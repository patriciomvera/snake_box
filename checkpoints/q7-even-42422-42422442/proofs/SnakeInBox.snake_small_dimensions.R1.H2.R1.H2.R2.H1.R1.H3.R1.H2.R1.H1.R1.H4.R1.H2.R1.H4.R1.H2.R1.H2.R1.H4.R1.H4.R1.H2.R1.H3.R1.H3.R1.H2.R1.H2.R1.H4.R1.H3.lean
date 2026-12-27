import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1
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
private def s31987 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3252619) (lf 8707655929791062081578) (lf 57349)) (node (lf 22542605918217) (lf 900827140072210486) (lf 22542605918217) (lf 22542605918217)) (node (lf 1135012671697354924) (lf 7084333437505344225310) (lf 1135012671697354924) (lf 1135012671697354924)) (node (lf 1925283) (lf 7822347334334842257472) (lf 1925283) (lf 1925283))) (node (node (lf 110512261243017) (lf 3359035) (lf 110512261243017) (lf 110512261243017)) (node (lf 11611234445) (lf 7600770210677578252312) (lf 11611234445) (lf 11611234445)) (node (lf 17248559281) (lf 9150368779262130241576) (lf 17248559281) (lf 17248559281)) (node (lf 16846282987) (lf 7010555456314998652936) (lf 16846282987) (lf 16846282987))) (node (node (lf 46732801155093) (lf 3482023) (lf 46732801155093) (lf 46732801155093)) (node (lf 532529) (lf 9371810764144247308312) (lf 532529) (lf 532529)) (node (lf 129756332376260) (lf 9150512896649229615148) (lf 129756332376260) (lf 129756332376260)) (node (lf 66528305913909) (lf 8781415867995595816972) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 87421510402190) (lf 107214866432028) (lf 87421510402190) (lf 87421510402190)) (node (lf 93696104703966975552176150) (lf 927840484519739420) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 2023575) (lf 7600923348458071916596) (lf 2023575) (lf 2023575)) (node (lf 16980598971) (lf 1098959680723943444) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 1597575) (lf 3473689) (lf 936845484885475376) (lf 1597575)) (node (lf 57727649128457) (lf 927848738507571264) (lf 57727649128457) (lf 57727649128457)) (node (lf 34638576148511) (lf 7379517371482252951582) (lf 34638576148511) (lf 34638576148511)) (node (lf 15638241477) (lf 9372081009808703979598) (lf 15638241477) (lf 15638241477))) (node (node (lf 11476787339) (lf 3227973) (lf 11476787339) (lf 11476787339)) (node (lf 34637904994343) (lf 6641602569237720039448) (lf 34637904994343) (lf 34637904994343)) (node (lf 15369674949) (lf 7822257249148155150376) (lf 15369674949) (lf 15369674949)) (node (lf 15906676909) (lf 7674701293364533772296) (lf 15906676909) (lf 15906676909))) (node (node (lf 7822230218758660702340) (lf 3375485) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 92487031301390908245950482) (lf 756691601501437980) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1071971074416656526) (lf 7084369475098456277038) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 9298276040563618382004) (lf 8707718963693170966540) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 319523) (lf 139651063988252) (lf 319523) (lf 319523)) (node (lf 35737953558553) (lf 954865381221548060) (lf 35737953558553) (lf 35737953558553)) (node (lf 16711885001) (lf 9372080995515052818484) (lf 16711885001) (lf 16711885001)) (node (lf 16980599021) (lf 765702100364902436) (lf 16980599021) (lf 16980599021)))) (node (node (node (lf 11074084997) (lf 3162407) (lf 9003083061446384140336) (lf 11074084997)) (node (lf 32438747504683) (lf 1135020368882270286) (lf 32438747504683) (lf 32438747504683)) (node (lf 106115691372719) (lf 9150449838557864919070) (lf 106115691372719) (lf 106115691372719)) (node (lf 16040911047) (lf 6493884492663606050824) (lf 16040911047) (lf 16040911047))) (node (node (lf 96217938911371) (lf 3539279) (lf 96217938911371) (lf 96217938911371)) (node (lf 105015240155307) (lf 7822203197156533583896) (lf 105015240155307) (lf 105015240155307)) (node (lf 99135754527523827993837576) (lf 7600842279266732589100) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 1144045712696983726) (lf 6493893502061884063756) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 6715326495144419672198) (lf 83567380234264) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 31339638579237) (lf 837761893560287260) (lf 31339638579237) (lf 31339638579237)) (node (lf 1728659) (lf 7822284274044454305838) (lf 1728659) (lf 1728659)) (node (lf 17114783975) (lf 9445525677347623534606) (lf 17114783975) (lf 17114783975))) (node (node (lf 125905692598437) (lf 810740302842593320) (lf 125905692598437) (lf 125905692598437)) (node (lf 94300641436780481776877608) (lf 1117005965339246620) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 137453047988378) (lf 9150539923744552026166) (lf 137453047988378) (lf 137453047988378)) (node (lf 141304358887615) (lf 1044925280483213348) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 10134610055) (lf 3195187) (lf 1153029265336860728) (lf 10134610055)) (node (lf 1417261) (lf 837753097467166744) (lf 1417261) (lf 1417261)) (node (lf 7084410014100092207262) (lf 9372062969021915398174) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1117020816129425608) (lf 7674584199774221926408) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 401421) (lf 3162467) (lf 401421) (lf 401421)) (node (lf 131404458746023) (lf 7822239225953552613400) (lf 131404458746023) (lf 131404458746023)) (node (lf 1663051) (lf 7084387488397454164012) (lf 1663051) (lf 1663051)) (node (lf 13577380158383141290032) (lf 7010501415318493364236) (lf 13577380158383141290032) (lf 13577380158383141290032))) (node (node (lf 2080612379) (lf 1135014318682636312) (lf 2080612379) (lf 2080612379)) (node (lf 134702322573477) (lf 1116987273641295900) (lf 134702322573477) (lf 134702322573477)) (node (lf 729159) (lf 9372062977818008420398) (lf 729159) (lf 729159)) (node (lf 141303956300009) (lf 6494019607249497178132) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 88859811084653856798556166) (lf 819750800632234030) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 16845856947) (lf 9150341752166807830558) (lf 16845856947) (lf 16845856947)) (node (lf 876647) (lf 9371846811632964010042) (lf 876647) (lf 876647)) (node (lf 8658067521) (lf 8707655927592038826022) (lf 8658067521) (lf 8658067521))))) (node (node (node (node (lf 90119) (lf 3326211) (lf 1044928579018096682) (lf 90119)) (node (lf 57727649128487) (lf 1135014320695902262) (lf 57727649128487) (lf 57727649128487)) (node (lf 138551351476396) (lf 9371729702649489375262) (lf 138551351476396) (lf 138551351476396)) (node (lf 1876069) (lf 9150539929242110165056) (lf 1876069) (lf 1876069))) (node (node (lf 900812294652502150) (lf 3522875) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 11879686285) (lf 9371657641756916432920) (lf 11879686285) (lf 11879686285)) (node (lf 1614019) (lf 6862999535715749363752) (lf 1614019) (lf 1614019)) (node (lf 15772246187) (lf 8707655911099364409352) (lf 15772246187) (lf 15772246187))) (node (node (lf 83418980840616371454885892) (lf 3195253) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 106114751766697) (lf 9298059816646293913624) (lf 106114751766697) (lf 106114751766697)) (node (lf 129756332327052) (lf 9298276000423524368428) (lf 129756332327052) (lf 129756332327052)) (node (lf 112434528969722038816768052) (lf 7231916387398939181068) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 855771350710796430) (lf 107215269134364) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 135801968418983) (lf 1144013269854748700) (lf 135801968418983) (lf 135801968418983)) (node (lf 8120901717) (lf 9371810779537410097204) (lf 8120901717) (lf 8120901717)) (node (lf 16846315707) (lf 9445777882225291624468) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 1335443) (lf 3490077) (lf 1098975073886732336) (lf 1335443)) (node (lf 128104447402149) (lf 1116999922857476160) (lf 128104447402149) (lf 128104447402149)) (node (lf 69823216705567) (lf 9297978755151535980574) (lf 69823216705567) (lf 69823216705567)) (node (lf 15906676901) (lf 9372081032898448162936) (lf 15906676901) (lf 15906676901))) (node (node (lf 1155085) (lf 3375433) (lf 1155085) (lf 1155085)) (node (lf 34637770743847) (lf 7379472332187444281368) (lf 34637770743847) (lf 34637770743847)) (node (lf 5302198343) (lf 9150449844055423057960) (lf 5302198343) (lf 5302198343)) (node (lf 8523735119) (lf 8781532959386884407304) (lf 8523735119) (lf 8523735119))) (node (node (lf 3691192343) (lf 3473789) (lf 3691192343) (lf 3691192343)) (node (lf 100617462112403) (lf 837756396002066460) (lf 100617462112403) (lf 100617462112403)) (node (lf 5436465225) (lf 9150404811357684154414) (lf 5436465225) (lf 5436465225)) (node (lf 2023543) (lf 6493992582353198022670) (lf 2023543) (lf 2023543))) (node (node (lf 1368227) (lf 878304192522305566) (lf 1368227) (lf 1368227)) (node (lf 66524279136281) (lf 900825483422728220) (lf 66524279136281) (lf 66524279136281)) (node (lf 1007709) (lf 9371783759039157452854) (lf 1007709) (lf 1007709)) (node (lf 16980549869) (lf 6567833613938326896676) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 13221601413) (lf 3326247) (lf 1044932977064607794) (lf 13221601413)) (node (lf 58827831861259) (lf 1135023667417153620) (lf 58827831861259) (lf 58827831861259)) (node (lf 140200686117039) (lf 7822320294045380313118) (lf 140200686117039) (lf 140200686117039)) (node (lf 1908841) (lf 8707493781512778776584) (lf 1908841) (lf 1908841))) (node (node (lf 113811198828687) (lf 3473749) (lf 113811198828687) (lf 113811198828687)) (node (lf 97318524477583) (lf 6715425574329711493144) (lf 97318524477583) (lf 97318524477583)) (node (lf 110514274869385) (lf 9371729710346070769708) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449976937) (lf 8559928838321111941132) (lf 7449976937) (lf 7449976937))) (node (node (lf 31337759285257) (lf 810737553325326360) (lf 31337759285257) (lf 31337759285257)) (node (lf 64324987412517) (lf 954855485616750620) (lf 64324987412517) (lf 64324987412517)) (node (lf 102762089264516544363790356) (lf 7600959373956556062766) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2039929) (lf 1071934784022183950) (lf 2039929) (lf 2039929))) (node (node (lf 125906229502117) (lf 1116985077504344104) (lf 125906229502117) (lf 125906229502117)) (node (lf 1531963) (lf 1135023662652096540) (lf 1531963) (lf 1531963)) (node (lf 778319) (lf 9372062982216054931510) (lf 778319) (lf 778319)) (node (lf 1153061709118554302) (lf 1153011673150717988) (lf 1153061709118554302) (lf 1153061709118554302)))) (node (node (node (lf 13356032135) (lf 3424565) (lf 1153055653616320568) (lf 13356032135)) (node (lf 24741897609229) (lf 954846689523630104) (lf 24741897609229) (lf 24741897609229)) (node (lf 1581121) (lf 6715389554328785485864) (lf 1581121) (lf 1581121)) (node (lf 1117020815994978472) (lf 6494001586253917896712) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 1204243) (lf 3309923) (lf 1204243) (lf 1204243)) (node (lf 8781505959783715651726) (lf 7084387477402337886232) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1925323) (lf 9371783753541599313964) (lf 1925323) (lf 1925323)) (node (lf 16577896691) (lf 6567788564747913576460) (lf 16577896691) (lf 16577896691))) (node (node (lf 10671579275) (lf 86865915133980) (lf 10671579275) (lf 10671579275)) (node (lf 16443154581) (lf 819750793317302300) (lf 16443154581) (lf 16443154581)) (node (lf 581655) (lf 7379517383576880857140) (lf 581655) (lf 581655)) (node (lf 1153058410315284712) (lf 792714902036152340) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 100616656707719) (lf 1135014320159031342) (lf 100616656707719) (lf 100616656707719)) (node (lf 9224227823600260169882) (lf 6641602572536254922782) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 106994141370981130044981282) (lf 9371873833230728282170) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249067257) (lf 801731996895559718) (lf 17249067257) (lf 17249067257))))) (node (node (node (node (lf 1106053) (lf 3178765) (lf 9445804915917683802154) (lf 1106053)) (node (lf 31339370061861) (lf 878307492936286266) (lf 31339370061861) (lf 31339370061861)) (node (lf 35738356244511) (lf 7379508364282998194206) (lf 35738356244511) (lf 35738356244511)) (node (lf 7852630117) (lf 9372062987713613070400) (lf 7852630117) (lf 7852630117))) (node (node (lf 2885787659) (lf 3277119) (lf 2885787659) (lf 2885787659)) (node (lf 130303739076749) (lf 6715371531134182948888) (lf 130303739076749) (lf 130303739076749)) (node (lf 46734143692805) (lf 9297969753449839362088) (lf 46734143692805) (lf 46734143692805)) (node (lf 8389501029) (lf 7674647250169005228040) (lf 8389501029) (lf 8389501029))) (node (node (lf 117110136283283) (lf 3408249) (lf 117110136283283) (lf 117110136283283)) (node (lf 105564995944616) (lf 9298086838244058185752) (lf 105564995944616) (lf 105564995944616)) (node (lf 100949364644900102929465358) (lf 6862999539014284247086) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 134706483601589) (lf 9002803818478277361676) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 253977) (lf 113262784528412) (lf 253977) (lf 253977)) (node (lf 1107986125593821334) (lf 927841584031383580) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 8120901657) (lf 9371846808334429126708) (lf 8120901657) (lf 8120901657)) (node (lf 70926889558125) (lf 9445831925420820168724) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 1409392645) (lf 3490079) (lf 8781505959779352690736) (lf 1409392645)) (node (lf 128104984289445) (lf 1144021520621748288) (lf 128104984289445) (lf 128104984289445)) (node (lf 69823216607263) (lf 7600896314765679738910) (lf 69823216607263) (lf 69823216607263)) (node (lf 1892455) (lf 950356289538883622) (lf 1892455) (lf 1892455))) (node (node (lf 11610988677) (lf 3490121) (lf 11610988677) (lf 11610988677)) (node (lf 61027123585067) (lf 9297933715856727310360) (lf 61027123585067) (lf 61027123585067)) (node (lf 13490512007) (lf 9298275998224501112872) (lf 13490512007) (lf 13490512007)) (node (lf 69826438291535) (lf 8781587002582412951560) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10671562903) (lf 3383707) (lf 10671562903) (lf 10671562903)) (node (lf 102816619585683) (lf 954849988058529820) (lf 102816619585683) (lf 102816619585683)) (node (lf 1712335) (lf 7379535394676855488558) (lf 1712335) (lf 1712335)) (node (lf 8121147447) (lf 8781397854696597929998) (lf 8121147447) (lf 8121147447))) (node (node (lf 55528894308389) (lf 954870333990141982) (lf 55528894308389) (lf 55528894308389)) (node (lf 31339638497305) (lf 1135012667535654940) (lf 31339638497305) (lf 31339638497305)) (node (lf 614427) (lf 9150449851752004452406) (lf 614427) (lf 614427)) (node (lf 115457138711704186634747998) (lf 8707655926492527198244) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 7231862348606289805445) (lf 3260715) (lf 8707718984583891894322) (lf 7231862348606289805445)) (node (lf 90068884532266470469812234) (lf 1144050657881211000) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 140200551866551) (lf 7822347315643144585246) (lf 140200551866551) (lf 140200551866551)) (node (lf 8121032777) (lf 6124985639985762959368) (lf 8121032777) (lf 8121032777))) (node (node (lf 927837191354310794) (lf 3424599) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 131403519221903) (lf 7600869289869380583448) (lf 131403519221903) (lf 131403519221903)) (node (lf 128107668906181) (lf 7379508371979579588652) (lf 128107668906181) (lf 128107668906181)) (node (lf 7449944113) (lf 8707529812508821061644) (lf 7449944113) (lf 7449944113))) (node (node (lf 119307280490633) (lf 864774695634100248) (lf 119307280490633) (lf 119307280490633)) (node (lf 64325255864341) (lf 783720896249823260) (lf 64325255864341) (lf 64325255864341)) (node (lf 134704470204565) (lf 9371846805035894243374) (lf 134704470204565) (lf 134704470204565)) (node (lf 113643749955258445950943320) (lf 9445831922122285285390) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 8412490009117514285188) (lf 878307491996762156) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 11585104749883086422042) (lf 1144052852273938460) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 17181638864) (lf 7822284280641524072506) (lf 17181638864) (lf 17181638864)) (node (lf 70927023841401) (lf 9445588739837034741796) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 2751668233) (lf 3408183) (lf 9445777908613570691140) (lf 2751668233)) (node (lf 59926672416805) (lf 6198817661073102192664) (lf 59926672416805) (lf 59926672416805)) (node (lf 4362592305) (lf 7822194198753371848744) (lf 4362592305) (lf 4362592305)) (node (lf 7315742763) (lf 7674593206973476683784) (lf 7315742763) (lf 7315742763))) (node (node (lf 12013707411) (lf 3178861) (lf 12013707411) (lf 12013707411)) (node (lf 3288719405) (lf 9150422813661565763608) (lf 3288719405) (lf 3288719405)) (node (lf 14027415693) (lf 9150449846254446313516) (lf 14027415693) (lf 14027415693)) (node (lf 9224480056519836713138) (lf 8707610877302113878028) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 837756402512576650) (lf 98966985670684) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 34638441930803) (lf 954858784151683100) (lf 34638441930803) (lf 34638441930803)) (node (lf 1777863) (lf 9297978767246163886132) (lf 1777863) (lf 1777863)) (node (lf 1153058410180968664) (lf 9002803822876323872788) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 6715398561535624495238) (lf 864790088797028387) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12550840493) (lf 7379472335485979164702) (lf 12550840493) (lf 12550840493)) (node (lf 1876163) (lf 9298276008120105762874) (lf 1876163) (lf 1876163)) (node (lf 17249050817) (lf 1098969576328593446) (lf 17249050817) (lf 17249050817))))) (node (node (node (node (lf 1597573) (lf 3178773) (lf 8781451916583824146480) (lf 1597573)) (node (lf 57728185999397) (lf 1135014320964337722) (lf 57728185999397) (lf 57728185999397)) (node (lf 69823350956087) (lf 9297969747952281223198) (lf 69823350956087) (lf 69823350956087)) (node (lf 7852564517) (lf 9298113886230101524552) (lf 7852564517) (lf 7852564517))) (node (node (lf 10403029131) (lf 3522881) (lf 10403029131) (lf 10403029131)) (node (lf 26941189349415) (lf 9150341748868272947224) (lf 26941189349415) (lf 26941189349415)) (node (lf 14295834821) (lf 9150404808059149271080) (lf 14295834821) (lf 14295834821)) (node (lf 139104127639725) (lf 1044909887320424456) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 117110136283269) (lf 3506553) (lf 117110136283269) (lf 117110136283269)) (node (lf 32439150206995) (lf 9371900836136794882072) (lf 32439150206995) (lf 32439150206995)) (node (lf 113813078204559) (lf 9150395804158429397038) (lf 113813078204559) (lf 113813078204559)) (node (lf 139104664330421) (lf 8781451896792614846476) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 4362313753) (lf 136352529055772) (lf 4362313753) (lf 4362313753)) (node (lf 31339772813353) (lf 1144014369366392860) (lf 31339772813353) (lf 31339772813353)) (node (lf 14564368537) (lf 9371873829932193398836) (lf 14564368537) (lf 14564368537)) (node (lf 14020102025499227553884) (lf 8707610890496253411364) (lf 14020102025499227553884) (lf 14020102025499227553884)))) (node (node (node (lf 4630683653) (lf 3227941) (lf 9445777897618454413360) (lf 4630683653)) (node (lf 1044928033423917192) (lf 1144024269602144328) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 106115691405495) (lf 9371783745845017919518) (lf 106115691405495) (lf 106115691405495)) (node (lf 16040927463) (lf 1153052355081388115) (lf 16040927463) (lf 16040927463))) (node (node (lf 5301723143) (lf 3408207) (lf 5301723143) (lf 5301723143)) (node (lf 61026049777679) (lf 6862972505321892069400) (lf 61026049777679) (lf 61026049777679)) (node (lf 57729796874309) (lf 6715398563727063498796) (lf 57729796874309) (lf 57729796874309)) (node (lf 140203773452495) (lf 9445777875628221857800) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 12282159251) (lf 3506559) (lf 12282159251) (lf 12282159251)) (node (lf 8929043885775664726162) (lf 774711497837576220) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 942163) (lf 9297996778346138517550) (lf 942163) (lf 942163)) (node (lf 16712130791) (lf 7010555459613533536270) (lf 16712130791) (lf 16712130791))) (node (node (lf 88255274414891845003001860) (lf 1144001175226966046) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 66524816023593) (lf 1117002666804314140) (lf 66524816023593) (lf 66524816023593)) (node (lf 1728667) (lf 9298059833138968330294) (lf 1728667) (lf 1728667)) (node (lf 115457101795695841518534718) (lf 8707664933691781955620) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 9597689991) (lf 3457325) (lf 8781713126461723738162) (lf 9597689991)) (node (lf 8633913991695816810658) (lf 774702701744455704) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 105015642808479) (lf 9150539910550412492830) (lf 105015642808479) (lf 105015642808479)) (node (lf 108807751456828358694338600) (lf 8559955857719852957704) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 122889) (lf 3391835) (lf 122889) (lf 122889)) (node (lf 105015105904783) (lf 9371756720948718764056) (lf 105015105904783) (lf 105015105904783)) (node (lf 8560226109437932765320) (lf 6863008545114027376684) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 8657936433) (lf 6272631652368769122316) (lf 8657936433) (lf 8657936433))) (node (node (lf 972861642219094152) (lf 927848735823216664) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 11363716797751741415444) (lf 864785690750451740) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 9002984002601856041108) (lf 9150539919346505515054) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 113643749955258445145505848) (lf 9002749779680795328532) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 30239724216359) (lf 1116987276527599660) (lf 30239724216359) (lf 30239724216359)) (node (lf 12819325083) (lf 6715371534432717832222) (lf 12819325083) (lf 12819325083)) (node (lf 843877) (lf 7600959380553625829434) (lf 843877) (lf 843877)) (node (lf 70927023808577) (lf 6567833615037838524454) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 92919001325703) (lf 3211577) (lf 92919001325703) (lf 92919001325703)) (node (lf 11068532859376786243596) (lf 6715326495137909162008) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 11806492703664705568816) (lf 6641611585233067819048) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 16040960235) (lf 7231889363602151653384) (lf 16040960235) (lf 16040960235))) (node (node (lf 1220629) (lf 3375473) (lf 1220629) (lf 1220629)) (node (lf 4362477613) (lf 7600923333064909127704) (lf 4362477613) (lf 4362477613)) (node (lf 15906513093) (lf 9150485875051465343020) (lf 15906513093) (lf 15906513093)) (node (lf 68727329415253) (lf 6567806579146423091212) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 4228112399) (lf 100060054863900) (lf 4228112399) (lf 4228112399)) (node (lf 34638307680295) (lf 819754091852234780) (lf 34638307680295) (lf 34638307680295)) (node (lf 2023635) (lf 7600896326860307644468) (lf 2023635) (lf 2023635)) (node (lf 8523833403) (lf 9445534687845413175316) (lf 8523833403) (lf 8523833403))) (node (node (lf 8486322024707295297670) (lf 954862087988478004) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16980123829) (lf 9371720695450234617886) (lf 16980123829) (lf 16980123829)) (node (lf 1892547) (lf 7822320312737077985344) (lf 1892547) (lf 1892547)) (node (lf 3187075) (lf 9445804913718660546598) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 90117) (lf 3285391) (lf 801734195918815274) (lf 90117)) (node (lf 57727112241189) (lf 927848737836482614) (lf 57727112241189) (lf 57727112241189)) (node (lf 138551351525556) (lf 7379481342685233922078) (lf 138551351525556) (lf 138551351525556)) (node (lf 1990851) (lf 9150512907644345892928) (lf 1990851) (lf 1990851))) (node (node (lf 756688309476966532) (lf 3391803) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 15906218155) (lf 7822131139562495524888) (lf 15906218155) (lf 15906218155)) (node (lf 140750441922736) (lf 9297942731852075089960) (lf 140750441922736) (lf 140750441922736)) (node (lf 16040943819) (lf 7231916385199915925512) (lf 16040943819) (lf 16040943819))) (node (node (lf 46731190509573) (lf 3506545) (lf 46731190509573) (lf 46731190509573)) (node (lf 97318524526761) (lf 7600959361861928157208) (lf 97318524526761) (lf 97318524526761)) (node (lf 114362766885004) (lf 9298086849239174463532) (lf 114362766885004) (lf 114362766885004)) (node (lf 68727329300565) (lf 6567833600744187363340) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 104464276209814) (lf 105557411520540) (lf 104464276209814) (lf 104464276209814)) (node (lf 105015642841255) (lf 954862082686615580) (lf 105015642841255) (lf 105015642841255)) (node (lf 1108004269683425430) (lf 7822284277342989189172) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 17114816755) (lf 1153002877057695764) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 1204363) (lf 3490073) (lf 1044931877552980016) (lf 1204363)) (node (lf 57728185999369) (lf 954868685058244672) (lf 57728185999369) (lf 57728185999369)) (node (lf 69823216705591) (lf 7600878300367170224158) (lf 69823216705591) (lf 69823216705591)) (node (lf 15638241445) (lf 9298276022413756923988) (lf 15638241445) (lf 15638241445))) (node (node (lf 13624270987) (lf 3260741) (lf 13624270987) (lf 13624270987)) (node (lf 26941189316623) (lf 6715389545532692463640) (lf 26941189316623) (lf 26941189316623)) (node (lf 14295801989) (lf 9297996775047603634216) (lf 14295801989) (lf 14295801989)) (node (lf 16980484269) (lf 8707718961494147710984) (lf 16980484269) (lf 16980484269))) (node (node (lf 954862087049461892) (lf 3391869) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 92487031319405306755432466) (lf 774706000279355420) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1071970524325265550) (lf 7379517380278345973806) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 9150688575524852891828) (lf 8781505939988143390732) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 352291) (lf 810737553727979550) (lf 352291) (lf 352291)) (node (lf 66524816023607) (lf 1116994970222805020) (lf 66524816023607) (lf 66524816023607)) (node (lf 14564270233) (lf 7084387493895012302902) (lf 14564270233) (lf 14564270233)) (node (lf 141304224719085) (lf 7010528450110397169700) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 13221568645) (lf 3211559) (lf 9445804919216218685488) (lf 13221568645)) (node (lf 32438613270539) (lf 1144027568137027662) (lf 32438613270539) (lf 32438613270539)) (node (lf 106115691372703) (lf 9298023791147809767454) (lf 106115691372703) (lf 106115691372703)) (node (lf 16040911015) (lf 630578718380752904) (lf 16040911015) (lf 16040911015))) (node (node (lf 113810124955787) (lf 3375445) (lf 113810124955787) (lf 113810124955787)) (node (lf 97318524510351) (lf 9150368770466037219352) (lf 97318524510351) (lf 97318524510351)) (node (lf 99135754527527676485877768) (lf 7822203208151649861676) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1076488969238724782) (lf 6567680478356856487948) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1253401) (lf 107212584484888) (lf 1253401) (lf 1253401)) (node (lf 31339638579221) (lf 864783491727163420) (lf 31339638579221) (lf 31339638579221)) (node (lf 1744981) (lf 9150449847353957941294) (lf 1744981) (lf 1744981)) (node (lf 17114783927) (lf 801718802756026382) (lf 17114783927) (lf 17114783927))) (node (node (lf 99517145063557) (lf 810740296400142376) (lf 99517145063557) (lf 99517145063557)) (node (lf 94300641405253634983526424) (lf 1135020364117164060) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 8389369941) (lf 9298113876334496874550) (lf 8389369941) (lf 8389369941)) (node (lf 140204310388927) (lf 1062939679261130788) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 11208351879) (lf 3227955) (lf 1062963868517138488) (lf 11208351879)) (node (lf 26941055131685) (lf 864774695634042904) (lf 26941055131685) (lf 26941055131685)) (node (lf 9371810785588751548590) (lf 9372080983420424912926) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 1117020816129425576) (lf 8560027915313891016712) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 401417) (lf 3195235) (lf 401417) (lf 401417)) (node (lf 131403384938639) (lf 9150404799263056248856) (lf 131403384938639) (lf 131403384938639)) (node (lf 7181295691) (lf 7379535393577343860780) (lf 7181295691) (lf 7181295691)) (node (lf 1990771) (lf 8707601870102859120652) (lf 1990771) (lf 1990771))) (node (node (lf 3959660571) (lf 1144003925751349272) (lf 3959660571) (lf 3959660571)) (node (lf 134702322573461) (lf 1135001672419213340) (lf 134702322573461) (lf 134702322573461)) (node (lf 974937) (lf 9372080992216517935150) (lf 974937) (lf 974937)) (node (lf 141303956283625) (lf 765693304271880212) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 88859811120682653817520134) (lf 837765199141748782) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12550758555) (lf 9297915704756752678942) (lf 12550758555) (lf 12550758555)) (node (lf 942183) (lf 7822347331036307374138) (lf 942183) (lf 942183)) (node (lf 8658034753) (lf 8781442903887011250214) (lf 8658034753) (lf 8658034753))))) (node (node (node (node (lf 155655) (lf 3350935) (lf 1062942977796014122) (lf 155655)) (node (lf 31338833174537) (lf 1144014371850010678) (lf 31338833174537) (lf 31338833174537)) (node (lf 1564735) (lf 6715425577628246376478) (lf 1564735) (lf 1564735)) (node (lf 7852597349) (lf 9298113881832055013440) (lf 7852597349) (lf 7852597349))) (node (node (lf 900812294652502148) (lf 3162431) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 15906250925) (lf 6346436649659320827928) (lf 15906250925) (lf 15906250925)) (node (lf 1630403) (lf 7084360464600666636328) (lf 1630403) (lf 1630403)) (node (lf 1941613) (lf 9002803816279254106120) (lf 1941613) (lf 1941613))) (node (node (lf 83418980840616371656237060) (lf 3277173) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 864788446912544936) (lf 9371846792941266337816) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1695823) (lf 9372062976718496792620) (lf 1695823) (lf 1695823)) (node (lf 112434676557187076642734132) (lf 8560081960708442816524) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 2080612377) (lf 109962102112284) (lf 2080612377) (lf 2080612377)) (node (lf 855784546461073558) (lf 837769590141796380) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 5973385241) (lf 7822320306140008218676) (lf 5973385241) (lf 5973385241)) (node (lf 16846250171) (lf 8781713109969049321492) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1597587) (lf 3522845) (lf 1153018270220484656) (lf 1597587)) (node (lf 97318121824393) (lf 1135012670153392192) (lf 97318121824393) (lf 97318121824393)) (node (lf 34638307647519) (lf 9371765731446508404766) (lf 34638307647519) (lf 34638307647519)) (node (lf 16443547845) (lf 116007603994632) (lf 16443547845) (lf 16443547845))) (node (node (lf 3020136461) (lf 3408201) (lf 3020136461) (lf 3020136461)) (node (lf 25841409253391) (lf 7600833261072361553944) (lf 25841409253391) (lf 25841409253391)) (node (lf 6912811079) (lf 9298023796645367906344) (lf 6912811079) (lf 6912811079)) (node (lf 8523735087) (lf 9002893888271801679880) (lf 8523735087) (lf 8523735087))) (node (node (lf 3691175955) (lf 3506557) (lf 3691175955) (lf 3691175955)) (node (lf 133602945179827) (lf 864777994168942620) (lf 133602945179827) (lf 133602945179827)) (node (lf 663631) (lf 9297978763947629002798) (lf 663631) (lf 663631)) (node (lf 8121147507) (lf 8707601871202370748430) (lf 8121147507) (lf 8121147507))) (node (node (lf 1400995) (lf 864780749256523806) (lf 1400995) (lf 1400995)) (node (lf 35737953542185) (lf 927847081589604380) (lf 35737953542185) (lf 35737953542185)) (node (lf 680011) (lf 7379562420672666271798) (lf 680011) (lf 680011)) (node (lf 1153060609606975724) (lf 792723698129174564) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 11074183301) (lf 3162411) (lf 1062947375842525234) (lf 11074183301)) (node (lf 90067113590792198824411146) (lf 1144030864524427348) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 140200686117023) (lf 9150485867354883948574) (lf 140200686117023) (lf 140200686117023)) (node (lf 8121032807) (lf 6493893499862860808200) (lf 8121032807) (lf 8121032807))) (node (node (lf 783713206178758790) (lf 3490133) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 131403519221927) (lf 6862999526919656341528) (lf 131403519221927) (lf 131403519221927)) (node (lf 114912455614601) (lf 6715425585324827770924) (lf 114912455614601) (lf 114912455614601)) (node (lf 8657952877) (lf 8781289767206029213708) (lf 8657952877) (lf 8657952877))) (node (node (lf 3825410057) (lf 819744752580083736) (lf 3825410057) (lf 3825410057)) (node (lf 64324987412501) (lf 1116985074618007580) (lf 64324987412501) (lf 64324987412501)) (node (lf 102762974726248130400632852) (lf 7822320302841473335342) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 70926621122617) (lf 8781713106670514438158) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 125906229436549) (lf 1116999921246863400) (lf 125906229436549) (lf 125906229436549)) (node (lf 34638576115755) (lf 1144030862041055260) (lf 34638576115755) (lf 34638576115755)) (node (lf 1040479) (lf 9372080996614564446262) (lf 1040479) (lf 1040479)) (node (lf 1153061708850118846) (lf 8707718976887310499876) (lf 1153061708850118846) (lf 1153061708850118846)))) (node (node (node (lf 1122313) (lf 3506485) (lf 9445777905315035807806) (lf 1122313)) (node (lf 59926403964965) (lf 1116976278524887064) (lf 59926403964965) (lf 59926403964965)) (node (lf 35738356228145) (lf 6862963506918730334248) (lf 35738356228145) (lf 35738356228145)) (node (lf 1925227) (lf 6567788562548890320904) (lf 1925227) (lf 1925227))) (node (node (lf 3422724115) (lf 3342691) (lf 3422724115) (lf 3422724115)) (node (lf 8781505959783715618958) (lf 7379535382582227583000) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1663115) (lf 7379562415175108132908) (lf 1663115) (lf 1663115)) (node (lf 16443662515) (lf 747674507715854348) (lf 16443662515) (lf 16443662515))) (node (node (lf 12550660251) (lf 107212987154460) (lf 12550660251) (lf 12550660251)) (node (lf 134702322458773) (lf 837765192095219740) (lf 134702322458773) (lf 134702322458773)) (node (lf 974871) (lf 7600878312461798129716) (lf 974871) (lf 974871)) (node (lf 1153058410315284696) (lf 7010555462912068419604) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 127005875314855) (lf 1144009973803499566) (lf 127005875314855) (lf 127005875314855)) (node (lf 12953542837) (lf 6715389548831227346974) (lf 12953542837) (lf 12953542837)) (node (lf 1892581) (lf 9150539925943575281722) (lf 1892581) (lf 1892581)) (node (lf 141304358969537) (lf 882796790993584166) (lf 141304358969537) (lf 141304358969537))))) (node (node (node (node (lf 1138821) (lf 3244301) (lf 801737494453698608) (lf 1138821)) (node (lf 26940786647049) (lf 927848738104918074) (lf 26940786647049) (lf 26940786647049)) (node (lf 69823350956091) (lf 7600869293167915466782) (lf 69823350956091) (lf 69823350956091)) (node (lf 7315693637) (lf 9372081002112122585152) (lf 7315693637) (lf 7315693637))) (node (node (lf 2885804043) (lf 3350935) (lf 2885804043) (lf 2885804043)) (node (lf 15906218125) (lf 6862945483724127797272) (lf 15906218125) (lf 15906218125)) (node (lf 11953940559313576148996) (lf 9371756729744811786280) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7315693613) (lf 855758700152291336) (lf 7315693613) (lf 7315693613))) (node (node (lf 99516071190661) (lf 3424633) (lf 99516071190661) (lf 99516071190661)) (node (lf 1466419) (lf 9371873814539030609944) (lf 1466419) (lf 1466419)) (node (lf 100949364644900102929432590) (lf 7084360467899201519662) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 136905641205973) (lf 9445525676248111906828) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 4362330137) (lf 116559171977244) (lf 4362330137) (lf 4362330137)) (node (lf 1107989974220062870) (lf 954863182198259740) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1777877) (lf 7822347327737772490804) (lf 1777877) (lf 1777877)) (node (lf 114852675792889672658419804) (lf 6494001601647080685604) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 2483134469) (lf 3522847) (lf 9002866888664269963312) (lf 2483134469)) (node (lf 128104447385737) (lf 954873085252239432) (lf 128104447385737) (lf 128104447385737)) (node (lf 96111964126363120197550110) (lf 7822257243650597011486) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 7449944167) (lf 950357389721616432) (lf 7449944167) (lf 7449944167))) (node (node (lf 94567463469188) (lf 3244363) (lf 94567463469188) (lf 94567463469188)) (node (lf 61026049810447) (lf 9371720692151699734552) (lf 61026049810447) (lf 61026049810447)) (node (lf 8486430125394151096454) (lf 9372062974519473537064) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 69826438094895) (lf 9002947931467330224136) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 10268893319) (lf 3408255) (lf 10268893319) (lf 10268893319)) (node (lf 133603213631667) (lf 1116979577059786780) (lf 133603213631667) (lf 133603213631667)) (node (lf 14027448521) (lf 7600896323561772761134) (lf 14027448521) (lf 14027448521)) (node (lf 8523800631) (lf 9445480641351349747726) (lf 8523800631) (lf 8523800631))) (node (node (lf 88253503491431971867082756) (lf 1116999920575774750) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 66524279119913) (lf 1144019866924613660) (lf 66524279119913) (lf 66524279119913)) (node (lf 1007643) (lf 9298023804341949300790) (lf 1007643) (lf 1007643)) (node (lf 115457138711704186634616894) (lf 8781442902787499622436) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 1105927) (lf 3309867) (lf 8781505960878864318514) (lf 1105927)) (node (lf 90068884532267569981440010) (lf 1144052856904466556) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 105015911243935) (lf 9150512888952648220702) (lf 105015911243935) (lf 105015911243935)) (node (lf 8121032745) (lf 6493920521460625080328) (lf 8121032745) (lf 8121032745))) (node (node (lf 927837191354310790) (lf 3473751) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 105015105904807) (lf 7822230218754297856024) (lf 105015105904807) (lf 105015105904807)) (node (lf 128107132035209) (lf 7822230229749414133804) (lf 128107132035209) (lf 128107132035209)) (node (lf 8657952817) (lf 8781316788803793485836) (lf 8657952817) (lf 8657952817))) (node (node (lf 84122707067016) (lf 864780748853870616) (lf 84122707067016) (lf 84122707067016)) (node (lf 64324987297813) (lf 810742494416699420) (lf 64324987297813) (lf 64324987297813)) (node (lf 1098997070630109380) (lf 9150512897748741242926) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 113643749955258445950943288) (lf 6493992585651732906004) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 8412526037914533249156) (lf 900814494413422636) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 94905178124557991190806554) (lf 6346436652957855711262) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1769680) (lf 9150449853951027707962) (lf 1769680) (lf 1769680)) (node (lf 8658083965) (lf 8781695104366632828964) (lf 8658083965) (lf 8658083965)))) (node (node (node (lf 4899151881) (lf 3506487) (lf 9445804950002544263272) (lf 4899151881)) (node (lf 59926672416781) (lf 6346391613663047041048) (lf 59926672416781) (lf 59926672416781)) (node (lf 4362543153) (lf 9150359772062875484200) (lf 4362543153) (lf 4362543153)) (node (lf 7449960491) (lf 8560036922513145774088) (lf 7449960491) (lf 7449960491))) (node (node (lf 12013723795) (lf 3244397) (lf 12013723795) (lf 12013723795)) (node (lf 3288719401) (lf 9297996766251510611992) (lf 3288719401) (lf 3288719401)) (node (lf 15906463941) (lf 9298023798844391161900) (lf 15906463941) (lf 15906463941)) (node (lf 2007157) (lf 8781397853597086302220) (lf 2007157) (lf 2007157))) (node (node (lf 1946329101) (lf 107214463729692) (lf 1946329101) (lf 1946329101)) (node (lf 31339772796967) (lf 1116988373152940060) (lf 31339772796967) (lf 31339772796967)) (node (lf 2023641) (lf 9371765743541136310324) (lf 2023641) (lf 2023641)) (node (lf 2056315) (lf 9445525680646158417940) (lf 2056315) (lf 2056315))) (node (node (lf 8486322024707362447522) (lf 864790095440904244) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 16980074677) (lf 7822194193255813709854) (lf 16980074677) (lf 16980074677)) (node (lf 1876131) (lf 9372062984415078187066) (lf 1876131) (lf 1876131)) (node (lf 17249018049) (lf 9445588740936546369574) (lf 17249018049) (lf 17249018049))))) (node (node (node (node (lf 1138823) (lf 3277077) (lf 9002812845468741419056) (lf 1138823)) (node (lf 57727112224777) (lf 1144021520219095098) (lf 57727112224777) (lf 57727112224777)) (node (lf 69823350956079) (lf 9371756724247253647390) (lf 69823350956079) (lf 69823350956079)) (node (lf 6778560549) (lf 9372062992111659581512) (lf 6778560549) (lf 6778560549))) (node (node (lf 11476770955) (lf 3547567) (lf 11476770955) (lf 11476770955)) (node (lf 34637904994347) (lf 9297915701458217795608) (lf 34637904994347) (lf 34637904994347)) (node (lf 15369576645) (lf 9297978760649094119464) (lf 15369576645) (lf 15369576645)) (node (lf 15906726061) (lf 1062924286098341896) (lf 15906726061) (lf 15906726061))) (node (node (lf 810731505810817156) (lf 3539321) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 63225878470707) (lf 9298275989428408090648) (lf 63225878470707) (lf 63225878470707)) (node (lf 131405532684431) (lf 9297969756748374245422) (lf 131405532684431) (lf 131405532684431)) (node (lf 134705544077493) (lf 1044912086343680012) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 532509) (lf 138549404860444) (lf 532509) (lf 532509)) (node (lf 31339772813337) (lf 864793387331960860) (lf 31339772813337) (lf 31339772813337)) (node (lf 1777865) (lf 9371900851529957670964) (lf 1777865) (lf 1777865)) (node (lf 14020088513050675347548) (lf 9445480653445977653284) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 4630814725) (lf 3260709) (lf 8781713125362212110384) (lf 4630814725)) (node (lf 1044931881915957384) (lf 954876381639639118) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 106115691405487) (lf 7379562407478526738462) (lf 106115691405487) (lf 106115691405487)) (node (lf 16577798375) (lf 5239505895649074839560) (lf 16577798375) (lf 16577798375))) (node (node (lf 5301854223) (lf 3440975) (lf 5301854223) (lf 5301854223)) (node (lf 61027123585039) (lf 7084333434206809341976) (lf 61027123585039) (lf 61027123585039)) (node (lf 99135754527527676485877828) (lf 6862972516317008347180) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 140203773452463) (lf 5460875833932270125068) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10671546503) (lf 3539327) (lf 10671546503) (lf 10671546503)) (node (lf 8929061900174174208146) (lf 783718697226534940) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1745107) (lf 9371783754641110941742) (lf 1745107) (lf 1745107)) (node (lf 16712130743) (lf 8560081961807954444302) (lf 16712130743) (lf 16712130743))) (node (node (lf 88255274414894044026257412) (lf 1144021518340046878) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 66524816023577) (lf 1135017065582231580) (lf 66524816023577) (lf 66524816023577)) (node (lf 2056395) (lf 7822347328837284118582) (lf 2056395) (lf 2056395)) (node (lf 141304358985975) (lf 9002812838871671652388) (lf 141304358985975) (lf 141304358985975)))) (node (node (node (lf 10134560903) (lf 3457327) (lf 1062953972912341048) (lf 10134560903)) (node (lf 8633859947400709554314) (lf 783709901133414424) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 140200551833775) (lf 9298113863140357341214) (lf 140200551833775) (lf 140200551833775)) (node (lf 136904835915945) (lf 8781316786604770230280) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 3288457225) (lf 3490139) (lf 3288457225) (lf 3288457225)) (node (lf 131404458746027) (lf 6863008534118911098904) (lf 131404458746027) (lf 131404458746027)) (node (lf 8560262138234951729288) (lf 7084369473998944649260) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 8657903665) (lf 6493992581253686394892) (lf 8657903665) (lf 8657903665))) (node (node (lf 118757524684936) (lf 954852741401444376) (lf 118757524684936) (lf 118757524684936)) (node (lf 12148170917) (lf 900814488306286620) (lf 12148170917) (lf 12148170917)) (node (lf 1098995421161226388) (lf 9298113871936450363438) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 113643749955257345633878072) (lf 9445471637450629873684) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 56628540137479) (lf 1116999921515298860) (lf 56628540137479) (lf 56628540137479)) (node (lf 16845889723) (lf 6862945487022662680606) (lf 16845889723) (lf 16845889723)) (node (lf 876645) (lf 7822320309438543102010) (lf 876645) (lf 876645)) (node (lf 8658083905) (lf 792724797640802342) (lf 8658083905) (lf 8658083905)))) (node (node (node (lf 110511187370119) (lf 3277113) (lf 110511187370119) (lf 110511187370119)) (node (lf 11879686315) (lf 6862900447727854010392) (lf 11879686315) (lf 11879686315)) (node (lf 12953575601) (lf 6715398561528040243240) (lf 12953575601) (lf 12953575601)) (node (lf 16846266603) (lf 7674611221371986198536) (lf 16846266603) (lf 16846266603))) (node (node (lf 46730922074131) (lf 3408241) (lf 46730922074131) (lf 46730922074131)) (node (lf 401453) (lf 7822284261949826400280) (lf 401453) (lf 401453)) (node (lf 14027366541) (lf 9298059827641410191404) (lf 14027366541) (lf 14027366541)) (node (lf 68727597867093) (lf 765688906225369100) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 86441664369572064459407374) (lf 107214597963804) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 30239992635415) (lf 837768490630152220) (lf 30239992635415) (lf 30239992635415)) (node (lf 1728663) (lf 9297996781644673400884) (lf 1728663) (lf 1728663)) (node (lf 8255266875) (lf 936830091722686484) (lf 8255266875) (lf 8255266875))) (node (node (lf 1384489) (lf 1116999922052169780) (lf 1384489) (lf 1384489)) (node (lf 16980123821) (lf 6641611579735509680158) (lf 16980123821) (lf 16980123821)) (node (lf 1892515) (lf 9150485886046581620800) (lf 1892515) (lf 1892515)) (node (lf 3195139) (lf 6567833617236861780010) (lf 3195139) (lf 3195139)))))) (node (node (node (node (node (lf 155653) (lf 3293443) (lf 8707664936990316838954) (lf 155653)) (node (lf 31339370061863) (lf 954863187500105782) (lf 31339370061863) (lf 31339370061863)) (node (lf 138551351525548) (lf 9150368773764572102686) (lf 138551351525548) (lf 138551351525548)) (node (lf 1990819) (lf 9298086860234290741312) (lf 1990819) (lf 1990819))) (node (node (lf 900803497552822404) (lf 3473723) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 130303739125901) (lf 9150296712871999160344) (lf 130303739125901) (lf 130303739125901)) (node (lf 565315) (lf 9371729708147047514152) (lf 565315) (lf 565315)) (node (lf 16040943787) (lf 7674638242969750470664) (lf 16040943787) (lf 16040943787))) (node (node (lf 46732801187861) (lf 3359091) (lf 46732801187861) (lf 46732801187861)) (node (lf 106114751783085) (lf 7822320290746845429784) (lf 106114751783085) (lf 106114751783085)) (node (lf 129756332376204) (lf 9150539918246993887276) (lf 129756332376204) (lf 129756332376204)) (node (lf 68727329169461) (lf 792710503989641228) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 104464276209806) (lf 105564055535644) (lf 104464276209806) (lf 104464276209806)) (node (lf 105015642841239) (lf 1116991671687872540) (lf 105015642841239) (lf 105015642841239)) (node (lf 1777753) (lf 9150449850652492824628) (lf 1777753) (lf 1777753)) (node (lf 17114816747) (lf 9445588731040941719572) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 1335435) (lf 3375389) (lf 1062946276330897456) (lf 1335435)) (node (lf 97318121824421) (lf 954870336271843392) (lf 97318121824421) (lf 97318121824421)) (node (lf 34638576082975) (lf 7822239229252087496734) (lf 34638576082975) (lf 34638576082975)) (node (lf 16443613413) (lf 9372062998708729348180) (lf 16443613413) (lf 16443613413))) (node (node (lf 11476885643) (lf 3293509) (lf 11476885643) (lf 11476885643)) (node (lf 61026184060967) (lf 6862963498122637312024) (lf 61026184060967) (lf 61026184060967)) (node (lf 8412670170696942895236) (lf 9371783751342576058408) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1135037413930598572) (lf 9445588724443871952904) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 954862087250813060) (lf 3416479) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 92487031319406406267060242) (lf 810734797835190300) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 1712209) (lf 7600878309163263246382) (lf 1712209) (lf 1712209)) (node (lf 9298262528114529304756) (lf 8781713105571002810380) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 417827) (lf 819744752982736926) (lf 417827) (lf 417827)) (node (lf 31339772715033) (lf 1135009369000722460) (lf 31339772715033) (lf 31339772715033)) (node (lf 16711884953) (lf 9150422830154240180278) (lf 16711884953) (lf 16711884953)) (node (lf 17249050869) (lf 8707628904894762926116) (lf 17249050869) (lf 17249050869)))) (node (node (node (lf 10000375941) (lf 3227943) (lf 855781789896474674) (lf 10000375941)) (node (lf 58827831877675) (lf 1117009266760155220) (lf 58827831877675) (lf 58827831877675)) (node (lf 140200686117047) (lf 9371810767442782191646) (lf 140200686117047) (lf 140200686117047)) (node (lf 16577781927) (lf 7010393326728413020168) (lf 16577781927) (lf 16577781927))) (node (node (lf 96217938911367) (lf 3391829) (lf 96217938911367) (lf 96217938911367)) (node (lf 131403519221931) (lf 9297942723055982067736) (lf 131403519221931) (lf 131403519221931)) (node (lf 99135754527527676485861384) (lf 9150368781461153497132) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1144045712696787118) (lf 639588116658765836) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 1677893641) (lf 783715955561054232) (lf 1677893641) (lf 1677893641)) (node (lf 64325255864371) (lf 900812289282998300) (lf 64325255864371) (lf 64325255864371)) (node (lf 64327135043605) (lf 9298023799943902789678) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577781943) (lf 8781451897892126474254) (lf 16577781943) (lf 16577781943))) (node (node (lf 125906229469349) (lf 878307491728326696) (lf 125906229469349) (lf 125906229469349)) (node (lf 94300641436780481776779288) (lf 1144027563506122780) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (node (lf 6241820701) (lf 9371900852629469298742) (lf 6241820701) (lf 6241820701)) (node (lf 1153061709118619886) (lf 1071946878650089508) (lf 1153061709118619886) (lf 1153061709118619886)))) (node (node (node (lf 13355835527) (lf 3277107) (lf 1153049056546455608) (lf 13355835527)) (node (lf 26941055131661) (lf 900803493189877784) (lf 26941055131661) (lf 26941055131661)) (node (lf 9371810785588751548574) (lf 6420241649148895789096) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1049465172316979368) (lf 8781388844198808289288) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 663561) (lf 3228003) (lf 663561) (lf 663561)) (node (lf 131404458745999) (lf 9297978751853001097240) (lf 131404458745999) (lf 131404458745999)) (node (lf 12175328513094792527882) (lf 7600896322462261133356) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7852679219) (lf 8781388846397831544844) (lf 7852679219) (lf 7852679219))) (node (node (lf 3959676955) (lf 1144021517937393688) (lf 3959676955) (lf 3959676955)) (node (lf 12148056213) (lf 1144008871808172060) (lf 12148056213) (lf 12148056213)) (node (lf 729111) (lf 6863008549512073887796) (lf 729111) (lf 729111)) (node (lf 136905641238745) (lf 7010528441314304147476) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 88859811120685952352403462) (lf 878307492130979886) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 16845856939) (lf 9371702681051725103134) (lf 16845856939) (lf 16845856939)) (node (lf 843843) (lf 9150512904345811009594) (lf 843843) (lf 843843)) (node (lf 17249067261) (lf 9002803832771928522790) (lf 17249067261) (lf 17249067261))))) (node (node (node (node (lf 548875) (lf 3482023) (lf 1153014971685601322) (lf 548875)) (node (lf 57728185999399) (lf 1144021519950659638) (lf 57728185999399) (lf 57728185999399)) (node (lf 35738356244535) (lf 6862999530218191224862) (lf 35738356244535) (lf 35738356244535)) (node (lf 7047258181) (lf 9371900858127027437632) (lf 7047258181) (lf 7047258181))) (node (node (lf 1138699) (lf 3211583) (lf 1138699) (lf 1138699)) (node (lf 11611185293) (lf 6420223625954293252120) (lf 11611185293) (lf 11611185293)) (node (lf 1663171) (lf 7600869298665473605672) (lf 1663171) (lf 1663171)) (node (lf 8389501035) (lf 9445525674049088651272) (lf 8389501035) (lf 8389501035))) (node (node (lf 99516071190675) (lf 3252619) (lf 99516071190675) (lf 99516071190675)) (node (lf 105564995961004) (lf 7822347312344609701912) (lf 105564995961004) (lf 105564995961004)) (node (lf 100949364644900102929465414) (lf 9372080991117006307372) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 136905641320661) (lf 8707655913298387664908) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 253981) (lf 109964249595932) (lf 253981) (lf 253981)) (node (lf 1107989974220161190) (lf 864791188308672540) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 8120901705) (lf 9150485879449511854132) (lf 8120901705) (lf 8120901705)) (node (lf 9372081034555501134010) (lf 9003074038853966594068) (lf 9372081034555501134010) (lf 9372081034555501134010)))) (node (node (node (lf 7158066364012550996100) (lf 3440927) (lf 8560145030894435418160) (lf 7158066364012550996100)) (node (lf 128104984289447) (lf 1135014321366990912) (lf 128104984289447) (lf 128104984289447)) (node (lf 69823216672815) (lf 7084387480700872769566) (lf 69823216672815) (lf 69823216672815)) (node (lf 16443547813) (lf 950373879711924232) (lf 16443547813) (lf 16443547813))) (node (node (lf 9887652997285959254020) (lf 3424585) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 61026049810471) (lf 7822194189957278826520) (lf 61026049810471) (lf 61026049810471)) (node (lf 13893181639) (lf 9371810772940340330536) (lf 13893181639) (lf 13893181639)) (node (lf 7449731119) (lf 8560226073697495678984) (lf 7449731119) (lf 7449731119))) (node (node (lf 3691241495) (lf 3539325) (lf 3691241495) (lf 3691241495)) (node (lf 102816485367955) (lf 900806791724777500) (lf 102816485367955) (lf 102816485367955)) (node (lf 663625) (lf 9371765740242601426990) (lf 663625) (lf 663625)) (node (lf 8523817079) (lf 747675607227482126) (lf 8523817079) (lf 8523817079))) (node (node (lf 1466531) (lf 878307491057238046) (lf 1466531) (lf 1466531)) (node (lf 35737953542169) (lf 954868679756480540) (lf 35737953542169) (lf 35737953542169)) (node (lf 1007699) (lf 7600923349557583544374) (lf 1007699) (lf 1007699)) (node (lf 2089087) (lf 7010555471708161441828) (lf 2089087) (lf 2089087)))) (node (node (node (lf 13221666949) (lf 3195179) (lf 1098976173398360114) (lf 13221666949)) (node (lf 90068884532267570048622626) (lf 1144030866671910996) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 105015911309487) (lf 9298059819944828796958) (lf 105015911309487) (lf 105015911309487)) (node (lf 7047274569) (lf 7674485120582419595272) (lf 7047274569) (lf 7047274569))) (node (node (lf 927828394254614662) (lf 3539285) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 105015240155279) (lf 7084360455804573614104) (lf 105015240155279) (lf 105015240155279)) (node (lf 128107132035269) (lf 6862999537914772619308) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449976881) (lf 9445372553860781031436) (lf 7449976881) (lf 7449976881))) (node (node (lf 84628054252196339615170568) (lf 878301993096364056) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 31339638464533) (lf 1134999473395925020) (lf 31339638464533) (lf 31339638464533)) (node (lf 102762974708232082422267924) (lf 9150485876150976970798) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 66528306077753) (lf 9003083042754686468110) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 6641602578041397330052) (lf 810742495423397932) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 11585104751532957909018) (lf 1135043453861691420) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 778271) (lf 7379562422871689527354) (lf 778271) (lf 778271)) (node (lf 1148555360443678910) (lf 8781505953182282924068) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 1677795335) (lf 3522869) (lf 9445804926912800079934) (lf 1677795335)) (node (lf 59926403964941) (lf 1134990677302804504) (lf 59926403964941) (lf 59926403964941)) (node (lf 4362592313) (lf 7084324435803647606824) (lf 4362592313) (lf 4362592313)) (node (lf 7449976939) (lf 747672308692598792) (lf 7449976939) (lf 7449976939))) (node (node (lf 10134659219) (lf 3178857) (lf 10134659219) (lf 10134659219)) (node (lf 8781505959233624260750) (lf 7600896311467144855576) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14027415749) (lf 7600923344060025405484) (lf 14027415749) (lf 14027415749)) (node (lf 16577880243) (lf 7010510422517748121612) (lf 16577880243) (lf 16577880243))) (node (node (lf 12550627475) (lf 94568939094044) (lf 12550627475) (lf 12550627475)) (node (lf 1098977826827436180) (lf 864786790262095900) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 103367511432038938879508502) (lf 7822239241346715402292) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 1121531563521933528) (lf 8707655917696434176020) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 100617059360903) (lf 878301994975412276) (lf 100617059360903) (lf 100617059360903)) (node (lf 12953542829) (lf 6862963501421172195358) (lf 12953542829) (lf 12953542829)) (node (lf 1925349) (lf 9298113878533520130106) (lf 1925349) (lf 1925349)) (node (lf 17249067201) (lf 1044926379994841126) (lf 17249067201) (lf 17249067201))))) (node (node (node (node (lf 1204357) (lf 3293453) (lf 7010564485504485965872) (lf 1204357)) (node (lf 57727649128485) (lf 954870335869190202) (lf 57727649128485) (lf 57727649128485)) (node (lf 35738356211759) (lf 7822230222052832739358) (lf 35738356211759) (lf 35738356211759)) (node (lf 7315693605) (lf 9150512912042392404040) (lf 7315693605) (lf 7315693605))) (node (node (lf 5033517067) (lf 3375425) (lf 5033517067) (lf 5033517067)) (node (lf 8707655931444491223180) (lf 7084306412609045069848) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 97926681115941660810297348) (lf 6863008542915004121128) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8389500973) (lf 882780298319167496) (lf 8389500973) (lf 8389500973))) (node (node (lf 117108257235077) (lf 3449251) (lf 117108257235077) (lf 117108257235077)) (node (lf 32439284441139) (lf 9150539907251877609496) (lf 32439284441139) (lf 32439284441139)) (node (lf 114912858300559) (lf 7379508373079091216430) (lf 114912858300559) (lf 114912858300559)) (node (lf 136905641074869) (lf 801717703244398604) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 532511) (lf 116561319460892) (lf 532511) (lf 532511)) (node (lf 9076653868811560468630) (lf 1116992771199516700) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14564368585) (lf 9150512901047276126260) (lf 14564368585) (lf 14564368585)) (node (lf 14020102025499227619436) (lf 747687701855387684) (lf 14020102025499227619436) (lf 14020102025499227619436)))) (node (node (node (lf 4630618117) (lf 3178789) (lf 9002947953457562779696) (lf 4630618117)) (node (lf 792726454291169416) (lf 1117002671837872200) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 96114251527134608856891438) (lf 9150422816960100646942) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 7047274535) (lf 116010288349232) (lf 7047274535) (lf 7047274535))) (node (node (lf 1171471) (lf 3293515) (lf 1171471) (lf 1171471)) (node (lf 34637770711055) (lf 6641611576436974796824) (lf 34637770711055) (lf 34637770711055)) (node (lf 1646665) (lf 9372080988917983051816) (lf 1646665) (lf 1646665)) (node (lf 140203773485263) (lf 9445669789237164769288) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 12282175639) (lf 3441023) (lf 12282175639) (lf 12282175639)) (node (lf 6863008549520194945170) (lf 1134993975837704220) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1712329) (lf 7822257252446690033710) (lf 1712329) (lf 1712329)) (node (lf 16712130803) (lf 6567833601843698991118) (lf 16712130803) (lf 16712130803))) (node (node (lf 88255274414894044227608610) (lf 1135014319085289502) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 66524279119897) (lf 927851479636181020) (lf 66524279119897) (lf 66524279119897)) (node (lf 104576584825608356753915930) (lf 9371810780636921724982) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 115457138711704186097745982) (lf 9002803831672416895012) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 2617368583) (lf 3326251) (lf 9002866889763781591090) (lf 2617368583)) (node (lf 102816082665643) (lf 711652306021744664) (lf 102816082665643) (lf 102816082665643)) (node (lf 140200551866543) (lf 9298086841542593069086) (lf 140200551866543) (lf 140200551866543)) (node (lf 7047028777) (lf 666607515399782408) (lf 7047028777) (lf 7047028777))) (node (node (lf 122893) (lf 3490135) (lf 122893) (lf 122893)) (node (lf 96218744414351) (lf 9150395792063801491480) (lf 96218744414351) (lf 96218744414351)) (node (lf 8560262142083443769540) (lf 9150395803058917769260) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 8657936489) (lf 9445399575458545303564) (lf 8657936489) (lf 8657936489))) (node (node (lf 972861642219094152) (lf 878307490654584856) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 11363716797751741530148) (lf 819749693805658140) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 972894631594852500) (lf 9298086850338686091310) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 113643749955258445950812216) (lf 6567779561946705330196) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 8412526040113556504708) (lf 900827139401121836) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12819325107) (lf 6420223629252828135454) (lf 12819325107) (lf 12819325107)) (node (lf 2097368) (lf 9298023806540972556346) (lf 2097368) (lf 2097368)) (node (lf 70927023841345) (lf 8781713118765142343716) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 4899282953) (lf 3522871) (lf 9445831971600308535400) (lf 4899282953)) (node (lf 59926403915789) (lf 6420178589958019465240) (lf 59926403915789) (lf 59926403915789)) (node (lf 70922862534705) (lf 9297933724652820332584) (lf 70922862534705) (lf 70922862534705)) (node (lf 8255266859) (lf 8781397851398063046664) (lf 8255266859) (lf 8255266859))) (node (node (lf 12013756563) (lf 3309933) (lf 12013756563) (lf 12013756563)) (node (lf 4362477615) (lf 9371783742546483036184) (lf 4362477615) (lf 4362477615)) (node (lf 13624713357) (lf 9371810775139363586092) (lf 13624713357) (lf 13624713357)) (node (lf 66528306159701) (lf 9445480640251838119948) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 10478164980977407000588) (lf 100059182293020) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 31339772796951) (lf 1135002771930857500) (lf 31339772796951) (lf 31339772796951)) (node (lf 1777815) (lf 7084387492795500675124) (lf 1777815) (lf 1777815)) (node (lf 8523849851) (lf 801722101290909716) (lf 8523849851) (lf 8523849851))) (node (node (lf 8486285992611741450374) (lf 864790088998453300) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 16980074669) (lf 9150359766565317345310) (lf 16980074669) (lf 16980074669)) (node (lf 1925351) (lf 9372080998813587701818) (lf 1925351) (lf 1925351)) (node (lf 1157564759124410560) (lf 8781695105466144456742) (lf 1157564759124410560) (lf 1157564759124410560))))) (node (node (node (node (lf 1204359) (lf 3293461) (lf 855780690384846896) (lf 1204359)) (node (lf 31339370061833) (lf 900827140743299136) (lf 31339370061833) (lf 31339370061833)) (node (lf 69823350956063) (lf 6863008537417445982238) (lf 69823350956063) (lf 69823350956063)) (node (lf 15906709733) (lf 9150539936938691559502) (lf 15906709733) (lf 15906709733))) (node (node (lf 13624254603) (lf 3178821) (lf 13624254603) (lf 13624254603)) (node (lf 26941189349391) (lf 9371702677753190219800) (lf 26941189349391) (lf 26941189349391)) (node (lf 13490495621) (lf 9371765736944066543656) (lf 13490495621) (lf 13490495621)) (node (lf 16980484325) (lf 1071931485487300616) (lf 16980484325) (lf 16980484325))) (node (node (lf 954846693886673028) (lf 3187075) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 92484965266054652776169490) (lf 9372062965723380514840) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1071971074416656582) (lf 9371756733043346669614) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 9298276040563618513108) (lf 1062926485121597452) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 532505) (lf 138551552344092) (lf 532505) (lf 532505)) (node (lf 66524279136309) (lf 900822184887795740) (lf 66524279136309) (lf 66524279136309)) (node (lf 2040025) (lf 9298276004821570879540) (lf 2040025) (lf 2040025)) (node (lf 14020102025498824900700) (lf 6494019616045590200356) (lf 14020102025498824900700) (lf 14020102025498824900700)))) (node (node (node (lf 9463472261) (lf 3309861) (lf 9003074054247129382960) (lf 9463472261)) (node (lf 1044931881915941000) (lf 954876383787122766) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 106115691405471) (lf 7600923336363444011038) (lf 106115691405471) (lf 106115691405471)) (node (lf 15638257863) (lf 6051162634893771505672) (lf 15638257863) (lf 15638257863))) (node (node (lf 5301985295) (lf 3457359) (lf 5301985295) (lf 5301985295)) (node (lf 91277957943850287122137102) (lf 7379481339386699038744) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 99135164195684672269221896) (lf 7084333445201925619756) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 140203773255855) (lf 6051171644292049518604) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 12282224791) (lf 83565232750616) (lf 12282224791) (lf 12282224791)) (node (lf 8929061901273685835922) (lf 810740295393411100) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1728707) (lf 7379562416274619760686) (lf 1728707) (lf 1728707)) (node (lf 17114783987) (lf 8707655914397899292686) (lf 17114783987) (lf 17114783987))) (node (node (lf 99517413531813) (lf 774711505823563816) (lf 99517413531813) (lf 99517413531813)) (node (lf 66524279021593) (lf 1144024264971190300) (lf 66524279021593) (lf 66524279021593)) (node (lf 1663131) (lf 9150512902146787754038) (lf 1663131) (lf 1663131)) (node (lf 141304358985967) (lf 9445534696641506197540) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 11208302727) (lf 3522863) (lf 1098982770468175928) (lf 11208302727)) (node (lf 8633913990596238000266) (lf 810731499300290584) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 140200551833759) (lf 9371900839435329765406) (lf 140200551833759) (lf 140200551833759)) (node (lf 128108474212521) (lf 6125057697579801018376) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 401423) (lf 3318163) (lf 401423) (lf 401423)) (node (lf 131403384971407) (lf 7084369463003828371480) (lf 131403384971407) (lf 131403384971407)) (node (lf 8560262142083443769480) (lf 9150404810258172526636) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 13577380159482921353264) (lf 6567779557548658819084) (lf 13577380159482921353264) (lf 13577380159482921353264))) (node (node (lf 118757524668552) (lf 954870333587488792) (lf 118757524668552) (lf 118757524668552)) (node (lf 12148170901) (lf 927836086473162780) (lf 12148170901) (lf 12148170901)) (node (lf 729171) (lf 9371900848231422787630) (lf 729171) (lf 729171)) (node (lf 141303956300021) (lf 6494001592850987663380) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 88858040197222780681601030) (lf 1135001675037114412) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12550824107) (lf 7084306415907579953182) (lf 12550824107) (lf 12550824107)) (node (lf 942181) (lf 9150485882748046737466) (lf 942181) (lf 942181)) (node (lf 8658067577) (lf 7231916401692590342182) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 92919001325701) (lf 3309881) (lf 92919001325701) (lf 92919001325701)) (node (lf 130304007577771) (lf 7084261376612771282968) (lf 130304007577771) (lf 130304007577771)) (node (lf 17248559295) (lf 6862972514117985091624) (lf 17248559295) (lf 17248559295)) (node (lf 15906726091) (lf 6567833598545164107784) (lf 15906726091) (lf 15906726091))) (node (node (lf 29139004497941) (lf 3441009) (lf 29139004497941) (lf 29139004497941)) (node (lf 4362477609) (lf 9150449835259330035736) (lf 4362477609) (lf 4362477609)) (node (lf 15906513037) (lf 9371846803936382615596) (lf 15906513037) (lf 15906513037)) (node (lf 68727597867061) (lf 7010528436916257636364) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 105014032031887) (lf 102258473984028) (lf 105014032031887) (lf 105014032031887)) (node (lf 65424633258023) (lf 864790088797028380) (lf 65424633258023) (lf 65424633258023)) (node (lf 2023623) (lf 9371783757939645825076) (lf 2023623) (lf 2023623)) (node (lf 17114833147) (lf 1062930883168108564) (lf 17114833147) (lf 17114833147))) (node (node (lf 26940786663461) (lf 864791194952532022) (lf 26940786663461) (lf 26940786663461)) (node (lf 16980025517) (lf 6715398556030482104350) (lf 16980025517) (lf 16980025517)) (node (lf 1990891) (lf 9298059838636526469184) (lf 1990891) (lf 1990891)) (node (lf 3219847) (lf 792726996664057898) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 548869) (lf 3318163) (lf 855777391849963562) (lf 548869)) (node (lf 26940786663433) (lf 954870335600754742) (lf 26940786663433) (lf 26940786663433)) (node (lf 138550948823212) (lf 9297942726354516951070) (lf 138550948823212) (lf 138550948823212)) (node (lf 8929278100447367282850) (lf 9371873836529263165504) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 900812293645844612) (lf 3506491) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 11879686309) (lf 9297870665461944008728) (lf 11879686309) (lf 11879686309)) (node (lf 614467) (lf 6715425583125804515368) (lf 614467) (lf 614467)) (node (lf 16846250155) (lf 8560081958509419560968) (lf 16846250155) (lf 16846250155))) (node (node (lf 83418980840614172431630340) (lf 3178869) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 106114751783081) (lf 9150485864056349065240) (lf 106114751783081) (lf 106114751783081)) (node (lf 129755929673868) (lf 9371900847131911159852) (lf 129755929673868) (lf 129755929673868)) (node (lf 112434676557187077582389300) (lf 7010555458514021908492) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 104464276177038) (lf 105557613084700) (lf 104464276177038) (lf 104464276177038)) (node (lf 100617327796375) (lf 1135006070465789980) (lf 100617327796375) (lf 100617327796375)) (node (lf 5973385289) (lf 9298023803242437673012) (lf 5973385289) (lf 5973385289)) (node (lf 17114816699) (lf 9003056024455457079316) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 1597579) (lf 3391773) (lf 1071953475719856176) (lf 1597579)) (node (lf 92919941079177) (lf 1116998271643877440) (lf 92919941079177) (lf 92919941079177)) (node (lf 69823216705583) (lf 9150404802561591132190) (lf 69823216705583) (lf 69823216705583)) (node (lf 15906676933) (lf 9372081013107238862932) (lf 15906676933) (lf 15906676933))) (node (node (lf 13624500363) (lf 3342661) (lf 13624500363) (lf 13624500363)) (node (lf 61026184060943) (lf 7084324427007554584600) (lf 61026184060943) (lf 61026184060943)) (node (lf 1630279) (lf 7600923341861002149928) (lf 1630279) (lf 1630279)) (node (lf 1957999) (lf 7674728314962298044424) (lf 1957999) (lf 1957999))) (node (node (lf 1237015) (lf 3441021) (lf 1237015) (lf 1237015)) (node (lf 102816619602099) (lf 819741997224149020) (lf 102816619602099) (lf 102816619602099)) (node (lf 5436465225) (lf 7822239238048180518958) (lf 5436465225) (lf 5436465225)) (node (lf 9298276040562678857908) (lf 6493920524759159963662) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1351843) (lf 878301993499017246) (lf 1351843) (lf 1351843)) (node (lf 66524279136297) (lf 1144016568389681180) (lf 66524279136297) (lf 66524279136297)) (node (lf 761931) (lf 9297996782744185028662) (lf 761931) (lf 761931)) (node (lf 17249050861) (lf 9445498667844487168036) (lf 17249050861) (lf 17249050861)))) (node (node (node (lf 11074117765) (lf 3260711) (lf 882803388063350834) (lf 11074117765)) (node (lf 58827831894059) (lf 1117009268907638868) (lf 58827831894059) (lf 58827831894059)) (node (lf 106115691307167) (lf 7600959365160463040542) (lf 106115691307167) (lf 106115691307167)) (node (lf 15503777959) (lf 7674476113383164837896) (lf 15503777959) (lf 15503777959))) (node (node (lf 113810124955783) (lf 3424597) (lf 113810124955783) (lf 113810124955783)) (node (lf 105015240155303) (lf 9371729699350954491928) (lf 105015240155303) (lf 105015240155303)) (node (lf 128106595147973) (lf 9297942734051098345516) (lf 128106595147973) (lf 128106595147973)) (node (lf 1144045712428351662) (lf 7010402336126691033100) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 3825410069) (lf 878297595049787416) (lf 3825410069) (lf 3825410069)) (node (lf 29140480991253) (lf 927833887449874460) (lf 29140480991253) (lf 29140480991253)) (node (lf 102762974726248130400632900) (lf 9371810776238875213870) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 9372063017957968363702) (lf 1044913185855307790) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 99517413499013) (lf 927848736896958504) (lf 99517413499013) (lf 99517413499013)) (node (lf 94300641436780481642561560) (lf 1117009263874179100) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 8389369885) (lf 9298276005921082507318) (lf 8389369885) (lf 8389369885)) (node (lf 1153061709118619838) (lf 1098968476816965668) (lf 1153061709118619838) (lf 1153061709118619838)))) (node (node (node (lf 11208417415) (lf 3391797) (lf 1071986461069115448) (lf 11208417415)) (node (lf 59926672416811) (lf 927825091356753944) (lf 59926672416811) (lf 59926672416811)) (node (lf 9371806279240076607646) (lf 6641602578033813061672) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1117020816129196200) (lf 9002749773083725561864) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 10035389090457404407816) (lf 3260771) (lf 10035389090457404407816) (lf 10035389090457404407816)) (node (lf 8781505959783715651750) (lf 9371765728147973521432) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1695947) (lf 9150422824656682041388) (lf 1695947) (lf 1695947)) (node (lf 111830139851395719213236274) (lf 6494001588452941152268) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 10671579283) (lf 86863767650332) (lf 10671579283) (lf 10671579283)) (node (lf 16443154597) (lf 810743593928343580) (lf 16443154597) (lf 16443154597)) (node (lf 974919) (lf 7084369478396991160372) (lf 974919) (lf 974919)) (node (lf 141303956185305) (lf 6567833605142233874452) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 100617059377319) (lf 927848737299611694) (lf 100617059377319) (lf 100617059377319)) (node (lf 105015911276715) (lf 6420241643651337650206) (lf 105015911276715) (lf 105015911276715)) (node (lf 942187) (lf 9298086856935755857978) (lf 942187) (lf 942187)) (node (lf 141304359002305) (lf 9445525690541763067942) (lf 141304359002305) (lf 141304359002305))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3514795) (lf 8707718980185845383210) (lf 77978150488493595035746308)) (node (lf 57727112241161) (lf 864793393975787578) (lf 57727112241161) (lf 57727112241161)) (node (lf 35738356244527) (lf 7084360459103108497438) (lf 35738356244527) (lf 35738356244527)) (node (lf 7047258149) (lf 9298276011418640646208) (lf 7047258149) (lf 7047258149))) (node (node (lf 1006739467) (lf 3244351) (lf 1006739467) (lf 1006739467)) (node (lf 15906218149) (lf 6641584554839210524696) (lf 15906218149) (lf 15906218149)) (node (lf 1613893) (lf 9150395800859894513704) (lf 1613893) (lf 1613893)) (node (lf 7315742765) (lf 801715504221143048) (lf 7315742765) (lf 7315742765))) (node (node (lf 117108257235091) (lf 3375481) (lf 117108257235091) (lf 117108257235091)) (node (lf 105564995961000) (lf 9150512885654113337368) (lf 105564995961000) (lf 105564995961000)) (node (lf 100948774286038799349235726) (lf 6715425586424339398702) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139104664576181) (lf 8781442889593360089100) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 4362330141) (lf 113260637044764) (lf 4362330141) (lf 4362330141)) (node (lf 1107989974220161174) (lf 900819985864507420) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 5973286937) (lf 9298059832039456702516) (lf 5973286937) (lf 5973286937)) (node (lf 2072701) (lf 9445804903823055896596) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1089541) (lf 3473695) (lf 8707718983484380266544) (lf 1089541)) (node (lf 128104447402121) (lf 1144019869408149568) (lf 128104447402121) (lf 128104447402121)) (node (lf 69823216672799) (lf 7379535385880762466334) (lf 69823216672799) (lf 69823216672799)) (node (lf 15369543845) (lf 1071972718918615048) (lf 15369543845) (lf 15369543845))) (node (node (lf 11610988683) (lf 3457353) (lf 11610988683) (lf 11610988683)) (node (lf 34637770743823) (lf 9150359763266782461976) (lf 34637770743823) (lf 34637770743823)) (node (lf 15503794375) (lf 7822320299542938452008) (lf 15503794375) (lf 15503794375)) (node (lf 69826438324303) (lf 8707800026287440527368) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 10268893331) (lf 3359103) (lf 10268893331) (lf 10268893331)) (node (lf 133603213615283) (lf 927828389891653660) (lf 133603213615283) (lf 133603213615283)) (node (lf 14027448521) (lf 7084387489496965791790) (lf 14027448521) (lf 14027448521)) (node (lf 8121147495) (lf 8707610878401625505806) (lf 8121147495) (lf 8121147495))) (node (node (lf 1351717) (lf 927848736225869854) (lf 1351717) (lf 1351717)) (node (lf 66524816023605) (lf 1116998268757737500) (lf 66524816023605) (lf 66524816023605)) (node (lf 1007691) (lf 7822284278442500816950) (lf 1007691) (lf 1007691)) (node (lf 70927023726655) (lf 8560081973902582349860) (lf 70927023726655) (lf 70927023726655)))) (node (node (node (lf 13221798021) (lf 3244331) (lf 1153019369732112434) (lf 13221798021)) (node (lf 90068884478223274941366282) (lf 1135043458626453624) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 105015911309471) (lf 9371846796239801221150) (lf 105015911309471) (lf 105015911309471)) (node (lf 8121032805) (lf 9445372551661757775880) (lf 8121032805) (lf 8121032805))) (node (node (lf 927837190347636870) (lf 3359063) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 131404458762415) (lf 7379508360984463310872) (lf 131404458762415) (lf 131404458762415)) (node (lf 114912455598217) (lf 7084360466799689891884) (lf 114912455598217) (lf 114912455598217)) (node (lf 8657952873) (lf 6493920523659648335884) (lf 8657952873) (lf 8657952873))) (node (node (lf 84122774184073) (lf 878304192119652376) (lf 84122774184073) (lf 84122774184073)) (node (lf 64325255864357) (lf 1144006672784883740) (lf 64325255864357) (lf 64325255864357)) (node (lf 134704738771093) (lf 9298059828740921819182) (lf 134704738771093) (lf 134704738771093)) (node (lf 70926621024313) (lf 9445804900524521013262) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 8412526040113757855906) (lf 864785697394393132) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 11585104751532957843482) (lf 1144050653250650140) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 17248755921) (lf 7600923351756606799930) (lf 17248755921) (lf 17248755921)) (node (lf 2105473) (lf 9002866882067200196644) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1677795333) (lf 3359031) (lf 9445831948510564352062) (lf 1677795333)) (node (lf 26941055082509) (lf 1143997876691763224) (lf 26941055082509) (lf 26941055082509)) (node (lf 70922862583865) (lf 7379472340983537303592) (lf 70922862583865) (lf 70922862583865)) (node (lf 7315742795) (lf 7231871349203642138632) (lf 7315742795) (lf 7315742795))) (node (node (lf 10403094675) (lf 3260777) (lf 10403094675) (lf 10403094675)) (node (lf 1450033) (lf 7822257240352062128152) (lf 1450033) (lf 1450033)) (node (lf 15906513099) (lf 7822284272944942678060) (lf 15906513099) (lf 15906513099)) (node (lf 16846315699) (lf 8560036924712169029644) (lf 16846315699) (lf 16846315699))) (node (node (lf 12550627467) (lf 107213926793244) (lf 12550627467) (lf 12550627467)) (node (lf 1499191) (lf 900815587817930780) (lf 1499191) (lf 1499191)) (node (lf 1777875) (lf 9150404814656219037748) (lf 1777875) (lf 1777875)) (node (lf 1153058410315186392) (lf 8781442893991406600212) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 127005875364007) (lf 878304193998700596) (lf 127005875364007) (lf 127005875364007)) (node (lf 16980123835) (lf 7084324430306089467934) (lf 16980123835) (lf 16980123835)) (node (lf 1990885) (lf 9371900854828492554298) (lf 1990885) (lf 1990885)) (node (lf 17249050873) (lf 1062940778772758566) (lf 17249050873) (lf 17249050873))))) (node (node (node (node (lf 1335429) (lf 3522833) (lf 8707664940288851722288) (lf 1335429)) (node (lf 31338833158153) (lf 1116999922454822970) (lf 31338833158153) (lf 31338833158153)) (node (lf 35738356211743) (lf 9150395795362336374814) (lf 35738356211743) (lf 35738356211743)) (node (lf 7852564549) (lf 9150539933640156676168) (lf 7852564549) (lf 7852564549))) (node (node (lf 9597722763) (lf 3440961) (lf 9597722763) (lf 9597722763)) (node (lf 1433647) (lf 7600815246673852039192) (lf 1433647) (lf 1433647)) (node (lf 11953940565910645915652) (lf 7084369471799921393704) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 13429788191944845590572) (lf 936823494652919816) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 117110136316053) (lf 3473785) (lf 117110136316053) (lf 117110136316053)) (node (lf 63225610018867) (lf 9298113859841822457880) (lf 63225610018867) (lf 63225610018867)) (node (lf 131405666967695) (lf 7822230230848925761582) (lf 131405666967695) (lf 131405666967695)) (node (lf 139104664461493) (lf 8707664920497642422284) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 237593) (lf 136350381572124) (lf 237593) (lf 237593)) (node (lf 35737953558581) (lf 1135007169977434140) (lf 35737953558581) (lf 35737953558581)) (node (lf 16711885013) (lf 9298086853637220974644) (lf 16711885013) (lf 16711885013)) (node (lf 14020102025499227619420) (lf 8560036937906308562980) (lf 14020102025499227619420) (lf 14020102025499227619420)))) (node (node (node (lf 2483200005) (lf 3195173) (lf 8781695110963702595632) (lf 2483200005)) (node (lf 1044931881915957412) (lf 1135017070347386952) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 96114251527134608588390430) (lf 9297996769550045495326) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 7449927719) (lf 1153049056546455635) (lf 7449927719) (lf 7449927719))) (node (node (lf 5301723147) (lf 3359055) (lf 5301723147) (lf 5301723147)) (node (lf 61027123585063) (lf 6715398552731947221016) (lf 61027123585063) (lf 61027123585063)) (node (lf 57729259986953) (lf 6641611587432091074604) (lf 57729259986953) (lf 57729259986953)) (node (lf 140203773485231) (lf 8781695088973470040072) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10671546515) (lf 3473791) (lf 10671546515) (lf 10671546515)) (node (lf 8929061901273753084066) (lf 1144001175226662940) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 696403) (lf 9150422825756193669166) (lf 696403) (lf 696403)) (node (lf 17114800375) (lf 792711603501269006) (lf 17114800375) (lf 17114800375))) (node (node (lf 88255274378863047984037892) (lf 1144001175226703902) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 35737953443865) (lf 954873077803057180) (lf 35737953443865) (lf 35737953443865)) (node (lf 1728715) (lf 9150485880549023481910) (lf 1728715) (lf 1728715)) (node (lf 115457138711701987074490430) (lf 801730897383931940) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 4765048839) (lf 3391789) (lf 9445588747533616136242) (lf 4765048839)) (node (lf 6862972516324592599178) (lf 756688302966538264) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 140200551866527) (lf 9371873817837565493278) (lf 140200551866527) (lf 140200551866527)) (node (lf 66527500509225) (lf 7674512142180183867400) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 3288457229) (lf 3359067) (lf 3288457229) (lf 3288457229)) (node (lf 131403384971431) (lf 9297969744653746339864) (lf 131403384971431) (lf 131403384971431)) (node (lf 7969930299079227113608) (lf 9371756731943835041836) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7315726385) (lf 6125057699778824273932) (lf 7315726385) (lf 7315726385))) (node (node (lf 118757524684948) (lf 900827138058944536) (lf 118757524684948) (lf 118757524684948)) (node (lf 11363716797751741530132) (lf 837764092583575580) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1098997070630109332) (lf 9371873826633658515502) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 113643491687329514818043960) (lf 738671706507608084) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1368103) (lf 927848737165393964) (lf 1368103) (lf 1368103)) (node (lf 12819325099) (lf 6641584558137745408030) (lf 12819325099) (lf 12819325099)) (node (lf 2097360) (lf 9371810782835944980538) (lf 2097360) (lf 2097360)) (node (lf 8658083961) (lf 9445804912619148918820) (lf 8658083961) (lf 8658083961)))) (node (node (node (lf 40134926082057) (lf 3178809) (lf 9445804952201567518828) (lf 40134926082057)) (node (lf 11068532859376786292748) (lf 6641539518842936737816) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 8657575993) (lf 9371720700947792756776) (lf 8657575993) (lf 8657575993)) (node (lf 7181262891) (lf 9002758780282980319240) (lf 7181262891) (lf 7181262891))) (node (node (lf 7748434236364146507923) (lf 3285391) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 401455) (lf 7379562404179991855128) (lf 401455) (lf 401455)) (node (lf 15906463885) (lf 7822320301741961707564) (lf 15906463885) (lf 15906463885)) (node (lf 66528306159669) (lf 6494019602851450667020) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 1302559) (lf 100066497314844) (lf 1302559) (lf 1302559)) (node (lf 34638441930791) (lf 1144009971319816220) (lf 34638441930791) (lf 34638441930791)) (node (lf 1728711) (lf 7379535397975390371892) (lf 1728711) (lf 1728711)) (node (lf 8389615675) (lf 9002812830075578630164) (lf 8389615675) (lf 8389615675))) (node (node (lf 8486322021408760414342) (lf 927848737702264884) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12953493677) (lf 9297933719155262193694) (lf 12953493677) (lf 12953493677)) (node (lf 1990887) (lf 7600959383852160712768) (lf 1990887) (lf 1990887)) (node (lf 3162371) (lf 8781713119864653971494) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1335431) (lf 3375385) (lf 882802288551723056) (lf 1335431)) (node (lf 57728186064937) (lf 927847087293972544) (lf 57728186064937) (lf 57728186064937)) (node (lf 34638576148527) (lf 7084369466302363254814) (lf 34638576148527) (lf 34638576148527)) (node (lf 16443580645) (lf 9372062995410194464846) (lf 16443580645) (lf 16443580645))) (node (node (lf 10403045515) (lf 3195205) (lf 10403045515) (lf 10403045515)) (node (lf 61026184060971) (lf 6420241640352802766872) (lf 61026184060971) (lf 61026184060971)) (node (lf 117111478853765) (lf 7084387486198430908456) (lf 117111478853765) (lf 117111478853765)) (node (lf 139104127590573) (lf 1098953083654176776) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 954862087250813074) (lf 3219847) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 92487031319406406334308386) (lf 9372080980121890029592) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 936862535504150670) (lf 6863008546213539004462) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 9298276040563618513076) (lf 1071933684510556172) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 303139) (lf 139648916504604) (lf 303139) (lf 303139)) (node (lf 35737953558569) (lf 927843783054671900) (lf 35737953558569) (lf 35737953558569)) (node (lf 1777817) (lf 9372062981116543303732) (lf 1777817) (lf 1777817)) (node (lf 17249050875) (lf 6567806592340562624548) (lf 17249050875) (lf 17249050875)))) (node (node (node (lf 10000343173) (lf 3326245) (lf 9445795912016963928112) (lf 10000343173)) (node (lf 1400875) (lf 1117005970372755534) (lf 1400875) (lf 1400875)) (node (lf 140200686117051) (lf 7822284265248361283614) (lf 140200686117051) (lf 140200686117051)) (node (lf 15638257831) (lf 6272523563778688778248) (lf 15638257831) (lf 15638257831))) (node (node (lf 43433863667727) (lf 3490127) (lf 43433863667727) (lf 43433863667727)) (node (lf 97318524510375) (lf 7600842268271616311320) (lf 97318524510375) (lf 97318524510375)) (node (lf 99135754491495030974873608) (lf 7379481350381815316524) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 1144045712696983758) (lf 6124958620587021942796) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 12282159239) (lf 89620398440472) (lf 12282159239) (lf 12282159239)) (node (lf 1482805) (lf 819747494782369820) (lf 1482805) (lf 1482805)) (node (lf 1990867) (lf 7600923345159537033262) (lf 1990867) (lf 1990867)) (node (lf 16577880247) (lf 9002803819577788989454) (lf 16577880247) (lf 16577880247))) (node (node (lf 95119098552453) (lf 878296496611885096) (lf 95119098552453) (lf 95119098552453)) (node (lf 94298575369917379513745432) (lf 954876376337989660) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 2056347) (lf 9298086854736732602422) (lf 2056347) (lf 2056347)) (node (lf 141304358985919) (lf 855774093315080228) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 13355786375) (lf 3162419) (lf 1153025966801928248) (lf 13355786375)) (node (lf 8633913991695749628042) (lf 819738698689249304) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 140200551768223) (lf 9298275992726942973982) (lf 140200551768223) (lf 140200551768223)) (node (lf 136904835670185) (lf 6493992579054663139336) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 106505) (lf 3514795) (lf 106505) (lf 106505)) (node (lf 105015105872015) (lf 7600878297068635340824) (lf 105015105872015) (lf 105015105872015)) (node (lf 8560262142083443753096) (lf 9371765739143089799212) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 13577380159482652917808) (lf 738667308461096972) (lf 13577380159482652917808) (lf 13577380159482652917808))) (node (node (lf 1269787) (lf 1116999920173121560) (lf 1269787) (lf 1269787)) (node (lf 16443154611) (lf 954857684640038940) (lf 16443154611) (lf 16443154611)) (node (lf 778329) (lf 9298276001523035996206) (lf 778329) (lf 778329)) (node (lf 136905775554793) (lf 747678905762365460) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 88859811120685952419553314) (lf 1135014320024813612) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 12550824091) (lf 7822176178857304195102) (lf 12550824091) (lf 12550824091)) (node (lf 827459) (lf 9298059835337991585850) (lf 827459) (lf 827459)) (node (lf 70926889590849) (lf 8560081975002093977638) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 110512261111941) (lf 3326265) (lf 110512261111941) (lf 110512261111941)) (node (lf 11611234469) (lf 7379409281792660979736) (lf 11611234469) (lf 11611234469)) (node (lf 141300197744817) (lf 7084333443002902364200) (lf 141300197744817) (lf 141300197744817)) (node (lf 15906726059) (lf 792708304966385672) (lf 15906726059) (lf 15906726059))) (node (node (lf 46731190542357) (lf 3457393) (lf 46731190542357) (lf 46731190542357)) (node (lf 401449) (lf 9298023787849274884120) (lf 401449) (lf 401449)) (node (lf 15906414733) (lf 7822347323339725979692) (lf 15906414733) (lf 15906414733)) (node (lf 66528306045013) (lf 8707628891700623392780) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 105014031999119) (lf 102259078152220) (lf 105014031999119) (lf 105014031999119)) (node (lf 93696104730989123407855638) (lf 900818886352863260) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1630359) (lf 7379562419573154644020) (lf 1630359) (lf 1630359)) (node (lf 16980599027) (lf 1071938082557067284) (lf 16980599027) (lf 16980599027))) (node (node (lf 31338833174565) (lf 878307492667850806) (lf 31338833174565) (lf 31338833174565)) (node (lf 105565599989932) (lf 6862972508620426952734) (lf 105565599989932) (lf 105565599989932)) (node (lf 1925315) (lf 9371846814931498893376) (lf 1925315) (lf 1925315)) (node (lf 3227907) (lf 7010555475006696325162) (lf 3227907) (lf 3227907)))))))
set_option maxRecDepth 524288 in
private def p31987 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x444c40c8ea1058e1fdc0e8801103ea07c431f836f07063ab4748860d01d60d9c75985450e9a1b9488383209033137c889822521b2443c40c47f7813a395c3168eb3050e137c11290d70c46136444f8e971d5a1d3430485eb21c639ec88990d91d4e00e424281a703e607d402980631c9a024c884910d1d420e0c74880eb0dca003c38491010fed44261b7809d1cae18b4759828709be089486b862309b2227c74b8ead0e9a182488990d910323a841c19108a1c708940d382bf222207442f585ed21c5444e11290d9050e069c0d181a51cf63a4415f911103a217ac2f681f3064e442a888c011002607d42fa825aa21f089486c8287034e0f248868e7b057e442c12b85ed00260742886c3cb10f9442e15f8258a1b30a1c86b8ea7034e073c86c81cca2133a44372831d220f1c2442f9101923a241a40cce9710320dc443ec35b1d21206604e828709be089486b8ea722020d6c72b8eb30a8a00e474880eb063a217c3fc881910f9440626f8225050e43ee0d3862d219f0d9c0e744df813a395c1438e97034e39c40d084df1d6618b487d8ea106ee0d9c0e781d503f608c40098015008e3ab4723863522020ad40ef88430ffa213443091051cf60c748678e90863b03ac18e51058122094c33586711d5e440e3d486a4856b0aa415a8e7aa2030f2486e8e91079639ec12e867f0d0a439c75750c18cfe1a9215ac297056e0ad486050ff84b61a1475850fd83be438418e50fb89be3acc87d862d050e069c1b381d5008e013c28450fb89be3acc14383670f5211ec20450f9878243be42f90ed923a21da26fce71050e3a5c8778e9109be0dbc1bb8ea1217f069c1ad90be91df4204085489f8a8615147538489009e18bc25248078cfe0972334c2970619137e738809d1cae3a5c26f81fb04623ab4305874d0c6a19a42a185451d4e1224027862f094a12d432c88ef100621ec87646699ce20a1c8778e91034e19a4753804f0c5e1c2e1ad81d48cd3027472b8039091e121426f82311d5a18d474b874d0c1607ec0d088070ff221040ef90ed10f21ff444f8909092a19a438550eda1da3a5a334c2871d2e1d348778e910de60274716878f0cd23abc34a835b19aa334c87ac5970ab119a631486a50cf219fc3344807890a182c40344df813a395c1438e9721ae3a9c24286170072151487a8ead0e9a137c42090f78ff2201e44e849689bf3a5c10686350342077c26f82970016201a43ed081020d201e72b8e97061611a41e0908110fa041c403881ca1eb0a1c31190ef1d22069c1ad81cea1e7241c878c91d109543be0d0809d1cae0a1c74b80eb0dca0dcc190885f0ff2227448390ef21ae3a9c24286170072151438484950e921d3425a86671d5943be74b837303421b9404e8e5701d60c8442f87f910ee07ec1188ead0e9a43b684083c2813b0a1c0d3804b013a3abc31490eb86ca0752870c843123e218204ec36521c2391c0258287034e0754317809ca1d3048c08d81350b32056a04ec68b0166027428050e78d923ac2870c36521c143960058320a1c707d400d825aa1c302a4345804b050e069c0ea862f0a11228648688a0a1bf3acc86ec6eb0675436e1608256a1b3012c72b80471c8e00bc00a8013090a069c2f685ef0c12188c314862d03963ab47578eb30a8a125c44e88a10ff22004420884b11c223cc86c8e7b034619c4048826d04a21a5c1e4878f080d436612d8297058a0b0c15f8eb11c9a39c4336863300aa06842f481e50dca0dbc19c8e90a1af069c027862f03a1435602380b2a1a70dcc74b46898c2a00dc0dd40a78d12029c12e50d181e2433e37590cd87ba0cea863d0c71cae432e74b834306a23a4475983dd219318b4375833b002a0752863c04b03aa17bc3168e971d660d1474883dd01e20cea862c1d50c52430e36b8eae9023204444e80ad020a125a472c80111ca17a2860ce4d1d620284342825aa17f0f5485ec335066e00542f781d4a177164c2e950b98346015415581e0a16f18e434f8eb30e963a5a069c6210cc10346068801b01a50d8637583610e4542d61dc83a307762a42755c3a7077a2b7225cc4850076125c2498eab0972151472b4eab9d6612e475548af847608d431186609047028433f825e901f244c48a8896901b245c48c880d101e22bc41184c30ad20532859c9172163240445750af9ce23a1414c8e7a9d5329fc3288a849cf330443288c168cd319a41568eb109723aa2334ce7b097239e2333c6690bd6199a856c53b0b26160a855c5312153139c28f44d185ae42a2263c4d1098e160a854c6850d851e2e3c587890c0d429e8458189214b05a401650a3895e12c40fc50a19e0a0a8c77544df8c6a078a26cc4df0ae21362341c6830d02170284fc5a302b5427649288c4917f203c45f509b895a139c299851ea1331e1c3e450978a6a174284ace691cfe083474350938d0a097a363c5f70bfa1bbc36187cc8d8b1b1c2fa86c4a12316940ad508f9062237c49c508d82c60f320aec3e304ba0f942e0415382ba15d40a943e387c6029412e508b826e059c0c4508985c607e234fc61f0cc11a6634c869f0c0d421e0b58182a10b0c541bf50838b220ea43aa43ada1060eb46d8839b1b09420e57e8ae3072e2b521d6c3ad074235ba840ce57028e3a5a83fceb11d5e1b34742507d813202742e0507b81e20ce283cc19f036d) (ReplayFast.packedGroup 6 0x19fc1f1800b1c5a0c8c0ea835b1d223a5c8748ea709e61e8435244f389e61702401c7f910be0c82191c09d1d0a099473d82610016069c009804f221209747538e910792121430b8545034a1b94075832321ee217a0e0c00b013a3a140d381c104c2435c7538485100607440e7802f008e012c7238e5704ca39ec88483671d223acc8718e969007070413090d71d4e1214005809d1d0a1824314862d1d5e3acc1398e47219e0d941ad8e571d223a5c2a280391005441e723809d01c23a12880c0650b0543d6034858291471f0436042318c72198a0e9c8a311ee242a0e0c2311d66027474281a71c5a074c1b28e571d2e0704023828d03a2435c3118ea71d5a151410f874d18e243d463941c183a63a5c1ad8e9106ca395c1188eb30016391c01881c121ae3a9c874c48521c7185c2a28803892e041e07586e5034a227445187f91006217c40d890b020e0c820e0c1d306ca395c1ad8e9101d608c475986e5034a3a5c005809d04fe0a3c1fb8e7b03823abc3388091049e213c400886306460c8488683731d42438c73841078e120ea408350e39d0a41fc18082ff05c231fa0e9c09d1d0a44a40e950cf834e011c14681cc83a708c4759912b1d4e185c24281a7039e074c13f828d051e00bc0258e7b0382391c7578e57034602443388545049e125c425891d1139432e03181f490230a5c04e8e85034e0a941518eb11c9a18360509092864b18fc75642318c5a069c11890ce838339ec04e8e85215e0a740e080631c99070673d809d1d0a069c14b90af053e07d43218eb080170704306800b1d6608c6147823080170cfc0e081a721c6074c0258e57008e391c01780150c1a09848958ea7090a432c00583c9013a185c1a58e91066a09fc14791191cf60c94048824f21e22042871c62921c518360e0833f034e073c314860c8383432c00583c9067e069c0e08e9722363a448648eb306a243a2864c1a7219143a672b804b01e207542f7833aa17b069c85e41c19d2e070486cc28f1d5d070686c8e912196002c1e4833f03823acc1a890e91cad070686c8e9103820cfc04e8e850dd6441a86cce97068a3acc865826104fe002c18a8e7b051a391c048828f1d5e0f2c75081c1067e027474291011cf619c40fd8e851ce242bc127884d0ffa210c86c81df03ba17dc2fe863700aa3ac472686d905ca447a866c91d1081432e0d18e7b04fe069474881a31cf60cfc0d390cb1cae012c07881d50bde4332005c33f013a3a140d3800b225a09840e781cd0c52011c75782731c8d44b619f800b034e44b4314828f039d44b619f800b22563a9c24281a71d5e08c47598611064a183413f8e7b21c6074c01780470096391c72b8091102243c412850e39d5e0274742862321c544ae0d3804f0c5e074a889c611090a00d424b87050d2d18361188eb3067e069c0e6804b2226395a192ceaf067e069c3388e7b04fe435c0e680470a1108c604e862d1d5e3a1436b86d920fe3ab475a86390ec6198a005c33f04623a448968e97068a44ac88d8eb31cf60704147910f1d5e213442787fd1002210c43181fb013a3a1436b86d91d5a3ad4114860d1ce21b8c1b9832500160772899c801108923ae0d381d50c5e18a4284480b8bd2202c4755131808e0752897c261013a3a140d3801301360754723862904e63aba88dc33f034e0d0c1a28e5722363aca896c2311d220cfc04e8e85034e44b485782291d2e3ab41a183451cae3acc025862d03aa430e14790c2a25b3a5c895c33f034e0d0c1a28e571d6609fc88dc04b0c5a07522a7c54f0aa2160c26c86418916019428d8641096508c619f809d1d0a069c1188e570096446c0ea91298c4618a48618eaca24f099c892c3dd1cf5448e338824ca237446c74b51218db6447e36087c11d69446e88d827f1cf609841188e5701e2012c0fd833f013a3a140d3911f20f61bac759828d051e0f541f683f51c8e3abc750811b01220a6c23581430496212c3fc88770dae3ab41148e7106ee36cc37e83c4a23f0a3c88f467d8cf619f42e0511f84fe39ec04e9119221e21343fe888d10961fe443b836f223608c472b80f1009607ec19f8e851d5e0f541f683f51d42046c235843502861eb41e286d90e921fd475a511d892a3a9a887c261013a443c74251199cf64464742511b8462395c19f90e8a23342bc14d83831d4143a607881a7066a012c8745117891a170288ac13f072508c61188e7b04fe432e0d3833f219544260238e470026027474281a704e63abc403c3dd100d08c619f823106de44248888eb322270d4474b5111834e18b437581d5002a0ce2118c2312213442474b510f89be0934723867105223aba884c1c1067e027474283511d660a3c3758eaf220f4364880c22921c71b5c75650d99d0a08ec30690c78db23ad2306c7a50ec61c7a118ce9706a208c475944df81220994125423183f60cfc04e8e85034e18b40ea8015005e011c02790dd1c8e3a9c1ea809104ca1214750829b0496212c42687f90ffa210c1188e7104523ab43068810846312140ef85d91021089633c8eae813b069c1438e97013a395c26f833f0686431c1a890d91d2239ec75981fb044a08c437581a30c5a39c475681d50c6a005402390dd0672391c1e483d506de3a8415a81df220a206642187f7923e213226fc09d1cae0a1c74b81a709be089486b8ea721b2)) (q (ReplayFast.packedGroup 6 0x13c02586391c8e3a9c72b88af0122137c25a824f0792176c86484950a8a3aca029c1c1013a08ec31181c5215e00e400581a700a6076c1ad8cb703aa0b9402390fc83b7014c0e08e970e1600e400581db04920f9c6674249813a071485781c100a600e4005870b04920f9e0e180b3220d0d860d1884110960784148c009049d092665b8441087642f20edc09d1d0a11a423a8eb506b60f5420087a720fd014e029809d1d0a41fc14890e880a70704018809d04763a5c0e290af1ce239ec0d1803903f618e4029836f03be210c3fe884d221e0f240ed8e4d0126093c3388eaf052243f20edc36f038206f40e2809d215e002c74281a705ca18342398d13003a111421c833a80a702740e290af1cf6068c029910f03b609241f341db838a02748578e7b03464364029c1c1013a08ec01881c51ce239ec0fd884d0ffa210c85c8e4d05ca07040de809d1d0a069c14783d51d5e0cdc2fe90c68063027474b81c5215e39c473d81a30bc217941b0805306de0dcc0ed8e9107ce213c40087ff051a23ac72380e901e2024400780311cad0f9e0e28e7b034600e40df824e80a70d840e28e7b00a606fe048828d1c8d014e0e08361037a06fc73886371d6218c42f285e10bb23a5c38581c5013a42bc73d81a3007207ec0058e85034e43941278e91109621343fc87fd10ee227442181dd0002014c02a8e4d0c1a3a8423583e707820efc72b8749028603c409088af005a150c25a84892239183638581c5013a42bc0058e8505ca343c2398d130886032a1f3c0f9038a02748578e7b034607040fd80390bc2093c42587f910ee3a5c0058e8508d618321b0ce710c6e3ac431885e50bc217640e0809d0476188c74b81c5215e39ec0d1803903f6002c74283e7005e011c027804b0386391c87e8ea71cae32dc04882e521ca093c7508e91109611ac1bb87f910ee22741e08749115e12d424a85430a8a0d8475943e78bc6070404e823b0c4607148578e711cf6068c0fd800b034e075443e835b0f423a4472b90e501d600241f350d383220efa43ec09d1d2e070411d86231ce2069c0ea837310f91c2e8698e9121f2004c04e81c1034e08ec311870aa24f3ac41728e4ca1a743e404681c5013a42bc7388e7b034600e400590d310861ff44268861049e179c3388eaf0c521e8472b8e9701d60dcc19050d3811a43940e2809d215e434a872c1c5013a42bc7388e7b034600e40e081fb001617842f1824f109a213c3fe88011d2e210c431837321ca0772869ce711cf6068c0e081fb21a6077a88cc1c51cf6068c86cc039049e19c486c5109909e44cc85c50f9813a3a1414690e981c2391a475c1c1037a0274738800b1d0a069c19a83ed07aa3a8474b846b06ee359a408c6731d61183684083be887317f436043e7864243840ee432f81ba3a120e2c1c103f6002c04e8e85034e3a5c13f88eb038a0cbc2358ea10f420f5c1b3835b1cae3acc74880eb0dca069488c8e7110220dcc19088610ffa210c0ef81dd0c6e01547588e4d05b61832197c09d1d0a43e419790e91ce10cbe1978ea104fe3a5c04e81a708720dcc74883e72212095c12e82db223f19fc83f4439813a3a1487c832f1d42027421c82db223e41fa21cc32f1d4209fc01c809d1d0a069c12b825b0d0a3ac41528cbd087232e288cd10921d307041148ead04fe027474281a70dae1b447578eb10cfe0b5c12d432fa212070447581c504fe00e404e8e85034e43a44e8911f1d5e41fc36b86851d5a097431c8607065e08a42058e971ce20ddc88c8cdaa23f070447581c504fe069c33f825d07e61a92884c09d1d0a43e604d80a121f143a604e910921d2070447581c304fe027474281a704b641fc16e80b321f1446e06b8e46a213070447581c504fe069c33f825d07de1a92475c27f1d2e00e4005809d1d0a069c475911b0c46075402390fd05ba0b64750846b199e41fc33f86a507de442288dc8eb038202747428ead04760b5c19148eb84fe02740d388eb04b619fc87448eb84fe23aa863d0c7114718e445151198e7e0e3287cd0f91c8d43de14b90eb00aa3a8487b81e091d7004c04d88eaa213004c12e50fd9c8e027474290f981ae39320aec1a1052e077c0f0837900aa3a8416c8e4c80733a5c04e8e85007218a475782671cf617b413081a704e6391c04d825d07ae3a848938e910792096c3168eb30c463ab40e081fb00161d340ae846b06e243e287bc63705b63ac2875c29703420ddc0ef81dd0c6e015475882dd1c990c8e3688eb082bb06943728323063d041e3c786a48073098404e8e850f42395c08380310072391c75384ff1d5e099c73d809d034e38b404d84ff02b90c8e1b883731d420b4c738410784c21e8472b809d1d0a069c1918eaf04e6099c7238e7b008e07541ad8e9106ce3acc74b809b013a069c71681070a8a43aa083ceaf0c22026c005809d034e38b4083885f21d73a9c0aec4f502ba43a6342907e864709843d08e570016069c1918e47008e07541b3835b1d663a4474b90cf09fe3a9c30b810710bd438e06e8e4ca19f151427f8ea690bf121430b8545092d0c8e13087a11cae07040fd800b013a3a140d382651cf619fc1918eb306ce0754897910904b60974748829707920f5c0d280eb1d42035c72682dd05aa3ac4738863706f243f23d0c1a7009643aa191c261013a3a141328e7b034e) (ReplayFast.packedGroup 6 0x9ec73d8261033e19cc15680e9123a20d41b18abb072e06d414586151d5d0d8e74b800b1cc2067c1cd83a1210206d468983630c61146e75a880306de027413d8e7b02fe42041ea80f1035a0d7419a417f9d2e11dc166800b1cc207fc0eb8e2d15762a5415682391d6218e436086c30f86146c4038a7d02fe160c2ce859b216e2bf2403c18d14c5200e23f85d69003065c5a547ff9d2e06b41e083bf0e96420475987fd81e20d8c86e47f9833e183c3a781b507821fde41b891f10f1027604e83618512391a084c0930556093a074c2ad0c6e0d82056c47f061d027604e828b1d5d027613d8e7b0122002c73080330cd617d413081ad033e185405683c907aa0944750884f1096243448e8839013a06dc14b82af055207ec72690cb1ce102b605681090bfa06b419d835d01d1179e3a683c0821303c4074c1731cad02b6005827b1cc2185473d80330cd617f41308e97035a067c05685430fee1fe419d80e901e2395c1a685e702111fe6048803304c2067c1e483ed04a2213c4868839037606dc1d583b114c51fde2a1800b1cc200cc130819f067e0d740dd8e57107623dc40d88ee815b09ec73d809104c202b474b465f8b42197c3b640ad8016398430a80330cd617f42f6819f015a204c40a890d11ba20e447a81bb0d2e0cfc1a7878f0e4a3aca3d0c19f03fe0adc0ef47718016398415f82c11ce23a840ff90ea8ed32a7c5f3818b16a11c2e2f081e4892f121424b469982f210ca25cc4b91d4d196687888348c67002c7308269224918c630c8eb28c1b433441a460b89ee17022f3c81d0376237441e45e58ce2024404e90f1049d13d627a85c0896312c40164495890a151424a4475835a17d42fe81f90877007419e4225835a0a5c112829f8036008c0fc85f70679089614b81ad053e07e400e8063067a39342fe829d04490a7e14b85f50c86097c758829f1cf510e607881ad001639840cf907b06760dbc1e483dd03ba39ec42187f704950c8e0d6800b1cc20984137826304e2391c73d8eaf0136201a147c00b1cc200bc01d80371d4e395c2a880f1024509260058e61007600cc75384ff1c8d08ee4258841049a092c2f0800903c108a60058e6104c2098c12e8e7a844b097c73d409d8122002c7308033033e20d404e824f0bb619c483c8eaf05160f9a04ec84f1002218c04e8e71109a1ff44218835001639840198ea1001639840cf822520f217640ef83771d2d08960058e6103b707fc74b409d913a20d40058e6100663a840d4809d1d5a18fc0ed8e91044a0cfc114907904763a9c1478eaf04923a9c0fd86eb06450f9e74282111d2d0c8e30e84850cc619943b284b509ae125424585430d321c92147c4850016398441a803320f207ec478889d0ce2444c2498eb3096a187c332423b867e002c730823b1d663a5c1a68e5701e201342a881228477002c11d8e6084933acc11dc34f1d2d08a619f800b1cc2182430a86190c363abc7598ea70dd6122434c87250aa23a5c1a68e56844b18fc0d4800b1cc2067c71681bb0366182430c861b03f63acc75386630cca1d7c263838700ce07da0edc83500163984019819f079606fc0dd85dd038b0c7c0e0c3711d2d06fe0058e6102df0d0474b409d906a002c73080330c1e41e401cc2191d2d00c6375907a80170704005803104523ab404e90c31d09002e01881c51cf600e4005809d1d0a069c0b7866b0ce219cc7578eb10c52190c0df81d50022011c87e82e3211232dc123829b199a3a8422886c0837f00c40e28e7b02de19cc75886430cd617840e082291d5a3a5c04e8e8506b63a4411283711d420b84890416f838200c41148ead02de18cc75880390016027474281a703b606fc65b82e321fa011c86241bf838a39ec04e81bf1d09076e0e28e7b013a3a140df81c100623a5c1148ead06ce3acc3a6835b1d2205bc3198eb10072027474281db1d420b84662823b08fa11cc65e423b8ed215cc3b841db83823a5c0e28e7b034600e40fd800b013a3a14235910d06e209341e090ed109505be0e28e7b013a3a140b78ea10536076c1ad823b1d21076e0e080311d2e0274742816f1d4211ac0e28e7b053608a475681a3007207ec0058cb703ce332c1b88e91217a44441e48eb3049a2d4c3a6884b0ff221dc0cb83c682df05bc0ed4225838a39ec0d1800b06ca0d9c72b8eb301d61b94401822483b700c40ed8e91038208a4756803900160274742823b196e0b84191423b838200c41148ead038a39ec0d1803906ca0d9c72b8eb30dca182c11287f910962384127800d0bd108960e080311d2e08a4756874d0c1607ec00588ed120e196438484b5113d076e1c190be837f0a6c750816f8062071473d809d1d0a0a7c7588643052e07041148ead0dae0894890405382de05b40164031838a02748578e711cf6068c0e081fb1d2e08ec311803100a63a441b981df10861ff44268861037e071473d81a30072002c0d387a11cae03ac19085e70dca093c759809106ce44c472341bf838a39ec0df911880a700c474b81c5013a42bc7388e7b034600e40e081fb00a63a841bb81df10861ff442681db051a0a3c7238eaf012219c412741db86b607040fd8e971ce2014c750837700160274742846b038a39ec0d190af0062077c42087f910ee0f043a4803910861ff4426889d0476188c0d389cd196e0754173802f008e))) (q (q (ReplayFast.packedGroup 6 0x39840ff8e7104323ab431f843b013a118475786310c3a19942d087c306be1dac401c4810ffb1e9c202443b835a1bb41c4843b03ed1f0e0d686ef080e1ea43b586ed07120cda377c4810f4e1002357c1ad01e20d742f2833b0bfa1bb435287a70ed50ab608380ad1d42002c73082ad1cf61abc1358eaf0dde1c1e547819716791bbe74b846d070a0d7441b891f10f242042ed8a950dab120475a46af815a02745458c670a430d7484042ad9d42027474b81ad0016398415685210ee2095c12c809b0cfe391c13a8eae8a4306b404e80a7020e02b40058e611082210c48e891f106a238c1c28a8f210203c42f2833b1d6617f437186ef0dda186412c89c3001639840cf82bf05860b147388eb10a4218dc64687cd0bd21abc6494385801639840cf835f06ba3acc72b8619006e06e2156c0ad013a3a5c0d682ad0ee2210448e883506c10ab6632825704b20ad400d85f503ea39c2128c06303f1041e7508e97001639841288eaf055a39c408381fb04323ab430e863f0cca06b40a9909f01e20d7409a8334820f3a5c04e83851d6a050c05681ad001639842ed8879123e24240a980f106ba179419d8eb30bde17f437186190e96041c38346318c3a179e31f822d0cc50e1624083848bb73a5c23783c70e921d3c3a58ead1d6618741af86eb0f521c7a1c2c7a708020d740a942ad828602b404e8e97035a002c73081ff06ee0ad41568001833e21dc43d891d11ee210441d81df03ba176400081b884a302b4750809d1d2e06b40058e61033e18541288ead08c20e1443b887b123a23dc420883b036a06e420880011ce20ddc15a81dc88c3002c730868b015a027474b81ad033e07ec0ff8e710c7e146c726841108c239ec3388093055e093c427890d10721a2472b80f106ba179419d83ff080e1bbc24087aa88c30afc12b801b03e910460058e6104d609d473d8e47057e026c12b43859d4209447568143070a002c7308615028602b47508e97035a067c0da8835123a210442584111cf619c4156836f06ee39c431f822d0a3607cc726829702fd10460a180ad1d42027474b81ad0ee2095c12c801b0026008c01380a10bfa1a1419e8e4d1d620dbc09a82bb077e429c65d841117cd0e160058e61015a027474b81ad04d609d473d8e470136095c15f8e7106ee0ab623683be84a3050c056809d1d2e06b40058e610432094413582751cf6391c04d82570ee20afc4208e71123a0ddc43b83bf078611a415642519d2e002c73082190c2a050c056819f036a20dc48f887904a2054a156ce970e9e1d3475a8eb306be1e9420042519d2e002c7308219015a06b4078835d0bca0cd4759836f0e9a0f0a056ce9700160e14730409d9d2e002c730819f04c202740a1827b05160a2473d8eaf1c8e1854338803301220ab47568219036e20d441b891d123e212c43c824f04a20f240568ea1083e103c1df8385869a0d3c72b85e51d6502b613d8e7b0512391c0488261001639840cf828b1d5e19c401986151d2e0ab47568219036e20d448e884b04a20f24127829708f61b2475886d51d6a1f04231838301590ab6230827b1cf60a24723809100163984019828b1d5e19c430a809d04c23a5c0cf8e2d055a0f5423d83631ce207fc0db8835107220f448e890d11ba212c07488f3114a093c75882970c720e142ed8ea70d2e1e3c201835f06ba3acc42f8e568bb7188426386970f1e198420185a506ba05621b1c1ad070618fc11682c703e50ab613d8e7b035a3a841b182ad1ce20abc2ed446184f639ec04e81ad0ae61604376815901e20d7419d907b07aa0e241b18e70870b04c41c284608bcb06b43fe45db8a3639321d5c62b0e3d03a633980e885673ac472682ab8ce60acc0bfc093049d027604e827b1cf60a2415580911c8d02760bf8e71013a018c16483250755146e164863f045a432a192ce97035a002c73081fb04320c940fa43ab84f639ec1448e470122002c730803305163abc338861502fe39c404e82c900c6098474b81ad033e06dc41a8837123a247c425887904a20f241d58ea1083e0ac42078eb10c8607e48658387045a3ab428d85db21ba3acc1a785e68bb73a5c19f835f07821d34759451b804603d40c180ca87570a2c757817f1ce202741648063035a0e0c0f881f9045a190c8738eac813b05fc738809d04f639ec0d68e4d07560a5c15782b31d423ac41c184398c8607e403490a90d850eae13d8e7b01260aaa1b0c00b1cc2067c1b042ab82fe39c413d8e7b04c23a5c0058e61033e0a2c14482ad1d5e391c163838308f618543388033049e213c4868839037606dc1d583991a4105fe13d8e7b04c23a5c0058e6103fe0d8c0bf8e4d01260aac02a8109067e0d341a78e571d661bac21c410980aa0aac0cf851b03c217642f081b50cb2042228dc19f1082210c48e891f106a21340da85db02110d8e75082a905590d860da81b30c2a092475742ad84c2002c730819f05160a2475785e51c8d05fe74b800b1cc207fc0eb809d04f639ec13081ad033e200c1b182ad1d62146c75a828b05120f547578e470c2a00cc0db8837123e21e40bf847721021ffc078835d069e437a156ce97001639840ff8261033e19cc156863703be210c48f884d049e02441b0451b859a18c21b1c2cd1006075c04e800b0a360d8c7588631914602b611c80ac86c73a5c0058e6103fe) (ReplayFast.packedGroup 6 0x3a840188e850536002c73082630792067c71683e107be041c033809c820f00c4742800b1cc2098c74b8211033e38b419f834f1d660a3c07981b700cf20d448e884b09be448c0338e4681e7002c7308e2d0971027674b800b1cc200c47428211070a1182018c031013a0f54056409d80620f54018809d08f603cc1ae83fe81e700c423d800b1cc2041c723819f1cae03cc75a829f1d5e09d43448835123a21044258520855b02942e0429f806211ec04e87fc81e700c423d809d07fe03cc74b835f070a3acc41b874b123e21e4157410781e600c404e8e97035a002c7308107015a0a7c73d82ad04d63abc23d83ff06be0e141ae8eb3106e247c43c88031d6a1d2c15742b190be3a9a157ce97210211dc1e342ad835a02740188107053e39ec05680f30016398415682c7059a39c40848e4c855b00c404e847b06190a7e04d90da82b306b414f410787aa00c2079c0311d2e002c73081ff043239c41b18eac8063041c018912480cf182c7574031820e00c43198e4700163984716826b1d5e0f841ef860a8063041c1e48ea1013a3a5c0d6800b1cc20564234803106de0cc4193833300ce0d341a78e571d6643441f0848107de39ec75a80f3055a0c1c1578e71070e0e2416582c9210e1f1c7588e4d0f5e05e45fc42af833e07fc11d8c75055e2ce2156cea10062041c198832706663a5c0058e6100ce0d3472b834f1d6605641f781ad21a239ec07984811d6a0f841b78469079202740cf8b51198e0ab473881ff04760abe48e88770fba065c1e242ad870e0e2484387c70ed2332484887d1198903ce04e81ad1c5a0ad415782b11ce2393475883870712146c2a7811f21221c82033c10700620c9c1b7815908d23a5c03380f308c220dc48f8879032e0efa079c10700620c9c1b7815907923a8404e8e97035a002c730819f03fe08647388ead0a3639340798297057e39ec049817f0496224447b885082ff11a434c40f39d2e002c73081ff1ce206b41928cb700360abc15d90ff1cf5019e0838031064e02745a9403182b2019c18381071d42027474b81ad07d600c46658cb706ee10b42158e7119ae2fa40b5817f067203cc0c1417f835a17dc37686c703f2139c03180690a3d00c674b81ad001600c4730406782b2041c04e806707d63a5c0d6800b1cc200c463340679d2e06b40058e611c5a07fc10c8e711d5a18fc0fb801d00d2019c1f583390bde1bb433286630b42160a0acc09d02fe0ab4185835d0016398404e8ea102fe0ab41db8eb30c320c2c19f810707923a5c0cf8e57006e0f740dd8e7b106a2474425841118da31a41d18417074231cc5e98a8b026216940ac44119d2e06b40058e61033e07fc10c8e711d5a18fc28d81f31c9a0a5c049824a876f0d7c185ce97035a002c7308031199e332c1cf8c66855b05fc0838ea1013a3a5c0d6800b1cc20c9c1568ccf18ce0edc1dc81ff04322a8466a8e711d5a0f841ef81350e76146c185818905962fa43e6841d19ad0ab6083832702fe3a8404e8e97035a002c730834d069e395c75990d107c239ec2368c6d03fe08641d98e711d5a33c41c4851b0ec61f1c7268eb519ea0abc3d78cbd05963ac20bfc10707923a8404e8e97035a002c730819f1c5a07ec0bf8e7b055a39c41bb82b50476247441a8411064e11841a78eb3051e0f841ef81b70973186c30a8ea709e63aba230c00b1cc2067c0da81b30c320a3c75944119d2e11b466d42ad83f605fc73d810707923a5c0d6800b1cc2067c1168ead0c1e0ab414b81e705963ac4339824d109e243441c81b5067e00c61a6834f1cae00c475942ad80163984756860f02fe39ec0838ea1013a3a5c1568327070e0e242368ccf197a0d3c75983e108221f1c67a8431210e2fba208c7a508110ab61e48ea11d2e06b40058e61033e0ab40fc86431d6219cc158824d197a32e44278397121a20e40da42ad9d42018c0338e4d055e32f465c841717ce0f7c0c4417f87ba041e0058e611d420ab42308ead0c1e08e40fd8107015a027474b87c3106a2474425841109723abc0bf85db196e333420f840f0ff21b5466745db815a002c7308ead0c1e1f0c41b891f10f23a5c1af835d1d661d342ed846921020f1a2edcead015a002c730860f0f8620d448e884b02fe0274186417f801639840cf8297057e0b2473d8e4d0ce205fa290c09d001639840cf85211cf619c40488669049d148604e8e970ee20c3225cc411015a041c15681fb0016398475084611d5a183c3e18837123e21e404e8e9709720d744018eb52102176a25cc1fb001639843778ccd1d6a11bc3fc8ccf083e0c1c65b4411815a041c15681fb0016398475084611d5a183c3e1883d11ba229411c809d035a104475786e31cf609a472385210dde0d7c1ae84ff097114860058e61035a02741568ea108c208e42088eaf0dc639ec13485211c8d1b8e33f910a8a433a8474b8eb508de02b415684611d5a1d3c0fd81070016398430787c3106e247c43c83c106de176c41d88f71216148405681ad066e0cd437186eb01e23acc72b90cf0e111f0e0058e61033e0e140dc802f006e395c078811a88c307ec056809d1d2e06b40058e61045a39c41bb82b50002118475a846f0ffd1186056809d09021184420891d106a0e141ff4461801639840cf81df03ba18dc02a8eb11c9a10ee168830c855b3a841568e970016)) (q (ReplayFast.packedGroup 6 0xf2c0498253109e2434431816f063d00e601c8eaf01ae027475840d7800e3a8414b80031d22002c730819f058a0b2c1688e7b1ce23934074837900aa213c89981e4813b00e475780071d420a5c0018e91001639840cf809d123e20dc426886101d239ec16182bf1c9a39c402a837903ca2114486888f0d963ad406b83c90f4a120413d840481af000c74880071d420afc73883790586393414b800b1cc2067c0bf810704c21e9406b831d1cae0da42044107857e39c4079ce9700063a440058e61068207fc1b040e9833e0f2c13591228197001c750829700063a441b8877108de39ec1e58434813b00e4757809d0d963ad204ec843000e3a840058e61013a3ab430f87631d2e09442f38e70813b210c01c8eaf1d2e001c750829700063a440058e61033e0d043b882191cf60f2c13591230cb206d201cc0071d420a5c0018e91001639840cf82490c4a0274756828b0f52430473d83cb019639c416582c91d6239340498253109e243441c86cf1d6a120401c800b1cc2067c0dc80d7867e1022065c0071d42000c7488625013a3ab4124828b0f52430473d83cb052e002c730819f06f2080c0ef88411086247448f8835109a06e48828253068e391c0468e57015b0114059409d8c4a09240038ea1052e000c748800b1cc2067c14587a90d4a19fc73d83cb00ce391c1349105109e243441c816f0375019e14586250f521a9433d867f0c0217d400380031c5a13fc83e80671ce218c4116875f0eca199426b857f00d20e3c0fb4067800e3a840018e911cf60f2c14b800b1cc2067c1bc80b3008a395c1a3831d10ca23dc4238851001b07940048252800f001c0058e6107ce001c0058e61058e076c738400780063a440058e61033e001c73882c705a60b8416f8e851cf63ac472682630556213c4868839001900c60058e61033e06dc124907e800f000c748800b1cc200c473d80071d5e09ac0334007806239ec14b800b1cc2067c00383c9013a098c74282cd059e393475880930ce618dc8848252813b001c1ed83d9079200c473d8297001639840cf823b123a20d40798249036d001e0018e9100163984003806782de00c473d800b1cc20d8408488351c9a247417280e91d61001e0188e7b00063a440058e61033e09841318e85059a0b3c23d8e4d1d6219cc31b90b91082210c48e891f106a238c033809d1d66186437281b9000e17a204ec7a90809019e0018e910016398419f834908021ea4759403180063a440058e6103560b0416d8e851d6218dc0ae8841123a20d4018826f04e2391c75783d7050900c60018e9100163984006c16f06c1000e0058e61033e3a5c0188e850422019c056800d013a20d448e8841000639c406580d71d42041c73d82d921ee3932083c0d71d42032c0018e7100ce02b4006809d106a247474b800b1cc200c4742821101d2042489340d781960a5c0018e7100ce02b4006809d106a247442588411d2e002c73080311d0a08440cf837721d6077c0ee8e7b0bc20a42065c003001a019c0568e97001639840188e8504220a3c11a90af08e60ad2001c067015a003404e8835123a212c01881ad001639840cf80031d420e0c065847502b2041c12f8e4d1cf60aac21c8eb08197000c7508067015a003404e8835123a212c0058e61033e0b4c17082df056639ea001c067015a003404e8835123a212c0058e6100623a140d6819f01960dbc11280031c8e035c726810705c60b547588e7b0ce60244127410780c6041c11e81f080073a5c0058e6100623a14108806701960dbc112846b001a02b40d68003056a08f408390e2801b00c41918e84800700c4742806701960dbc11280ad001639840cf809d106a20f448e88dd1096229414f8e7b055e39341718eb120fe003433986d10da6093c7568eb500060a4c30e87630ece3acc35784ff0562395a157c031065d0a7e0338031035a0b5c15d40cb8062019c0d680cb053e39ec16a82d71c9a0abc72382bb850a41fa157c03101ae3a12142c67f01360a1412e429f81960a5c74b80311d0a11ac03380ad001639841088263013a20d441b883d123a247c46e884b10f222941e08749001a0b8c871400d9d0a002c7308263033e3ac483f86730da2093c7568003001a024431f861d1c8e198425a84ff1d4e186c24940cb9d2e00c4742846b00ce02b40058e610422067c1478e7b04c60a6c04e8835106e247448f884b10f20f043a482af01963ac483f867305561b441278e4d1d5a024403180cf0c7e18747238661095a13dc28e40cb855e3a5c0058e6100623a14108828f1cf60a6c235826300ce02b404e8837123e21e41e08749107a23744528835123a222c42581ad033e38b4321829f1d5e185436b86711d5a093c001800d01263934031810701960e1c1c48177086e1eb436085ed0cc212d426384931d4d0a7e32180311d0a0a3c73d829b1d2e11ac0058e6104c6084403380ad013a20dc48f8879077e20d448e888b0cf20a7a15acc6518f20fdc63f42af80623a141478e7b05363a5c235800b1cc2098c1088067015a027441b891f10f20efc41a891d1116212c0cf808d049e19ac3398eb10c860a7e36087ad032210da147c0311d0a0a3c726829f0136446a14fc067006206b4849911f04bd0a3e0338031035a0284411909320fd019e033912484a30ddc31b87a0820f18fc128406787aa) (ReplayFast.packedGroup 6 0x178608c81110059177e09e85dd82d606222edc6510985131e2e184c6871b2494488438b871616041c645d99052237c49544c78eea1cb429b85890df6131a2abc7770aa71bf43cb4385870a1d422a7c74309ed148609a84ff8b32055a27bc7e707cd13ce29b86fb0a95137e228824a898f152c46288cb124a237c488893312561d443d886c90f2512e684e891087c31c043aa431996720f8459c8319032e2a2a18cc319027a26f44df859f033631b40ad8157007e0ce204ec72d013912de1bf8477879a11d6438846f924a220a11dc775047511ae498886e88c31adc21a443984a6243a21bc931119e15b221ac73d0e82181a219c89b1131105e49b8411920222f21f3c77d0f8d0f960398e7e86332ce418c83e1831a2f4a1eec731073a42121dbc5c706c31bec3cb4319967231a418c85850aea15cc1db8c6d064a31ac2cd859f0b2631bc5458c710a6e03fc1b08c770fda0bb21b0c36118e60ea409487310b961de421183dd0f6624bc49a8931122a243c40f88d10eb2053425b856c87bb0d843eb8c72876f06642cf8a8a86332ce46348319076e31dc3f685d4876f0d8463987310b960f6463a87750b8e1f440cb8a8b02620c9463584230f6624bc4998931124a24844418797078e1bcc37d83b718cd0f663f885d4878f0c5484643c588ae421a1e0c7e50ba90ede63883898a76045c2ab43878b1a19443ac42af8b9610c415743858ace130a1c1c73b0ed50d8e43d85e911ee239a1b0c1c506310ce6221832f00b2061a0bfc7f302fd0cbe221829f00ce059c0164325887a421a191c02d063f05a40c0431d913620ca18ccc6d03362ce2185c7390e6a181a06bc0d7125d0bb622587c70b7e060a170c7850f06181a16fc78708ae1f3216cc53b0aad0b5e24c855285a71384283408b8a76154a044c0890022022a15fc6b70d76181a15dc59d0fd21752159c7770f2d0ac62d28156855f1aac3da42ab87360dfa14fc443052304f40c1428f8b4a0562142c7cf036109f644d887484a724c4497424d8e7604f4125c327071d09262e5873308321eca11dc5cb0e6610bc3d941db8b2e076a116c73308320272114c4ad09b90896492892283cb249c0df854a83bb231c3cb8915124d076e3f985d4838b1fcc0d841c18b4a05ba0dfc915118d06ee227813d210d02762e587750faa02743d981b7924606d6492893281e7167407941b18b3a17520bfc5a50ba905be098815682bb18e43e24159826a055a084c8df1061041e492882681e71fbc2ea40d792622252065c1350e860e3a04ec7d501271dd43cb408f8262421a033c169030500e601d81b6801b12642aa400b8c8e19142c140078d0a1b02002c7430f8d000e0058e611c5a0014742800304c2098c138826f1cf63abc72381ab0cfe0a141f183e50c15000e01c800d000a3a140038ea1052e000c748800b1cc23a5c1b8821108d60d8441a8837123a247c445887921a610ca01cc003037e3a42018c04520fa02ca006c0051d0a001c75080031d220f2c73d800d05aa393488d80071d42000c74883cb1cf6003416b81ab0792001415d400d800e3a840018e91079639ec0d583c9000a3a1414b800b1cc2067c738837903fa003472682dd1d6218dc0ef8841123a20d401c8e47050a3abc30a8271006100e60058e6104de03ca006c0051d0a002c7308e7103fa000c74880071d420de41e58e7b07920a5c0cf80b500aa0bac0ee86851082210c48e891f106a1fec0068361063200e47238033011e06dc2ef800e807306ac04d828104b900360d5800b1cc209bc114809b1c8d00160038ea1052e000c748800b1cc2067c01c8eb306921864372800d079639ec16182bf058a39347388eb100aa0de431b81e51082210c48e891f106a2184190800503b606e2006c0031d2200e475986e5001639841a480071d420a5c0cf80671cf6003473882c9013a39340498253109e243443181c4801b019c73d80031d2200e475986e5001639841a480071d420a5c0cf8379063e219447b884710a2032c72682d11d6219cc31b800c8197024c02a870b04a5019e0018e9100723acc372800b1cc20d240038ea1052e067c16182bf058a39347388eb106f2015431b831f21c2079201cc00b1cc2035c01c86090c2a3abc033827d0cfe440a033c0d70072001c750829700063a440058e611cf60f2c0658e4d059239c40338379109e24340834067800e3a840018e910796002c73080d70072183c75686151d5e176414b819f049a09a40338e46820f17742ec819f108a218c0ef81b1063d032e0038ea100063a4473d83cb020e3ac40058e6101ae00e43078ead0c2a3abc14b819f016a024c17682530c62213c4268763121a247c74b8eb5108a22343d780ca820f035c01c85d9000e3a8414b80031d22002c730819f058a0b2c1688e7b1ce239341e5837900aa024c0f2881904a5035e0038ea1052e000c748800b1cc2067c33585e1013a39c41bc81071d620b1416880d71cf6393475783cb00aa024c31281e51086247c426824b04c2440a083c66b0ce619b473d8eaf04fa03a63129102813b0afc16588111cf500e60038ea100063a4401c81c1000e3a8414b80031d22002c730819f013a3ac416282cb05a239ec7388e4d079601540498253109e243442281db03b902762f180071d420a5c0018e91001639840cf86371ce20afc1648e7b1c9a)))) (q (q (q (ReplayFast.packedGroup 6 0x11741c7491d8152141a48ac74308ba1f32489c059010924363ee877511ef1cb447b490b88ae2412484c085120f007408d49058f0e1f1a481c411105d24063b9877d11ee33d247fc6ab0f6923de35487b091eb010c01e850889d313a430348f188b222da477c73f06561bc2476c50d11d716bc3d848e98ada42c426148e79266089445e48e38b220ed440e48e18eea1cb43d848df8046046a3fdc3a90ff52376254850e91b71bec1c2c651070923662b3875091af189435248d589d217023d1c87509321e8a469c513082e1ed245fc8bf1205176e25485da91a304dc01648cf8e5a232e3ba87b2918f06040b584628e7b139c28e47278d5a144a390c7270bde1c82341c6830d8517a639e85e8918b1de43d948b38fca22ca45ec5c7056522de0f38392916b07a488a48b191621d42317c04f0c5e0752459c74307cd22c62b384ba8f8b1df43e248ad864e0e2a453c5af0f312296355842d0f6d228e0f3838a855f1dd4157489f8e761db244ec03f0086155244dc13f1133017c2c148938942022a33cc7d70cf10cbe09e832e867304f419c47f984321fe2406c58f1019131e3eb84c6900f064440340398c3600e2309c613092d22461dc8eaa8d13067c3444321835242220f0c1a5064106860d081e083bf06840ef424f8346093a249c4850925153629b854c8a1f1724287454b8a6e152a2a3c5370a8d1ece2e587b282f717340bd47b58b961ed23d8c5cb0f611ee62e587b88a271724289450d8b921432288c5c90a2106e60cf81b88367067c0d9488991362222436c89b10d916d646f85b490ef237c43b482991be20a2447c8df116120de48f883690b3240442c4879922a21e2446c915122521a648a886890fb249443e4867924a219a42bc92510ad1b9e49886e6910724c4441488192622202445c893114d139646e84e490f723dc43d481b91ee206a373c9050dcd17a647485e88b6b236c2da488391ae16d243ec8d90b6915b6469856c90f323442b6487791aa15b2272c8b509c9202645984e4801f202400741e38c6a06840f148758b2a0b5a438c13103051ede2e587b690df1cc484148658352432a431c1ad21b921860d490a289a3190c268485f8356424a0eac1a703a9129624484a48de314fc37843e383560f8a07bc54101ed073e0d381ce83a3069c0e841cd834e07320fbc1a903ed07e60d481f884af06ac12b41f5835207d20f9c1a903e507c60d481f08ab714ec2ad45558a7615522acc53b0ab112ce24584b284bf06ac12f42598356096212ec1ab04b9096e0d5825a867706b419d433d835a0cf219ac1ad06690cde0d6833690bb06b483d485b826a4242410c59b1041177e22785de8a9f11142a7451b8352146a053c1ab014d21460978154909b166c2ea484b8086140a423c4af0b0521162738504908305ac2298184907b10e43aa47a38f4614220aec74102b920e63be87e6902f16040ab45a1889e04f41c741e58e0a079203ac81700ea168441048338a66174a418c2ff0dbd01d640b859d19de209c18c881719d6175403a87e919e901d641886550b0e174c29882ff00ea33b425486a909861b7c3b3c767115920c629285d29007055c098880283cb14dc2e381e490571b8c49548278f9e17520f2c797020a079240bc8170d31208e25c8756902f01c440b8404904314d42e94817902e191c401481799e201c4679831919ea1f443968817154e0ef42f38cef0b26208240bccf119ea1cb40388cf30fa21dd418c88210b0a16642d18cef19d61bec32b88170ea1208603887f50ba9207e2988500903b1cb43e887750b8e1bf43048796903324443a8481792220ede4928923076d148608b8520901f203c23c481581ae11e2038c19b00e1204e17e8478902324544564805913620aa3e1c199155d1dc63ac890f1262172c49787b280e303cc038467b8ef2172c21187330f6506d60da88828c171de421183c680e319ec670831919e21f0c5538591077a194c3058cf50fca0c443b882ff0b3601c2305ccf10b961de439687d70eb2243c498892f0f66108c2148cdb17de04f430547c38f86200e0c68bee8f871f0c67a87ff8fca1b5a3fec3a70ff71cc43ac43898b320e223f3c45d00091f0e0988cf10cf6338418c872d0dae1f3c329859f0ba6149417f860b125e24c447c86df0d5214c4676460b8ef2172c3d987b10816109c35481870c1632f22a4c5370a911ebe3968cf48f4312a4261467b831a19ea3b8c31905fe0c4481190970ccd1da637089130ecf245447e47658e6e1daa39ec00f11ba2012065c45101950e2638c83888e1713ac2e046efa162208233dc67b03362fba334c7590d5219a448b46e391be232a36bc59f0ba91b5644d88168d9f3adc73282031ce91b1e49888b680e30c640448e7f00e201d455446b7807a02ca33dc19b0cf519e62e5872d0cf11abe33986de8cf719ec0798cf08cf70c6433d8699832e2a9a33dc59f0376023c1e085d30baa336c205845319ea14943e78731197a172c17986530cf31aac36f87b70ce7094c47c466d8a6e162408287010b8a152a16bc53b05ad003629d800c8cd7195c2c68075095214a426146698dbe196648088fe81970c9c065464788ae023a322cfdf04464252319c6a90dbd18c644d885c8c33240442d460b819233b2304c755071b0e3449145e78b22171c29b80ff0df6152c2f1c4b90ea9) (ReplayFast.packedGroup 6 0xb23d7c7790f5d3eee2c6865118e939a6328898c9cbf397c1cc839b1531397e56a83a5191d16563968594842f397c0ff82171ce5397e74c82011fd939763298b4490db21b410a820904423972436c86d0436080c734486d9f76397a3fcc3730ff1174629885d086b31c043368105119a21b41ac4fa7a01a0d047d343e3814e1a141f185c09ff71a1412c4fbb841e3e4a75acc171d6a309a27bc4f70ae60f627cfcf9f1f76405c1318fb89f77099c1358fa89f3f40147fd82711f3d3ede83e804901653d567aa83a9073a2ad27aacab7076a343a1a8cfb721e23eec1a88f54a1e30d3c1a68f769f6f41347ba83531f6d3b768788edd04c63c0a878c26904ca3ea277ccef91ff609bc7cf48238e02208a314c629039d43b602281228643190c19050eb8b26175231ec7ad1cca18f2462caf10dfa2bca2adc72d1189012e025855aa1d3012c0278554a1cf17e42ff86c28c0b17cc00b860502361c7c16c482d905e104441685cd017612a443c85ab0a1d43963559030a1c716bc2864d69904235a286ec1870b7a15fc29150db911a0e1a42ec59321b61bac42e90dca1c3189438f50df8b26436604590d905b1437638f862b0aa9436e16c808b01e24366026811aa1a71f443ba85958eaa10e43d8400d8b2a0032024c04500921552868d0c3030e061409d90a4886b10d43e547c9812e033a230c7c708c21f22867c5bb0a01432e0b58184a19309c47d150c781922efa679c67b04fa33ca862c67b18b9430e0b3813703053ad618a8c3489271a64249487382ca1ddc23b4109884204b475a816510e604240bd50c1887a061285fc137064942f63aa838d0f3942e63368105062a21aa85bc60b036a19ea857c7dd20dd42a62dd87c891a304ec46850a38316316223bc315084211dc75a50978b12163458250938fda424a84ac7310e5a2e62849c5d50ae615d4176491992321d62844c44b0f8d4216223818691d3172425488e8a10722a426150818ca23642411c5891046152a83fc18d182941ee06481849d6b04b475a4903920605ea75ac42107b93ace2da892a9d631cc467a486b90d60d5a757c7310e5a372a756c5750ba911d637e8474828303b40a04eab80963a9e31681d49d433a84218842718393a865fe84291a3d3a462158423085e2ffa73dc6510cf110ae215841f085a30e231ec73315c518ee31e863b0b0539d641580929ce31bf441ec775107a1eca6e2c72d0e623712732c72d0e622b9a13ec27d127533d62c486fb0b86178a435c6e310d533ce21183dc99e31c0437e8b1699df10e433d4ced84a619ea23ac6090aad0dfe18a84230e66182c23a837e99d7020409a909e824b1dd421488bd036e1eca08fc125002a047a670c3a917d5333e37d8754996f004c04243838b3a0e0a5f7c2250f2d2d6635587b690130bdc35586de80db2394404400f901601b40074a8b8eea0792481c9030a2527463bc84270f6526fe37e89be939f02f4289488b8a622d7241fc7050565200e2c081888f5f109c47f46b98e5a1d5232ec65d0936135235ac3bd0ca61d6a34cc88b107d01d603a87cf0dae1a6225fc6b90d6a181a061c1690186060203ac69900ea200c5ac8115021e42ec292853b0b3e273c4e888210a6233ac67684a9097e03cc0388cf10b1a19440c68bef0262056c0358079098600b445484eb02d2094c3d785c0897f20846758075217614c467684a90d32200c08b8ccf16b2167c2ea852519e612fc67887f50dfa16343288e7117de04c4323815b19c201ac45e84c3111e24aa25fc69900ea200c5ac85c7217614c4676859f104233ac08a810f0baa14944e789d10fd233d43ba818d17de04c40ad8cbd1152248425f8cb7151512fe03581310d5212a425f84bd0caa158c18c87b100f224dc016841102d2144c05a8180997b1aa43ba825317a61ed405a840b030d23b625985829107167c0ab44b989721d421e0c777110501d667785370d32167c41085d319d61494298858719da1724254807501e60f046788cf50ca21cb43548c8d117624d44764c8d902221e42618127191901d64108ceb0d32167c2e9853119da12a467785870a4a33cc2e1880301f239c45f78131197a01d466787050a96230c46686c7100a2d640f285b30b5e05d406a850e80eb1a642cf89cf13a204340898b59005a01d403c815a997b1a64098882119d6167c2e9853119da12a42c3852509d605a40c080b50182025c65e82f70d5a144c45c86c7213a23e42a48e650db939c60c68b5890071a642cf880316b1246643b89189ccb1a2c24785069cc3187c34f8e578bee1c7a726c3cd1113222449647658fd21d92723c4eb0a0d38b6099808699b7025c0594ccb873a1d5265dc7870f9932de3798796991b01ac0ad4c79895a147263bc13502b531d64468811116131ce0c48c7181820314016432180c60c82637c6570ff931b628980db0dbd1bc619986f098d71ccc46548db9022223446d4c698b02056a633c13102b5240624784da8f5f1df43d7890098cb123c2a44bd384a61b1c3ba86a90f62159c2894b3980ba08da553c48f0de6022a41cc7e5107115f62be85229517123c04549cd812e127405949c388ba060a34cc69916b126fe1da8754937b42cc26145e38bc6152a3c9c82b0f2524c62e581290e6621dc49c87b0925f143420b87b0924b227411e49239022131248fc13d0e86)) (q (ReplayFast.packedGroup 6 0x12862508eb68aa716bc2d38552917f1b7c45f8512a37f14ac2968b02a37b0be434243ab8aaa0eac16c51bb8cb224a23adc6510b1a22343ad8567070d46e67dd8926a36f0ecc8d951a18b1a4682657c651195d4436217910ca36b06f411e48478e8a211a228c74308a232ea458c58d116142f639890bca2ab270c06b915491931cb40b284290ef206948a08933126a11bc4468751068a0f32458c547119242748588911116146ce3298752a363194437351af8b260b628d6c59b095a14cc26b44b1891612c26cdc6fd1b352a9e1da83a91acd22b60f388ac8eb72234408875b154e12ea8d5c74308b61f328d4c6510dc1469e0f382349d4b0c0c75241dd820207728d2c7f521d5468e3ba87771bad1d5639883a30ea946863288768a33f18743304ea583ce3a9272bc5eb1cad393672682b2a33b17c4301871ea33717e4301874710a146662f885f90cc1465e31d86609b371bec6cd45fb8be617ec0d481a7232b198411b45e38b12178a8c9c39307161cfc19d43d3876a0ea46b841a58e5a1de421487708347068c0d283d2a32317b42f7878ca31f40947e1826f1e3946363289186a3171ba438f85eb0e8d462611e82350c7e1a7a8b4c7ed087e45a42ea518785ee19e2339c6730dc132be3298caea30b10e41c3513da27a24a2279c58909e5145628a85c0a30717b42fe871ea30302ec287517f8bfa097a8bec7ed088a00128bdc5ed0bfa1c728bcc7770eea329209cc38b072604e419d517785f640922e6c7430f950f062e683c0a2eb0e7423a51738cfe0962738c72d1ce145c612a82e696732ce411e516f8e423e028b6ccf115ad2ce659c8084a2d710a42ad51698ae62412665c7311995459e22484f6a2cb01fc0e18234a2c709041e75161913a0552835c38d0ea508a62cd853304511da63b4875885fb0bf417c8318915b113445648b388b622ca1f3c7e507cd3c46398872d1b69360e78886fd0df6360a788cd870e02382a752c1bd04692146245853d0b050cb62cc810f10a10b2e16582c70f9903de19680f6902f3c442a28ece81ef04bc07b462d8ae6205a314c629039e18b43d5421b9d4a41ac10d8fd0a2bf06b40d48390a0c341a47c1854520c10f862c483e0a2bb24cc23783cc9cbb264c4ca802c92f725ec4bb802c934f194472e46698e5a19a23a9c7530ac61d6a1e0c16507811e4e2c48792916f116c3a18135116d26964d289a7005930c63548c30a2b317542b99158a2b7114c8434ead9d5a061a8acc77d08be1f1a8abc72d0ef21aa4497515585f211e2419c59b1065453e0c385750ba5434e209840d1731425e09e8459030d3a862b885d28c0317ec0d481ab0c021afc1734e918e5a434a23bc16508ed2f4e3e98bd28d6b164435a4c8588323212452c73311491fee75087ad1d210abe3e982ae8dcf16443fd45398a721b9a272c48709c9201e0ca880693871f648a742498eea09223b2c591212d0e0e3f983828c2716743b2419f827a270a01cc19f007100d601a8612898f172c263515382620c928a8c5930aa93aae2cf83d886d70dac755514f8ef2104c8a0514d826a220a8a5c6a921c61ed28a0c72d0f6544f632c86e089bf1d0c26f46098e5a182404944c980be1324259513182d606027e2c53d0916169439b85829e9b1fc487541dd8e0a07742a546cf9fea122430185f1038a1b3c38e871f0b2645042aa46cf838a3fd42ff80270bf200840bb9131019a44fc36787dd1f8a06344c880bb1ea21fb47a6913ca2931fb436b51479266451611280929e9b1afc3548f4ca26344c440fc489091a207a7e2c4891d6e1bec0c689949d6f164c04546cf831a2672111c6cf1d6e088c10d8fc4a2871124241513b8912180c2f885990aaa022c08b871ea26344c42f88ff50bfe1a940bb86d70fda0fb489d5141822e44c289fc18d133144f60c689a0a27712342ff86030a7a00ac013817122731e342e051378b0e163452347938df61e4a0a7c14f0b05136e04084da9eb30d447c083411eb144d632887669feb1fc436b91309fa7257c32889569d6f3adc7fa82011fa544c60c681911285136e244848b0b46136a897d12d201609c47fe512d84c609ac812512b900a05d2894c53d0916398e3a18e62a24f1e042e051259e0a3c741338efaa247169429e848b0e76398e09a858290db04f41c947678a4e1e843b386e08f27170c3c9854a842f21b410b91231f8208747315123842e3eba890c1e7089a0e4a124c7d50491447e22a89048d0318e434086068f3b0bec34247958f2a16a43ce46858d2a1b7212dc0a10d0a096a677c59119de1fea88ec42f0852336288dc01b016544662128bf883a3095c12c801303a144560d5825d0bfe00b20e8c5ed03a1444e311804703a108ce311823300820742885c22f221544465c98ba108462f2a887c18b136931f663e8c44a21b10a46d1510b8c7e01740fb510980c607c2759c03f010d1e6e02e81f48ceb017431f81f48c1b19d433b8eb30f3501563068054990b10bc2118c2c98fb10846eb405580aa0ae48844bd598fa32142148bd4a21318dc0d05107988a06345d9469b8d36181a882c18d1695440e050885ea1ff190c4324bed884e10c45f650fd96c243e60c68bf4a1ef00cc83c425b85ba096a878c72d0fae1ec2806c34d06863ea27dcd00d069a0d0c7dc500d9f860d1c82548cf8fa2233a802c0ef013e) (ReplayFast.packedGroup 6 0xcf41b652438a2e1b123e6c7cd084a109c5f247cd97b610c465245bb8262439a2bfc1ad03520e2a291c7d90e5a1eda0c4c45f01921f342dd85bf0a4615fc0c441a1868a0682920c7010bc502762e186fb013948fe040909ea47b04bc08682b0a4773f1451852398e5a2c8c5398f4d17e6171407f923707f22fa291bc701076a178a418c653106148d62958668804b007c01280ce9f3b489c7ce5233835a06ac1f4453f8a7e0cea335d0b30cd51bbe05e86eea3030bdc6a14ccb8b921cc40968ccb121e1b1c21b85ab230120b636687948b4f20b40bd450f915222ac36382250a1e169c2ab523181b23a02917c0d91d1148b69138c169f3b3e7460c522b9e1a037c74452298146033a913d22718be1c1462c52278dfa1c0462d502da05a40c4364902ea3b7036406a8e409f3b1bec60a489982662262725c26d1f3917ae2f591da999345ec46b4cc19b06383c70487051b092f9e265805f0965145672580df1d810f8639683e082fb05f428a424d889e093254fca9f0b3e17546608be70fda3322912c6fb117a20ae41584f2887f10fc27b4903895214a405d8902a1df1fa436b41a1878643bc0d050f78c2a09d487b5131826244c2911c6a924162432910c73b071d47f62e391fca43f0a3c42d803f0245485e1d48386a3e708948ff515d862a457433d516382c6458a885c77722c5417e3bb908ca057442c82f847b2055417e82f910b88fa120480e48ff8eea23fa303c8d50c0d441617a8e7aa1cf167c90b8cc284971cec1254e4d847e0a524e4c7771c9921563bb83151c99035e06b867a9007200c3e64849864e0fa20e4c7750fa61ec2057c1c90d420a5405780b10059134e21391f2894b0174269866701123acc158813522150b963e082e50d89125631084a483a7151424a81d30e11015602a81b883c302cc04c81808107006c009808283431b940f04009909221540d08009049d1f562df81888b471f5490144d78b4612c4016807b09ad20064e48801153141ee223907aa00b112c27b4be184a61b1c3548fc102f2452a4e4c9c9220a2f824e4c9c9026206042cf815b02ae01644e5c8211d65272636b81310b3e272c4e48b4b200a061c0cd847d19513de62fb833a9c5b032484b475f82ae38b40a9421384260d341a3904e84273e0c1a08f78840308041098fe68d87187c3af871e85c3007401180ce81a30b8c190864301a2439c36286c30fce17b4170521da256233290dc0ef02e148663548fc0920b115c0b589052132160412d8188a42f40140c142ed82621fac39b82eca42b1694802c15b02ae016401f9004a427324427b8c92a423028412b520f8a8214ec091520d8c06006419d81230c5a0e3a8b0c599022a4582375c6eb066d482e20b8512a4130594096842102f5456600980ce96a315942b484c2953f2d4454f4cc1998201d27e0c6c704a623aa7dbc7ed21d51dae2d2876a9eaf3eac7e082091f290d2e7ab834b1f8d23b600588ec998f106c5ac48c78262231c6614cc58e861f32475c5130a22159c4754cc38262061a5a8c19716a133060cd8b50997f045c8d74be797ce05fc6624be79d56331c3e987750b96167c3968be7198642ec29288210a6232fc66086510d5224342548935197b24bc65cc5ab19192f9e7558cc70b3e1bec263858901f2453465c8cbd02de2f9a65ec72d0fa608ec49a888d0ea220843288cbe912704d439d915e8e271c4c2cb889299771f948ac46f18e7e1bc2646c58d191931b62958c6c8c1b19c430646058a763eda014c0290c0931d63e98cbc91b7161c46d482d8a5220b23e5c58d18e915f62be87ca89ab159c3dc44af895e135222ac4551975481e38291caa40b0f541c952038eea1e628a5c7b70ace452a900c6a91aa546ae84d82d10a5d116e2cb82d8872b1d0c22d839523552a9e5538acd073a2b7288bc53d222d46ce1dc91b28e4717c43018722a3ff1ddc8fec6950f3115561d48db28947128c2aa438580e60e128fdc6950dc30bec3704c798df61d42297c4e70a5e31e28fcc743088a1f2a8fbc653193547ae8f5893298cb427463244b98972152a8fac1fb077d0bce1798678a3e71de43b847fd8ca61ff28f8c12f021a05528f7c6a91755005e00b8029023547b61fe8074a3d711bc1e74c8b99162a541d98acc99170ed41de8c8a98d3057434fd19f0d3e1eaa2b8c5a70a19147e2b8851e8bd315cc6344491892217a23b8c72d0ee147a61d783b907762a3a07bc10d01ed479e1d183af16f1127e2d18115093d0e560d681a90729479638c91aea3c71bcc8d751e1971204045e543b7876e24ca8efc3b31039477685887a08c4f03e40a946258c4e189404548bf8dfa332a377c6ad117d05360a686ef0f41476629384a9017e476248cc59107521cc448c51db8bea1a9232bc3b30cad476621286ad1205475e345912504da09cc7fe41dd8b8607725f7c23b17de24ca667c589199d44f689e8794a26b1a542c69134a3ab16242e186fb0eaa0e341594c6f8b1a31ba8e9c65114c905b6353873c81ef05b407b51d180fa044c0a951cf8df60aca385c70b0059473652c81bd14ad472e34a8794893f127c44e804921d201428d5c2bf235547260f3874308b60e4a8e3c0f909e7170c27946578cae1d4a8e2c7f50dad470e875872120d1470640787529d43170c159473d8a623a8439e470b80a61c2a2d7c5310ba5))) (q (q (ReplayFast.packedGroup 6 0x16142cd8931095235325fbcd25236235225b1c7d110792ac60988123056118ee31d876c93bf076c39248f182c61c3e3bc915c88a3108c0c9c73304fa19ea038c4510e1e064c2e688f100e241444ecc3d90aea0c92038c0f315622d8c03a8071072e0e8c4ef8cd513b627643ff859f0262439c0ad815723a2118c03c810d063f00b4638831e96c73aac92e839d07520fe45504ab1850a03cc82890931d560f642c2925d032e05745528ab308461de44eec6510ee123c62e6870f08a223c407987e513ba2d9414287f100ea057420c8b61074616343288ab10ee244c43bc8b5695630a142c6815d0602194414d92350ee22a7c3bc88ef019233924eec7f121ea01d2478c5cd0e1e114407989dd00ea175c29283d90b0a43ac142909311e21b5c2988b6114b22d7c5ae812900e614dc32888e893bf0e841d18aae93bb1b5c87a48f18e661cc468544518326114403a88b383362d52228c1930b9a3aac228470f8b9a1c3c75580750f8706543bfc19b16451c3e3878b23032e29ca387c18d0f8511465aa81971545064e2e6819308a21c3c3bf854f0fca01d43a48a9f02ba0bd414284b50ca22124186903890931df4634477f96ca414475591088e1f1dfc387854f00ea03cc890477f90721c3a258c4dd09b21274258470f81e6342a228c8b316ca066c45980751d56065c55941938b9a064c387845101e6495225bc4a90a4e1aa487190f088a31c3c0cb870f08a205740ce80750fe20fe48758b53096e047c1da8f828e1f114452c905108a229640ae87f108821c3c539813d03760fe41ec90c301e643ac550811f0ae62abc55681050e023e44431838e8e1f114493645df83fe408a28dc70f0efd11467558075032a11444b7896d05522c8a228ceab20a10aa622c85ba832717340c982a908a2296447880750a360634539451b8fe22a7c35587ad02ba110c0dd851b0bae2a94921842720d9114654f8eab00ea167c14285d30a4a1142154c5cd03260aa4755807501e6494a154c0f3155d0a6e2968450832717342ef80f30536064c1428a9f0836057435582a88bbf173414d807501e6050c0c8815d24722fd214dca9f02ba1aac14d851b00ea106c142819901e60aa45b0451b8fe2110c75642a98e5a0eec8c2852285372a7c35587ad02ba0a140dd80f32422067403a87f10886175c921906d2022109c14d82a919ce410c7fc86510a3641ca228c41b22090aae2ef816b08a21e1c12d8849081109f613e82aa8b9b1734558819716c50aae094831505550cc690f8331244117364ee85cd00e927766688d090b3e277c4ee815d050a1634328852d0dae174c3f685311a1a340c2548b63031a2fdc09890e702b6102c0358bf12105338608b845a99a32d8c0cd900897e3094c36386a90a56452a4eac7f309051a6605d842902ca1a64911856902f5274e3798cbe850b20841428ce100e90a161428eab19f62d6c85e8cf913a627549278bf1212604c48a98cfd19c633444908253119e102c8734cd18b8e057445e85570de61bec6688cbf19ed493e0c68b5aa17b3384804c1c500e933860cd8b5a99a703244204aa98b121bec85e48f183362962142c8210509209e16884828f87064452c469f81fe131a142caa9032e2d6a0aec28502ba492c34f87d716c91a7e142815d032e1f5c55942858f9e1b5c1429255155d12de66984b68b4f04f439d88f08533161c05d85a682bb0a140ae8299249e01d22e6c19b16c50a7622e85cc8533424c142829917ea209c2cf8191155d0a660ae909305321f3c36b925b0316496214cc7dd17ed05760ae87c300ea459c54f84f70a9e10fc3e78ce10d3e17542b987c51ff6402414c847b20450a6614c829d1fda0c847a3469f8f9e21343e180751d5649ac27b840b22ce2a7c2a79093050a49a4298819124bd057614287cf0efa0574426869e99c30a143e1807521263aac2a78ce124a249b60c68a58a4d71f3c2eb5251a4d6494292fca5915562aa492f81610d5a240a935c3a903162d52670cbf519c229ca934cbf50ca22fc287ac19d14b11f0e14287cf0fc62d8436b87c291db43d44765051833601d2305d01708f641420dac7330ef2182c0da87b8a4cf0e4433ac22f0ce907ce09681f2a4cb3e541a38fe8a49b170c92652638882120a2fbc5f70e8a495e19d838e921300fc48450b98e020e7485c486b8cda041443542159fda08547ed524d8b0e152a884d257156512de9268b5283e70c540b284b683e307cc88481f10bf200448685261804e00ac0b89116a4bf2a8c0968a7290470414411525d832e2aba92dc7dd156149663ee8b62904717144114cd381fa334a92bc19716c949560cb8b60a4a7066c5b0525183162d82927c7e10fc63422669c0ff19a5493608080fd16bd492e3e786d6a2432fd40c78b608327064c5fa4ea7807a336a37bc3671d4d14e663890a6862f1cc437b83170a7123ae09a91208d330c7449d882f082202ec35488ea80df1a6401c404f8a4e12a4469400f80de003a025c04f009524560cf85bf1229492646885828b4f04b4399842f0b4d491e2548e358a52144a719c1b70f69234e35988d2907b1bec396883c9c6338d471983731c6105be2cf816e91df114c047477f8efe23ba854c7cf21d515f6854857c88b71c5422d45e18fe2175a16cc5e105b117662ec8174a10b04c48425163884e24cc2379162a48b) (ReplayFast.packedGroup 6 0x294a2d2c0f30b4a24760cd899c8b4b27dc33d893b086624dc208893308de24d435487790c0625641e485ff01e61e342d2813110a21ca42e48489003200ac0138021123a208436b9117131a14a4180875d02be12a423c8eb7079a14341ba8e5d0b56161c43c491d8cf624cc11285c70b461a2c2e38163020e04c42d28489091a055c07c891d02e927de4ac89c7833626824d7c5c30b4526460cd896a92b304c47e248f18ef21aa43da48e9941a04f4176485383322652176c73b05d91c8e2ce88f08bcf162c0ee4121824228840cd899086b305ac88b412186b2048452087810e46256488b899102d6179a391cb3b06b1048609089908bcf062c4d7412196c60d641f5835902421e3c89d86030be21c742f38a03147e28f437d8019005627dc0918105073a3e022f3c019005645341f5812286b326441ac818d135d0d664748a41024228fc1ac87d1138d0d664c888e91482048451f835913ee284c2f38959026213fc4298a3c8bcf23a45208991024228fc3918a030e620d644fb84890752179c51e89e7a2a20da475b48e986b20fe44fb472386b227dc5098121147e14f424587231d5645342cf89910a42290407c8e63147a48943e88a428e4725641ac89f7142626443918a3d11d20fe452048e991d2048451f922503161f444d789c7a126290a391c99106b227dc5098121147e12242ff860322a23adc2f286f30e32290487587cf0fda22f4521878d1242249c396926104a6223422189d10d6a0e2c4f381e7138d0d6609086030be20cfc1ac8a3d0e463d3438f472389123ada1acc02b0c060cfc19d8a13024228fc2a187010e460d64501839d062a41321acc5430056180c19f833b0032048c090833f0a861c8c51f870113ae06bc4c88121147e0d641da914d12b1275e1a88f5906860d1c7e342ed8b3a2142090c0f30242280c0ed82ed0be2180c392838282430bb44fb81db147a0064301802b0be2275c4ac812102020e6c0798a410e4a1c147c049d785da076c00c802b13ae3fd455889ae93af0bb40ed86030be21c9400c802b0fe61dac091862c85db2af44c88b6307d6284c4c881db17ee0fe45208a0302c628f42e282ed0382290c07c83f713ae02ac0ba882504a61f4c33d4bf79322448c5b1c19712b12cee8a98abd8d9e26ba4e9c73b11e304f442848e9891203e407f915114791bde76f8efb04d63c72373ce070d5a351a337c27f0ded01b625484ab00d9064e474866f0dce110c223844b081620846918d510fae23c46a78eab157a064c1fc8d1491e3102c373866f0896111c4108d5111d223c46a588e716dd23c620586e70cde112c22388211aa223a43eb855b126608942218d2316de23c445e81971a2a1bcc65f8abc91d319bc2238cd08ee3166c1ec466f888e112c3378771038a35823b8c447089619bc4e986e70ee22b1c0988eab0dae358c5bb87cf10a7214c91247718886111c225866f1a5a1cc432887490a5a274c2c385370ee21b9c2058143025201cc4748d570a62175c3f88b3a8cdf19bc22387d30fae31b433780f31d56111c3eb8d09158519be4e986e70886111c205866f16c634ac5fb81c51a512fde467872d08721ac25b1c52d0b0e12d40798eab0fe234a455b85d70ab619440398935111a20443d0853117ed19be373867b126a22343998b63242e19bc3738779088e31e407987f118d233e629885d698f3050c67c4b638dce19ec49a8811111a1ccc4e985870886111c5b18c790ca20e1c6868eab0b3e319c035852d0f4216bc6aa4d0d958a0fe47aa4c7998f22b0c0798ac498f33aac636c1c51abd2d8e373867b126a223439989d30d6219ba429c0f9110519be20586e713a61394223866e8d63161c3288c788cdf07145b94485890a1522272c52d126608942e191ff126e19642088935102211bc3bc85cb0b0e14dc0b1905f117a068c43e8799079e1b9438184870cde0254127884f10a6239427284ab0d621934560cc6d0f41274e3b886e70886111c225840b1a4e35743bc8b630cf6274c4998ac1044a3aac6ad8b7111e247f468b83f7153d2d8e3e987d71ab603cc6ac49d3832e2dc23b8c6e7088e112c2c990eb03b60f643e787711ac2358c2c689d3158e065c5bb49d38886111c2258d2d0e6204c4441811716ee34742e391748ee343ac3e7859307b2076c3738443088e102c3bc8b631a56357c399867b0b1a194449a8771111a0e741d487511a36274c5624b638dce1de487587cf03b6110c223840b16c6110c223840b1a52343456181311106045c5b988f11a3134362238d09832e2dca5b1d0eb0f9e42ec2928593119e16343968651126a1dc444688110ea21bcc75b848f09761314254806b18ce2d8c0398ab696c70ea455fc531157d1b9e21e8443088e112c2058d1f1a761ccc5b187cf0fe21fcc69c8d37119624d444688211a6219441c3858d0dce0e743a88ab91a221bec09884ff1a692d8e21e84470baa167c55c819716d52cee59d8b629a07048c008915899fb3c1476f82631df533ee3e883a910792d8e5638ac314b62b044738ac4967733e40cb8b7316d216441d48b62951b2a340cb8b3a99f32dd40cb8ac499ef1f4473848e78fa2233c37d88e689ff045c27f4ce3822e0702119c3650466444c72a81731c852d8e5bb8b6316e133460e288211a9931a622584470d8a110c6948d5f1aa648041ec87f11c72)) (q (ReplayFast.packedGroup 6 0x28341dd883c90a3102c234891907461f7c00c802b004e008441e895d03323972291c5c912c2292450489e91d5e28dc529853702521acc2548879126a148a2acc3a703ca1d24098855910a2167c48e4851874e191c2acc3a703ba07942ac88e914211d1e45d8935096d1566098859f10a21d2430185f921263aac50d8747143244ec8a68a1501f2131a21bc731025210da08dc489003200ac08d919d0ab124760dd919a923328c451089a0887f10fc16f4883921610fe2c083c4874f24641d389b1087e26d47558718887f12241d389b11d6e180c2f881e50e921e3c38f81dd07d626a21d3c96b087e0e9c4da443f8a8625ac0ee89a903ca1d2409080190bfe00ac2fc8eab0fe210fc08e884d13760ede35f87d712390e9e0f281dd135204843ee916913761dd41db890c83cb07940e283a7110624664b5819b1359220e0ca89f7038a079229ec48d0a7a449a3dbc6a90fb61eda1d3c88303ba0e9c474c19b13010e9e1d3819b1389220e0f281c51312077450883a7032e2552391c6a90e661ec2289c6550f41079628981e48b1705ac86045138a2644fc4d9451383ba285c1d3c027004244c447780ce83bb144c39183a703ba3aac0f2c95f032e26620eec5130e46293c1d381dd0fa6294484986cf1365077628981dd227607742448019005624620eec5130e46293c3bb83a70912006424685ff004e17c452381e512be162c0ee89fb07ee1a94059850683cb144c3918121149e266452383a70eee0f242ff86030b3e1b5c41085d30fda28d42928a510f1a44dc354926103ca04c44fd8c7511f21e741fb89da8ee31de447b4723874e1c8c92583c90fba1f5c3b8899d134a26823b8c7d707921dc44d2819712c91dc63eb87dd12c2294c849910e8e470e9c2898121003200ac01380210ee21c8c441859111d2397438c8fb7133a122475b86f30b262684396890d126a22342e987510a6a39a2474c121074e1dc42898723032e220a391ceab227629243918a4d0d52243449a89371022104432c88210faa28ca391d0930e45220e244895d12863adc38c86f312c222f43bb892104a623dc7db89648ee30e9c28981210032180c01585f10a86220c08e87710f1e1ddc37d871d11d2250c45e892104a623dc4b287ed109a466450048e98a86180c28985f10ee21e3c38e86fb0eee00640158883023a16241d3812113ae271c47487ed13421aa40a38594938f1bec2638f910fda26823b8c883074e144c4e38771032e25823b8c0190a8600ac441811d074e144c1e481210bfe17e43f889a50d7e1dc448ed199139e03fc4b28fd31239273e7c48f8f0ca21aa451c49c7933a1fc4474c943003200844269199131a39a450e4883874e3aac0908883138e294c47486a911ee24d449b88110822196441087d5146d271e75590930d9e26d2441c513074e271c8a489a1098e03e43678883026225aa4e3c6031d56167c1e485ff244a03e48a691490f1a466c0989260934b40144e74995889621c21c6c38d239d25ee37d8958874f25ec1d3438d871a333a4bdc4890032123401385350a06140414980b2923b1aa483944db827a47221d3c513074e048424480190056271c48e84db1233454475b83690235136e48c84db0fc6066c7348943133a26541dd86fb20d63a8248cc4db0fc646641e485c9003200ac01380210efa1f9493087e7134a2634734894312f612a471b8129123126963f289a4940312247e9895d20ea3e242a29070934b1f8c0cc8fd3129a0e8c83247198912006401591511d6e1c6408d44db89b6266248ec7ff140644ec509848b0a7a167c73187ff123a28dc50091d514652476245853d0b3e398c00c802b004e00842c68651123a26940cd8e5c923b1ffc48e49a58b3e0064015802700421ddc37d85c312b21ca4398819510a204c44d249c7874e144c4e38a13833626624e3c3a70242284c4e34a218332259250ec08500e63ae2509c9c3126e1964208893510221aa43f187d503362632501c7e10fc6293a4e2c19d128520be209809c89b706644af43a7874e1f3c36b84d4874f280c26d89c50a2628a429e848b105e1354098859f10a21ffc73189890e5228b489d89ff144a0e9c37d8ccf071a22f2501c9ad13ef06344c449d781fe48924e7c77d24c10dae8a8836b1d6d26460b291d889b7144c41784d5145214f4245859f1cc626244ff873109b61ffc516913b0eee289437d85c70b121f744acc7971033089440c44db8c92194426d8a1c905f04842898a2914621f5c354877921e224d44088937082219643ea8a1d091200642468027109a14d43fa85030a021a8c05947d58a56163432884a915811d7622e87e7027a1f521a8c39b062a3dd21a5c9d706a20d141a4834a8b4b3d147a483731e61144e2d281210a2620bc4ac89ad01e628b489189ff026248ec211859d10a2262424488210dae174c50e87cf0eba149435484a911e23adc49b8a250822273c272495992b203cc51649598eee448c4ff80bb241214ac18e82bb146120be0bf85128e471b3c4d845138b4a071426ac955032e262218ec31d127620bc20886a90852135428945a58b4a06544c845a5833a1c8c2d248e98ef21ddc529472388261034474873712b21c8c4a645a5833a16940cd89428b4b16940904813873e204a2d2c95901e627dc89180190056009c01085a5033625ea4fbc7db0fc2) (ReplayFast.packedGroup 6 0x407580a104ba19fc2fa85ed006e484406481210586096c05a81ab0632424c24187cf0fe61fc42dd88010cc6101c0ea838b06be46bc0d981d9032e171c5498a9d152e47fc490852b17a507665a78b4716921aa417d86fb208107560d982fb0d2a40b47f08f6d204a0ddc0a38a9083672a6c0cb8b4c83431b940e9410ba2f64912075c037000206142dc85bf02d20f8c12b82eb09023ab201bc00108d211ec0c98447088611f48b982592422095c7fd85ed0bfa004c011816901360cf40c08131006e00cc33781d507f203ac08581a102ba06cc7fc82a71e6506ce15282a31e9d03ae0d980eb1fc106ce0d98ff7054e3cba0d9c2a505463d2a0d0c10b04e6068415282a31d95068677982a71d7d042e0758f5d1fce3b9c7ed8fe502e6051c3c88a6c81d7042c15c90271ede410c80c80eb2081042e7938f411e6e3cd479f80eb828e03ac1b9874b034100de01b805580aa09c413a8ee71e1e0ae4760405580aa3f8481d82b91e7901561378ef1054a3c9201bc15d03fe00dc81f82a520ed00de109861502163dcc8218f41006e0152085c2a5074d00ce01981b3021605747cd82a51fad06ce7c98fb305723ca2085c2731dae0a9477240339f623e641518f2a80030fb4000810b006609ec13f8281036603540708f2883673b6c06e8ebc806700cc0ef83ed000209ec1fb827f05020984085846903660b6c0c9844308fa001c42f823700460cd40f2817303b20d1c1a682b705463d0a0f2c1e51d863b147668ec9068e1fe20f2c2a321423c0c15b8f0b0ff23c4a0d9c10b0356430c0c38575026204f419a81b303ca03747838f0306f20d1c56489ed16f2051407f90d11c8222746b641e59d8e3b0c1bc83471592051c76241b382e603540708f3908e23cd2019c1df07da000413d83f705060fec13f828104c206cc7c98ee700663f820d9c1b301c23b5a0d9c10b03ca430c0c3813d066a06cc0c3813d026209440b98a5d028e035479642519dd63bb4774814706e22b220f2c10b05b6112c221847d000e217c11b802302d20cd40c081b30aea1604098876f03ca07fc0708eeb1dde1d3c72f41ff9dea035479941e59ae635bc5bc8d710fa205cc77a41df800209ec1f682810216077c76780d51e4d077e07080dd1d75042e16e9102800f18e416d844b000d0006130828104fe0fec14183f704f60004085828101c23bcc14082830d9a3bc20d9c34d24c9042e7c98ee71fc23d74019c03302e63d747ed834d028e1a245c38a5d107604c40e0815710362e142cc810b0e421bec7f2400184f60fdc14183ed050209840ef81e50002112c0c98447088611f40d98f731ede1b2c7b641b388d206cc15c82b704a205cc7868f051d821a240ff8147014220ec12f887b0bfa0efc19b83731e050ade1a38353069a404c375902884a31aac5c441b39e1e409c0b9834d028e05bc52e400183ca077c13d83f707da0a0486180011e1e3dbc0b990310542409c1a6837716f1000686181e503be09ec1fb828307da09fc140826108d20a8419a83bb00023c1c80e901502e60d341db4001856e06cc782834d06ee07fc0a38001077d06ce0b981b3106a4334128901308e30de41a38b78836706cc0ff902520260d1c34441b3806e06cc87b8fb887773dac7b48ecf1ece09440ff80330682210c41b81b283cb077c13d83f707da09fc1408fb31db63d4c0b981e521863eb47d5837705420cd48068b78854304f48c941e584f60fdc1f6827f0326111c22182b91f563ca4050825f0bfa0cdc7d4900d076d077e1fb828307da09fc140826103be0a5c15082a503ca3f347ea847d0db23f5a0f2c3f705060fb413f828104c211a40f2844307760cd419b802322fd0eee1d38f251f16419c7dc905902e60ede1b98b78874f07f430a80e11da63c7c78c8037069a0dcc0a390790fee0efa0f2c0e11e45077e0c981e503be0e9c0708f24874f038430a81fd08d23b4c791803720f220ec43d8f1f069a0ddc0a383be83bf07f486181df074e1b340708ed0874f07f401b81b320f20d3430a80e11e39077e31b8835219a077c1b780e10d9a0cd478b83791e4107960f286cd01c23b8a0f2c0e11dc9076659e81d916f107763f0841b11fd062635e81888333117c35e80c90afa06243dd8802824304840c681991312065409041998d9e04860f2874903ba048400c85ff005617e41d38559077626042388a1b08e61c6450a811d033221341db41998ab207741dd894f130211cc3f8819888e70eec0ee81e5074e15642388a1b1302253c50c84730d3e2852239c1dd077607941d3855908e2286c4c0894f11c627bc24489e688e326044a790930333066450843bb874e06ec09081e5074e1564291857502d614f41dd9093218202d423888210baa1f3c26a819712ca11cc4ab44d593422634239c6a9107911c64b0819713390eee1dd855909a90eee0f2855907760e9c0b5853d08e21f6423487490fea122400c8603005617c4875811d08e61c74830447390a62572238c3a70f0e0d62236c47108da11cc8174471a04a11c482d47d98fbe1f645294523874e0f1429143bb87760e8c4a64523874e05ac29e855903ca1d248cd85850b26148c192908712aa28b44ff8a251462102c67d483d8952238449b84111c69148e0f28749074e466c2c9859b0b0a05ac29e85590242456c843840b0a461f7c4288a07129a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x107c0cb8a78803b1e0c3c38743027247e432181f5003a04fc92b45458fba0aec60b44718efa0aec238453f99b600443e4453d81523932291c721244e148c5428a83217229e2291c0fd1eee3e041da8eb48a3b062c4d145198022241a26ad06b117912e68a483b6892f1f7491243439f920d0c7de4495892a141a0f5c1eb0725123608280fd15f5122e00988de88ef065c239c18d14f910060c68c4085bb0aec1bb81790b8e0b743c387730802374c6ba86fd0fba1e5c49589270dc622343368dd1031a30b43c38dd30b261e1c2df85d5033e1efc6d1887110de2ba2200c4010f0e05e48499149181a062c565440186ee05e48a485c70f0e1dcc20086fd0fba1e5c49586e30cda11cc8498fb7186511ce3c3818b1f6e2bba200c78715e2424c0c58c3482f30edc20087ed0dae05e415d8a6a82f30ddc3ee817888e33edc3904179876e1fb436b840114ba0ddc3c38a61212629544398a5f23f2111437e87490efa3edc390906f084a05e452d88271ea1105e4108ba886a71fac3c1877d07060d4c4ef440185760ddc16e87830efa1e1c2008b7b16fa2e143f69093164a11c43a18445082e0ef409c8b3d03ce2d9c21290eb0e422e0c37d90ae882f0b742008b7d0fda0ddc3be8fb7082e2e12238c40105ba2df43f68b8506ee1df45bc83a91f6e105e5c186fb0e421f748344401876e424c200400990160022200c77d07be1c840a1811f07c606441d38b3087c7064459943df9f6e0eda1dfc19116550eee0808bac874f0ed408087011f010dde1bb877d074e29b416e8bb12126064459a43a78dae1df41bb82dd0fda2ec21bbc5bf06ee0e9c4ca83b78efa1e1c20143a786ee0b740c6877d2292310a1c2c6210c3e022a1bbc3b7070a1fb48fc83ab074e0ddc3be82bb1f6e047c39083bb076a0e6c6e343bb81fa062c9138f80876f0eac1d382dd0efa062c62143ab8efa1e1c8498402874f0e141bb82dd0efa2bfc1d39093150d0e9e3be878715e61dcc3f691f915ca11dc15d8b1a870b065c3de82dd0efa0e1436b8afe870b1df43de81970dae424c1bcc18d150d0dde16e877d1b0e0ddc8498c1886ef1df45c383770efa0b748a48d8686ef062c56b43538e6e1674309861f0edd0cf62c983aa8677171c0b185d911790bf60cd8b2685d7066c59442dd8f0e1df4234840285b7065459a42b98a8214fa153d0ef054e0ae417e8319073e01c40ae819b16ca106440a8c6a85730654459813511260bb4154877e856f113412542a78f8601c40989091056200fc03c819b02620ac447782a70f1e11a419f8400854f04c4153818112da03240908c71021a2d4a153c0ef02d225bc4b6802c854b33fc3548d0685472fb488c8ce885070b54908428196aa2d942178b2284ff0fc403a426588fa0992113c2270f3509c63568e0684df18ac28342658f821fd212fc56f0b8109668eb912504ca402a128d1d7204908de11b826f04e609947d2423784663b8c1318efe8467099c1388ed8844315dc28c85c0843f44cc479421d902e3c220d4ccfd03523eac1328fa0835309bc1348ffc81a3048406885310bae174c3f6859f13ca06744a340d18242122c24685ff0bf21b04298851c807706a40684037807600da10cc7d70ee108563eb88f6836b108c0da42118fb6331a07ac61b01e9083e3e888e0841b1ba4361420b903e0482104c58d070905362c7814c840f1f5c33442058b1212e2100c7d722ad07fe3ee88da83cb1f848de41d38b2226fa0e8c7e32365073e2e1883e839b47a464541cb8fbe154a0d0c41d221903d601d849681d71ec4041c417248d01561b9905680971b4c41640398f121bc201bc61b092600e2019c2e321fd00be1af83df01ea218a003cb1b032e2f32000c02f006e07940fe81fb0002001c23e802704ba17b42fa87f30cc5001e0fe81fb0906064c223800722e6484412b816901360604019813100aa020c0ae82011c9e07fc1518e8c8083412c1bc905a805f073c01b81fb0002074487d81cd088e009c11b825d005e01040e5867f0096068424080ea834317d40fd8483041206843f58662834317d41ad838b03f6435c10481fb21f6199433184b50e9206841028207041a074c7b4820b1ca50836814820b1d15074e372820d041640940e9901e841b3a2474181d38c22074a103d013041639f2102c1fb21f6081410382331d3e3a547498e550a8a44420d0c20f041a08747f78f5f1fd23fac7f886110341083673b8e6f1cd60834728420f9fba3d747ec8fe5041b185c0d0420984120834322821f043a39ca106c2091cda3f6c1108fec84130834107820704123a62107c20d1cfe083c811420d840a08341058e8683fb08440fe8f57040a08347d7421184a2085410882191fbd09467ca8f93043e3e5a0fec1fd0406177a11bc1ab2186009c88a82570042031486841d58b8215ec0c141cf800200dc0fd833f039a073c1a584070f4a1ea40ea833f039e120c0c984472422095c7fd809b006601540ae8212804f06ac0098027014243420e7c1ab039e095c12e84470bfa430c19d41cf8036004c0118027065e0cd20e6c1cf039a17b4009825c83cb000424081d588f603ac0d9d21104ae05a40c240eb85863ab201bc001006e03ac90882c30142430c062911504ba17b42fa81d50365077e1598ba683ab075420381d98fe2120a0eac4830fe6070c8b291948367) (ReplayFast.packedGroup 6 0xce401f914c876f1d1c35484a919790e962d5892e86a7477448b434fa1d2249205fc431017e234a1a5c92f0b5624c203bc58f00ee144a110cbd118c6062c58f41558b3e0552032c0650aee1704110922881eb1cf491485c080df01bc07a4269891a0eec531421b8436402c37b82691f850d1e76e8ef883b30fe40ec8b5286831c045e542bb8a7617020f0c341057505460f081d8829f0544907814e83b307641fc8b2503223aac52e41e1832e07641fc81e085e304142e2921d0cd90b2663890d085770d2c7d542b983ce0a82131c1351146079c8c9839301e218b2111c2630571081e07c817483c33aac01a41d9868e0fbc1fd83f9200a3aac07981d90326111c23d8241040e0f642c98575023e0d4c1788f61028e3ff20ecc1e103b1081e52e8ad9156a2b540b1872d0fae0d320f0c0f31d560d1c1f783fb07f2120410382ef200a0f642c98ead023e48440f085d70a4a213456c8ab5159e2b542138e7a83c3088c0f0819717110786120842703c20d3a111c19716cd081e24082ef218640141f783fb07f20c1c15d82a107b2213475685d70aea1614333808901920b4429281830b7e18a43838223040e2b643548ad0840f065c5bc8b89170a2e044d383a5040d0aee24082c91d5907860a39006807b00f475381e0846f08dc15d43ab82c60d321a9c257242202940c0434d8ef2090421391eb13a10d1e1f783f916f63aac0cb8aca84b3108c2178c0c84a3096412842bb857609d61a382751c950d1e76d826b1ded0d0e1a18d110846343a1a1c427085a359215cc2b91f590d068978fa104ce3f0a109c21306863d6a011c02306823da41a3901286830d341a08f6680473eac8068f52802b008c00a80b2857340bc1358ffe805f0ae4017434f8482109c7b24263869e3f2c131900e869f099c864434ba25a3ff2017c02f0b810c267b48f7d04ce3d8a15ac05b215909f617d85cc83e31aec3a08454836b18fc3cd813510b6427c33340338e8604f41c989150066061a010c11702a500662dd859f004200640908c6703e2174a002c3f70612001423f81b50dae0eda0dac00508fe1b5c0da41f18a66021a0dac005087a0c240da8a93032e2d020dac309000a110c22581f10326102c13e8a57153a2a4435581b484fb065c59f8b4f0e661aac3bc827d0f7107c6184800508fe2cf436b8197151d063e47c86dc80ab1bf43ba86ab21e2171c8a3401d8eea451c8a0400589020c1418482ef04c20fb414383fb038a01542228353000a10d40c7801d19661f7465a401d8fa61f5c6584005803a00120c7d02b1fa210941a7834d20de17947c2405588d20ad41a589c1190e323c1d58c89031e107c86181f120563fcc19a8054869743ac390834b031e20021a5d0eb21861b5c19a811f06950ad615a8c81190631ec1ce86fd0fba470a222d0c3027a061c15085f710c910d63e68bd487bf005c8be43b7876e0f7c53843b783220eda1efc191032e2c821dbc18d14ad0eae3eb87dd24250e8605e88d28733174c2eb859d0fe90dfe1ce881c86ef11bc82f418f831e0d4e59e818d17ad063e1a98b4d19462f8c64d812d073a0dfc0c7818b196a32ac8a48a9a86a70d4c64a8bdb16821f740c78c9f0b8e0e7439886fd06ee3edc65081050bc50dde8bc8bef19490d4e1a98b3f17b2171c0c58a910fba155c490825322d632748a48195192d0d4e37e8873073a0c54590886b17be42a4439839d0dfa0c540b185c70e6211d485b89c90b222f942068a7122922f7219bc3370dd61bb43b5435185c2340a1a4c59f18cd0b762d4859482ab04c40aa42bf8872083a15dc2371f6240041348f0c84f711ec27b426d84f60aec7d1826d1dc10aee13a826b1df909ee7908fcb04d2403a10dc6f704da09d47d041ad835a086c80d83411f69086e1a783451f5106b68148fab0692404a0bcc13d08b231ca0b9c0a1019d04fe09f8a95216a2a6209fc13f192e0ea4654413f874242d464c41398b2e160a07ec7dd1629005e1db80170efa1e1c20383050fda450a048c7830f0a0afc21a4035831a29da00bc3b7006a005c222857e802f12e401a83b702f2005c4a490930a39005e25c8035002e069c2f981ad076e05e41bb82dd0f061df404885430e4a0d2a048c0910f9e03f47db895a81fb06b407e835121d62812048c1630b8e024407e81a7035a1fb41098f5a812325144a5895b083e478c42a403582f2063425c83df01220edc0bc82dd06ee04e401a909306a62a0c5428105092d00d61db813909720f7c08f8091006a05e41bb87830efa03f43f6909306a647e491387211f223dc43ee86d90db626cc7c68f870c3a1a0209cc4b907be047c04883b702f20b743c38783066e1df484982bb0a4502461db909302f2063425c8179032e29da01ac4b9076e05e41bb82dd0f061df43c382ef0756101c240828b08f60a2413d8309050e007419b821b027e1e1c3c183370efa101c13084b9076e05e41bb82dd006a04e404881730c161e44238905482e70d041a284711f9d02463c38783066e3efc822834908e2417201aca8d073200d418a8197156d00d6801904b1e2a1e443388173012241341278f75109e047c45085430aa200d4823421b8436109409c8a8d0a8a413c1ccc39907622ada2a2c3cb1f4d10968158fd10682415a10dc18d057621345fd8bd70112199c09c821a827f06342a24139884a)) (q (ReplayFast.packedGroup 6 0xa4622c82908a7b39d42a543c38b3e44a409a874322be11742dd43638caa19341b183c28a673194283452f9a6e20842d785d31bba379429284a9017a1c9a28ec6a10d35144e38b869d0f5513de2a1878f0e0a45ba1f3c7e509ee0f9a288c531108913de28882d109ed137e09e84de89a31d0c22e886c8313117c0c490c302420b220c4c45f031203242c0818685bf134416f451188ae426227bc90b09a3115c2c085dc87d3115c0b583e885cf08fc17344bf8b72060225cc6a30f5501de2938076818f030c063802c895b02f4923437780320ddc0cd8e0886ef066c1bb43bb857e174a1bbc37700320eec70687d70b3e12e41bb859f00320eec70687d7031a30fc47785d31ba212b46d7867b126a24dc40884110cb21f5c41085311bf2007c70044ad944a288c15443bb87761ffc1bb43bb86ee00648e283770032167c1dd84ad0973350441085d31bf21494298865105e63802256c01906ee063461f8a251446117c2dd43e782d61f9422b83e7213215cc2bc87410ba21a0a24bc6492369123636e88f911f61b1c11288a70a2111c629784ad0cba12fa224c52d0e8e20441db43bb87761f8c3f08e22877738243ee8e0a876f164403985da86ef066c00c819715f50bce2548558857f117409e87430a6a067c48a81870b7216fc32087e70b9e160a152c4811e19080632982f282db0c4c096c377126503f60db87ae803300643e786d70032071407e812d032e080207ec16d01fa401429e420197922f1c3eb8bcb200a14720c5c1931d5904b600c81c5025a424c3ee85e5178d05b658a87d71631020e35980bd010504b63ee87d31c49006600c916910420804096859f1d56454c2e982a518ba312462d852d0a6219442e5872d0eea0edc628412d8402006409689d90bb22cc2096c201104200648b482a5025a05b45c98dc514d22f245e58bb7242e062c15f42a5904207148b48e231c4a316470b877503760c942c58dc10aea02d439985d30a6216ac70e416d8402208400c9169025a05b4192858b0aea02d42e985310bfe13dc6e28775054a065c58242a58b56065c586416d9b8a20845418c5d1892316c6129217121e22341298747041e05b4628412d8402071400c916903760fac096420184023aac25c42019042071400c91690972167c2e98531031a2f245e38bcb176e2efc0c587750e5a02ec075418b8d4e1aa439e8bbe824b171c37e895880330064092859f0dae3aac8a485d30fe637b44108def0a4a14c46f58ddb0b961dd43968de30ca20eda092c01915de065c5d0404f8d5217d200cc1c5009e00640c5859f0dae3aac2e9847d091a20842928531054a080409083f7024a29142dd818d18b104960908eab089211c485b81251b86386421a858d0ca2232462d4125a16e1cb409085c70dfa155c0928921125624a43638253111e196410c855314760eec6dd4471824227e42dd907e8893292c2dd856e8317013c00c8821031629a45af8bcb178e2edc1fd83f70ef214cc3b2865117922e0c46483b50dfa2cc42698595088604f45b886a9218e061a0c5c019009e208422487f1032e2ab458a8b0507ee1d94328818b15a5112600c804f104217542c28197155a2c5458283f70ca22b4c1fd818b96321cb42468b170b8e33c44ac412d89a23052027c1c50fda21348a49093003217542eb85730a62125c1fd83f7002e45f43e38449025a14740c58197162a013c541412d825a11c224bcbf303222ab2027c87315c100660e285130b3e1b5c75591490ba611f4240848d104214942988121040217b40278497003217ec2dd85450ab624cc0c6822523fa316a24bceab04c2292c71385bb0b8e063424b45138bbe17e45348bcb178e20845db85330b5a144a2fcc5df104217e42f085250a620bec27b8197162a2c1458686510d521abc10c45f98bbe12342ff91fd1242094c27b85f9032e1cf458a86a7041d17fe0cb8b168bf347f4490819704a62c5458682191631177e849851d2126177a0c5cc5b03162c5a2fad1fd23761e722f9c9290cb247ea2f8c193198517b617d81211d56167c63b806b086a063462c8c4918b644d46284435888615fc1dd42a58b3e0a146828d07054a33fc328872d0b9612a421a45e5a1462c522efc4b90bb3065c54145ada12604f4221829f1796061c0af87790e5a02d41a68b7101922efc2d5c6a901d511fe0b185c708fd15f68b187ae8adf063462e455985ee1bba2a9cc4918a2007e35487d4803332bc00c801f0a8b108c2148c24803f156c49a888d031a30946248c6f17bd00662cf85d30a4a04c463381571d66007c00c840b230e064a027cdc11c4a385c70e804f0e661aa407580b50176421462c420197962f1c5db8bbf0b961cb43288747095232e4100404f9c4a38746ac80bd084e013a29eca69031a2a0a027ce17009e3872299cbc717262edc3288cee8a4714b48c6451d94d2144e0c88b3089ef065c58c44d196622a0c62e8c5b11c6316225cc191031a29a2096cd6d1b16364c68b812d1321125e24b8bf323e624ca24bd0c518490e56345853c8597430c6388186815f07b43a18cc505960e5435e84d1015d12363bc87771c4d11fe8ff8889221511c600b908918290cc6226824b826a092c19844558192048207ec0fd162d112e21481650e1d111617d80ab1e0910d665e8746874b16b41d24431a1b61d1a1ddc59f18ee) (ReplayFast.packedGroup 6 0x76c69b88a5126e104429744398d0604c42cf8749233610e43168d0f0686148c6b4462d8e5a04c43168da71a5627442138933213a18ec33680188c7742ec29282f71cf619e46dc923f23ed18b62e386fd003a024c205892104a6083c35589e10b7510e6098869b068618b46bd8d1b0cf624dc32c863b0032162421c8c91247e148c6c7463b8d5642ec29285231062363c91f8c908c5b04c42e38775003a31ac37986fb12660064083846f044a43ac85d91af0f32149407c868b0c76058c1e78175047e02a42408295034e18b231dcd110402148c31d469b8e5a04c485b8669073a006485d91610a4a1a2469c82f7085a40aa344d0b70262171c37e801d0126102c21689211986430c4f18c75018e34ca341c5531b521a0c0e28dc88d0728346b98a0b1b96155c49586e30cda0064875862d88fa16ea2a9c5531b4235f468e862d038a367a316c7770b8e1cc431680191b361624912895901f2420432981550102324a316c59f2176149431645538d06154c0e28e288aa704c42cf85c7078e0064382855302c60c544e4840b083e21c466180d11ac227ac90a4553838a37ca1e3c5c703b637cc6b081630eee107c1e38855110a221c3798411105246bc07c8175104216bc06a8e1b0aa6387a341c39d0c5e37d46b182f7083e40aa317c59f0dfa171c1ce8731104218bc0b1847510aa163420f8d508c5f18bc69d45ad80ca16b4201467194f22a2453b90b714f516b62d686710d0607145714683838a177a338c67115b62adc5648ae50d03109c33fc6fd003919c63388ab5068620842918ace8ce31d2485b88c515e62ae4216801c8ccb2b2c4738ad68b5b2c7c5638ae715ea2b642e38163083e215437e87050bbe15460ed80188913307c6168c45216e303a1a8c19b15d22b3456e90b7160101961f6806485c3167c41085af02ae0b845fe8bfb180616341bf8c0685c310b4611861d1841055e2cf88210b5e174c292815718aa301c30e8c4c82af1d24467801d126e1bf432c8bfb1cf2202209bc8210b5e313c30e8c5680cb066c0328c1f14fa30046218c450e66167c21688cb126e104441085af187612b461e40658cca04dc898813102d6055c89880b5011e102c098859f02d6066c8e285af0ba60484012852502de0d4429d87130616160c03284a70ee60b846a288d31c090b86205819b0b8e16b43ba8c6b0f6a1aac69041578336384c708819b1a8e0bdc2e38a31145e02d42cf88210b5e174c6ff82e11c0e149417986ad091a19543458cad2122055c03e807906a200b43e48e470aa2122209bc66502d6066c57f8afd159a2aec56e8b010b8e1674399842d119624cc11280930de61c1457d90d9026e12240c046658e921994047840b234a066c7888d830cde00747058d870cd236ca00ec5c7003919be0cd8f111b1236d47068669873a0bd2332c19b15fe2b3455d8add1602171c37e842d228e31aa0f5c74503d5198e398866187461d622ccc6f30df632fc1bb44398e5a2d6421c87fc82f30054302804902f10196098853b0b32019232ec3850cc5196e296875a848f1dec12383ce8aaf171c2ab46458eea47f231dcd77247e322231cc4590afe115231bc5270c1719443054455998611542dd462f904216bc6f0861d1bd118b641085af210236441798d988c57162437d853c8c53149c8d44621911a184a0e1c1c3234d187e29681fe8c3b14ac32882f28c371bec328852d1162123c280868b22790bd62e281052481084617a821108362052305c6a90dbe23e43638253096d10863288c4e871b170c1c641f3884207ca13ac301230109ce305922c818706ec061403388ba00ca119c27504e608ca308c5c30c210fa63c383e883b30fec0ec44e580322eb2243c7d309c900ae015920c80db121c03642ab889e0aaa30bc7d7246908262968208863b1de418e438d8fbe0e3230ac5c3155107ce3bb81f2894b08bc25244378b2210da309c7dd0d6118463ef91ce8c171d247ce4607820248da301c65109a917fe41085af11d917e6006836910e912ce72b918b096517b62e38093117a30e2260c6510b1a13021b5c62f06d5179609884fe8bbf2bc456a90b71639024622f80908bbb0d741af91ae89431c6c25044d7870a198224fc1190945126629d884d0932127c29a87a320fa135a0bcc5bf02f1176e09a8459059512b635984ac8bb301248748294872b0f3c1ca879888c343cc3844091812211822d6c933044a024c37984899d6e122485d853b0b3a1c4c2d784ed004a1704185863b0f150d5e37983568b2f16742cb4039807246bc75b804d0e7616743b6865b0b59165e2c0859700a516b602985808b2f045425140c38262458485d8ce30a76167439d82ed11260a3c42d90ad021e030c26588ed17ce3de41c8458582620bb444982a8896712cc85644af8b3a213429a849910ea1c343b184af0b010b662cb871505b1160629d87130f16181a185c73906161e2c46a404180823fba25fc67d0d4905860b081631869030e09880c3018e12fc01645778b0e2a2a032c0650b0515be20d87db05ea2294282c397102913a60358c66865311641c78393065207b429c432380f20c8a0dac3910eda08bc0da44bf897e226218fc079063d126e2848505093613a22acc73b11d5063e29586a917e2063a15bc135056d154e35692468a9715dc85540d781ae204a2a2c6210cc9))) (q (q (ReplayFast.packedGroup 6 0x2fd45f48bf9096a01962c6872d0eea49a40924009955e2acc5398aa10cfe06ec2168aa2800b00240024039888e0ae2005c13122c2176a004c009001600e420183050fe6498a01cc039088201940e7859f026a453463b826301f200fc0eb801904e6048c2e280f1071e1ca40f68c5f18322f8c1d985e283db17b449586e309e649344108c4a83af45342cf8c770882098c09a810f232607b44e541cf94f62a1c5448a77150a155c490892b04a61b8c33680190b2624342d78a8080cb0c140159097052203240af8065039e006408f872103ae171456b8b1b020a33c43368f71119a038489541d78b8e1dd40eb8ad515a20d8449082531219075e3828a8b020a3dc42c48af101c20cea0e7d0970192048422090c3005604f418285930052437c1658863071e464c0a7c73f05aa43842ec40658056053c56c4039833600e48e28a7c8073066c01c8a2d14560aa457f4039a38a066c5748acd15fa155c49586e30cda00e2005c00900ca0fb4226819b037629f4125819b135626b4005406580120fb4226819b0376303c6218c4518821dd439686fd026e24844938253111a1ec435381cf22e2079c03241cf860601968db8bdc801301940e7830503ae07142cf8009044e080c6058c0d182e306412c81630cf6171c473801d126600643798107217646bc29280f902ea14d42d780e11822182c6094203840630a46138c1d0eea1cb42ab892104a62434611883318421634328812484071ccc85b8c37186a171c3ba86fd06fe1e5c2c68921185e094c4198c310f61002614b82271872318c61589b71372306c63081630eee0c542ab85c7073a1cc437e8921124e11d426a846b11020c5c434855f0aca15741e883550702183430782030c6a0022113c2970be2111c064860108a907ee38287011c51075e338844713aa0a1c0eb82270b8e1dd40fd80190b120d845458921159233b456542878bbe2b8a113caf315ca42dc56b41fb888e430c86f86f30c7a1dd409b892104a61ec4353820d044e19ec0fd8aca844f2b8c4868ade841b111c83d80c921b907ee2ef90b706fe16344868aeb10662bb20ebc44721862c7c5738af515b22c742e381630eee0c547328669073a155c23a8019124215942c690df08d622041c08b0b1cae460c1e881d710661afc17341cf80ca100a0dbc705026d05fe0cd8a0f13fa42dc4f9416782be01bc2d54157a16e36c209bc5c70125030e0cd848880cb01941f688ef0336303c60f8c43188a1ccc06187750b3e066c39180fd8b5e30f2061c7750b8e167c0cd8933020e089404986f30e0a30fc8d780f910ea30ec29685af187a1aa42d584a9125e16c4037c0d502e901961f6819b15ba2bfc5668b0114fa171c3ba84531082430c05a80c915f201bc57d870500ca024a037c5c72176437c29286f301262f4c4904065836e1c8a01cd1a515f500160328039000a01bc061802b02fe30345fd8c1b182e109c0ab40c3833635d46078d871b12344c21380c31b0a00748d28cc080df100c015817f01fa01bc62f8c07186e1cb43bc84270f6624cc84e866d003242ec2928523040231346758be280df05fc2e3806f180a30d421382f70f5e24cc237822520be024c1a2902a80df171c8a680f90b3e31dc09a86fd0cfe18ac2f6840b0032248449390bb021e094c29291930bee083c3cd822b045e089c0fd80810d562ffc601833b01c219447dd806f1f5d03f66048c610b3e04da015c135088610d4176913b0055030e09a859f0e76030c147921f0a8203c4068c5ff072101560cd8e130e92155c49586e30cda469470640058072066c0028acd14ee2ad45658ad915ae0a7c2138167038a2b5433282870039001601c80d1000a2a1c5448a7514f6015454283830de603f42f64005853e04f42218167030e07140a781cf15e62b1458d8779084e45044998935213a223433680192176437c3799243236e1aac17b80052061073e0e285c7041a2bc456187af1266089404981cf050f1bcc86f8018841b171c37e8093124224ac12986e3041e19b400c90bb0d562ae410c8abe829f0a7c0e2813d0886061c0b38b1f12ca258c57a8b1d0dfa155c49589270dc6223433680190b26437c43191b7000a2a74150838f00c608341a7832e81a3066c5748aff15762c0453e8777084e04f433f8afd0b3a1cec3d78933044a073c57d90bb215a16bc29284a707422be201cc19b01a206ec01c83ed181d00e61f6803880d3302409b8c60807306ec0cd8c01188631141438c410d561cec3ba85c7037604d42cf819b02b60a3c01f814f007230fc1258705081638cc049403980be26ac4d690bb099630ec75980390de6024c49086c7095a14c461e400b8e7604d4856853b0b3e0e3c1c98333001601a42cb4287833606ec02a8c4281a30fb40cd81bb14f9019603284030b5a0344233842b0ff60b8421c8c2718161fcc19b848305de0a1c212443981a210ac17087fb0872071460b44398b3e42dc2978c368857318c6158c09183630e42e3842b02c6215437e87050aa23182068c683087203442cf817f1b4a34a43d78937082220842d78db7095a36f2068c4390d06034431d81c51b3918ee1a18c6b126e10440bf859f1a3220842d78d8d095a3652068c59f216e034429781c51be114be85b85c70a5e31ac00c89330e0a4512068c131081610b44388cc31a6e03444f192148a5f) (ReplayFast.packedGroup 6 0x1e9c04788ef22620f5c172830d03da14fc7928f0f04ce3c02034c261081101566208c3d02aa30ea020c261033629f457e8acd0e5a010457d866915ba06ec1ff40418336164c57e82fb104216bc57b863715f100ae0c6800500562b6460d819b1b12454c061402b800a01540e2804100aa01a400c80c51d5604946318e291bea00ac85c8dca824b3aac0fd8105240e24ac37188210cda493470d40c5820a171458e8af50cda058c4668805015605d2061c2611d56101a034c0550b26010413083d9080d010602a81c500aa030c034804100321c1408280c522a6318427981bf0247249c8e540c595122c740dd8e650cd22b9a020c055018601a402080c522a642ec63085250dfa02ac34a82fb2396249c494888d10b219648db827923f62f940d786490ca20c1c11e8081189d03162c980c300d20984544896512c62c740dd858b217e02ac5738c7121be0e74024918311ae1a5478e40c39d562764544406998c6454c58f404180aa164c020915300d101063c7826115122c7421e81bb217e0c94573885d21be04ec1ce8e57230607e446b8695008101560cd8c451602048c02a80f3080501560cd8c450246384402a81250186031202ac19b1c22048c02a8dd68247098409180f30811048e47781bb0336384409191a50cdd043e24c810f001900160c6800484030a2c144851083db1aac3548d3e83c700e4067417384aa05ca0ebcdc7216e37c20e7c7750eee37ca002c197000905fe29380f18b1e1ccc35484a9069502560dd840280131cfc19985a0800b0024002401f8cd6195a004c0f30f1e01c40cd80f11d56007c00480951889036e328858d0a5a1cb42d587470952182c40880db098502560cd8eab188202544108c3a812b167c2e9852503363aac0aa80fc80133aac3c7807103360fd40048377012a374c7088d85216e18e46d840958f1e01c41fa82971d56031431c809482af194c17f8616812b1cb42e585c50a6e167c2e985251d56066c0ab8d7513ea27c46b381630ef2108c33d8933126a11bc43e83cf079a19dc04a831b049e213c0eb888d0b1214dc3288c8d0ea212ac37f88e482af1cb42e2819b020a19b43808669118608146d182530ca208640e740c5833628bc51882a90cdd0026755819b001228a46e98a271c2236140058156801304c48b08eab0336030c004817f03c603140e790b71b0220cc6bf41cf9b5a20cc6d5417f826245840cd81cf02fe075e4108d7e839f142c09084590afe176a0bfc17f033642dc4108daa82ff066c0eb4009826245842cf85d30a4a05540cd80090b5e3602004c19b0012031622c9097218603240628121143e14e2004c72d233605fc165840b039e058c3bc855b126624d4237888d00120f320e7c19b0b5e373a0aac72d0d52073c25483a4818704c48b0859f0ba614940cd8d89145e28c46eb800b059636d4788840b018620846ff40c3862a0e742c68651070e243c488891708d6219c85883dd0ad22d4425d806b091e055475b80f906ad007e755859f0f1e01c40cd801f1802303c6228c410e5a0fd461680c302c61de421389d1126624d4237888d079a002461d85d319d614941008bdc839f1cb42e586510e8e12a464641cd8e02015e3288204803f1e3c03883f5024a167c2e98eab0336007c6a18dd300ae16bc70140578f5e24dc208819b0a6a12b46fd401f8f1e01c41fa81250b3e174c2928eab0336073402b8d2f003e16bc69f401f8d52086449a89371022104432c801f1a7a33ac4188c7e80af167c2e985251d561e3c0cd81cf00ae078c21382010b5e37dc6758ca683c7373c4198dcc80af167c2e9852506de066c0eb81630ef2109c3d78933126e11bc30c8659048e080435582f7017a0e84404818f057a015c3278697043e078a0ebc8211b99073e2cf85d30a4a073c2d78dcf084e148a0e7c6510b1a1d1c254881109d2130a0e6c1310b3e118c8cd817f0b750496755859f0336351c6c48e11024a0ddc337866d0e02427448891b7195a33ac0e68dfe824b3aac0cd8e111a8e167c2e981310a76458409281cf1bfe20cc4238ceb0d8a381c1878cad0cba1ab417b8653206d073e0cd8e110b3e073630e85af1c0d04966eb8a31145e36246a38131118e118c6da92432186107c18a8335018e09c48294123837644c43c0808f0b3e174c755819b1a8e3844337853b02fa381c29a861d1bfd03c61fd80f103362bf45668b0114fa1cb41fa835108b2048c57d82f5039a430c15c412388b2164c2ea90c30f4a4362078c3fb03362aec57e8acd16021cb41fa8ae90ef2109c4e88933126a11bc446908d001201964108af6801316341c38651068a1d42002c0050b9a066c03a800901e217340918285096a04945fa8be900ca2fe2092c8ef080d048e0cd8075155e2acc5398aa1088e0a14861858d23be0dfc18c8aa3037600e2004c0050b9a066c03a8a9f001203c63f986d7033601d45598aa103b60a142bb80188013173400480f102462fd45f48bf9054619fa091c19b00ea0a142e6802b024600642c38125151633541a188e7199904960cd80750056154c66f4123833601d401582850246335466b83430a45048e0cd80750056167c098919b0b9a048c09290b70c5a3372092d0bb0a4a04c48b08ce70d123362091c19b00ea167c66f862f078d03c65578aa515661a045504009833601d40049153050a)) (q (ReplayFast.packedGroup 6 0xf745c840b1869216743c7819b08d2101413080b105da071c0ce8a5f14c20c0412480d7126e295c8e68659060608f441085af0c9246fc3198a66838f066c0e381dd033a11ca0e3c19b05a902c6234878f080a0d242ce89d30e7604f48af846b08b2169c1948393071e02c40e381ef06ba0d7c028889f093a1512235c19b08d20a1c2358a5b03ba11ce49b8411104216bc53284ad14cd11ae0cd846905ca0b8435581dd127610cc2d784790d8a051c0a58e5b1c5e0d740684467832a2cda22aca5f11de2da2229c40d101e198a001c52d00e6000c1868e84889b3a6c06f8f1c888f0c0c2314441912e11e212fc4e70a6216bc39e83990f7a097a21cc6a917c223e434243e18d5214ac3ce43dd8d5214ac3ce88f911f61b1c12982250f62168c2b3857087b3092420c850485af0f642cf8c6705ad0e965e08b951c5a2dca17cc72d033611e444a889704a622344e187b7070e2e7c4198b9c85af0e943f287ef07b2167c0cd87cf05ae0fcc1fe8071032a2ccc59b8b2907ba0e8c1f042d7874a1f943f787a507b2167c0cd87cf08720fd4038819516662cdc59283af03360be416b847908320f8663b8b2685af1cb444b888d07c20e1c59882d7165910f644686510a5a1d6c1a0875288730e943f287ef03361f3c0ca8b33166e2ca459283af1386104c49d8433060211e21d2c3d9033606541d241a798e20b340d38236886b2e542b78b7287b3066c1ec842b833a10aa218c52b243110ae53587ef14d910965d38b9d173e1cb4218441f8cb218a220dc2f903360f745ce8637173d0f76209915487b30f1c3f287cf07b20fcc1fe80711042067414dc19b08d229bc5308a6505f2104c3bc82550b1a0a6c31b89dd14b6299c1d180c9212e297a1ecc3c707a2067410840efa17646bc86f8eb701de13b415d42118fca066c3e78a6f14ba1cb41d783010422296c4108a650c6e299c29884e70192147c2d743d1833611a412a43c78336067453643a586922cd21cac19b05cd02760ce819b14d20e5404e81bb0832297a1cac19b14d220bc530438b8b121bec2e1853c8707170c4ac43818336065452a437f86662eba1abcbb106ab0634621435197660d2e0cb8b00868b2bfc0cb8bb086870ddc272433b8b860d8219bc19516650cd60cd819d14d509ae71e8e4904d638fa199c19715f90cbe2e183178df61624304401b803632da008c01122350c3e02f9248827314ec09c430594de01cc5de42318c4608c2050c0a1019a4404030c06101990bbe8f78bb285db0bb48698ba708322e2a176cb9b1766108c5c642e7833a29ba143c28705ce103c20d8ba685cf2dac2098b7685cb0bdc1808b6c85c32db416ac19d14b50ae68e98a6a854b2ccc3288b2c85471aa45e0429196ee1ab45e2428796da2e6c2138bb2850702ec5d5427d975e1bec2724273832a2ec2138c19114d5099e37d906a84bb2cac12cc19114c509564038b2b033a2952125ca5b0d5629ba123cb35032229b2113c13d071615fc1978063030d00962cf80250b5e04820d9c1b31d6d00962cf85bb198616bc3008024843f06345424219a2a206ce27c90ba821717bc2fe86a4804f1a1c3c64001a1860fe41f58001050606cc01390970bfa042a10bc72d0eea25ea013c02704b9084e3bc867b1b6208546d642059ba637346e7820385f6182a0fdd0cf0a1214042db803083ef171427988cd037e201449381750b660d820edc1630b8e19ec2118933020e11bc112839502e9075e2e987f50e76227c2528390839b19ec66e916b17d507166748d0b237222f20dbc7cb124d060e57d86fb15f904b60cd8125831a307a079c67b084604b2062c19b031a30b2061c4a90eea19ec21183a1090d015e0cd847280830634622402f8c4a12fa015c7750bcd00a60c68c608047065c002c02b000a01040c6802301e6008c0a880230fe23aac130884d1e9a006408f810507de0f642f085750a4a14c405582fb1daa3dcc27e84f108f600a40c180670b7e43543d5802f0425008e01180c30b3e09840e288210b5e174c292805703ee1dd48fe8921018a094c090813122a610d463a8d790cf635aa02bc59f0ba614942d78821038a00642e28105036e04941398c5f189a1cb402b4125820a167c2d78121104207142e29153086a075c092872d039906de0828a8b036e131c2c38921189638540988c74828302ac17d82a48187076c2cf8261104216bc0a080c303ef09f46ce8d8f0c6e365a0a0c59f0b5e208485d852503b6030c0a08c5f035b31340aa8c548283167c2d78821217614940ed913b22a610d40eb812502aa36fc85b8de6824b36e485b8dde8187076c85d85251042167c2d780c3018b1dd48fe89290cb217d48fd86a918a6194462340c384c2454c20340238046071400c85c51042030c56b8ad5159e1dd439686fb0b1219444ac40c380321c8408f810501863e4424082fb1ee1030e3828cf11635008e0ed859300462b5c56a8775104216bc56780db15a1008e2c980ab05f620842d785d5237e00a41308407090206ec0114029950a29fc3058a808047164c08d802904c20dac42e8023035a122c28c89091cae460c73088d7096646240fb814111a2085c0248a9b0d2a3c32020c18d008101a62e887a70a210106002804101e601a2020c02b000a0104034859f0ba614940cd88210b5e01542cf85af01561b5c130819b07fe) (ReplayFast.packedGroup 6 0x8f411a84cd0c7e034a008c7490f1e1fd402887cf0022033404b82650f7e0ddc29d90bb0042015c22f8abb05ee39fc81380d90d5a3cdc0be8af8819b1d2402887cf0022025c1bb802100ae254c4aa90bb0b26208424f853115ee0b2457c861d1575025e1f886fb008e2ba426a86490ca646d454a40478692054c07c9225018900463a4807500220ddc1ee90ba802301d434a85c70b121bec3ca892b124e1b8c44684f30a8e1d4c07c848f0c9219440a98af707ba1362000c7ed09020fdc1fc847d03d21d243e7820d00e200445e882fb015600040cb8021163d00461fb87cf03d211f424087ed041a01c41f583f90e9200444cd899d174a0bec8158e7f0852108c21380e501be2cd45cb8b752042000478285cf02f100461fb80710022164c17d80ab008b39fc78280d90092336c79b401187ee01c43a480ab05f600061fb8e7f1e0a039406c801120423cdc29884fd19b6025c0228047019a00040f0420d87ee08340a18197070a2d9417d8e7f10420c121c2c3f7065e006410c83eb070a1a548bb421984320da40d943858b2614ec2c8874916ae0a1425a865100e633bc0d28e9916aa2c8c1c2813d232d0b2686182c8841b0fdc1fc8749041a10742cf8c7702a6425407c811719ea006220eca590d2a0bec81285eb1042467c15c9022841b0fdc1f5820d083a2acc17d83dd1cfe0394810441d8b3e31dc0a980f9022e00649128cf50e6236a2106c3f707d608c40c6820d08390c5e81580e31d2508362e38317003242ec1ee820d15490f7634a82fb01560f72106d0bb0a4a164c3ba82850ca216343ad80db09a624d45558a9f041e1a9c106441d8b8e29cc34a82fb01560c5c8128f05003213f485d423182a603e408b838b003107a60f4805104621fcc3f7834507cb1fbc3f9805117620dbe1a4835485ff1de42be423180a208c45d7819705ad08c60f487cf0fda0fe45e68007032e0d241b741e984621fcc3f6848107ee0fac3e781e905fe2f3c5d18a6b056e167c63b902b08462e5217fc82107ee0dbc1a48aaf160e0bfc34a80ab0a5a40841eed02509fa3c121b7c3f707d606345428c61186a2fd42cf8c7705f6309c211902a86b32fd488e8d0a85ff0bec55742b785f62d820f4c23110421fcc24083f7032e097a0f3c29f027a07ac0b48187115e079c0f480ce84bf2d845dc82fb07c908c615b823100a2097c16bc18d03950ade2ce87e904621e3c02887cf04be20841cc85af0a4a0abc12782b707e201d402082d18eea17d4354818d18790ade020818d00ae03140ea8c3b187a33840618c3e8533321460f424f8b8e0cfc1a48b0115ba2bdc57c87750e660a6435484a90e4603ac4978ae90bea24cc05b80bd0b62138c0798423018611bc112831b079e04dc901824f0d221182157c36f10b62c0457b8af903aa1aa409e8c7511f2248409b86f3113e192417986df15760bfc2d38a9485331dd41f88075052b191449082530e46229457c8cd31575097e0cb823180a22ebc02887e917661f3c1188a6306923384595823b89ca170c12f83f100ea1a54901892104a60abc11d8b6d056e2e3212fcce109ca1fa45d9859d1736059441085af10b62ea45d58299171908c602883bf00a21fa45d987750f1e1f3c5d9859d10420e642d78ba90a4a2eac177807301e22e3439d813d1d3a38ac2c186c50c82425a0f8c52d00e63a5a0eac05710b604b20e5cc4106922bf2058c6950281014616b84690162066c3e7805103aa09541948821032a167c5928b2d054a16bc37e83af0a5a16343a98393121e244448b84a90d8e089485881cb0986036446e41d585ae1e3c23480b10fea014400b84090806066c323845702d60cd4410843f03760f14865825f03aa0f742ba813b064213ac2e98173019e13c427781f105a20a5445782310602269c811405185ae1e3c23480b10fea066c3e7882100a20954194859f032a31dc2e98b2d054a2c9c29283010b1a0e8c39886630ed2246c34a8433164611e41f8840d165101461a4841d0f0e0fc422b816b06b210fc1e290cb246607542ba825b09d6174c1f488d109e213b41ae835b00a1107619a84199042066c180819d14c2299415c858d0832297c1d184528833208453282bf033e42ec2de8a690657170c30d408d811a12c2171c32b071d02be22e813d05c6422c05743dd8336479a19bc3f108d2115c21f90cb087611b2194c19b066d0b9e2cf8c7683cb0d741c741c783362c8c5988695135d02c63f4819b0162119c3f4819b016216740ce8c6714dd02c616b80b10f9e071c0f282d583360c040ca8b2507b22c9a153c19b083a106459341e585aa071e23482d70f1e02c4201859d0f9e0254633819b038e0a5c0ce845514ba0c041ec409588d21e3c04a40b18fd202c40cd846703360d2417340b18f9e0b5c3f4859d0f1e066c23480b106520fc416a82550b5e0e640f783930a4a092420c86a9126e0f7432c81e5054d0ca63e782d70fd202c43ba859d0f1e066c234832905da0f442d7839902a617a41c9852506d21aa43b687b50c9224dc32c83010dbd0f7605887750b3a1e3c0cd846905ca071c2d7839902a617a429283690eda19241c986a90d5e1ed21c9c19b032a2cba194c2d70f9e1fa405882d58b3a31dc1e840b18b3a066c1a480b107e209340e38cd303de092449b819d0cb229641f08a6683df1dd40cd8b550d2a)))) (q (q (q (ReplayFast.packedGroup 6 0x42c41db814481e32ebc5318b7d0e420d0c08f83a681df014402280c11766043c00080ef0fde100c3e78a6316fa1fbc5d887750bce13942ce8807165606ec5c680f1028b16bc5d540f1a17614943ba80f1082d03be0608051008a043c00087cf0fea1e943cf8b7d01de04ee5d98baf0e5a298c1a1813b0b52181a09dcbb3175e1cb4531834304d204ec0d5859b1751043e0288045000203043e7810f0fd21fbc5d98403176204b63ba859f10b62e3439988210b5e2ea45d585ab016a0a0c8988b2a821f0144022800101821f3c096879f0fca2ecc5d7859f0ba614940a2810f09c905165d78bb30e5a167c5be8701027616a431385e2821f167c4c28989021e16bc5d48155175504ee5d985890e0216542d782ee825b011402880c1175e00045be87cf0fea100c5d8864702532cac37e8821025216345d441298b3e20842d785d317522eac29284a9003e18746658b4316da22dc5c6411b8fd20dfa060c001008a1f3c01187e50806102402880c102361fa43f287cf01d306340cb8a7d159a06ec0b583c5087e115c56e818502761cc417a83772176217428b80e88237030400080450f9e008c3f4805106fd03a60b983e88183000402287cf00461f9420180510c8e0d540288001008a1f3c01187e50806030400b87e90046191c2cf815302b603e42bd8135026603b408d837722760454074411b99ea1cc409640e9831a26ac38540c18c8e02963f484008097012c026832f1b3629bc8f08f80809b2e1c1d38a6c80972e145e68a6b020213da022c0010f9e1fb43f987f1090211f4011804d008a012c5e88b890dfa03041f68b6505f61a5405240c1804629bc5e88b8913422e9c3bb85e70032164c0c88b372186436443180c1062a2e6409e829f044e0e3c2de80490e7e1c7c870826e8183404c0718e8e80970114026802301d204a4861831700960fb42c58325037603ec2ba8591023601c45cb82fb085a39fc5ba80df028a030478280ad1ed1046e19780192176436437986b91d22244435482250f2a1a54445404b880e008c026804501d204a4861831700962e1c5d28a6d08a2109c2c88b9716ea425c01c80c9169a055c5e1404ba186008c19780190b26436437980110b221ae47488911044a1e5402586c9204620847304011a1864364431811b14c2108c2138a5f0022296a094cb35164a295419786fd0b22006474885930d5204762d78b2e81d303a41f6819101f7107453640e9862e10a40c88a60811b10a42178b8a808b0134011859f18ce31dc0ad8127011a0fb407d804517a22d940748b8881f72cd45928b2301d31a5437e82fb014b40a4812918301d10116011859f18ce31dc0a980f902b6049c04683ed212a0c5c140842f05f62e5c73f8cf501be011400c408da12a02345e88ba717122cdc0f98b98811b02345948b8b085e0c5a046c08d164a33cc593408d88520c5a026c023170a2f345e78775062e003c53585e70032164c0c88b332186436400a83ed1042097a00ad0c3179a2e143ba85e7003226642038ba310c611442138b9516e6004609e82a1044e0e3c0a79096801f167c6338c77166610bc5ca400180a21f3c0f48001002202945d887a70f3e1f945d9872d001e13948f2838901f2298c0d585f91751003e1fe83f302e20fcc12c8b2b14c616242a1853717362ecc3bc83fd00ea26144c481290a3604f40f88ba90b3614d400a804d023a03ec0078069235a273484d400f8b120bec5d989851306261c5d582ef0a56185c2ca90631d2e1924327864b0dea1a3c046800e823b01d417d8f691ef60c348d5852b175501360fd804d023900562a08015108e126a0f8c1f101b608362988baa835714b4328807302fb20341c3412997362ecc3bc872d0b962e3417681290cf633bc4ee89350c922ea443c859b094e14d426e417182fa01d2092c779041a2aea052c0110002014409280a500420d141f982c2814b0f240928593002200040288021068a1e9c3cf83fd0e324794302807506ca044408c821b0356029c15d80a502e2095c16482c108890496132800100a204943d3879f07e60ff403a817d0587065c5744265879207a43a48377000201443e781250f4e1e7c3f283fd00ea05f40cb807502c61624580872d0ef20d3455d8057041b208457b80db13ba2be420582018a6203248a7417d8b3e47c40a9815b02260d942bd81330062086c0bcc0a7055a4452092c011000201441b7834481cb0fc41f4830d058a0b0c16f40cd8bf22bda023c2fb01563a2c81e881701ca13f481a4011800207a43a4878f0fea01443e78011008e298c066812501a60efa092c04714c61d241a1827d0b8604941f88b9b056624ac493888f111a082420b41258f1e01d4202830d06221a5445686151719033602380cd04aa034e85d8593130a208424f8531175206245d5861d16d903365318749068609f42e180cd07e22e6c1598927111a1ad43a98497168503363c780750d2a0bec8128cc92051011e2cf8c7702a600845c680f91d621392008c1e90e921f3c02880010f1e1fd400881970e92011c1bb85930042254c06688210402127c57b8af90c3a2aec0c48056819b164c3c78075080a086434a87870c0a1132023c0cd01a60fc40238ae881a71e3c03a8405061a0c4434a88ad0c2a2b741a48124819b1bec1e484d5008e1944032401183d200040cb8010812f) (ReplayFast.packedGroup 6 0x12043f687f10fe600140238023069200445c380ed179900461a480232186004400a83bd075208c41da8b3d16f225cc4b881bb027a0a841238b7b0072061c033806300322d9c0168593084e012406f40158046430c5c28bcf04360e6c1d88019172a2d2c2c990bb21b206ec09e8039002a061c5b9924305ee4392008c3490046430c0298a5d14de0e741d9824714be295c00c81bb027a00e42c990bb080e061c52d824b2486004417b903080a7265c4cc85bb14d5011e00287f30fe21fb4240847d00021f3c1a483eb07ee011c0468061179a2f445d28071133626741de83a90e5a2d345cb829f02be0d340298b7480c31f3c24087ed0fe21fcc002804708fa00041a4808d07ee0fac08a8591077a0ea40a5869505f6051c0308ba717321ddc14f87930b7e00642c982190c0a05ca030c147098e006410c80608297430c142896f12da02b418c8b55096a006409e81e70b26061c0f580c709ae0d3a08acbcf17460adc5b0869501c647fc3ca88210b861bcc5dc8019036601cc74440e3924224a412986590cf61ebc1f083a4811b0fdc1f58a6d14c229bc52c869505f61de404680190b2608640718172811b29ac2e183610b12085c49086490572094c114890d14cd014e0e182c8808f065c02983f707d600141a487f30fe21fb4240847d0f9e02345598b1f12ca2bd44b1869505f602ac2e381630eee1e64495892910521b8c42c817504ee03e41208ac70592011c2c9821900920502023c5c705f61a541fb80190b121bec2a3804706be332480b83cb205d023602983f707d600141a487f108fa1f3c396808d00e22bcc3bc83ab01372b144108b0901b60804588408d80a60fdc00283490fe61fc43f684810f9e023410c85930f9e026c34a82fb0282038e02480e28137164c3ba828501b616bc555408d8eea171c1fb801907160d842c486fb01f224844958929015a085c00e82530dc6216434a86490ca6083c2a386d107ee0fac055804704ee0d7c1b38cc9202e08f41e58a9280a70fdc1f5800506921fcc3f887ed009b065c3e78b1d15e22abc58d82ff0c8a2b0c490892904a6196433d83e115c638b458740058fe21fb4240847d00021f3c026800500a6008c046809b170e03b61da8a6c8137008c85d852501360fb41b580ed0462297452c86fd073a0ecc8e58a5f14ae24848d382530496083a04dc231080e026c076c3b503222c9204dca5d14aa29841ce83b3085245ac52f8a5701be24dc1468659047a469c324880914b502363f687cf00a6008c00287f304e22cca029c0050fe207c402683f704320fac00287ed090211f400087cf001e014c0c88b230d2a0bec030c14b1d11014e52a8a6114de2964214869505f640ba007c1972176149408585930eea06345398a7b015617d434a82fb05fe3c343538a75009202cc66d809b05d1001602685930fe61fc43f680010f9e050c63b8021000a003c5c381fb1799003e02685930002056c09387ed0f9e00840a1800518ee1fcc3f8848108fa003c046806107da00043f680210f9e050c002859318ee07cc0ad813302a604543f887f3227642ec240847d01da2d544bb869505f6014c017817301c7336c07140ed873a10bc5a980df0d2a0bec27e902e80c302340f9806101d90236592839d164d0186046916b211e0182076cb7b073a2e2a030c16502f60374918400f8b26056c0998021028600140a98115065a44ec63b90bb170a265c5e78b33039a2e54016800f09fa112c04d8ba307da0dac1118b60809b00643f987f10fda120423e80010f9e0184390802301da047c123804d1799091e01185c30436162437d8231042e024c3248227124208a4129890d14ce0ed45c0423197120ed45374227857219441da8b7e84372e14535802b179d03b600c859f18ee054c0ad80f901da43b40e681f3098e2e1c0fdc39d172d07ce5c4839d173107365e7800f01bd01861fb83eb00321fcc3f887ed090211f400087cf104201840e681f1839e07a60cb8246839f0de453641cd81421d9437d80ad0d2a1e5449586e309e6051c0b0c6fb0d2a1e54490825301c22954537916b14c103862e180e10ca2085c085c18d151103860c68a7e815b170c1428651042e4422050c0a1032e0f8a051cbcf174610a459940a1843e29aa04fcd0b039a339a030c3f707d6167c63b81530bd2056c2e985af06ca0d74085807100c202b427e809b1f3e088c1b88b97031a30a2030c57b01c20184050809f014608dc2e09191097d055e5e6818d18bd042e2cf815b0af6054c1ae836501f216bc2e98c7707ee0fac2e1810b0df608c427981bf124e1e54159869519d1042e2e1852501f2073c0f686950f3224ac414810b015202b427e809b1f3e088c1b88b9502c205d2085c1e902ae042c33e84ef227107b65b082851a16340466e80c319cd055e0ab817306b107a690d809f01c106ae57e8afb0c2a2b720d0c651030b099c19d40e3a45e3cf2070c0e123b61452070c0e301ba038471d417385f648aa0b8c1ed0dcd037e06f80e101c6391206fcf0701be3a020abcea301be3c820a7c52b0919051605d856b0b55043e574842315b901160228c7d1b6903be34a85c323f646ec901402f8a7600ba060c165063a05ea022c1a10531000602887cf00020114060810f01de1f943f480f194c62ebc5be8bb101e2105c85d85250b261bf43288753122e)) (q (ReplayFast.packedGroup 6 0x174c2928027004601dc04b83ed013e2e245e78b37174e2ef45e280bb0b1a1944254850f0f41027e04f842501ba2dfc5968bb5085202ec67b8561244503762c681550ca22e044648b2e813f028c5dc8ba317820a8c81588f101ba12a490540978b3e174c2928077012e2e245b2809f177a1bf421e8122812f025c39680c10d2a03345da82fb2341033648689370cb20f82060c59f050a05545ae409796c20adc5998439178101de5e68bd1177605545e140278b3e174c29285af024212043f6847d004a20843f987f100021f3c1f583f700ee006429d889d197e13fc290811704321d7c37983670e22049c02d812f22a217ec016848f09f613b404b807103c2009c156409781820a1404b81c516c9030634a918e812f167c142809702aa19445ae84d519c9025e6738bf51a020d6405d80c080ef0fdc1f5859f0ba6149424087ed08fa00942d788210fe61fc43e7807702ae162404b80cd17a203660c68c62819b19440aa8de7034a315204bcbbb031a313203bc02500ee1a54142809716ca342c67480150c05025e19790fc80ef167c2e980250b5e01dc04b8159026a03e40f2872919ea027c68540978a4a025c04f861517320634615409f87ba2f3a04bc1ed0c2a337a03bc5c3065e480c490825300ee2f040c68c5280ef1dd435487b50392028c3948077011b056409a81e480ef0f7404f40658eea0f8447c825308621c8c05d8c1e80a32c0457b8af9237e080a01bc76515fe2bdc574818315ba2bec3bb86510e620e0a018cad7073a2b92008c65101dd002610d8bcc800b2a9c1d640038ca2085a000c03100a2001400080110692298c4c289890f9e00dc3f487ef17662ec40018b7d08060e6c1d8802b02d62e345a184e5027a113c00481eb0b01000e018800500a200dc3f787e9000600441a48a630f9e0fc4032806d827a2ec45d987750b3a0e6441085af0a4a2ea45d584a918ea22a403b8b430b4e0a1c1d08b6c80cb1fbc5d887e917661dd42ce80338f9e00ca01bc00304c200c40288005000200441a48a630f9e2ebc1da8591077a0ea45be8b43171a0ff41f881bd17621fd45cd891f0eee0d7c2ee834304fa170c1b0892b124e223c371888d041213cc2a38149006e399a001c03100a20014008834914c61f3c00187e90fde16745d98bb1081210143ba8061849a00ce5c688210b5e2ea40bf8baa800700c40288005000200441a48a63175e0ea45c680330fca2ecc20b807505f6000c224820c80671fd41558404806300c400880050066065c3e787e906921fbc028806115fd018e09e86f306be04dc1c7892108b2094c3d78aba80c316741cc88210b5e149415740338f9e1fa42ce87ef0e9201440cb834915fe174c01185250a6a14c412740318022001400080510f9e00c401187e5080600cc024c64703762a9a019c647066500c60088005000201441a4803100660fcc1f887f51c1e2bfc1558554806700c40088349000a014401980478fca0d12019c011000a000402887cf0fea1e943d3879f00650116574867b15b900ce1fe8075069200cc1a5819715d20bec17f8abb008a425c0648af90c6e0192022c19706920ff403a8ae905fe2aec3bc816305f6254c4aa872d0b9602ac4488add021e04fc33d89331272041c42b846f079a0f3c189831b06ea0dcc11f8245048600e41bb85930116479430290bb06ca044408c826d012e09ac63882c701b23afa01cc9510a6e17142c485b510ee05d407c836d035e09e4349806d00c900ce0bb8032806300143c787f50022000402887cf069205dc01883f109be115c21f90cb0876096c19083e906b608d409f88910067065c0e540318f1e10141a48031122a11740cf813d0066247c3a18ea5116a16f40b481870bba033c1bb88330a2e065c57e8abb15ee0bdc19540318692065c57e8ae911221ddc09f81bd00422bf456e87310b8e0ddc0c1858906c2256449586490ca21b8c11e823915ee151c181859b10c22402010d0bb0a4a164c4a980cd093e16bc328818915f20bcc55d4011800a0004028801100422df401c8bb10fde00c201cc005004209540288005004200e43f48bb300221e3c20187cf025900e6008800500a200845be800100632ebc1da839d14c60b9c5c64021832e004400287cf00461fa40008051031a310453e8c0f0b3e0e7463b8c1e80230014028801116560644028800500222cac3e78a6300421fa41f28bb319c208ea010c051000a00440108bb10f4e1e7c3f283f307fa00c2010c051175e1f3c01c8b9b07e201d434a8baf0042054c272827d01f220ac3ca40398eee008427285c306c224ac0a986e3238d00460cb8010802b1d242cc4011800a014400880150f4e1e7c3f283f307fa015c018c0750b3e47c40a9815b18ee044c1b2857b02661194022803102f209b200ac0510f9e0d5402b87490042054c1bb80f90df613cc91281bf124e1e5406283f10d2a01d2008c00500a200443f782d68023001402880111c1e0f9457f4011800a01443e784010fd2004402b80410bd216740a983690eda19240ad8133022647c4010801507e201d418886950c8a197c494818d1876196429686e0802b1014144828b031a26b44d5802d104213ac24a4011800a01443e787f500ae054c07c83650082167400883f100ea19144948659031a0f8407e4011880a07543ba81db0189001600087cf08fa) (ReplayFast.packedGroup 6 0x1fd401481c106ba0d94000803f01f2009491e84050f9e1eb4231813108161e3c2cf806b104216bc1cc8525006201bc5d0819b1ba101be3ba85c300de066c1808b9d171625f44bf8b9f031e31ac1168c750d221a3449c86f9115201da037c1210eea2e6c5078dcf1b4637346388c750e660604412816680630484098840b067e00c4037819b1726264c06b8c7106462d22049c079214901be3ba8daf09ca38046fc87330b8e058c63a804d8b56209403740318262102c0a1806b0b8600c40cd804d17222e3c4ba8979060231d42c3818f112a22a429e87a10d221a3423c86f906c501360cd85c302421dd4035867b045a035c49986f90e060894901868d0126013404bc13113160c7c5a2404d8cf624cc84e8587090a0132049c12102622d1c4c7831e809b19ec49a8811126611bc49c87330d5212a403b892f0b62068a018c297081600c46d58b8d1b5a121c47840318b8619ec499822501261be4901868d0d2224d440889390eea00c44c38983175201dc5d540318cf624cc08385c3052e102c3ba816302ea076c24380d5059e0b1c1668df70d521692014c0070f1e1eb43fa859f000201ac3e780290e76056409a835d06d20e4444f84a507310096003878f0f5a1fd4202859f000201ac3e7804d005207040988067198601642cf8821004a16bc7598303019d00a63ba803100b606546d788210b5e00a202dcc3f03362cc2018c05b0f5a1e3c41085af07321494018405b80b60bac616405b832a06345cd40318062023402d82fd183d023661d819b1659016e2e1867b1266089404986f924061a343488935102224e43ba805b033625a44b3839300ef161c39985370b9612a42d587a110ee12f405c80b70c9a04ac248405b9656030c61e404d8e760232018c775005206540c68b8c80531ccc0ca818d17562ea414185aa801f0f4c01840078fda00a43e780070046003c3f98bcf046200045c483b3169e02045de859f03e61fc45e8847d00d6016c2d78b65178a0fb430e826316ed00a63f687cf000e008c00787f30fe200a45c38bcd076a01dc53640298eea1fb43e780070046003c3f987f1090211f4000882100520fb4026890901de025a026c8210eea167c01285af0ba61494026877501362e7459686991769026e06e80db173d012e2e1804a809b2e8c5dc8b3301460a8c5e08165028a240a014c8210eea00a40268089121203b404bc0190012170c2c486fb0e5a089c4ac404d8d2a20842cf80250b5e174c292804d0e5a03345c08bb50dfa163432888190f29013659982a317821e7405d8bd311f100a65a98b61009a0ed452c40078fe61fc43f6800100d61f3c1fb800700522f445b28bcf00b70bec34a8821177a1634328852d23f61d9c47e8bc503fe16bc2c98018805300a43f687f1000e016c0cb8b1e80b700a43f687f1000e120423e802501b100a600383f70fe61fb4240847d000201ac3e788210052016c00c80970d2a026c0cb86fb16161e5429680b183fe249a04dc1971639025e1428ab30162342a014c8210b3e00942e98525012e1a5401480150f2a24a432c818d084247ea003c7f10136001c00787f3179a1f3c3f683f707d62e9403b8a6d07522e5c3bc899d13360004410801b17761adc06d81e917860ce429884e7109501de2cf88210b5e174c292807681371f3c23e84810fda1fcc1f583f7000e026c3ba80011042016c00c85c301821a543cc8921124e094c44680a10e5a083c10a86130d4e1cf45da40a18eea170c34a87990142038c5d140c1850a2d8452c80b18b1e02b204dc59f104200942d785d30a4a013434a809b019a2e7c5da8b2f05f645ac328867281370adc051818f178101362cf85d30a4a16bc0608b60804f03e40b7400787ee0fac3f987f1090211f400087cf1042009c00d805b0d6e013403880df000e065c579877905fe026a026c0190b8a20843f987f10fda1f3c3ba80b1009a1d9437d84c7067602b407c892b0d2a1b8c2a382fb0156050466488168163028434f876501c1009e41087f30fe21fb4240847d0f9e167c01285af0ba614940138157031a06b2013c59f0ba614942d784810fda11f4012882107ee0fac3f987cf0b8e009c00a804b026e006449381170432454424784fb1f7602c4142404b8eea162419d8217124219441298215188e45ac6ec4027a1f219144948659031a0f84629400f8fe61fc43f680010f9e009c00780231042242407780190e42012a077c8210b26128c8d79151067a16bc0428e5709921ba415a40ed8b26128c1b591af1cc22ce204bc18d17f1003e1fb83eb004e1fcc3f887ed090200043e788210036016c00c800f0d6e03b404b80ef174e2ef45e78777034103be04b80ef0eca111405640ef888a342a076c82101da01c407780fb179a2eec17d852d089240842988bc281df006c35b844481db1f3c19785c301da2e8c5b080e323fd03b63e7832f0099003e00084810fe6009c410805b00320fdc1f587f10fda1f3c0508765001e08840568161032e027e0c88b36801f1f3c1fb87f1004e1fcc00c8481001e027c0f480fa80b7022429d85930942127c042805b232e2ce41b38365235d003e01387f1001e037e0cb81ce801f0fdc1f580270fe61fb4240847d0f9e027c00c8219001d027e19780a0812f01c42228bd0804f167c3f987f10fda120423e800100d61f3c41085af004a))) (q (q (ReplayFast.packedGroup 6 0x43e7802d0262014c3f781c1247a2f444cd899d0b7600fc1b2835d06d20c04205803100f20fc4477913107ae01c401e830d018e08cc0c78bc2806304c42cf803080f3066c5d2840b133a266c5e8813108c62e5c63880d70302024c5a64053802a00940cd804d005a1794098859f000e000403587cf0fea2f3c5e387a707e60ff45d1803d0ef2104c2e985250b5e20841518bc117721ed45f884a90b0e24dc45484bd0822123c05b404d8fca1fa45e6402d804a066c00a83290fde0b6a012c007002a016c0148001004a04c401683f307e203dc47791311c26383c5168a2b00ea00f41868d4503820bec05586ab007e3c3c06386c4805b0054003805b004a00b42e2802900f21fbc0e08e131baa28b451585bb01f21de40b1840b000e384c2cf87cf00a616bc4108db31c0a37f43998bf1009901e600a800700b6009401685c500521f3c3fa8e111452289c6e983fd02c601d417f80ab1a860aa46d8867b00cb24cc013c107004e05d202dcbb10fde2eba016c029005a1fbc6708e0a805b1fd41c48e0880531f943f48e0e804b001c20087ef06a9005641087cf0002009401483f1000e1e3c3a487f50196191c00a802d033601ac02d8cbf022e4544379848f00ca065459640658b1a19443e186950f2a24ac493888f111a01e2016c19b00d6162437d87c30d2a1e54493888d0eaa074459f80810c3e2e3a00ac02907e2001c03a86950f1e00943a487f50c8e00043e7802d002a139465f81170bf245443798ba9091e1e54328852d036d005634a8749000e000403587cf002a0ddc3ca81170bf245444958927091e223c44680650b1a194403cc8d9098100b603a8695019601ac2c486fb0f2a249c446861f005a2ea45c680810ffa2d0a016c06b00ea1a5437d8795124e187c323882100c900a6014802d0262066c003878f004a1d243fa859f000201ac3e783bb0b5e20842e9852509fe01ec2c486fb00f22e2c5cf8b9d0eaa12a432889bc80f7066c5db8b93177e163432883530cc501e60cd85890df61844493888d03fe1d545c7402d8052066c00380250e92000403587cf005a32fc08b85f922a21bcc2478079011a0a942c6852d098a42c448b87550a422c9a03cc195005100b60168029000e016e0ca805a805b00a400380250b3e0004035819b032a20842e98b29011a149405886108053001c3c78405004a1d243fa859f0f9e00b45cd877700522cac037c749077620840698b8d175209f427287310b1a19441c14029800e260c4c38025067e167c0a1800100d61f3c014853b113a32fc08b85f922a21bcc5d4848f0b1a19442968fbb098a249c8588795122e1a4434687530ea21ca4397872b0e622264405808710fe47d2014c7770e92001c000806b0f9e09f427285370b12170c19d89211256249c1e086e309c2151c24780290a4a14d40ff8ba8805b00940168131000e1e3c3a487f50b3e000403587cf077616bc41085d30a4a01bc27f837680df16240378dcd1b46373c32887310f4242cc309406f804e4892016c025002a1d242cf80070f9e20842e9852500de0ddc08b9151091e01947dd802c80df167c2e985251042009400a8007000201ac3e7802d03fe01960c68c3a805b249c45e80c4804b00943c7800700021f3c01683f101ee0194477808f0c8e06ec898813107aa0f5c3fa80b500b23a9c67081c1007e0d94037819b060226845b2899f1796031c34a85c3178a0a440a7406f861a01d45178db5146206a411b834705f6031c2f583730d8a05c40fc8fe2805b1e3c2cf8007000200b409a806502de18e41e1835d06d21fd444f873b24cd0196003802500dd014e09a859f000e00040ac835d06d2075a016c02d022e33840b78064805b001c3c78405004a167c000809b0262014c3f4923d038203e401f83650146066c4d0899f173216ec2318c71030216e40b4802d00ba01ec44c8079177a1d845a7839f0caa07f47a3828901aa3c6a051c7e90262001c3c784050b3e00040358bb3145e28c470685c70b76118c41085af18e2174c6ff8e07030214942c385b90b7a05a4016805d113201e43b087390e6a32b428e865503fa1e8414485331155014e012809b0f1e001c00087cf0fea028c0cd8bc70b860c040cd8999132e167c0a1806b104216bc2e98bb9178214942c3816f00a603e401f810d08be2dcc05e86ad05e6123492386550d1622e44608b4b213a1b5403c854901ce00b424780a91c8d02de169850c8147001c3c787f5004a026c5d78e091b62374c29b859f104216bc6fd8e030b0e172425480a30816117c13a8d43017a1ab492388b911821044237863120be0af41bd837d0ad9028e5138a290b75026e003806e80cb001c032406f80ca1fa4883819b08cd01961948401175d00963c780070f5a1fd4670802507e2001c3c787ad0fea167c00087cf00de01940b588ef011e070489883d507b6000402c8369000e0c343c787ad0fea1f3c41085af07323acc362852501ea15e43b6822f01360b9471881ef1719026e00387ad0eea1f3c0cd807502e217d2037c73b0662056409a832706d206d2032c59f0f5a1e3c2d783990a4a01bc03282a703de31ac4998225032a071a032c07500ca2eaa037c19b05a201d2014c5010526140a012c0070f1e1eb43fa859f000200a40e0813106ba0da401280318e7616141c88675113d0096003878f0f5a) (ReplayFast.packedGroup 6 0x84595800b14c61e3c00f87490fea1f3c01383f102d6137c03a8b8d0d2a0bec1d486150686164c2ee802f01ca4092013c013000e0084595878f003e1d243fa87cf1736009c2c9877700dd009e003878f00422e6c3bb801f0016298c0098b2b0e921fd400087cf04fa13942e183611256249c371888d09e61ad44378b43171a136c26882e5123e08ac1af814720510086003878f003e004c00580210812100c0cb878f0e921fd43e78a7d00921d240744021832e001c01083f100ea1a543c7801f0e921fd43c3833f0026002c000806b0f9e29f40b584df05f602ac0148add0e6202ac17d86950b8e1d240c1837703561e542c481f7112224ac493892902061b8c446861f10b2151c3a882790c9e124c0dc4021800e1e3c202801f0026002c0cb80070f1e1d243fa800112aa254c53e80210e86134409e82bf08ba009a010c0070f1e1d243fa87cf00421d243c78821006d007e3c780130016001c00087cf003e26144c48a6316562ebc3f48bb3005a2df4201802b09ca00c62ce889d0a7605ac38984af0616006c1878084805b007c0038baf0fd22ecc3ba859d00262cac0058a630f9e018400f8013000e2ebc3f48b2b0016298c3c787cf00da001c00f8baf0fd22ecc3ba859d001600cc531401f8016001c3e7801f0236008a014c5dd01ca164c302802f1e19007e0cb801e804f017448a87bd0c860b8c28e80af11ea07d404290a70b3611c43e4849a804b1cec09e915f13a614ec44d82d8803f004c00580070f9e2bf453e87e916021dd400f83f1049a01d414a8adc803f002c003801314fa1e3c202800715d21fa4580859d00021f3c00f873b00c61db401288210111009609e873b0b4e08bc55d8391084e05b43d7401f95d2058c3ba859d0b8e011456e89330e6603cc0838225062604dc41085af0de6022457b8af9037a16ac1b680d5040d00565be83b501e1004e0058007100d002e3e78015003e004c3f787e5004a00a40cd80010b3e1e9c3cf806b000e082c00583f5004e0c0401683af0f1e01c441085d30a4a00c409888ef011e00f418683d704a1002e2cf85af0602066c01683af1042002c21280411789002e29583af0602066c2cf882100621094020899f177a1634328843d0c3a1e8444b8b77216211e448b90d30ea6002c1a0404188260be2016cb81171218dc4108b7e8053066c2cf8b85179e2ccc2d788210ba62f045dc8525095200a45d188ef037610d2014c30103361de42098bf1074222545b98479072e18e45ca40278a620132009c015000e100c00987490fea191c00f819b05b60054003840300261d243fa8647003e066c2cf800100d61f3c0128b25075e1bf44108b2d0a5a04743a48b2d054a16341a98752804b065400f4013802a001c201801f00261fa432383288027001c3fa80150806007c0cd80010f9e009400982db032a009a009c59f0b5e0004098816b11de023c89886c507b6016406780f50026483c158402783360b5459b40259042167c2d781350e760a3c01f920f01a223b4902401f803e1f9400380150f9e008c5d987ef175e167c2d788210ba62eac5d4852502a9007e00a8007080600943a487f50c8e0d5c00a8007080600943a487f50c8e1f3c00f812916f9007e00a8007004a1d243fa840300021f3c2cf85d30a4a20842d7864700d606346078c3d18761bf400f861d095216343288bdd1802130c45b90b1183e245c45f4025800e005401384030b3e1f3c012864711de06ec2d7882100462db45c68bab17522ecc04188a4804f1f3c5d880290045009600a80070806000403587cf004a2ebc59587e917661dd45d9859f0b5e20842e982ef17560a0c5d485251f8212a407588a9017e158c3998b6d09862e3432a8559168500963e780a5004500560138025002a167c00087cf005a1e9c3f283f307fa0e2403880410b3e174c292806b041616bc41080551042167c2d785d30a4a066c0298b9f02aa2e7202ac19b133e2f2c5e28bbd0b121874254865116ee130c15490b1212a2e6448b866080a720842cf85af0416174c2928131007a0c040cd841b0826270c1dc8933126a05bc84e881101f200fc08680550a0e123c0298bb70c162efa02ac59f0b5e082c09885bd014e13ac438818100b2069c06740538b1201ac2a6874d0cf2131404b8b6e80830c043f287cf0081013647a84e700d2140475380b30132152c27a4041833616bc41085d30a4a0654018cb37165e182c596402d804e066c00a8301000e00943a487f50b3e1f3c0168b350c8e17941dd85af1042174c5d28bc9172e2f0c5dd85250a6e0e8c398840d0b9212a43288c8d088100b6013819b002a001c1394027804a0054003802717621f941f98b9b17661de42cf87cf0b5e00b410a8baa805b24dc32c8411126a20442d7882105de2eac3ea8ba8804f005400380270fca00943a480010f9e00b42f283770b1228ac2cf806b077616bc41085d31b6638146fe85250c3a12a43288d4509860624858807d122e1ff4655402d800e1f941aa4027804a1d242cf8007000201ac3e787f507e60ff41c4807506ee16242e2802d0ba61494410859f0b5e02ac0188dd71c0e37fc0b186510f42009c4554031815620842cf85af0e921cb410283ab02c601943bc8749042a084c31c8d3e805b1f3c2cf85d30b5e208429280410e92063402a4025802a00940cd804d000e)) (q (ReplayFast.packedGroup 6 0xe0028003000e424c1f14007800600044268bb900e600145e782a3000e0fbc1fc83fb03b20adc2ea90eb032215cc2ba8019023e2ccc080800b00120e6c5ca8443116a061c861806703c5002e5dc80890cce2d2c32a8e5880133da47bf83070d89001e0008013179e2f343e9800907d60fdc0508b6080070014000884d00061e3c1f783f907f6076403883b50bae175487585250ae6006408f8101000e002c8b387c504f63fec18487a9074d002e08083b500162f1403986510e5a1f5c0be400b82021c041da859100e619440a6880d0ad61d5a003c1d9000243ac00c8101076a1e3c1fd8071176a0bec0038bbd04f63da2003c3b50d521f5c0034003800a00340058002802743ac00c400ba12600044268015212614a40c88b35054a1f741db8811216223f448b91fb23622c8c59383f707bd000e002800d0002213400580010006004c00ac191165d004e224809e800716442eb90eb0baa149400c85750b860c940098bc50fba000a009c6fb0b8601cc3ee81ff0892249c0ef400d800221345dd8bb5001a2ef48498191165900363ee872d121a24d449b888d0cb2074c1f08b7f07ee2d6a002c00119f20034002801b00ad0016006819b00260004426801b15fa2bdc328801f10721df44248add0e620084566800510460d0c00a8ae907fe0c5425c86eb209100863be819b15f2254c09083fd0a2601d404882fb01562aec1868f0b017a14fc79d401f83362c043eb802300a247b200dc197001b004c000884d001a2eac5d48a63175e09742e4852909520edc22488a9176620e45c684370a6e0082006c00d04a90056009877d0b261e3c00083f507e60f9c1b580710c0a24140d4400d80260004426800d0a4a06745358a6514ce0ae43f1830105e618dc52d8cbb14dd004e0008cf9002a004c23b825c8027007c00a80130002213400d802515fa2bfc3ee90eb006d00960008013002a007c2018197024221345d48a63176226145d78bab173614b41db87770fba22ac30e822516da0cec04884a10685007e00a80130002213400f85d50ae6447c12a819715fa2bdc57f8af915761f7430e401f802600044414015866a005400983c70fbe067420c838080370a743ae803b09a100560098001033a220c1c04013800233e400983510036004c000884d002a0dfc8d18001109a1f74396801f0042171c1b08197124e188457b401b80260d440098001109a00543ba801b175e37ec701852d0fa61aa401185f504fd006e000884d003600868758342803f2ea453184491755006e3ee87750716170c1b0892104a6083c177802301fe0fc40288074802b2bfc7078e05089237f2009c00119f20e5400090eb000221340cd800b04aa027419a400d8002175a005cbcd17a22eec53684491785001e2c8872d0c0e1c0416e4001802a067400a819b0026002c52a80070376004c005801503362954003816b003e1f94536801b000201ac3e78a5f001a297437e882107460c043a4819b057229943a991c10a5a163448b84152162296c3d0819914cd003600a801b0336002c52f83a300262954003816b003e1f9453687cf07e2296434a861514d2164c0178336800f0054005819b0602004c52a801f0fca29b400d800700021f3c2018a610042297c3a184d108ba04f40f2800d0772247c52b835f0bba136c1158a6914b61bec2079032801b1ddc0cd83010e9200940068a690c22061449686530866295c23c84db081e0b82012c089057208bc115902280430c040cd83a30e6210341c6847914d2225c2c9865b0bf2299200fc015033a008400f800700361d243fa801500160842010c015033a001c00d87490fea1e3c1fe807107e6005400587cf10420a6a00fc01500160f4200dc0150336002c00d801f0042009200fc0150016007a012c015033a00540cd801300161f3c5368a5d14aa29bc18083d9012a297a00dc0150336002c00d80218f1e10aa00dc0150016006c00fc7e90669006e00a819d000e1fd400a819b0026002c000893f1286295400f8031000e1fd400f845b06ca1674000889d002a002c0cd801314aa250c49f84051042022400d8913010a0094468805f02721d8459c844721a1007e0058015033629a40098a55000e1fd400087cf1042066c5378a6d00d60224532801f14be169c52d81dd126e10441cc84ad0a62299a00fc52d033629b42e18a6f0eea24f44a08249045a24cc49a89390df21c0c11288110732168c346853100ee299a00ac01f000e00545d887a500b6002c0008021004e164c04591af1212133c85d402794c62df41da87e50fde1f3c09d4021803e001c00a8bb10fca2ecc1f98b9b0ef20ff402d87a7001600043e7882100362ea435b80db0a222eaa00fc0150016001c3e7801f008e008a00fc197003e1d2400a80130016001c000806b0f9e255457f895314fa1e943f283f307fa2c04574807505fe2aec01083770b26022c8f2889d091e044463890bb212e1494267804515ee24d42c68651124500865748b0100ea0bfc55d80ab05f6254c4aa8021027a116484b803d0596032401f804300a2087403f83108043162405582fb15d20bfc3bc81630e5a172c0878add008a04944998939020e215c23783cf079a0914121831306360dd401c401f802a002c003801f0fde0d1200fc0070665005600580070f9e1e3c00f87490042298c00a8013000e) (q (ReplayFast.packedGroup 4 0x1f4c0274007800243ac0058003000a000400c80072126002400b811f22fa003c3c786fb0e421f747c881050069003e00783ef07f601c40a880ab05e206340b18a7a801f1c8456b916d001e04147c04009800a001c8498003003217140058001109a0fe41f583f706f246fc3ee818d14f629cc75485f323fd001e00280190016000c0038023002200243e8810a8013008c0088001109a00241f783788023000442685d50aea0c94004c0110fba0022008c3fb02ba0544055866d05e2230c0b186c704a62bb457a84b715d5001e00180050032002c00083f907d60fdc0038001109a0de40c68a890fba012a003c019109a17548df857500121bec00a80131606001c5898011155500562058193002a2bd455987dd08fd00563e8801c8027006437d85c50eca061c05a87dd015a0bec34a848d0f2a1aa4494841f1615002658f8af316120024588400d816a062a005c1970005001e3ee87d71c41000e002800314d6299c0038a6f2126295405d800b07de07642a78a610212297a005c001109a000c5328a6b000a299c0038a6f0ca212a4294858d14da004c3ee909314aa1bec2e1800b14ba005c665917d14bd002e1f583f714c229642f982b2800f00044268a6514d6001c1f78a6100131de43eb80da800f00044268a6514d629b43e8877501b5) (ReplayFast.packedGroup 2 0x436b80010362000467c80050006002c0038b0f0012424c10f4009800221345838b1d00122c6c1f783f907f62bc456a8aaf21d6058c05580190d5217140828175104a1b1c0c684ad248e00345424009963a00243e9802280132c743ba8001109a2c1c29483f7155e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31987 : (runProg 6 (evenMask 217) (s31987,get4 s31987 0) p31987).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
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
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1597 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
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
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 28] [16] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6685 := (m.poolC false [51, 63] [40] 0 0 (by decide))
  have Z6705 := (m.poolC false [54, 63] [40] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 27] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h56 h78 h92 h94 h102 h112 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u80 := (R u16 Z777 16)
  have u30 := (R u94 Z1519 94)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u112 (R u109 (R u102 Z2357 102) 109) 112)
  have u111 := (R u112 (R u109 (R u107 Z2409 107) 109) 112)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s31987 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3322,Z7574,(R u1 Z3 1)⟩,⟨Z992,Z4480,Z992,Z992⟩,⟨(R u94 Z1567 94),Z5225,(R u94 Z1567 94),(R u94 Z1567 94)⟩,⟨(R u113 Z2517 113),Z5768,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z187,Z3589,Z187,Z187⟩,⟨(R u94 Z1129 94),Z4930,(R u94 Z1129 94),(R u94 Z1129 94)⟩,⟨(R u94 Z1666 94),Z5337,(R u94 Z1666 94),(R u94 Z1666 94)⟩,⟨(R u113 Z2718 113),Z6821,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z475,Z3830,Z475,Z475⟩,⟨(R u56 (R u8 Z1221 8) 56),Z5020,(R u56 (R u8 Z1221 8) 56),(R u56 (R u8 Z1221 8) 56)⟩,⟨(R (R u102 Z1990 102) u110 110),Z5491,(R (R u102 Z1990 102) u110 110),(R (R u102 Z1990 102) u110 110)⟩,⟨Z2962,Z6968,Z2962,Z2962⟩⟩,⟨⟨(R (R Z772 u80 80) u111 111),(R Z4148 u78 78),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1384,(R Z5120 u78 78),Z1384,Z1384⟩,⟨(R u107 Z2240 107),Z5610,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u109 Z3141 109),(R Z7255 u92 92),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3436,(R Z7646 u92 92),(R u65 Z27 65)⟩,⟨Z1008,Z4564,Z1008,Z1008⟩,⟨Z1584,Z5249,Z1584,Z1584⟩,⟨(R u113 Z2551 113),Z5852,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3635,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1153,Z4953,Z1153,Z1153⟩,⟨(R u102 Z1774 102),Z5367,(R u102 Z1774 102),(R u102 Z1774 102)⟩,⟨(R u102 Z2779 102),Z6857,(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨Z509,Z3873,Z509,Z509⟩,⟨Z1278,(R Z5057 u78 78),Z1278,Z1278⟩,⟨(R Z2046 u111 111),Z5522,(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨Z2995,Z7012,Z2995,Z2995⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4188 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1419,(R Z5142 u78 78),Z1419,Z1419⟩,⟨(R u107 Z2276 107),Z5652,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u94 Z3193 94),(R Z7413 u92 92),(R u94 Z3193 94),(R u94 Z3193 94)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3498,Z7685,(R u65 Z64 65)⟩,⟨Z1044,Z4668,Z1044,Z1044⟩,⟨Z1603,Z5274,Z1603,Z1603⟩,⟨(R u113 Z2613 113),Z6719,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z340,Z3688,Z340,Z340⟩,⟨Z1176,Z4973,Z1176,Z1176⟩,⟨Z1861,Z5424,Z1861,Z1861⟩,⟨(R Z2835 u120 120),Z6889,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z559,(R Z4051 u78 78),Z559,Z559⟩,⟨Z1309,(R Z5077 u78 78),Z1309,Z1309⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5545,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u107 Z3042 107),Z7117,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z922,Z4262,Z922,Z922⟩,⟨Z1435,(R Z5175 u78 78),Z1435,Z1435⟩,⟨(R (R (R u109 Z2328 109) u110 110) u111 111),Z5695,(R (R (R u109 Z2328 109) u110 110) u111 111),(R (R (R u109 Z2328 109) u110 110) u111 111)⟩,⟨Z3246,(R Z7448 u92 92),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3555,(R Z7753 u92 92),(R u65 Z125 65)⟩,⟨Z1095,(R Z4910 u78 78),Z1095,Z1095⟩,⟨Z1619,Z5311,Z1619,Z1619⟩,⟨(R Z2675 u120 120),Z6787,(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨(R u16 (R u8 Z367 8) 16),Z3765,(R u16 (R u8 Z367 8) 16),(R u16 (R u8 Z367 8) 16)⟩,⟨Z1192,Z4996,Z1192,Z1192⟩,⟨Z1890,Z5454,Z1890,Z1890⟩,⟨(R u56 Z2866 56),Z6938,(R u56 Z2866 56),(R u56 Z2866 56)⟩⟩,⟨⟨(R u45 Z622 45),Z4116,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1342,(R Z5099 u78 78),Z1342,Z1342⟩,⟨(R u43 Z2212 43),Z5585,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3083,Z7215,Z3083,Z3083⟩⟩,⟨⟨Z959,Z4374,Z959,Z959⟩,⟨(R u94 Z1499 94),Z5205,(R u94 Z1499 94),(R u94 Z1499 94)⟩,⟨(R u49 Z2495 49),Z5724,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R u56 Z3279 56),Z7508,(R u56 Z3279 56),(R u56 Z3279 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3327,(R Z7592 u92 92),(R u1 Z8 1)⟩,⟨Z996,Z4508,Z996,Z996⟩,⟨(R u94 (R Z1571 u78 78) 94),Z5234,(R u94 (R Z1571 u78 78) 94),(R u94 (R Z1571 u78 78) 94)⟩,⟨Z2522,Z5776,Z2522,Z2522⟩⟩,⟨⟨(R Z192 u72 72),Z3596,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u94 Z1135 94),Z4936,(R u94 Z1135 94),(R u94 Z1135 94)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5341,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2726 113),Z6825,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z484,Z3843,Z484,Z484⟩,⟨Z1238,Z5027,Z1238,Z1238⟩,⟨(R (R u102 Z1995 102) u110 110),Z5506,(R (R u102 Z1995 102) u110 110),(R (R u102 Z1995 102) u110 110)⟩,⟨Z2970,Z6975,Z2970,Z2970⟩⟩,⟨⟨(R Z776 u111 111),(R Z4152 u78 78),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1401,(R Z5126 u78 78),Z1401,Z1401⟩,⟨(R u43 Z2245 43),Z5616,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u109 Z3150 109),Z7286,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3456,(R Z7650 u92 92),(R u65 Z31 65)⟩,⟨Z1019,Z4580,Z1019,Z1019⟩,⟨Z1588,Z5256,Z1588,Z1588⟩,⟨(R u113 Z2555 113),Z5872,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z247,Z3652,Z247,Z247⟩,⟨Z1159,Z4957,Z1159,Z1159⟩,⟨(R u43 Z1789 43),Z5379,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u56 Z2795 56),Z6866,(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R u43 Z522 43),Z3877,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1283,(R Z5062 u78 78),Z1283,Z1283⟩,⟨(R u8 Z2056 8),Z5529,(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2999,Z7070,Z2999,Z2999⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4212,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1423,(R Z5148 u78 78),Z1423,Z1423⟩,⟨(R u45 Z2300 45),Z5662,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u94 Z3202 94),Z7423,(R u94 Z3202 94),(R u94 Z3202 94)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3506,(R Z7692 u92 92),(R u65 Z68 65)⟩,⟨Z1062,Z4688,Z1062,Z1062⟩,⟨Z1607,Z5279,Z1607,Z1607⟩,⟨Z2628,Z6727,Z2628,Z2628⟩⟩,⟨⟨Z346,Z3712,Z346,Z346⟩,⟨Z1180,Z4979,Z1180,Z1180⟩,⟨Z1867,Z5430,Z1867,Z1867⟩,⟨(R u56 Z2841 56),Z6896,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z579,Z4070,Z579,Z579⟩,⟨Z1316,(R Z5082 u78 78),Z1316,Z1316⟩,⟨Z2177,Z5552,Z2177,Z2177⟩,⟨Z3052,(R Z7134 u92 92),Z3052,Z3052⟩⟩,⟨⟨Z927,Z4302,Z927,Z927⟩,⟨Z1466,(R Z5181 u78 78),Z1466,Z1466⟩,⟨(R u45 (R u43 Z2393 43) 45),Z5706,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R Z3261 u111 111),(R Z7452 u92 92),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3566,(R Z7768 u92 92),(R u65 Z130 65)⟩,⟨Z1101,(R Z4915 u78 78),Z1101,Z1101⟩,⟨Z1625,Z5315,Z1625,Z1625⟩,⟨(R Z2680 u120 120),Z6794,(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨Z406,Z3773,Z406,Z406⟩,⟨Z1198,Z5002,Z1198,Z1198⟩,⟨(R u109 (R u102 Z1924 102) 109),Z5463,(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,⟨(R u113 Z2921 113),Z6948,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4123 u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u94 Z1352 94),(R Z5103 u78 78),(R u94 Z1352 94),(R u94 Z1352 94)⟩,⟨(R u43 Z2223 43),Z5589,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R Z3100 u92 92),(R Z7228 u92 92),(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨Z970,Z4416,Z970,Z970⟩,⟨Z1518,Z5209,Z1518,Z1518⟩,⟨(R u49 Z2505 49),Z5737,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u112 Z3296 112),(R Z7512 u92 92),(R u112 Z3296 112),(R u112 Z3296 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3372,Z7631,(R u65 Z19 65)⟩,⟨Z1000,Z4516,Z1000,Z1000⟩,⟨Z1575,Z5238,Z1575,Z1575⟩,⟨(R u49 Z2527 49),Z5787,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3610,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1140,Z4940,Z1140,Z1140⟩,⟨Z1746,Z5350,Z1746,Z1746⟩,⟨(R u56 Z2745 56),Z6833,(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨Z495,Z3859,Z495,Z495⟩,⟨(R (R Z1253 u72 72) u120 120),Z5040,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨Z2020,Z5510,Z2020,Z2020⟩,⟨Z2982,Z6980,Z2982,Z2982⟩⟩,⟨⟨(R u16 (R u8 Z782 8) 16),(R Z4164 u78 78),(R u16 (R u8 Z782 8) 16),(R u16 (R u8 Z782 8) 16)⟩,⟨(R Z1410 u92 92),(R Z5131 u78 78),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u43 Z2252 43),Z5624,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3169,Z7292,Z3169,Z3169⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3465,Z7664,(R u1 Z40 1)⟩,⟨Z1028,Z4588,Z1028,Z1028⟩,⟨Z1592,Z5261,Z1592,Z1592⟩,⟨Z2575,Z6354,Z2575,Z2575⟩⟩,⟨⟨(R u102 Z292 102),Z3658,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1163,Z4964,Z1163,Z1163⟩,⟨(R u107 Z1819 107),Z5415,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2804,Z6871,Z2804,Z2804⟩⟩,⟨⟨(R u107 Z545 107),Z3881,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1292,(R Z5067 u78 78),Z1292,Z1292⟩,⟨(R u112 (R u102 Z2077 102) 112),Z5533,(R u112 (R u102 Z2077 102) 112),(R u112 (R u102 Z2077 102) 112)⟩,⟨(R u43 Z3009 43),Z7092,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z898,Z4232,Z898,Z898⟩,⟨Z1427,(R Z5155 u78 78),Z1427,Z1427⟩,⟨(R u45 Z2310 45),Z5669,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3232,Z7430,Z3232,Z3232⟩⟩⟩,⟨⟨⟨Z87,Z3522,Z7708,Z87⟩,⟨Z1067,Z4728,Z1067,Z1067⟩,⟨Z1611,Z5292,Z1611,Z1611⟩,⟨(R u56 Z2645 56),Z6750,(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨(R Z350 u72 72),Z3719,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨Z1184,Z4984,Z1184,Z1184⟩,⟨Z1877,Z5434,Z1877,Z1877⟩,⟨(R u56 Z2847 56),Z6913,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z606,Z4081,Z606,Z606⟩,⟨Z1323,(R Z5088 u78 78),Z1323,Z1323⟩,⟨Z2201,Z5558,Z2201,Z2201⟩,⟨Z3073,Z7172,Z3073,Z3073⟩⟩,⟨⟨Z932,Z4332,Z932,Z932⟩,⟨(R Z1491 u30 30),(R Z5192 u78 78),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u112 (R (R Z2482 u110 110) u111 111) 112),Z5711,(R u112 (R (R Z2482 u110 110) u111 111) 112),(R u112 (R (R Z2482 u110 110) u111 111) 112)⟩,⟨Z3265,Z7467,Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3574,Z7826,(R u8 Z158 8)⟩,⟨Z1108,Z4921,Z1108,Z1108⟩,⟨(R u16 Z1633 16),Z5321,(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u49 Z2688 49),Z6800,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3810,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u56 Z1205 56),Z5009,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u102 Z1973 102),Z5470,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨Z2942,Z6955,Z2942,Z2942⟩⟩,⟨⟨(R Z665 u78 78),(R Z4138 u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1361,(R Z5109 u78 78),Z1361,Z1361⟩,⟨(R u107 Z2228 107),Z5596,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R Z3104 u92 92),Z7236,(R Z3104 u92 92),(R Z3104 u92 92)⟩⟩,⟨⟨Z983,Z4429,Z983,Z983⟩,⟨(R u94 Z1550 94),Z5213,(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨(R u113 Z2509 113),Z5750,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R u112 Z3306 112),(R Z7529 u92 92),(R u112 Z3306 112),(R u112 Z3306 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3412,Z7640,(R u65 Z23 65)⟩,⟨Z1004,Z4548,Z1004,Z1004⟩,⟨Z1579,Z5245,Z1579,Z1579⟩,⟨(R u49 Z2531 49),Z5805,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3619,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1149,Z4949,Z1149,Z1149⟩,⟨(R u102 Z1768 102),Z5360,(R u102 Z1768 102),(R u102 Z1768 102)⟩,⟨Z2769,(R Z6843 u92 92),Z2769,Z2769⟩⟩,⟨⟨Z505,Z3863,Z505,Z505⟩,⟨Z1260,Z5046,Z1260,Z1260⟩,⟨Z2035,Z5518,Z2035,Z2035⟩,⟨Z2991,Z6989,Z2991,Z2991⟩⟩,⟨⟨(R u16 Z789 16),(R Z4180 u78 78),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1415,(R Z5137 u78 78),Z1415,Z1415⟩,⟨(R u107 Z2272 107),Z5637,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R Z3182 u30 30),Z7407,(R Z3182 u30 30),(R Z3182 u30 30)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3491,Z7681,(R u1 Z44 1)⟩,⟨(R Z1039 u92 92),Z4620,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1599,Z5267,Z1599,Z1599⟩,⟨(R u113 Z2602 113),Z6705,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u8 Z307 8),Z3682,(R u8 Z307 8),(R u8 Z307 8)⟩,⟨Z1167,Z4968,Z1167,Z1167⟩,⟨Z1849,Z5419,Z1849,Z1849⟩,⟨Z2830,Z6877,Z2830,Z2830⟩⟩,⟨⟨(R u107 Z554 107),Z3885,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1304,(R Z5073 u78 78),Z1304,Z1304⟩,⟨(R u45 (R u43 Z2114 43) 45),Z5540,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u107 Z3033 107),Z7110,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z907,Z4251,Z907,Z907⟩,⟨Z1431,(R Z5162 u78 78),Z1431,Z1431⟩,⟨(R u109 Z2324 109),Z5678,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3237,Z7440,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3531,Z7727,(R u65 Z115 65)⟩,⟨Z1090,(R Z4906 u78 78),Z1090,Z1090⟩,⟨Z1615,Z5300,Z1615,Z1615⟩,⟨Z2652,Z6759,Z2652,Z2652⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z3735,(R u16 (R u8 Z358 8) 16),(R u16 (R u8 Z358 8) 16)⟩,⟨Z1188,Z4990,Z1188,Z1188⟩,⟨Z1886,Z5443,Z1886,Z1886⟩,⟨(R u56 Z2855 56),Z6933,(R u56 Z2855 56),(R u56 Z2855 56)⟩⟩,⟨⟨(R Z615 u92 92),Z4096,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R Z1333 u30 30),(R Z5092 u78 78),(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨Z2205,Z5574,Z2205,Z2205⟩,⟨Z3077,Z7200,Z3077,Z3077⟩⟩,⟨⟨Z941,Z4358,Z941,Z941⟩,⟨(R u94 Z1495 94),Z5196,(R u94 Z1495 94),(R u94 Z1495 94)⟩,⟨(R u49 Z2490 49),Z5718,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3271,Z7501,Z3271,Z3271⟩⟩⟩,⟨⟨⟨Z175,Z3582,Z175,Z175⟩,⟨(R Z1121 u30 30),Z4925,(R Z1121 u30 30),(R Z1121 u30 30)⟩,⟨(R Z1647 u30 30),Z5327,(R Z1647 u30 30),(R Z1647 u30 30)⟩,⟨(R u113 Z2708 113),Z6811,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z459,Z3826,Z459,Z459⟩,⟨(R u56 Z1216 56),Z5014,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u102 Z1981 102),Z5478,(R u102 Z1981 102),(R u102 Z1981 102)⟩,⟨Z2952,Z6960,Z2952,Z2952⟩⟩,⟨⟨(R u16 Z732 16),(R Z4143 u78 78),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1371,(R Z5115 u78 78),Z1371,Z1371⟩,⟨(R u107 Z2233 107),Z5601,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u45 Z3121 45),Z7247,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z988,Z4446,Z988,Z988⟩,⟨(R u94 Z1558 94),Z5221,(R u94 Z1558 94),(R u94 Z1558 94)⟩,⟨(R u113 Z2513 113),Z5755,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3318,Z7565,Z3318,Z3318⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3324,(R Z7578 u92 92),(R u1 Z4 1)⟩,⟨Z993,Z4488,Z993,Z993⟩,⟨(R u94 (R Z1568 u78 78) 94),Z5226,(R u94 (R Z1568 u78 78) 94),(R u94 (R Z1568 u78 78) 94)⟩,⟨(R u113 Z2518 113),Z5771,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z188 u72 72),Z3591,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u94 Z1130 94),Z4931,(R u94 Z1130 94),(R u94 Z1130 94)⟩,⟨(R (R Z1676 u80 80) u92 92),Z5338,(R (R Z1676 u80 80) u92 92),(R (R Z1676 u80 80) u92 92)⟩,⟨(R u113 Z2719 113),Z6822,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z477,Z3831,Z477,Z477⟩,⟨Z1228,Z5022,Z1228,Z1228⟩,⟨(R (R u102 Z1991 102) u110 110),Z5492,(R (R u102 Z1991 102) u110 110),(R (R u102 Z1991 102) u110 110)⟩,⟨Z2963,Z6971,Z2963,Z2963⟩⟩,⟨⟨(R (R Z773 u80 80) u111 111),(R Z4149 u78 78),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨Z1397,(R Z5121 u78 78),Z1397,Z1397⟩,⟨(R (R u107 Z2241 107) u111 111),Z5611,(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨(R u109 Z3143 109),(R Z7256 u92 92),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3437,(R Z7647 u92 92),(R u65 Z28 65)⟩,⟨Z1009,Z4566,Z1009,Z1009⟩,⟨Z1585,Z5251,Z1585,Z1585⟩,⟨(R u113 Z2552 113),Z5860,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3637,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1154,Z4954,Z1154,Z1154⟩,⟨(R u102 Z1775 102),Z5371,(R u102 Z1775 102),(R u102 Z1775 102)⟩,⟨(R u102 Z2780 102),Z6859,(R u102 Z2780 102),(R u102 Z2780 102)⟩⟩,⟨⟨(R Z510 u78 78),Z3874,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1279,(R Z5058 u78 78),Z1279,Z1279⟩,⟨(R Z2048 u111 111),Z5523,(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨Z2996,Z7013,Z2996,Z2996⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4202,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1420,(R Z5145 u78 78),Z1420,Z1420⟩,⟨(R u107 Z2277 107),Z5653,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3195,Z7415,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3500,Z7686,(R u65 Z65 65)⟩,⟨Z1050,Z4672,Z1050,Z1050⟩,⟨Z1604,Z5275,Z1604,Z1604⟩,⟨(R u113 Z2614 113),(R Z6721 u92 92),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z341,Z3707,Z341,Z341⟩,⟨Z1177,Z4976,Z1177,Z1177⟩,⟨Z1862,Z5425,Z1862,Z1862⟩,⟨(R Z2836 u120 120),Z6890,(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨Z565,(R Z4052 u78 78),Z565,Z565⟩,⟨Z1310,(R Z5078 u78 78),Z1310,Z1310⟩,⟨Z2155,Z5548,Z2155,Z2155⟩,⟨(R u107 Z3044 107),(R Z7118 u92 92),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z923,Z4263,Z923,Z923⟩,⟨Z1437,(R Z5176 u78 78),Z1437,Z1437⟩,⟨(R u45 Z2335 45),Z5696,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3255,(R Z7449 u92 92),Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3557,(R Z7755 u92 92),(R u65 Z126 65)⟩,⟨Z1096,(R Z4911 u78 78),Z1096,Z1096⟩,⟨Z1620,Z5312,Z1620,Z1620⟩,⟨(R Z2676 u120 120),Z6788,(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨(R u16 (R u8 Z370 8) 16),Z3767,(R u16 (R u8 Z370 8) 16),(R u16 (R u8 Z370 8) 16)⟩,⟨Z1193,Z4999,Z1193,Z1193⟩,⟨(R u45 Z1904 45),Z5455,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2893,Z6942,Z2893,Z2893⟩⟩,⟨⟨(R u45 Z628 45),Z4118,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1343,(R Z5100 u78 78),Z1343,Z1343⟩,⟨(R u43 Z2213 43),Z5586,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3089,(R Z7217 u92 92),Z3089,Z3089⟩⟩,⟨⟨Z960,Z4378,Z960,Z960⟩,⟨(R u94 Z1500 94),Z5206,(R u94 Z1500 94),(R u94 Z1500 94)⟩,⟨(R u49 Z2496 49),Z5732,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R u56 Z3282 56),Z7509,(R u56 Z3282 56),(R u56 Z3282 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3328,(R Z7593 u92 92),(R u1 Z9 1)⟩,⟨Z997,Z4510,Z997,Z997⟩,⟨Z1572,Z5235,Z1572,Z1572⟩,⟨(R u49 Z2524 49),Z5777,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z193 u72 72),Z3606,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u94 Z1136 94),Z4937,(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5342,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2734,Z6827,Z2734,Z2734⟩⟩,⟨⟨Z485,Z3847,Z485,Z485⟩,⟨(R Z1249 u120 120),Z5028,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z1996,Z5507,Z1996,Z1996⟩,⟨Z2972,Z6977,Z2972,Z2972⟩⟩,⟨⟨(R u16 Z778 16),(R Z4154 u78 78),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R Z1407 u92 92),(R Z5127 u78 78),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u43 Z2246 43),Z5619,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u109 Z3151 109),Z7287,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3458,(R Z7651 u92 92),(R u65 Z32 65)⟩,⟨Z1021,Z4582,Z1021,Z1021⟩,⟨Z1589,Z5257,Z1589,Z1589⟩,⟨(R u113 Z2556 113),(R Z5990 u92 92),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u8 Z261 8),Z3653,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1160,Z4959,Z1160,Z1160⟩,⟨(R u43 Z1792 43),Z5380,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u56 Z2796 56),Z6867,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R u43 Z528 43),Z3878,(R u43 Z528 43),(R u43 Z528 43)⟩,⟨Z1284,(R Z5063 u78 78),Z1284,Z1284⟩,⟨(R u56 (R u8 Z2059 8) 56),Z5530,(R u56 (R u8 Z2059 8) 56),(R u56 (R u8 Z2059 8) 56)⟩,⟨(R u43 Z3002 43),Z7078,(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4214,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1424,(R Z5150 u78 78),Z1424,Z1424⟩,⟨(R u45 Z2306 45),Z5663,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3205 u110 110),(R Z7424 u92 92),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3517,(R Z7693 u92 92),(R u65 Z69 65)⟩,⟨Z1063,Z4690,Z1063,Z1063⟩,⟨Z1608,Z5282,Z1608,Z1608⟩,⟨(R u56 Z2633 56),Z6736,(R u56 Z2633 56),(R u56 Z2633 56)⟩⟩,⟨⟨(R Z347 u72 72),Z3713,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1181,Z4980,Z1181,Z1181⟩,⟨Z1870,Z5431,Z1870,Z1870⟩,⟨(R u56 Z2842 56),Z6898,(R u56 Z2842 56),(R u56 Z2842 56)⟩⟩,⟨⟨(R u16 Z582 16),Z4074,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1317,(R Z5085 u78 78),Z1317,Z1317⟩,⟨Z2178,Z5553,Z2178,Z2178⟩,⟨Z3065,Z7167,Z3065,Z3065⟩⟩,⟨⟨Z929,Z4304,Z929,Z929⟩,⟨Z1477,(R Z5182 u78 78),Z1477,Z1477⟩,⟨(R u45 (R u43 Z2394 43) 45),Z5707,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R Z3262 u111 111),Z7464,(R Z3262 u111 111),(R Z3262 u111 111)⟩⟩⟩,⟨⟨⟨Z141,Z3569,Z7811,Z141⟩,⟨Z1102,(R Z4918 u78 78),Z1102,Z1102⟩,⟨Z1630,Z5316,Z1630,Z1630⟩,⟨Z2681,Z6795,Z2681,Z2681⟩⟩,⟨⟨(R u1 Z414 1),Z3774,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1199,Z5003,Z1199,Z1199⟩,⟨(R u109 (R u102 Z1925 102) 109),Z5464,(R u109 (R u102 Z1925 102) 109),(R u109 (R u102 Z1925 102) 109)⟩,⟨(R u113 Z2928 113),(R Z6949 u92 92),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u109 Z660 109),(R Z4124 u78 78),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1353,(R Z5104 u78 78),Z1353,Z1353⟩,⟨(R u43 Z2224 43),Z5591,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R Z3101 u92 92),Z7230,(R Z3101 u92 92),(R Z3101 u92 92)⟩⟩,⟨⟨Z971,Z4418,Z971,Z971⟩,⟨(R u94 Z1546 94),Z5210,(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨(R u113 Z2506 113),Z5740,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3297,(R Z7524 u92 92),Z3297,Z3297⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3375,(R Z7633 u92 92),(R u65 Z20 65)⟩,⟨Z1001,Z4528,Z1001,Z1001⟩,⟨Z1576,Z5240,Z1576,Z1576⟩,⟨(R u49 Z2528 49),Z5788,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3613,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u94 Z1141 94),Z4941,(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨(R Z1754 u38 38),Z5351,(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨(R u56 Z2747 56),(R Z6840 u92 92),(R u56 Z2747 56),(R u56 Z2747 56)⟩⟩,⟨⟨Z499,Z3860,Z499,Z499⟩,⟨Z1254,Z5041,Z1254,Z1254⟩,⟨Z2021,Z5511,Z2021,Z2021⟩,⟨Z2986,Z6981,Z2986,Z2986⟩⟩,⟨⟨(R u16 Z783 16),(R Z4166 u78 78),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R Z1411 u92 92),(R Z5132 u78 78),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u112 (R u107 Z2269 107) 112),Z5632,(R u112 (R u107 Z2269 107) 112),(R u112 (R u107 Z2269 107) 112)⟩,⟨Z3179,Z7399,Z3179,Z3179⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3467,Z7665,(R u1 Z41 1)⟩,⟨Z1031,Z4600,Z1031,Z1031⟩,⟨Z1593,Z5262,Z1593,Z1593⟩,⟨(R u49 Z2576 49),Z6450,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z3665,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1164,Z4965,Z1164,Z1164⟩,⟨Z1833,Z5416,Z1833,Z1833⟩,⟨Z2807,Z6872,Z2807,Z2807⟩⟩,⟨⟨(R u107 Z547 107),Z3882,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1293,(R Z5070 u78 78),Z1293,Z1293⟩,⟨(R u112 Z2080 112),Z5535,(R u112 Z2080 112),(R u112 Z2080 112)⟩,⟨(R u43 Z3018 43),Z7094,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z904,Z4244,Z904,Z904⟩,⟨Z1428,(R Z5156 u78 78),Z1428,Z1428⟩,⟨(R u45 Z2311 45),Z5670,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3234,Z7431,Z3234,Z3234⟩⟩⟩,⟨⟨⟨Z88,Z3524,Z7709,Z88⟩,⟨Z1068,Z4732,Z1068,Z1068⟩,⟨Z1612,Z5295,Z1612,Z1612⟩,⟨(R u56 Z2646 56),Z6752,(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨(R Z351 u72 72),Z3721,(R Z351 u72 72),(R Z351 u72 72)⟩,⟨Z1185,Z4985,Z1185,Z1185⟩,⟨Z1882,Z5437,Z1882,Z1882⟩,⟨(R u56 Z2849 56),Z6914,(R u56 Z2849 56),(R u56 Z2849 56)⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z4082,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨Z1327,(R Z5089 u78 78),Z1327,Z1327⟩,⟨(R Z2202 u110 110),Z5569,(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨Z3074,Z7190,Z3074,Z3074⟩⟩,⟨⟨Z933,Z4334,Z933,Z933⟩,⟨Z1492,Z5193,Z1492,Z1492⟩,⟨(R u112 (R (R (R Z2483 u80 80) u110 110) u111 111) 112),Z5714,(R u112 (R (R (R Z2483 u80 80) u110 110) u111 111) 112),(R u112 (R (R (R Z2483 u80 80) u110 110) u111 111) 112)⟩,⟨(R u56 Z3266 56),Z7480,(R u56 Z3266 56),(R u56 Z3266 56)⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3578,Z7847,(R u8 Z159 8)⟩,⟨Z1111,Z4922,Z1111,Z1111⟩,⟨(R u16 Z1642 16),Z5324,(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R u49 Z2694 49),Z6801,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3813,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u56 Z1208 56),Z5010,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u102 Z1975 102),Z5471,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2946,Z6956,Z2946,Z2946⟩⟩,⟨⟨(R u16 Z682 16),(R Z4140 u78 78),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1362,(R Z5112 u78 78),Z1362,Z1362⟩,⟨(R u107 Z2229 107),Z5597,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3105,Z7237,Z3105,Z3105⟩⟩,⟨⟨Z984,Z4430,Z984,Z984⟩,⟨(R u94 Z1552 94),Z5216,(R u94 Z1552 94),(R u94 Z1552 94)⟩,⟨(R u113 Z2510 113),Z5751,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R u112 Z3309 112),Z7545,(R u112 Z3309 112),(R u112 Z3309 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3417,Z7641,(R u65 Z24 65)⟩,⟨Z1005,Z4552,Z1005,Z1005⟩,⟨Z1581,Z5246,Z1581,Z1581⟩,⟨(R u49 Z2532 49),Z5815,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3620,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1150,Z4950,Z1150,Z1150⟩,⟨(R u102 Z1769 102),Z5361,(R u102 Z1769 102),(R u102 Z1769 102)⟩,⟨(R u102 Z2770 102),(R Z6844 u92 92),(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨(R Z506 u78 78),Z3864,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1267,Z5054,Z1267,Z1267⟩,⟨Z2041,Z5519,Z2041,Z2041⟩,⟨Z2992,(R Z6996 u92 92),Z2992,Z2992⟩⟩,⟨⟨(R u16 (R u8 Z791 8) 16),(R Z4182 u78 78),(R u16 (R u8 Z791 8) 16),(R u16 (R u8 Z791 8) 16)⟩,⟨Z1416,(R Z5138 u78 78),Z1416,Z1416⟩,⟨(R u112 (R u107 Z2273 107) 112),Z5642,(R u112 (R u107 Z2273 107) 112),(R u112 (R u107 Z2273 107) 112)⟩,⟨(R Z3183 u30 30),Z7410,(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3493,Z7682,(R u1 Z45 1)⟩,⟨(R Z1040 u92 92),Z4650,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1600,Z5268,Z1600,Z1600⟩,⟨(R u113 Z2603 113),Z6713,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u8 Z309 8),Z3683,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1168,Z4969,Z1168,Z1168⟩,⟨Z1858,Z5420,Z1858,Z1858⟩,⟨Z2831,Z6884,Z2831,Z2831⟩⟩,⟨⟨(R u107 Z556 107),Z3886,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1305,(R Z5074 u78 78),Z1305,Z1305⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5541,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u107 Z3035 107),Z7113,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z908,Z4252,Z908,Z908⟩,⟨Z1432,(R Z5163 u78 78),Z1432,Z1432⟩,⟨(R u109 Z2325 109),Z5687,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3238,Z7442,Z3238,Z3238⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3540,(R Z7744 u92 92),(R u65 Z116 65)⟩,⟨Z1091,(R Z4907 u78 78),Z1091,Z1091⟩,⟨Z1616,Z5301,Z1616,Z1616⟩,⟨Z2663,Z6761,Z2663,Z2663⟩⟩,⟨⟨(R u8 Z359 8),Z3739,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1189,Z4991,Z1189,Z1189⟩,⟨Z1887,Z5444,Z1887,Z1887⟩,⟨(R u56 Z2858 56),Z6934,(R u56 Z2858 56),(R u56 Z2858 56)⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),Z4098,(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨(R u94 Z1338 94),(R Z5093 u78 78),(R u94 Z1338 94),(R u94 Z1338 94)⟩,⟨(R Z2206 u110 110),Z5575,(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨Z3078,Z7201,Z3078,Z3078⟩⟩,⟨⟨Z956,Z4360,Z956,Z956⟩,⟨(R u94 Z1496 94),Z5197,(R u94 Z1496 94),(R u94 Z1496 94)⟩,⟨(R u49 Z2491 49),Z5719,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R u56 Z3273 56),(R Z7502 u92 92),(R u56 Z3273 56),(R u56 Z3273 56)⟩⟩⟩,⟨⟨⟨Z176,Z3585,Z176,Z176⟩,⟨(R u94 Z1123 94),Z4926,(R u94 Z1123 94),(R u94 Z1123 94)⟩,⟨(R u94 Z1653 94),Z5328,(R u94 Z1653 94),(R u94 Z1653 94)⟩,⟨(R u113 Z2712 113),Z6812,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z463,Z3827,Z463,Z463⟩,⟨(R u56 (R u8 Z1217 8) 56),Z5015,(R u56 (R u8 Z1217 8) 56),(R u56 (R u8 Z1217 8) 56)⟩,⟨(R u102 Z1982 102),Z5479,(R u102 Z1982 102),(R u102 Z1982 102)⟩,⟨Z2958,(R Z6961 u92 92),Z2958,Z2958⟩⟩,⟨⟨Z750,(R Z4144 u78 78),Z750,Z750⟩,⟨Z1374,(R Z5116 u78 78),Z1374,Z1374⟩,⟨(R u107 Z2234 107),Z5606,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u45 Z3125 45),(R Z7251 u92 92),(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩,⟨⟨Z989,Z4460,Z989,Z989⟩,⟨(R u94 Z1560 94),Z5222,(R u94 Z1560 94),(R u94 Z1560 94)⟩,⟨(R u113 Z2514 113),Z5758,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3319,Z7567,Z3319,Z3319⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3325,Z7584,(R u1 Z5 1)⟩,⟨Z994,Z4490,Z994,Z994⟩,⟨(R u94 (R Z1569 u78 78) 94),Z5232,(R u94 (R Z1569 u78 78) 94),(R u94 (R Z1569 u78 78) 94)⟩,⟨(R u113 Z2519 113),Z5772,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z189 u72 72),Z3594,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1131,Z4934,Z1131,Z1131⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5339,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2720 113),Z6823,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z478,Z3833,Z478,Z478⟩,⟨Z1229,Z5023,Z1229,Z1229⟩,⟨(R (R u102 Z1993 102) u110 110),Z5496,(R (R u102 Z1993 102) u110 110),(R (R u102 Z1993 102) u110 110)⟩,⟨Z2965,(R Z6972 u92 92),Z2965,Z2965⟩⟩,⟨⟨(R (R Z774 u80 80) u111 111),(R Z4150 u78 78),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨Z1398,(R Z5124 u78 78),Z1398,Z1398⟩,⟨Z2242,Z5614,Z2242,Z2242⟩,⟨(R u109 Z3145 109),Z7271,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3451,(R Z7648 u92 92),(R u65 Z29 65)⟩,⟨Z1016,Z4568,Z1016,Z1016⟩,⟨Z1586,Z5252,Z1586,Z1586⟩,⟨(R u113 Z2553 113),Z5861,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3639,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1155,Z4955,Z1155,Z1155⟩,⟨Z1781,Z5372,Z1781,Z1781⟩,⟨(R Z2782 u120 120),Z6862,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R Z511 u78 78),Z3875,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1280,(R Z5060 u78 78),Z1280,Z1280⟩,⟨Z2049,Z5525,Z2049,Z2049⟩,⟨Z2997,Z7031,Z2997,Z2997⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4206,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1421,(R Z5146 u78 78),Z1421,Z1421⟩,⟨(R u107 Z2278 107),Z5660,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u94 Z3197 94),Z7419,(R u94 Z3197 94),(R u94 Z3197 94)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3501,(R Z7689 u92 92),(R u65 Z66 65)⟩,⟨Z1051,Z4682,Z1051,Z1051⟩,⟨Z1605,Z5276,Z1605,Z1605⟩,⟨(R u113 Z2616 113),Z6723,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z343,Z3708,Z343,Z343⟩,⟨Z1178,Z4977,Z1178,Z1178⟩,⟨Z1863,Z5428,Z1863,Z1863⟩,⟨(R Z2837 u120 120),(R Z6891 u92 92),(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩,⟨⟨(R u16 Z576 16),Z4066,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1311,(R Z5079 u78 78),Z1311,Z1311⟩,⟨Z2175,Z5549,Z2175,Z2175⟩,⟨(R u107 Z3045 107),Z7125,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z924,Z4276,Z924,Z924⟩,⟨Z1438,(R Z5177 u78 78),Z1438,Z1438⟩,⟨(R u45 Z2336 45),Z5697,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R Z3258 u111 111),(R Z7450 u92 92),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3559,(R Z7762 u92 92),(R u65 Z127 65)⟩,⟨Z1098,(R Z4912 u78 78),Z1098,Z1098⟩,⟨Z1621,Z5313,Z1621,Z1621⟩,⟨(R Z2677 u120 120),Z6790,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),Z3769,(R u16 (R u8 Z371 8) 16),(R u16 (R u8 Z371 8) 16)⟩,⟨Z1194,Z5000,Z1194,Z1194⟩,⟨(R Z1913 u38 38),Z5457,(R Z1913 u38 38),(R Z1913 u38 38)⟩,⟨(R u49 Z2902 49),Z6943,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u45 Z634 45),Z4120,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u94 Z1350 94),(R Z5101 u78 78),(R u94 Z1350 94),(R u94 Z1350 94)⟩,⟨(R u43 Z2214 43),Z5587,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3092,Z7219,Z3092,Z3092⟩⟩,⟨⟨Z962,Z4384,Z962,Z962⟩,⟨(R u94 Z1501 94),Z5207,(R u94 Z1501 94),(R u94 Z1501 94)⟩,⟨(R u49 Z2497 49),Z5735,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R u112 Z3293 112),Z7510,(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3335,(R Z7596 u92 92),(R u1 Z14 1)⟩,⟨Z998,Z4512,Z998,Z998⟩,⟨Z1573,Z5236,Z1573,Z1573⟩,⟨(R u49 Z2525 49),Z5778,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z194,Z3608,Z194,Z194⟩,⟨(R u94 Z1138 94),Z4938,(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5345,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u56 Z2736 56),Z6828,(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨Z488,Z3854,Z488,Z488⟩,⟨(R (R Z1251 u72 72) u120 120),Z5036,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z2017,Z5508,Z2017,Z2017⟩,⟨Z2975,Z6978,Z2975,Z2975⟩⟩,⟨⟨(R u16 (R u8 Z779 8) 16),(R Z4156 u78 78),(R u16 (R u8 Z779 8) 16),(R u16 (R u8 Z779 8) 16)⟩,⟨(R Z1408 u92 92),(R Z5128 u78 78),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u43 Z2250 43),Z5622,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3153,Z7288,Z3153,Z3153⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3463,Z7662,(R u65 Z34 65)⟩,⟨Z1022,Z4584,Z1022,Z1022⟩,⟨Z1590,Z5258,Z1590,Z1590⟩,⟨(R u113 Z2557 113),Z6006,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z272 u38 38),Z3654,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1161,Z4960,Z1161,Z1161⟩,⟨(R u107 Z1815 107),Z5381,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u56 Z2797 56),Z6869,(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨(R u43 Z531 43),Z3879,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1286,(R Z5064 u78 78),Z1286,Z1286⟩,⟨(R u56 (R u8 Z2068 8) 56),Z5531,(R u56 (R u8 Z2068 8) 56),(R u56 (R u8 Z2068 8) 56)⟩,⟨(R u43 Z3005 43),(R Z7085 u92 92),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4216,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1425,(R Z5151 u78 78),Z1425,Z1425⟩,⟨(R u45 Z2307 45),Z5665,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3211,Z7426,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3519,(R Z7695 u92 92),(R u65 Z70 65)⟩,⟨Z1064,Z4692,Z1064,Z1064⟩,⟨Z1609,Z5283,Z1609,Z1609⟩,⟨(R u56 Z2634 56),Z6742,(R u56 Z2634 56),(R u56 Z2634 56)⟩⟩,⟨⟨(R Z348 u72 72),Z3715,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1182,Z4981,Z1182,Z1182⟩,⟨Z1875,Z5432,Z1875,Z1875⟩,⟨(R u56 Z2844 56),Z6900,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z589,Z4076,Z589,Z589⟩,⟨Z1321,(R Z5086 u78 78),Z1321,Z1321⟩,⟨Z2179,Z5556,Z2179,Z2179⟩,⟨Z3067,Z7170,Z3067,Z3067⟩⟩,⟨⟨Z930,Z4319,Z930,Z930⟩,⟨(R Z1489 u30 30),(R Z5190 u78 78),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z5708,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R Z3263 u111 111),Z7465,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3570,Z7816,(R u8 Z146 8)⟩,⟨Z1105,(R Z4919 u78 78),Z1105,Z1105⟩,⟨(R u16 Z1631 16),Z5317,(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u49 Z2682 49),(R Z6796 u92 92),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3793,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1200,Z5005,Z1200,Z1200⟩,⟨(R u102 Z1970 102),Z5466,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u113 Z2934 113),Z6951,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u109 Z663 109),(R Z4130 u78 78),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R Z1357 u92 92),(R Z5105 u78 78),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u43 Z2225 43),Z5592,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R Z3102 u92 92),Z7234,(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨Z979,Z4424,Z979,Z979⟩,⟨(R u94 Z1547 94),Z5211,(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨(R u113 Z2507 113),Z5741,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u112 Z3300 112),(R Z7526 u92 92),(R u112 Z3300 112),(R u112 Z3300 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3378,Z7635,(R u65 Z21 65)⟩,⟨Z1002,Z4532,Z1002,Z1002⟩,⟨Z1577,Z5241,Z1577,Z1577⟩,⟨(R u49 Z2529 49),Z5799,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3614,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1144,Z4942,Z1144,Z1144⟩,⟨Z1755,Z5352,Z1755,Z1755⟩,⟨(R u56 Z2749 56),(R Z6841 u92 92),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z500,Z3861,Z500,Z500⟩,⟨Z1255,Z5044,Z1255,Z1255⟩,⟨Z2026,Z5512,Z2026,Z2026⟩,⟨Z2988,(R Z6982 u92 92),Z2988,Z2988⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),(R Z4168 u78 78),(R u16 (R u8 Z785 8) 16),(R u16 (R u8 Z785 8) 16)⟩,⟨Z1412,(R Z5135 u78 78),Z1412,Z1412⟩,⟨(R u107 Z2270 107),Z5635,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R Z3180 u30 30),(R Z7401 u92 92),(R Z3180 u30 30),(R Z3180 u30 30)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3488,Z7676,(R u1 Z42 1)⟩,⟨(R Z1036 u92 92),Z4612,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1594,Z5265,Z1594,Z1594⟩,⟨(R u49 Z2579 49),(R Z6454 u92 92),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z300,Z3668,Z300,Z300⟩,⟨Z1165,Z4966,Z1165,Z1165⟩,⟨Z1837,Z5417,Z1837,Z1837⟩,⟨Z2827,Z6873,Z2827,Z2827⟩⟩,⟨⟨(R u107 Z548 107),Z3883,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1301,(R Z5071 u78 78),Z1301,Z1301⟩,⟨(R u112 (R u102 Z2086 102) 112),Z5536,(R u112 (R u102 Z2086 102) 112),(R u112 (R u102 Z2086 102) 112)⟩,⟨(R u107 Z3028 107),Z7107,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z905,Z4248,Z905,Z905⟩,⟨Z1429,(R Z5158 u78 78),Z1429,Z1429⟩,⟨(R u45 Z2312 45),Z5671,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3235,Z7432,Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3525,Z7710,(R u1 Z100 1)⟩,⟨Z1070,(R Z4904 u78 78),Z1070,Z1070⟩,⟨Z1613,Z5296,Z1613,Z1613⟩,⟨(R u56 Z2647 56),(R Z6754 u92 92),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R u16 (R u8 Z355 8) 16),Z3722,(R u16 (R u8 Z355 8) 16),(R u16 (R u8 Z355 8) 16)⟩,⟨Z1186,Z4988,Z1186,Z1186⟩,⟨Z1884,Z5440,Z1884,Z1884⟩,⟨(R u56 Z2851 56),Z6916,(R u56 Z2851 56),(R u56 Z2851 56)⟩⟩,⟨⟨(R Z613 u80 80),Z4084,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R Z1329 u30 30),(R Z5090 u78 78),(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨(R Z2203 u110 110),Z5570,(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨Z3075,Z7191,Z3075,Z3075⟩⟩,⟨⟨Z934,Z4336,Z934,Z934⟩,⟨(R u94 Z1493 94),Z5194,(R u94 Z1493 94),(R u94 Z1493 94)⟩,⟨(R u112 (R (R (R Z2484 u80 80) u110 110) u111 111) 112),Z5715,(R u112 (R (R (R Z2484 u80 80) u110 110) u111 111) 112),(R u112 (R (R (R Z2484 u80 80) u110 110) u111 111) 112)⟩,⟨Z3268,Z7483,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3579,Z7848,(R u8 Z160 8)⟩,⟨Z1114,Z4923,Z1114,Z1114⟩,⟨Z1643,Z5325,Z1643,Z1643⟩,⟨(R u49 Z2699 49),Z6803,(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨(R u65 Z449 65),Z3816,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u56 Z1210 56),Z5011,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u102 Z1976 102),Z5472,(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨Z2949,Z6958,Z2949,Z2949⟩⟩,⟨⟨(R Z696 u30 30),(R Z4141 u78 78),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1363,(R Z5113 u78 78),Z1363,Z1363⟩,⟨(R u107 Z2230 107),Z5598,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u45 Z3108 45),(R Z7238 u92 92),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z985,Z4431,Z985,Z985⟩,⟨(R u94 Z1554 94),Z5219,(R u94 Z1554 94),(R u94 Z1554 94)⟩,⟨(R u113 Z2511 113),Z5752,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3312 u120 120),Z7558,(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3418,(R Z7644 u92 92),(R u65 Z25 65)⟩,⟨Z1006,Z4556,Z1006,Z1006⟩,⟨Z1582,Z5247,Z1582,Z1582⟩,⟨(R u113 Z2549 113),Z5840,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3632,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1151,Z4951,Z1151,Z1151⟩,⟨(R u102 Z1770 102),Z5362,(R u102 Z1770 102),(R u102 Z1770 102)⟩,⟨(R u102 Z2777 102),(R Z6845 u92 92),(R u102 Z2777 102),(R u102 Z2777 102)⟩⟩,⟨⟨(R Z507 u78 78),Z3866,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1275,Z5055,Z1275,Z1275⟩,⟨(R Z2043 u111 111),Z5520,(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨Z2993,(R Z6997 u92 92),Z2993,Z2993⟩⟩,⟨⟨(R u16 (R u8 Z794 8) 16),(R Z4184 u78 78),(R u16 (R u8 Z794 8) 16),(R u16 (R u8 Z794 8) 16)⟩,⟨Z1417,(R Z5139 u78 78),Z1417,Z1417⟩,⟨(R u112 (R u107 Z2274 107) 112),Z5650,(R u112 (R u107 Z2274 107) 112),(R u112 (R u107 Z2274 107) 112)⟩,⟨(R Z3184 u30 30),Z7411,(R Z3184 u30 30),(R Z3184 u30 30)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3495,Z7683,(R u65 Z62 65)⟩,⟨(R Z1041 u92 92),Z4652,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1601,Z5270,Z1601,Z1601⟩,⟨(R u113 Z2604 113),Z6716,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u8 Z310 8),Z3684,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1173,Z4970,Z1173,Z1173⟩,⟨Z1859,Z5421,Z1859,Z1859⟩,⟨Z2833,Z6886,Z2833,Z2833⟩⟩,⟨⟨(R u107 Z557 107),(R Z4049 u78 78),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1306,(R Z5075 u78 78),Z1306,Z1306⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5542,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u107 Z3037 107),Z7114,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z920,Z4254,Z920,Z920⟩,⟨Z1433,(R Z5164 u78 78),Z1433,Z1433⟩,⟨(R u109 Z2326 109),Z5690,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3239,Z7443,Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3543,(R Z7746 u92 92),(R u65 Z117 65)⟩,⟨Z1093,(R Z4908 u78 78),Z1093,Z1093⟩,⟨Z1617,Z5302,Z1617,Z1617⟩,⟨Z2670,Z6779,Z2670,Z2670⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),Z3756,(R u16 (R u8 Z361 8) 16),(R u16 (R u8 Z361 8) 16)⟩,⟨Z1190,Z4992,Z1190,Z1190⟩,⟨Z1888,Z5451,Z1888,Z1888⟩,⟨(R u56 Z2864 56),Z6935,(R u56 Z2864 56),(R u56 Z2864 56)⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),Z4100,(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨(R u94 Z1339 94),(R Z5095 u78 78),(R u94 Z1339 94),(R u94 Z1339 94)⟩,⟨(R u43 Z2210 43),Z5576,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z3079,Z7203,Z3079,Z3079⟩⟩,⟨⟨Z957,Z4362,Z957,Z957⟩,⟨(R u94 Z1497 94),Z5198,(R u94 Z1497 94),(R u94 Z1497 94)⟩,⟨(R u49 Z2492 49),Z5722,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R u56 Z3275 56),Z7505,(R u56 Z3275 56),(R u56 Z3275 56)⟩⟩⟩,⟨⟨⟨Z181,Z3586,Z181,Z181⟩,⟨Z1125,Z4927,Z1125,Z1125⟩,⟨(R u94 Z1655 94),Z5329,(R u94 Z1655 94),(R u94 Z1655 94)⟩,⟨(R u113 Z2713 113),Z6818,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z471,Z3828,Z471,Z471⟩,⟨(R u56 Z1219 56),Z5018,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u102 Z1985 102),Z5480,(R u102 Z1985 102),(R u102 Z1985 102)⟩,⟨Z2959,Z6963,Z2959,Z2959⟩⟩,⟨⟨Z764,(R Z4145 u78 78),Z764,Z764⟩,⟨Z1375,(R Z5117 u78 78),Z1375,Z1375⟩,⟨(R u107 Z2238 107),Z5607,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u109 Z3134 109),(R Z7253 u92 92),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨Z990,Z4474,Z990,Z990⟩,⟨(R u94 Z1563 94),Z5223,(R u94 Z1563 94),(R u94 Z1563 94)⟩,⟨(R u113 Z2515 113),Z5759,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3320,(R Z7568 u92 92),Z3320,Z3320⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3326,(R Z7589 u92 92),(R u1 Z7 1)⟩,⟨Z995,Z4492,Z995,Z995⟩,⟨(R u94 (R Z1570 u78 78) 94),Z5233,(R u94 (R Z1570 u78 78) 94),(R u94 (R Z1570 u78 78) 94)⟩,⟨(R u113 Z2521 113),Z5773,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z190 u72 72),Z3595,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u94 Z1132 94),Z4935,(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5340,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2725 113),Z6824,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z483,Z3842,Z483,Z483⟩,⟨Z1232,Z5026,Z1232,Z1232⟩,⟨(R (R u102 Z1994 102) u110 110),Z5498,(R (R u102 Z1994 102) u110 110),(R (R u102 Z1994 102) u110 110)⟩,⟨Z2968,Z6974,Z2968,Z2968⟩⟩,⟨⟨(R (R Z775 u80 80) u111 111),(R Z4151 u78 78),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨Z1400,(R Z5125 u78 78),Z1400,Z1400⟩,⟨(R u43 Z2244 43),Z5615,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u109 Z3147 109),Z7285,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3452,(R Z7649 u92 92),(R u65 Z30 65)⟩,⟨Z1018,Z4578,Z1018,Z1018⟩,⟨Z1587,Z5255,Z1587,Z1587⟩,⟨(R u113 Z2554 113),Z5862,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3641,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1158,Z4956,Z1158,Z1158⟩,⟨Z1784,Z5375,Z1784,Z1784⟩,⟨Z2787,Z6863,Z2787,Z2787⟩⟩,⟨⟨Z512,Z3876,Z512,Z512⟩,⟨Z1281,(R Z5061 u78 78),Z1281,Z1281⟩,⟨(R u56 Z2055 56),Z5526,(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨Z2998,Z7041,Z2998,Z2998⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4208,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1422,(R Z5147 u78 78),Z1422,Z1422⟩,⟨(R u45 Z2299 45),Z5661,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u94 Z3199 94),Z7422,(R u94 Z3199 94),(R u94 Z3199 94)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3503,(R Z7690 u92 92),(R u65 Z67 65)⟩,⟨Z1057,Z4684,Z1057,Z1057⟩,⟨Z1606,Z5278,Z1606,Z1606⟩,⟨(R u113 Z2617 113),Z6725,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z344,Z3710,Z344,Z344⟩,⟨Z1179,Z4978,Z1179,Z1179⟩,⟨Z1866,Z5429,Z1866,Z1866⟩,⟨(R Z2838 u120 120),Z6893,(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩,⟨⟨(R u16 Z577 16),Z4068,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1315,(R Z5081 u78 78),Z1315,Z1315⟩,⟨Z2176,Z5550,Z2176,Z2176⟩,⟨Z3047,(R Z7132 u92 92),Z3047,Z3047⟩⟩,⟨⟨Z926,Z4288,Z926,Z926⟩,⟨Z1439,(R Z5180 u78 78),Z1439,Z1439⟩,⟨(R u45 Z2339 45),Z5705,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R Z3260 u111 111),(R Z7451 u92 92),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3564,(R Z7763 u92 92),(R u65 Z128 65)⟩,⟨Z1099,(R Z4914 u78 78),Z1099,Z1099⟩,⟨Z1624,Z5314,Z1624,Z1624⟩,⟨(R Z2679 u120 120),Z6791,(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨(R u8 Z376 8),Z3771,(R u8 Z376 8),(R u8 Z376 8)⟩,⟨Z1196,Z5001,Z1196,Z1196⟩,⟨(R u109 (R u102 Z1918 102) 109),Z5461,(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,⟨Z2916,Z6947,Z2916,Z2916⟩⟩,⟨⟨(R u109 Z657 109),(R Z4121 u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u94 Z1351 94),(R Z5102 u78 78),(R u94 Z1351 94),(R u94 Z1351 94)⟩,⟨(R u43 Z2222 43),Z5588,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3095,Z7227,Z3095,Z3095⟩⟩,⟨⟨Z967,Z4396,Z967,Z967⟩,⟨Z1503,Z5208,Z1503,Z1503⟩,⟨(R u49 Z2499 49),Z5736,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3294,Z7511,Z3294,Z3294⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3337,Z7608,(R u1 Z18 1)⟩,⟨Z999,Z4514,Z999,Z999⟩,⟨Z1574,Z5237,Z1574,Z1574⟩,⟨(R u49 Z2526 49),Z5786,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3609,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u94 Z1139 94),Z4939,(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨Z1731,Z5349,Z1731,Z1731⟩,⟨(R u56 Z2738 56),(R Z6829 u92 92),(R u56 Z2738 56),(R u56 Z2738 56)⟩⟩,⟨⟨Z489,Z3858,Z489,Z489⟩,⟨(R (R Z1252 u72 72) u120 120),Z5039,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨Z2018,Z5509,Z2018,Z2018⟩,⟨Z2979,Z6979,Z2979,Z2979⟩⟩,⟨⟨(R u16 Z780 16),(R Z4162 u78 78),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R Z1409 u92 92),(R Z5129 u78 78),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u43 Z2251 43),Z5623,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3158,Z7291,Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z35,Z3464,Z7663,Z35⟩,⟨Z1025,Z4586,Z1025,Z1025⟩,⟨Z1591,Z5259,Z1591,Z1591⟩,⟨(R u113 Z2558 113),Z6018,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u102 Z283 102),Z3656,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1162,Z4963,Z1162,Z1162⟩,⟨(R u107 Z1818 107),Z5384,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2801,Z6870,Z2801,Z2801⟩⟩,⟨⟨(R u107 Z542 107),Z3880,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1287,(R Z5066 u78 78),Z1287,Z1287⟩,⟨(R u102 Z2076 102),Z5532,(R u102 Z2076 102),(R u102 Z2076 102)⟩,⟨(R u43 Z3007 43),Z7091,(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨Z883,Z4228,Z883,Z883⟩,⟨Z1426,(R Z5154 u78 78),Z1426,Z1426⟩,⟨(R u45 Z2309 45),Z5666,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3220,Z7429,Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3521,(R Z7696 u92 92),(R u65 Z71 65)⟩,⟨Z1065,Z4724,Z1065,Z1065⟩,⟨Z1610,Z5284,Z1610,Z1610⟩,⟨(R u56 Z2639 56),Z6747,(R u56 Z2639 56),(R u56 Z2639 56)⟩⟩,⟨⟨(R Z349 u72 72),Z3716,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1183,Z4982,Z1183,Z1183⟩,⟨Z1876,Z5433,Z1876,Z1876⟩,⟨(R u56 Z2845 56),Z6905,(R u56 Z2845 56),(R u56 Z2845 56)⟩⟩,⟨⟨Z593,Z4080,Z593,Z593⟩,⟨Z1322,(R Z5087 u78 78),Z1322,Z1322⟩,⟨Z2197,Z5557,Z2197,Z2197⟩,⟨Z3070,Z7171,Z3070,Z3070⟩⟩,⟨⟨Z931,Z4330,Z931,Z931⟩,⟨(R Z1490 u30 30),(R Z5191 u78 78),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u112 Z2478 112),Z5710,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3264,Z7466,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u8 Z152 8),Z3572,Z7817,(R u8 Z152 8)⟩,⟨Z1107,(R Z4920 u78 78),Z1107,Z1107⟩,⟨Z1632,Z5318,Z1632,Z1632⟩,⟨(R u49 Z2687 49),Z6799,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u65 Z437 65),Z3797,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1201,Z5006,Z1201,Z1201⟩,⟨(R u102 Z1972 102),Z5467,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R u113 Z2937 113),Z6954,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u109 Z664 109),(R Z4132 u78 78),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1360,(R Z5106 u78 78),Z1360,Z1360⟩,⟨(R u107 Z2226 107),Z5595,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z3103 u92 92),Z7235,(R Z3103 u92 92),(R Z3103 u92 92)⟩⟩,⟨⟨Z980,Z4428,Z980,Z980⟩,⟨(R u94 Z1549 94),Z5212,(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨(R u113 Z2508 113),Z5742,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u112 Z3302 112),(R Z7527 u92 92),(R u112 Z3302 112),(R u112 Z3302 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3399,Z7639,(R u65 Z22 65)⟩,⟨Z1003,Z4544,Z1003,Z1003⟩,⟨Z1578,Z5244,Z1578,Z1578⟩,⟨(R u49 Z2530 49),Z5804,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3616,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1148,Z4945,Z1148,Z1148⟩,⟨(R Z1756 u38 38),Z5353,(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨(R Z2759 u38 38),(R Z6842 u92 92),(R Z2759 u38 38),(R Z2759 u38 38)⟩⟩,⟨⟨Z501,Z3862,Z501,Z501⟩,⟨Z1258,Z5045,Z1258,Z1258⟩,⟨Z2032,Z5515,Z2032,Z2032⟩,⟨Z2990,Z6988,Z2990,Z2990⟩⟩,⟨⟨(R u16 (R u8 Z788 8) 16),(R Z4178 u78 78),(R u16 (R u8 Z788 8) 16),(R u16 (R u8 Z788 8) 16)⟩,⟨Z1414,(R Z5136 u78 78),Z1414,Z1414⟩,⟨(R u107 Z2271 107),Z5636,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R Z3181 u30 30),Z7406,(R Z3181 u30 30),(R Z3181 u30 30)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3489,Z7679,(R u1 Z43 1)⟩,⟨(R Z1037 u92 92),Z4616,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1597,Z5266,Z1597,Z1597⟩,⟨(R u49 Z2588 49),Z6685,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u8 Z304 8),Z3680,(R u8 Z304 8),(R u8 Z304 8)⟩,⟨Z1166,Z4967,Z1166,Z1166⟩,⟨Z1847,Z5418,Z1847,Z1847⟩,⟨Z2828,Z6875,Z2828,Z2828⟩⟩,⟨⟨(R u107 Z551 107),Z3884,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1302,(R Z5072 u78 78),Z1302,Z1302⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5539,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u107 Z3031 107),(R Z7108 u92 92),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z906,Z4249,Z906,Z906⟩,⟨Z1430,(R Z5159 u78 78),Z1430,Z1430⟩,⟨(R u109 Z2322 109),Z5677,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3236,(R Z7434 u92 92),Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3528,Z7711,(R u1 Z104 1)⟩,⟨Z1089,(R Z4905 u78 78),Z1089,Z1089⟩,⟨Z1614,Z5297,Z1614,Z1614⟩,⟨Z2648,Z6758,Z2648,Z2648⟩⟩,⟨⟨(R u8 Z356 8),Z3733,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1187,Z4989,Z1187,Z1187⟩,⟨Z1885,Z5442,Z1885,Z1885⟩,⟨(R u56 Z2853 56),Z6932,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),Z4088,(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨(R Z1330 u30 30),(R Z5091 u78 78),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R Z2204 u110 110),Z5571,(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨Z3076,(R Z7192 u92 92),Z3076,Z3076⟩⟩,⟨⟨Z936,Z4344,Z936,Z936⟩,⟨(R u94 Z1494 94),Z5195,(R u94 Z1494 94),(R u94 Z1494 94)⟩,⟨(R u112 (R (R (R Z2485 u80 80) u110 110) u111 111) 112),Z5716,(R u112 (R (R (R Z2485 u80 80) u110 110) u111 111) 112),(R u112 (R (R (R Z2485 u80 80) u110 110) u111 111) 112)⟩,⟨(R u56 Z3269 56),Z7487,(R u56 Z3269 56),(R u56 Z3269 56)⟩⟩⟩,⟨⟨⟨Z161,Z3581,Z7850,Z161⟩,⟨(R Z1119 u30 30),Z4924,(R Z1119 u30 30),(R Z1119 u30 30)⟩,⟨(R u16 Z1644 16),Z5326,(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨(R u49 Z2700 49),Z6804,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z455,Z3823,Z455,Z455⟩,⟨(R u56 (R u8 Z1211 8) 56),Z5012,(R u56 (R u8 Z1211 8) 56),(R u56 (R u8 Z1211 8) 56)⟩,⟨(R u102 Z1979 102),Z5475,(R u102 Z1979 102),(R u102 Z1979 102)⟩,⟨Z2950,Z6959,Z2950,Z2950⟩⟩,⟨⟨Z724,(R Z4142 u78 78),Z724,Z724⟩,⟨Z1365,(R Z5114 u78 78),Z1365,Z1365⟩,⟨(R u107 Z2232 107),Z5599,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u45 Z3115 45),Z7246,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z986,Z4444,Z986,Z986⟩,⟨(R u94 Z1556 94),Z5220,(R u94 Z1556 94),(R u94 Z1556 94)⟩,⟨(R u113 Z2512 113),Z5754,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3317,Z7561,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3432,(R Z7645 u92 92),(R u65 Z26 65)⟩,⟨Z1007,Z4562,Z1007,Z1007⟩,⟨Z1583,Z5248,Z1583,Z1583⟩,⟨(R u113 Z2550 113),Z5851,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3633,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1152,Z4952,Z1152,Z1152⟩,⟨Z1772,Z5363,Z1772,Z1772⟩,⟨Z2778,(R Z6846 u92 92),Z2778,Z2778⟩⟩,⟨⟨(R Z508 u78 78),Z3868,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1276,Z5056,Z1276,Z1276⟩,⟨(R Z2044 u111 111),Z5521,(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨Z2994,(R Z6998 u92 92),Z2994,Z2994⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4186 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1418,(R Z5141 u78 78),Z1418,Z1418⟩,⟨(R u112 (R u107 Z2275 107) 112),Z5651,(R u112 (R u107 Z2275 107) 112),(R u112 (R u107 Z2275 107) 112)⟩,⟨(R u94 Z3188 94),Z7412,(R u94 Z3188 94),(R u94 Z3188 94)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3496,Z7684,(R u65 Z63 65)⟩,⟨Z1042,Z4664,Z1042,Z1042⟩,⟨Z1602,Z5271,Z1602,Z1602⟩,⟨(R u113 Z2605 113),Z6718,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z320,Z3686,Z320,Z320⟩,⟨Z1175,Z4972,Z1175,Z1175⟩,⟨Z1860,Z5422,Z1860,Z1860⟩,⟨(R Z2834 u120 120),Z6887,(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4050 u78 78),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1307,(R Z5076 u78 78),Z1307,Z1307⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5544,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u107 Z3041 107),Z7116,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z921,Z4256,Z921,Z921⟩,⟨Z1434,(R Z5172 u78 78),Z1434,Z1434⟩,⟨(R u109 Z2327 109),Z5691,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3241,(R Z7445 u92 92),Z3241,Z3241⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3553,(R Z7747 u92 92),(R u65 Z118 65)⟩,⟨Z1094,(R Z4909 u78 78),Z1094,Z1094⟩,⟨Z1618,Z5310,Z1618,Z1618⟩,⟨Z2674,Z6781,Z2674,Z2674⟩⟩,⟨⟨(R u16 (R u8 Z364 8) 16),Z3763,(R u16 (R u8 Z364 8) 16),(R u16 (R u8 Z364 8) 16)⟩,⟨Z1191,Z4995,Z1191,Z1191⟩,⟨Z1889,Z5453,Z1889,Z1889⟩,⟨(R u56 Z2865 56),(R Z6936 u92 92),(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨Z618,Z4112,Z618,Z618⟩,⟨(R u94 Z1340 94),(R Z5096 u78 78),(R u94 Z1340 94),(R u94 Z1340 94)⟩,⟨(R u43 Z2211 43),Z5584,(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨Z3080,(R Z7205 u92 92),Z3080,Z3080⟩⟩,⟨⟨Z958,Z4364,Z958,Z958⟩,⟨(R u94 Z1498 94),Z5202,(R u94 Z1498 94),(R u94 Z1498 94)⟩,⟨(R u49 Z2493 49),Z5723,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3277,Z7507,Z3277,Z3277⟩⟩⟩,⟨⟨⟨Z183,Z3587,Z183,Z183⟩,⟨(R u94 Z1126 94),Z4928,(R u94 Z1126 94),(R u94 Z1126 94)⟩,⟨Z1660,Z5330,Z1660,Z1660⟩,⟨(R u113 Z2714 113),(R Z6819 u92 92),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z472,Z3829,Z472,Z472⟩,⟨(R u56 (R u8 Z1220 8) 56),Z5019,(R u56 (R u8 Z1220 8) 56),(R u56 (R u8 Z1220 8) 56)⟩,⟨(R u102 Z1988 102),Z5488,(R u102 Z1988 102),(R u102 Z1988 102)⟩,⟨Z2960,Z6967,Z2960,Z2960⟩⟩,⟨⟨Z767,(R Z4147 u78 78),Z767,Z767⟩,⟨Z1383,(R Z5118 u78 78),Z1383,Z1383⟩,⟨(R u107 Z2239 107),Z5608,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u109 Z3137 109),(R Z7254 u92 92),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z991,Z4476,Z991,Z991⟩,⟨(R u94 (R Z1566 u78 78) 94),Z5224,(R u94 (R Z1566 u78 78) 94),(R u94 (R Z1566 u78 78) 94)⟩,⟨(R u113 Z2516 113),Z5760,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3321,Z7570,Z3321,Z3321⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31987 ok31987)
