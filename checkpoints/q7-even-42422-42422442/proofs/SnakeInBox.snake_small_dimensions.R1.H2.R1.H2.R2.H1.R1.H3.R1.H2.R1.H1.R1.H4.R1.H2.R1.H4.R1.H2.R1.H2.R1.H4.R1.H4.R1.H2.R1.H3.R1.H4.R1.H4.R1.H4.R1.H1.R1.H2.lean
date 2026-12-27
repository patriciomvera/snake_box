import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1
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
private def s32943 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227913) (lf 57349) (lf 57349)) (node (lf 10846928735012479320070) (lf 1117009268907638868) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 106115691405471) (lf 765690007548936206) (lf 106115691405471) (lf 106115691405471)) (node (lf 7852630117) (lf 8560172049193664806954) (lf 7852630117) (lf 7852630117))) (node (node (lf 84122371432583) (lf 3350935) (lf 84122371432583) (lf 84122371432583)) (node (lf 59926672416811) (lf 9298113855443775946768) (lf 59926672416811) (lf 59926672416811)) (node (lf 114912455614661) (lf 738665109706276872) (lf 114912455614661) (lf 114912455614661)) (node (lf 15772246187) (lf 1044942872669356092) (lf 15772246187) (lf 15772246187))) (node (node (lf 26939175854089) (lf 3252619) (lf 26939175854089) (lf 26939175854089)) (node (lf 26941189365777) (lf 8264925058224903012382) (lf 26941189365777) (lf 26941189365777)) (node (lf 1008921229322158224) (lf 9002803819577788989454) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 16577880243)) (node (node (lf 5973155865) (lf 1135014319085289502) (lf 5973155865) (lf 5973155865)) (node (lf 9076653869361651925158) (lf 9150593962542034059310) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 104576584825608356753915930) (lf 828752495416639524) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 16846315707))) (node (node (node (lf 1597575) (lf 3473695) (lf 1597575) (lf 1597575)) (node (lf 11208532105) (lf 7600770206279531741200) (lf 11208532105) (lf 11208532105)) (node (lf 12819226783) (lf 1062965521542905892) (lf 12819226783) (lf 12819226783)) (node (lf 9003074085041038983332) (lf 828759092486406192) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 2885804043) (lf 3359055) (lf 2885804043) (lf 2885804043)) (node (lf 15906218149) (lf 7822194189957278826520) (lf 15906218149) (lf 15906218149)) (node (lf 13893197963) (lf 792708305234821128) (lf 13893197963) (lf 13893197963)) (node (lf 1648378493627318318) (lf 1099009158747635772) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 936845489248256136) (lf 3539325) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 1581233) (lf 8265069173412979130398) (lf 1581233) (lf 1581233)) (node (lf 9003002018649834406084) (lf 9445831922122285285390) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 16712114405)) (node (node (lf 1269907) (lf 107215270101046) (lf 1269907) (lf 1269907)) (node (lf 136902151184567) (lf 1116998273187381306) (lf 136902151184567) (lf 136902151184567)) (node (lf 6241820749) (lf 9445669804630327558180) (lf 6241820749) (lf 6241820749)) (lf 9445872513900345131228))) (node (node (node (lf 13221568645) (lf 3195179) (lf 13221568645) (lf 13221568645)) (node (lf 15637815433) (lf 7379481334988652527632) (lf 15637815433) (lf 15637815433)) (node (lf 97926681079912863791333380) (lf 1062965522348212272) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1621353597059760200) (lf 9445615768031868780592) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 94567664795780) (lf 3359067) (lf 94567664795780) (lf 94567664795780)) (node (lf 34637770743823) (lf 105563317436440) (lf 34637770743823) (lf 34637770743823)) (node (lf 100949364644900102929432590) (lf 1044909887320457224) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040714415) (lf 9003074085033454960744) (lf 16040714415) (lf 16040714415))) (node (node (lf 10268876947) (lf 1116999919636250640) (lf 10268876947) (lf 10268876947)) (node (lf 8929061901273685835922) (lf 8264979109117012951084) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 2023623) (lf 1071938082557100052) (lf 2023623) (lf 2023623)) (lf 2023655)) (node (node (lf 105014031999119) (lf 109964250579016) (lf 105014031999119) (lf 105014031999119)) (node (lf 34638710399019) (lf 138551351017548) (lf 34638710399019) (lf 34638710399019)) (node (lf 123709823844560) (lf 1071947978161750054) (lf 123709823844560) (lf 123709823844560)) (lf 137455464202430))) (node (node (node (lf 13355786375) (lf 3277107) (lf 13355786375) (lf 13355786375)) (node (lf 90068884532267569981440010) (lf 1135012668878323728) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 13893165191) (lf 1153037516237963332) (lf 13893165191) (lf 13893165191)) (node (lf 2040041) (lf 1044936275599523896) (lf 2040041) (lf 2040041))) (node (node (lf 96217938927759) (lf 3309929) (lf 96217938927759) (lf 96217938927759)) (node (lf 105015105904807) (lf 9150593950447406153752) (lf 105015105904807) (lf 105015105904807)) (node (lf 44535523123217) (lf 9445669789237164769288) (lf 44535523123217) (lf 44535523123217)) (lf 15906513073)) (node (node (lf 10268893331) (lf 1116999920173121560) (lf 10268893331) (lf 10268893331)) (node (lf 1499191) (lf 9150593961442522431532) (lf 1499191) (lf 1499191)) (node (lf 14564368585) (lf 7674611236765148987428) (lf 14564368585) (lf 14564368585)) (lf 9445854497302812360888)) (node (node (lf 1368227) (lf 927851487487967304) (lf 1368227) (lf 1368227)) (node (lf 1126002723126591642) (lf 1008919572671742028) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1925351) (lf 7674674290458467172394) (lf 1925351) (lf 1925351)) (lf 141304224555201)))) (node (node (node (node (lf 155655) (lf 3457291) (lf 155655) (lf 155655)) (node (lf 88859811120685952352403462) (lf 1135043458626453624) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12953575607) (lf 116008006680590) (lf 12953575607) (lf 12953575607)) (node (lf 7852564517) (lf 8707800044979138199594) (lf 7852564517) (lf 7852564517))) (node (node (lf 110511187370119) (lf 3260741) (lf 110511187370119) (lf 110511187370119)) (node (lf 33538393350181) (lf 6420178589958019465240) (lf 33538393350181) (lf 33538393350181)) (node (lf 114912455598217) (lf 8707601867903835865096) (lf 114912455598217) (lf 114912455598217)) (node (lf 59930564993069) (lf 1153029265336860732) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 44533509398543) (lf 3449251) (lf 44533509398543) (lf 44533509398543)) (node (lf 167129056133136) (lf 8264961087021922041886) (lf 167129056133136) (lf 167129056133136)) (node (lf 1728707) (lf 936826793187835918) (lf 1728707) (lf 1728707)) (lf 68727597867109)) (node (node (lf 119307280490633) (lf 107215270019116) (lf 119307280490633) (lf 119307280490633)) (node (lf 9076653868811560468630) (lf 900825490804768822) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810587) (lf 936838887815741476) (lf 1810587) (lf 1810587)) (lf 70926889558077))) (node (node (node (lf 1597587) (lf 3195173) (lf 1597587) (lf 1597587)) (node (lf 15637815463) (lf 9297870661063897497616) (lf 15637815463) (lf 15637815463)) (node (lf 1153027620231119024) (lf 950357389318963242) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7047274567) (lf 882802288551755824) (lf 7047274567) (lf 7047274567))) (node (node (lf 1400971) (lf 3539279) (lf 1400971) (lf 1400971)) (node (lf 34637904994347) (lf 864786796167675928) (lf 34637904994347) (lf 34637904994347)) (node (lf 59928551710789) (lf 8707655911099364409352) (lf 59928551710789) (lf 59928551710789)) (node (lf 13503516619794991923246) (lf 8560172060188781084734) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 10134659219) (lf 774708755769425936) (lf 10134659219) (lf 10134659219)) (node (lf 32439284424723) (lf 6715398563727063498796) (lf 32439284424723) (lf 32439284424723)) (node (lf 778329) (lf 747678906030800916) (lf 778329) (lf 778329)) (lf 16980549845)) (node (node (lf 10671579275) (lf 1008913531129298998) (lf 10671579275) (lf 10671579275)) (node (lf 1581241) (lf 1135009369000869946) (lf 1581241) (lf 1581241)) (node (lf 16980386013) (lf 9445795905419894161444) (lf 16980386013) (lf 16980386013)) (lf 1139548161054703836))) (node (node (node (lf 11074183301) (lf 3375405) (lf 11074183301) (lf 11074183301)) (node (lf 1044931881714614408) (lf 8264925050528321617936) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 117111478853765) (lf 127550328823868) (lf 117111478853765) (lf 117111478853765)) (node (lf 16712016103) (lf 8707908134668730171440) (lf 16712016103) (lf 16712016103))) (node (node (lf 25840603766799) (lf 3375457) (lf 25840603766799) (lf 25840603766799)) (node (lf 61027123585063) (lf 1116998270905679896) (lf 61027123585063) (lf 61027123585063)) (node (lf 131405666967695) (lf 1152996279987961864) (lf 131405666967695) (lf 131405666967695)) (lf 16040960177)) (node (node (lf 10268876933) (lf 878296495538143256) (lf 10268876933) (lf 10268876933)) (node (lf 12013838485) (lf 927847087897952300) (lf 12013838485) (lf 12013838485)) (node (lf 1777753) (lf 8707800032884510294036) (lf 1777753) (lf 1777753)) (lf 66528440295481)) (node (node (lf 104464276177038) (lf 113262785462350) (lf 104464276177038) (lf 104464276177038)) (node (lf 34638576115755) (lf 1135020368680943694) (lf 34638576115755) (lf 34638576115755)) (node (lf 843877) (lf 8707800042780114944038) (lf 843877) (lf 843877)) (lf 2105597))) (node (node (node (lf 11208417415) (lf 3211577) (lf 11208417415) (lf 11208417415)) (node (lf 102815948431499) (lf 8265042144118633463824) (lf 102815948431499) (lf 102815948431499)) (node (lf 44535120453701) (lf 639585917903945736) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449976939) (lf 1153022668267028536) (lf 7449976939) (lf 7449976939))) (node (node (lf 113810124955787) (lf 3244397) (lf 113810124955787) (lf 113810124955787)) (node (lf 131404458746027) (lf 6715389548831227346974) (lf 131404458746027) (lf 131404458746027)) (node (lf 53331750395921) (lf 9445795890026731372552) (lf 53331750395921) (lf 53331750395921)) (lf 17248690353)) (node (node (lf 10671546515) (lf 819744752982736926) (lf 10671546515) (lf 10671546515)) (node (lf 34638307680295) (lf 864793394713935918) (lf 34638307680295) (lf 34638307680295)) (node (lf 16711950553) (lf 9002776810074652622884) (lf 16711950553) (lf 16711950553)) (lf 9445854496202495295672)) (node (node (lf 1315075282931302404) (lf 113262784528460) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 1423205656064114732) (lf 9298276019115222040654) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 1990891) (lf 9445561721537805353002) (lf 1990891) (lf 1990891)) (lf 17248821441)))) (node (node (node (node (lf 1106053) (lf 3277077) (lf 1106053) (lf 1106053)) (node (lf 12282290311) (lf 684626313297985552) (lf 12282290311) (lf 12282290311)) (node (lf 105015911309471) (lf 1153037512614084622) (lf 105015911309471) (lf 105015911309471)) (node (lf 15638241477) (lf 9445777894319919530026) (lf 15638241477) (lf 15638241477))) (node (node (lf 10268778629) (lf 3408201) (lf 10268778629) (lf 10268778629)) (node (lf 11068532865974057410602) (lf 7600770210677578252312) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 7969930299079227113608) (lf 8707610875103090622472) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16980484331) (lf 1153035862406725692) (lf 16980484331) (lf 16980484331))) (node (node (lf 5436219409) (lf 3187075) (lf 5436219409) (lf 5436219409)) (node (lf 1450159) (lf 927847086958428190) (lf 1450159) (lf 1450159)) (node (lf 64327672045589) (lf 1152999578522845198) (lf 64327672045589) (lf 64327672045589)) (lf 13724936103172250566740)) (node (node (lf 972878684850667668) (lf 1008913530458210348) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 171531867463734) (lf 1008911881861857334) (lf 171531867463734) (lf 171531867463734)) (node (lf 2056395) (lf 1098968476816998436) (lf 2056395) (lf 2056395)) (lf 114852675792889672658419772))) (node (node (node (lf 2483101701) (lf 3326245) (lf 2483101701) (lf 2483101701)) (node (lf 12416589989) (lf 7379472327789397770256) (lf 12416589989) (lf 12416589989)) (node (lf 140750441873584) (lf 950367284923760682) (lf 140750441873584) (lf 140750441873584)) (node (lf 16040927463) (lf 1071953475719888944) (lf 16040927463) (lf 16040927463))) (node (node (lf 13624270987) (lf 3424597) (lf 13624270987) (lf 13624270987)) (node (lf 26941189316623) (lf 9297942723055982067736) (lf 26941189316623) (lf 26941189316623)) (node (lf 12249124497688531386436) (lf 7674647250169005228040) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1958119) (lf 9002947964452679057476) (lf 1958119) (lf 1958119))) (node (node (lf 1220629) (lf 878304191582781456) (lf 1220629) (lf 1220629)) (node (lf 11289920813158002606098) (lf 7822203208151649861676) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 103367511432038938879508502) (lf 8707628896098669903892) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 8121147447)) (node (node (lf 1269909) (lf 107214866579514) (lf 1269909) (lf 1269909)) (node (lf 2039993) (lf 954873085050912840) (lf 2039993) (lf 2039993)) (node (lf 2072797) (lf 792724797909237798) (lf 2072797) (lf 2072797)) (lf 17249001663))) (node (node (node (lf 1006706695) (lf 3211569) (lf 1006706695) (lf 1006706695)) (node (lf 1400875) (lf 864793392700669968) (lf 1400875) (lf 1400875)) (node (lf 8412670170696942895236) (lf 130856044576828) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638257865) (lf 9445795912016963928112) (lf 15638257865) (lf 15638257865))) (node (node (lf 81604190059559036492267526) (lf 3490145) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 97318524510351) (lf 9150485864056349065240) (lf 97318524510351) (lf 97318524510351)) (node (lf 1071971074416656526) (lf 7674728314962298044424) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 17248936145)) (node (node (lf 14295441557) (lf 105564056256536) (lf 14295441557) (lf 14295441557)) (node (lf 16443187365) (lf 1135012670757371948) (lf 16443187365) (lf 16443187365)) (node (lf 5973385241) (lf 6494001601647080685604) (lf 5973385241) (lf 5973385241)) (lf 70926621024313)) (node (node (lf 6509813777) (lf 123158188548192) (lf 6509813777) (lf 6509813777)) (node (lf 138001528610995) (lf 1117015865776078944) (lf 138001528610995) (lf 138001528610995)) (node (lf 942183) (lf 7010555475006696325162) (lf 942183) (lf 942183)) (lf 17249018049))) (node (node (node (lf 13745036271623) (lf 3522875) (lf 13745036271623) (lf 13745036271623)) (node (lf 6862972516324592599178) (lf 954842291477512208) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 57729796874309) (lf 9002650693891923230728) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040960235) (lf 8707908139066776682552) (lf 16040960235) (lf 16040960235))) (node (node (lf 6420178585566483398790) (lf 3244399) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 131403384938639) (lf 774706002426953758) (lf 131403384938639) (lf 131403384938639)) (node (lf 14027448521) (lf 6493992582353198022670) (lf 14027448521) (lf 14027448521)) (lf 1153052362329948336)) (node (node (lf 12282159239) (lf 107215269904414) (lf 12282159239) (lf 12282159239)) (node (lf 105015777091763) (lf 954868685796442158) (lf 105015777091763) (lf 105015777091763)) (node (lf 16711884953) (lf 792723698397610020) (lf 16711884953) (lf 16711884953)) (lf 8389615675)) (node (node (lf 10773348923200854310916) (lf 123158389325900) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1564735) (lf 116009886015530) (lf 1564735) (lf 1564735)) (node (lf 1990819) (lf 1044928579018129450) (lf 1990819) (lf 1990819)) (lf 3260675)))) (node (node (node (node (lf 1597573) (lf 3424537) (lf 1597573) (lf 1597573)) (node (lf 127005875298439) (lf 6346391609265000529936) (lf 127005875298439) (lf 127005875298439)) (node (lf 12819325087) (lf 1153037513016737812) (lf 12819325087) (lf 12819325087)) (node (lf 15906676901) (lf 9445831937515448074282) (lf 15906676901) (lf 15906676901))) (node (node (lf 13490069641) (lf 3391821) (lf 13490069641) (lf 13490069641)) (node (lf 130303739125925) (lf 9297870665461944008728) (lf 130303739125925) (lf 130303739125925)) (node (lf 8560262142083443753096) (lf 7231889363602151653384) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16980484269) (lf 1153049056546455612) (lf 16980484269) (lf 16980484269))) (node (node (lf 114908697059465) (lf 3416479) (lf 114908697059465) (lf 114908697059465)) (node (lf 12953460909) (lf 1135012669817847838) (lf 12953460909) (lf 12953460909)) (node (lf 102762974726248130400632852) (lf 8707800029585975410702) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16980549875)) (node (node (lf 1269787) (lf 105564794544174) (lf 1269787) (lf 1269787)) (node (lf 12416639129) (lf 105565599137850) (lf 12416639129) (lf 12416639129)) (node (lf 1810525) (lf 8560172045895129923620) (lf 1810525) (lf 1810525)) (lf 114852675792886373586534460))) (node (node (node (lf 4630814725) (lf 3260711) (lf 4630814725) (lf 4630814725)) (node (lf 15637880997) (lf 8264916043329066860560) (lf 15637880997) (lf 15637880997)) (node (lf 1663171) (lf 1071972721200316458) (lf 1663171) (lf 1663171)) (node (lf 15503777959) (lf 7674728336952530599984) (lf 15503777959) (lf 15503777959))) (node (node (lf 1417355) (lf 3359063) (lf 1417355) (lf 1417355)) (node (lf 61026184060943) (lf 837753098675372056) (lf 61026184060943) (lf 61026184060943)) (node (lf 61028331806735) (lf 9002839845076273135624) (lf 61028331806735) (lf 61028331806735)) (node (lf 1958063) (lf 9003074065242245660740) (lf 1958063) (lf 1958063))) (node (node (lf 10182981044251920580612) (lf 927848735286345744) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 16308953267) (lf 8264961094718503436332) (lf 16308953267) (lf 16308953267)) (node (lf 1777815) (lf 828743699323617300) (lf 1777815) (lf 1777815)) (lf 16712130791)) (node (node (lf 4228112411) (lf 1135014320964337722) (lf 4228112411) (lf 4228112411)) (node (lf 136902151184537) (lf 113262583201868) (lf 136902151184537) (lf 136902151184537)) (node (lf 1843297) (lf 882796790993616934) (lf 1843297) (lf 1843297)) (lf 140754267586798))) (node (node (node (lf 4765048839) (lf 3326257) (lf 4765048839) (lf 4765048839)) (node (lf 90067113590792198824411146) (lf 927847086018904080) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13893181639) (lf 140746079068220) (lf 13893181639) (lf 13893181639)) (node (lf 136904835899593) (lf 8707746006181656166450) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 113809185431691) (lf 3342691) (lf 113809185431691) (lf 113809185431691)) (node (lf 131403519221927) (lf 9150512885654113337368) (lf 131403519221927) (lf 131403519221927)) (node (lf 44535523156041) (lf 8560226073697495678984) (lf 44535523156041) (lf 44535523156041)) (lf 15906709713)) (node (node (lf 14295408773) (lf 107212584878104) (lf 14295408773) (lf 14295408773)) (node (lf 134152768077988) (lf 1116987273641558060) (lf 134152768077988) (lf 134152768077988)) (node (lf 8120901705) (lf 6789167521225479897124) (lf 8120901705) (lf 8120901705)) (lf 113643749955258445145505848)) (node (node (lf 319523) (lf 136352529645688) (lf 319523) (lf 319523)) (node (lf 855786745484361882) (lf 1117002666804346952) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1925349) (lf 8707655929791062081578) (lf 1925349) (lf 1925349)) (lf 17249050873))) (node (node (node (lf 9740205138888510980100) (lf 3277117) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8633913991695749628042) (lf 9150512881256066826256) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 99135754527527676485877828) (lf 8707529810309797806088) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16846282987) (lf 1062953972912341052) (lf 16846282987) (lf 16846282987))) (node (node (lf 7600842271574581174406) (lf 3178869) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 8781442908838841073806) (lf 9297933719155262193694) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 15101206729) (lf 8707610878401625505806) (lf 15101206729) (lf 15101206729)) (lf 7852679219)) (node (node (lf 1677893641) (lf 954870333990141982) (lf 1677893641) (lf 1677893641)) (node (lf 100617327796375) (lf 1008901980485681198) (lf 100617327796375) (lf 100617327796375)) (node (lf 1007709) (lf 8560081973902582349860) (lf 1007709) (lf 1007709)) (lf 16980598971)) (node (node (lf 1876133) (lf 1008919579315667022) (lf 1876133) (lf 1876133)) (node (lf 34638307647519) (lf 950373879711924232) (lf 34638307647519) (lf 34638307647519)) (node (lf 7315726437) (lf 1153014971685634090) (lf 7315726437) (lf 7315726437)) (lf 3350935))))) (node (node (node (node (node (lf 155653) (lf 3260681) (lf 155653) (lf 155653)) (node (lf 10847144912193109418018) (lf 1135023667417153620) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 12953575611) (lf 950352989393338382) (lf 12953575611) (lf 12953575611)) (node (lf 7315693637) (lf 8707746001783609655338) (lf 7315693637) (lf 7315693637))) (node (node (lf 9731907719) (lf 3547567) (lf 9731907719) (lf 9731907719)) (node (lf 33538124898341) (lf 9150593946049359642640) (lf 33538124898341) (lf 33538124898341)) (node (lf 128106595147973) (lf 7231862342004387381256) (lf 128106595147973) (lf 128106595147973)) (node (lf 9224444023324234301610) (lf 1062957271447273532) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 44531361898505) (lf 3375481) (lf 44531361898505) (lf 44531361898505)) (node (lf 1369121227842879504) (lf 9150368773764572102686) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1728595) (lf 828740400788733966) (lf 1728595) (lf 1728595)) (lf 9224480056519836713138)) (node (node (lf 84628054252196339615170568) (lf 878301994438541356) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 9076653869361651925142) (lf 864793395250806838) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1810643) (lf 8707691955289546227748) (lf 1810643) (lf 1810643)) (lf 16846250171))) (node (node (node (lf 1204363) (lf 3522847) (lf 1204363) (lf 1204363)) (node (lf 15637733541) (lf 7822131135164449013776) (lf 15637733541) (lf 15637733541)) (node (lf 7084410014100092207262) (lf 950352991003951142) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1892455) (lf 7674674293757002055728) (lf 1892455) (lf 1892455))) (node (node (lf 9814001136677396004875) (lf 3408207) (lf 9814001136677396004875) (lf 9814001136677396004875)) (node (lf 1062946280693907620) (lf 8264916047727113371672) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1053955576127045770) (lf 7231916385199915925512) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 13503516619794991923246) (lf 1153052355081388092) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1204243) (lf 3383707) (lf 1204243) (lf 1204243)) (node (lf 1450129) (lf 9150512888952648220702) (lf 1450129) (lf 1450129)) (node (lf 8117540287063797563540) (lf 6272631656766815633428) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 16712114389)) (node (node (lf 1269899) (lf 107214598144054) (lf 1269899) (lf 1269899)) (node (lf 12416639129) (lf 1135012671696896058) (lf 12416639129) (lf 12416639129)) (node (lf 8389369941) (lf 8707908128071660404772) (lf 8389369941) (lf 8389369941)) (lf 1153060609606975724))) (node (node (node (lf 1220741) (lf 3244331) (lf 1220741) (lf 1220741)) (node (lf 15637880969) (lf 783705505100316688) (lf 15637880969) (lf 15637880969)) (node (lf 97926681115941660810297348) (lf 116010422599730) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 13282196222757368004680) (lf 8560226095687728234544) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 1171471) (lf 3391835) (lf 1171471) (lf 1171471)) (node (lf 61027123585067) (lf 927847086555775000) (lf 61027123585067) (lf 61027123585067)) (node (lf 100949364644899552838074382) (lf 1062924286098374664) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16040960233) (lf 9445795942803289505896) (lf 16040960233) (lf 16040960233))) (node (node (lf 1220755) (lf 1135014318145765392) (lf 1220755) (lf 1220755)) (node (lf 12416606373) (lf 9150422824656682041388) (lf 12416606373) (lf 12416606373)) (node (lf 1630359) (lf 1153002877057728532) (lf 1630359) (lf 1630359)) (lf 2023607)) (node (node (lf 87421510402190) (lf 12886237260) (lf 87421510402190) (lf 87421510402190)) (node (lf 33539064487979) (lf 954876383585796174) (lf 33539064487979) (lf 33539064487979)) (node (lf 140752589652184) (lf 1098969576328626214) (lf 140752589652184) (lf 140752589652184)) (lf 2105473))) (node (node (node (lf 10134610055) (lf 3359031) (lf 10134610055) (lf 10134610055)) (node (lf 102816082665643) (lf 900799095412162576) (lf 102816082665643) (lf 102816082665643)) (node (lf 15503777927) (lf 1062965524495695952) (lf 15503777927) (lf 15503777927)) (node (lf 1908937) (lf 1062950674377441336) (lf 1908937) (lf 1908937))) (node (node (lf 113810124972175) (lf 3342697) (lf 113810124972175) (lf 113810124972175)) (node (lf 96218744414351) (lf 9298167903037351002136) (lf 96218744414351) (lf 96218744414351)) (node (lf 53331750412305) (lf 8707908112678497615880) (lf 53331750412305) (lf 53331750412305)) (lf 17248886993)) (node (node (lf 10671562903) (lf 1135014318682636312) (lf 10671562903) (lf 10671562903)) (node (lf 34638441930803) (lf 9298167914032467279916) (lf 34638441930803) (lf 34638441930803)) (node (lf 16711885013) (lf 8560054952304818077732) (lf 16711885013) (lf 16711885013)) (lf 9445854497302812229816)) (node (node (lf 1400995) (lf 1008916278633300040) (lf 1400995) (lf 1400995)) (node (lf 9224227823600260169882) (lf 1008922871206674508) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990887) (lf 8560118005998136262698) (lf 1990887) (lf 1990887)) (lf 17249018081)))) (node (node (node (node (lf 548871) (lf 3293455) (lf 548871) (lf 548871)) (node (lf 12282355879) (lf 6346364587667236257808) (lf 12282355879) (lf 12282355879)) (node (lf 106115691307167) (lf 1062965520066510862) (lf 106115691307167) (lf 106115691307167)) (node (lf 6778560549) (lf 9445669807928862441514) (lf 6778560549) (lf 6778560549))) (node (node (lf 13490004103) (lf 3293509) (lf 13490004103) (lf 13490004103)) (node (lf 59926672416805) (lf 864778000074522648) (lf 59926672416805) (lf 59926672416805)) (node (lf 128106595131529) (lf 6494001586253917896712) (lf 128106595131529) (lf 128106595131529)) (node (lf 68726792233005) (lf 1044949469739221052) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 3288473609) (lf 3473785) (lf 3288473609) (lf 3288473609)) (node (lf 167129056116752) (lf 864793393640194078) (lf 167129056116752) (lf 167129056116752)) (node (lf 1990867) (lf 1044913185855340558) (lf 1990867) (lf 1990867)) (lf 68727597867093)) (node (node (lf 119309428007061) (lf 954857689941966892) (lf 119309428007061) (lf 119309428007061)) (node (lf 1515577) (lf 105565330702390) (lf 1515577) (lf 1515577)) (node (lf 1728715) (lf 1044925280483246116) (lf 1728715) (lf 1728715)) (lf 70926889492541))) (node (node (node (lf 7158066364012550996100) (lf 3227941) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12416508041) (lf 6420241635954756255760) (lf 12416508041) (lf 12416508041)) (node (lf 140750441922744) (lf 950360687853895722) (lf 140750441922744) (lf 140750441922744)) (node (lf 7047274535) (lf 936845484885508144) (lf 7047274535) (lf 7047274535))) (node (node (lf 1663115) (lf 3244369) (lf 1663115) (lf 1663115)) (node (lf 26941189349391) (lf 783709903146827800) (lf 26941189349391) (lf 26941189349391)) (node (lf 59928820162629) (lf 8781442887394336833544) (lf 59928820162629) (lf 59928820162629)) (node (lf 1958123) (lf 8707746012778725933118) (lf 1958123) (lf 1958123))) (node (node (lf 12013707411) (lf 878296495001272336) (lf 12013707411) (lf 12013707411)) (node (lf 63225878470707) (lf 864786797509853228) (lf 63225878470707) (lf 63225878470707)) (node (lf 680007) (lf 6494019607249497178132) (lf 680007) (lf 680007)) (lf 16443547861)) (node (node (lf 12550660251) (lf 105565599850554) (lf 12550660251) (lf 12550660251)) (node (lf 12953526425) (lf 9298113878533520130106) (lf 12953526425) (lf 12953526425)) (node (lf 1843421) (lf 765703200144965670) (lf 1843421) (lf 1843421)) (lf 1153060609204256988))) (node (node (node (lf 13221666949) (lf 3457325) (lf 13221666949) (lf 13221666949)) (node (lf 1044936279761125512) (lf 9150368766067990708240) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 1026937276696404162) (lf 127557509644348) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1908967) (lf 9003056039848619868208) (lf 1908967) (lf 1908967))) (node (node (lf 43432789811215) (lf 3408225) (lf 43432789811215) (lf 43432789811215)) (node (lf 61026049777679) (lf 1135012669415194648) (lf 61026049777679) (lf 61026049777679)) (node (lf 131405532717199) (lf 7231979435594699227144) (lf 131405532717199) (lf 131405532717199)) (lf 17248936169)) (node (node (lf 1253525) (lf 878297595049787416) (lf 1253525) (lf 1253525)) (node (lf 16443138213) (lf 954868685662224428) (lf 16443138213) (lf 16443138213)) (node (lf 6510288981) (lf 8707908119275567382548) (lf 6510288981) (lf 6510288981)) (lf 70926621122665)) (node (node (lf 855771350710796430) (lf 116561118781524) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 94905178124558541550665754) (lf 1008922877649223764) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 876645) (lf 8781713119864653971494) (lf 876645) (lf 876645)) (lf 17249050849))) (node (node (node (lf 13356032135) (lf 3277113) (lf 13356032135) (lf 13356032135)) (node (lf 129205167038635) (lf 9150485859658302554128) (lf 129205167038635) (lf 129205167038635)) (node (lf 57729259987013) (lf 7010402333927667777544) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315742763) (lf 7674728341350577111096) (lf 7315742763) (lf 7315742763))) (node (node (lf 96217938911367) (lf 3342701) (lf 96217938911367) (lf 96217938911367)) (node (lf 131403384971407) (lf 6862963501421172195358) (lf 131403384971407) (lf 131403384971407)) (node (lf 53331750363153) (lf 9445831918823750402056) (lf 53331750363153) (lf 53331750363153)) (lf 1153052362330144976)) (node (node (lf 12282159251) (lf 878301993499017246) (lf 12282159251) (lf 12282159251)) (node (lf 93696104730989123407855638) (lf 900825490267897902) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101272217) (lf 9445498667844487168036) (lf 15101272217) (lf 15101272217)) (lf 2056315)) (node (node (lf 1315106069726666786) (lf 116559171977292) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 173731159187514) (lf 9150593983432754987092) (lf 173731159187514) (lf 173731159187514)) (node (lf 1925315) (lf 855777391849996330) (lf 1925315) (lf 1925315)) (lf 3187075)))) (node (node (node (node (lf 1138821) (lf 3293461) (lf 1138821) (lf 1138821)) (node (lf 15503646887) (lf 7822104113566684741648) (lf 15503646887) (lf 15503646887)) (node (lf 12819325111) (lf 950352989795991572) (lf 12819325111) (lf 12819325111)) (node (lf 15638241445) (lf 8781713122063677227050) (lf 15638241445) (lf 15638241445))) (node (node (lf 110511187370117) (lf 3424585) (lf 110511187370117) (lf 110511187370117)) (node (lf 11879686315) (lf 7822131139562495524888) (lf 11879686315) (lf 11879686315)) (node (lf 8560226109437932765320) (lf 6494019600652427411464) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906726061) (lf 1062977062656868412) (lf 15906726061) (lf 15906726061))) (node (node (lf 9731956873) (lf 3219847) (lf 9731956873) (lf 9731956873)) (node (lf 106114751783057) (lf 954868684722700318) (lf 106114751783057) (lf 106114751783057)) (node (lf 64327135043605) (lf 7674728318260832927758) (lf 64327135043605) (lf 64327135043605)) (lf 139104933028083)) (node (node (lf 7969822186296669536392) (lf 1116999921515298860) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 171531867463704) (lf 1135012671428460598) (lf 171531867463704) (lf 171531867463704)) (node (lf 1663131) (lf 1153011673150750756) (lf 1663131) (lf 1663131)) (lf 114852675792889672658288700))) (node (node (node (lf 4630585349) (lf 3162407) (lf 4630585349) (lf 4630585349)) (node (lf 11879620745) (lf 774698305845559312) (lf 11879620745) (lf 11879620745)) (node (lf 565315) (lf 950373881993625642) (lf 565315) (lf 565315)) (node (lf 15638257831) (lf 1098975073886765104) (lf 15638257831) (lf 15638257831))) (node (node (lf 11476885643) (lf 3473749) (lf 11476885643) (lf 11476885643)) (node (lf 61026184060967) (lf 864791194214252568) (lf 61026184060967) (lf 61026184060967)) (node (lf 12249124504285802504266) (lf 828737102253850632) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 16040911055) (lf 9445669822222513602628) (lf 16040911055) (lf 16040911055))) (node (node (lf 46730922074131) (lf 105564056190992) (lf 46730922074131) (lf 46730922074131)) (node (lf 11289920815357025861650) (lf 9150368781461153497132) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1777875) (lf 792714902304587796) (lf 1777875) (lf 1777875)) (lf 7986798647)) (node (node (lf 1810581) (lf 954870335869190202) (lf 1810581) (lf 1810581)) (node (lf 16711622809) (lf 1008916280579457096) (lf 16711622809) (lf 16711622809)) (node (lf 794719) (lf 7231916401692590342182) (lf 794719) (lf 794719)) (lf 17248936127))) (node (node (node (lf 2617319431) (lf 3244337) (lf 2617319431) (lf 2617319431)) (node (lf 32438747504683) (lf 7822257235954015617040) (lf 32438747504683) (lf 32438747504683)) (node (lf 1026937276495052932) (lf 134154579509308) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16712016101) (lf 9445831940813982957616) (lf 16712016101) (lf 16712016101))) (node (node (lf 81605370723245044590043142) (lf 3514795) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 131403519221931) (lf 927825091357147160) (lf 131403519221931) (lf 131403519221931)) (node (lf 1071971074416623758) (lf 8707745983091911983112) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 17248936113)) (node (node (lf 1220741) (lf 107215269855256) (lf 1220741) (lf 1220741)) (node (lf 16443187349) (lf 900814488574951468) (lf 16443187349) (lf 16443187349)) (node (lf 6510288969) (lf 747687702123823140) (lf 6510288969) (lf 6510288969)) (lf 113643749955258445950943320)) (node (node (lf 6509764625) (lf 123158187999299) (lf 6509764625) (lf 6509764625)) (node (lf 105015911211163) (lf 1135030264285593696) (lf 105015911211163) (lf 105015911211163)) (node (lf 942187) (lf 7231916403891613597738) (lf 942187) (lf 942187)) (lf 2105569))) (node (node (node (lf 13745036271621) (lf 3178813) (lf 13745036271621) (lf 13745036271621)) (node (lf 8633913991695816810658) (lf 1008885487811264528) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 44535120437257) (lf 6272559592575707807752) (lf 44535120437257) (lf 44535120437257)) (node (lf 16846266603) (lf 9003074058645175894072) (lf 16846266603) (lf 16846266603))) (node (node (lf 7600770206283894702214) (lf 3285391) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 131404458745999) (lf 7822194193255813709854) (lf 131404458745999) (lf 131404458745999)) (node (lf 114912858284177) (lf 738668408241160206) (lf 114912858284177) (lf 114912858284177)) (lf 1153052362061512880)) (node (node (lf 1253401) (lf 900827138461597726) (lf 1253401) (lf 1253401)) (node (lf 101717107957927) (lf 1008911881324986414) (lf 101717107957927) (lf 101717107957927)) (node (lf 9150593986187708924056) (lf 7010555471708161441828) (lf 9150593986187708924056) (lf 9150593986187708924056)) (lf 2072827)) (node (node (lf 1417381) (lf 136352529055820) (lf 1417381) (lf 1417381)) (node (lf 34638576148527) (lf 950352988990685192) (lf 34638576148527) (lf 34638576148527)) (node (lf 1597603) (lf 1062942977796046890) (lf 1597603) (lf 1597603)) (lf 3285391)))) (node (node (node (node (lf 1138823) (lf 3522841) (lf 1138823) (lf 1138823)) (node (lf 8486322024707295297670) (lf 864777999537651728) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 105015642808479) (lf 950352990869733412) (lf 105015642808479) (lf 105015642808479)) (node (lf 16443547845) (lf 801737494722134064) (lf 16443547845) (lf 16443547845))) (node (node (lf 13490135177) (lf 3440973) (lf 13490135177) (lf 13490135177)) (node (lf 15906218155) (lf 6862963498122637312024) (lf 15906218155) (lf 15906218155)) (node (lf 1663051) (lf 7674611221371986198536) (lf 1663051) (lf 1663051)) (node (lf 1135037413930598572) (lf 1071986461069115452) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 11879456905) (lf 3441021) (lf 11879456905) (lf 11879456905)) (node (lf 1450157) (lf 927828389892030494) (lf 1450157) (lf 1450157)) (node (lf 102762974708232082422267924) (lf 9445669792535699652622) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 16443662549)) (node (node (lf 3959676955) (lf 107215270035502) (lf 3959676955) (lf 3959676955)) (node (lf 16711622839) (lf 927847088837476410) (lf 16711622839) (lf 16711622839)) (node (lf 6510321749) (lf 8707745998485074772004) (lf 6510321749) (lf 6510321749)) (lf 139105067245805))) (node (node (node (lf 1122437) (lf 3309863) (lf 1122437) (lf 1122437)) (node (lf 15637717129) (lf 9150359758868735950864) (lf 15637717129) (lf 15637717129)) (node (lf 1613893) (lf 1098994318964588586) (lf 1613893) (lf 1613893)) (node (lf 9076870068535266164902) (lf 8560172052492199690288) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1187973) (lf 3408215) (lf 1187973) (lf 1187973)) (node (lf 34637770743847) (lf 8264979098121896673304) (lf 34637770743847) (lf 34637770743847)) (node (lf 100949364644900102929465414) (lf 9445561702846107680776) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16040714415) (lf 9445795923012080205892) (lf 16040714415) (lf 16040714415))) (node (node (lf 1243039678052057092) (lf 954852740864573456) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 12550824083) (lf 9150404810258172526636) (lf 12550824083) (lf 12550824083)) (node (lf 1728711) (lf 8707691946493453205524) (lf 1728711) (lf 1728711)) (lf 16712130743)) (node (node (lf 4228112399) (lf 109964048269347) (lf 4228112399) (lf 4228112399)) (node (lf 16711622809) (lf 116561118134348) (lf 16711622809) (lf 16711622809)) (node (lf 8657838161) (lf 936839987327369254) (lf 8657838161) (lf 8657838161)) (lf 140754267586750))) (node (node (node (lf 9597689991) (lf 3162419) (lf 9597689991) (lf 9597689991)) (node (lf 90068884532267570048622626) (lf 954868683783176208) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 15503794375) (lf 1062953972912513086) (lf 15503794375) (lf 15503794375)) (node (lf 16712016101) (lf 855785088431390776) (lf 16712016101) (lf 16712016101))) (node (node (lf 87420906365063) (lf 3178857) (lf 87420906365063) (lf 87420906365063)) (node (lf 105015240155279) (lf 8265096191712208519192) (lf 105015240155279) (lf 105015240155279)) (node (lf 53331750412365) (lf 8707800026287440527368) (lf 53331750412365) (lf 53331750412365)) (lf 15906709681)) (node (node (lf 2080579607) (lf 927848735823216664) (lf 2080579607) (lf 2080579607)) (node (lf 134152768077972) (lf 1135001672419475500) (lf 134152768077972) (lf 134152768077972)) (node (lf 5973286937) (lf 765702100633337892) (lf 5973286937) (lf 5973286937)) (lf 141303956283625)) (node (node (lf 352291) (lf 138551351337084) (lf 352291) (lf 352291)) (node (lf 1126004372998078634) (lf 1135017065582264392) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1990885) (lf 9002803834970951778346) (lf 1990885) (lf 1990885)) (lf 141304224751841))) (node (node (node (lf 9740205143286557491204) (lf 3162431) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1417261) (lf 9298086833846011674640) (lf 1417261) (lf 1417261)) (node (lf 99135164195684672269221896) (lf 9445399573259522048008) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16040943819) (lf 1071961172301299772) (lf 16040943819) (lf 16040943819))) (node (node (lf 7600842271574514024582) (lf 3195253) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 8781505959783715651726) (lf 864786796570329118) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 123709085524113) (lf 765690006005432334) (lf 123709085524113) (lf 123709085524113)) (lf 16577896691)) (node (node (lf 3825410069) (lf 1008913529518686238) (lf 3825410069) (lf 3825410069)) (node (lf 105015642742935) (lf 8265069182209072152622) (lf 105015642742935) (lf 105015642742935)) (node (lf 679963) (lf 8707655926492527198244) (lf 679963) (lf 679963)) (lf 2056435)) (node (node (lf 11611185285) (lf 1117005970372755534) (lf 11611185285) (lf 11611185285)) (node (lf 11732412989545260630046) (lf 936823495659749384) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 7852597349) (lf 8707718980185845383210) (lf 7852597349) (lf 7852597349)) (lf 3547567))))) (node (node (node (node (node (lf 286725) (lf 3293449) (lf 286725) (lf 286725)) (node (lf 10847144907794593103878) (lf 1117015865977405536) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 106115691372719) (lf 792711605313208334) (lf 106115691372719) (lf 106115691372719)) (node (lf 7315693605) (lf 9445615764733333897258) (lf 7315693605) (lf 7315693605))) (node (node (lf 110510650499207) (lf 3195205) (lf 110510650499207) (lf 110510650499207)) (node (lf 59926403964965) (lf 9298167898639304491024) (lf 59926403964965) (lf 59926403964965)) (node (lf 114912455614601) (lf 7674584199774221926408) (lf 114912455614601) (lf 114912455614601)) (node (lf 1941613) (lf 1071964470836232252) (lf 1941613) (lf 1941613))) (node (node (lf 3288473615) (lf 3408249) (lf 3288473615) (lf 3288473615)) (node (lf 167129056133164) (lf 9297942726354516951070) (lf 167129056133164) (lf 167129056133164)) (node (lf 696403) (lf 855761998687207438) (lf 696403) (lf 696403)) (lf 2007157)) (node (node (lf 101715094462601) (lf 878304193461829676) (lf 101715094462601) (lf 101715094462601)) (node (lf 9076626847213796245654) (lf 9150422830154240180278) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1810635) (lf 855774093315112996) (lf 1810635) (lf 1810635)) (lf 2072701))) (node (node (node (lf 1335435) (lf 3277089) (lf 1335435) (lf 1335435)) (node (lf 12416589991) (lf 8264852992934283558928) (lf 12416589991) (lf 12416589991)) (node (lf 106115691389105) (lf 116009617293350) (lf 106115691389105) (lf 106115691389105)) (node (lf 7449944167) (lf 8707691961886615994416) (lf 7449944167) (lf 7449944167))) (node (node (lf 1171595) (lf 3440975) (lf 1171595) (lf 1171595)) (node (lf 1433647) (lf 9150359763266782461976) (lf 1433647) (lf 1433647)) (node (lf 44535388921925) (lf 7674638242969750470664) (lf 44535388921925) (lf 44535388921925)) (node (lf 1648378493627121710) (lf 1153055653616320572) (lf 1648378493627121710) (lf 1648378493627121710))) (node (node (lf 1543675923) (lf 878285499884830736) (lf 1543675923) (lf 1543675923)) (node (lf 12953460881) (lf 9298086841542593069086) (lf 12953460881) (lf 12953460881)) (node (lf 9003002018649834406036) (lf 6493992585651732906004) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 139104664461525)) (node (node (lf 1532059) (lf 927848737836482614) (lf 1532059) (lf 1532059)) (node (lf 16711622839) (lf 9298059835337991585850) (lf 16711622839) (lf 16711622839)) (node (lf 8389369933) (lf 8781713118765142343716) (lf 8389369933) (lf 8389369933)) (lf 1153060609606975708))) (node (node (node (lf 1351813) (lf 3260715) (lf 1351813) (lf 1351813)) (node (lf 828759099600830600) (lf 7600842263873569800208) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 97926681115943859833552900) (lf 116010825252920) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1621361843598311496) (lf 8707800048277673082928) (lf 1621361843598311496) (lf 1621361843598311496))) (node (node (lf 17043571204107) (lf 3490139) (lf 17043571204107) (lf 17043571204107)) (node (lf 61026049810447) (lf 954868684320047128) (lf 61026049810447) (lf 61026049810447)) (node (lf 131405666967755) (lf 1071931485487333384) (lf 131405666967755) (lf 131405666967755)) (node (lf 17248936173) (lf 9445831973799331790956) (lf 17248936173) (lf 17248936173))) (node (node (lf 14295408787) (lf 878288798956634136) (lf 14295408787) (lf 14295408787)) (node (lf 12416606357) (lf 900825490133680172) (lf 12416606357) (lf 12416606357)) (node (lf 2023575) (lf 7674728321559367811092) (lf 2023575) (lf 2023575)) (lf 2039929)) (node (node (lf 104464276209814) (lf 13087801420) (lf 104464276209814) (lf 104464276209814)) (node (lf 33539064422427) (lf 1008919579114340430) (lf 33539064422427) (lf 33539064422427)) (node (lf 140752589652176) (lf 1153012772662378534) (lf 140752589652176) (lf 140752589652176)) (lf 70926889590881))) (node (node (node (lf 11208351879) (lf 3408183) (lf 11208351879) (lf 11208351879)) (node (lf 96218878664843) (lf 7600959357463881646096) (lf 96218878664843) (lf 96218878664843)) (node (lf 8486430125394151096454) (lf 1099008065611399276) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16712016073) (lf 1071957873766400056) (lf 16712016073) (lf 16712016073))) (node (node (lf 113811198713999) (lf 3178861) (lf 113811198713999) (lf 113811198713999)) (node (lf 131403384971431) (lf 9298275989428408090648) (lf 131403384971431) (lf 131403384971431)) (node (lf 53331750395977) (lf 8781713103371979554824) (lf 53331750395977) (lf 53331750395977)) (lf 17248886961)) (node (node (lf 10268893319) (lf 878296495940796446) (lf 10268893319) (lf 10268893319)) (node (lf 31339772796967) (lf 9298276000423524368428) (lf 31339772796967) (lf 31339772796967)) (node (lf 14564368537) (lf 8707628904894762926116) (lf 14564368537) (lf 14564368537)) (lf 9187586568371679461560)) (node (node (lf 1466531) (lf 1008916280780783688) (lf 1466531) (lf 1466531)) (node (lf 68723570860077) (lf 1117009263874179148) (lf 68723570860077) (lf 68723570860077)) (node (lf 1892547) (lf 8707691958588081111082) (lf 1892547) (lf 1892547)) (lf 17249018049)))) (node (node (node (node (lf 155659) (lf 3178773) (lf 155659) (lf 155659)) (node (lf 11745419399) (lf 864774701002719248) (lf 11745419399) (lf 11745419399)) (node (lf 12953575599) (lf 1071972719321268238) (lf 12953575599) (lf 12953575599)) (node (lf 15906709733) (lf 8707908131370195288106) (lf 15906709733) (lf 15906709733))) (node (node (lf 84122371432581) (lf 3342661) (lf 84122371432581) (lf 84122371432581)) (node (lf 59927477755949) (lf 7379409281792660979736) (lf 59927477755949) (lf 59927477755949)) (node (lf 128107132035209) (lf 747672308961034248) (lf 128107132035209) (lf 128107132035209)) (node (lf 13429788191944845590572) (lf 1062963868517138492) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 5435957257) (lf 3506553) (lf 5435957257) (lf 5435957257)) (node (lf 12953460911) (lf 900825489194156062) (lf 12953460911) (lf 12953460911)) (node (lf 1728659) (lf 1062927584633257998) (lf 1728659) (lf 1728659)) (lf 13724936103172250681444)) (node (node (lf 828746454143238280) (lf 954870334929666092) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 66524279136281) (lf 927847088569040950) (lf 66524279136281) (lf 66524279136281)) (node (lf 2056403) (lf 1062939679261163556) (lf 2056403) (lf 2056403)) (lf 68727329366077))) (node (node (node (lf 1089541) (lf 3260709) (lf 1089541) (lf 1089541)) (node (lf 15637880999) (lf 6715389541134645952528) (lf 15637880999) (lf 15637880999)) (node (lf 140750441922736) (lf 116009885728810) (lf 140750441922736) (lf 140750441922736)) (node (lf 7449927719) (lf 1044931877553012784) (lf 7449927719) (lf 7449927719))) (node (node (lf 10403045515) (lf 3375445) (lf 10403045515) (lf 10403045515)) (node (lf 61026184060971) (lf 7600842268271616311320) (lf 61026184060971) (lf 61026184060971)) (node (lf 100344827939109294114947140) (lf 9002803816279254106120) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040943823) (lf 8560226103384309628990) (lf 16040943823) (lf 16040943823))) (node (node (lf 12013723795) (lf 878297594512916496) (lf 12013723795) (lf 12013723795)) (node (lf 11289668611578869858322) (lf 7379481350381815316524) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 974931) (lf 6789167512429386874900) (lf 974931) (lf 974931)) (lf 9298276040563618513108)) (node (node (lf 12550627475) (lf 107215270133818) (lf 12550627475) (lf 12550627475)) (node (lf 16711688377) (lf 109964048302152) (lf 16711688377) (lf 16711688377)) (node (lf 16980353237) (lf 7231889380094826070054) (lf 16980353237) (lf 16980353237)) (lf 17249034479))) (node (node (node (lf 13221798021) (lf 3506477) (lf 13221798021) (lf 13221798021)) (node (lf 1044936280432230536) (lf 9297942718657935556624) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 954873085387358340) (lf 129749620514876) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 136904835915977) (lf 8781713125362212110384) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 43433863553039) (lf 3440993) (lf 43433863553039) (lf 43433863553039)) (node (lf 97318524510375) (lf 900803493458673688) (lf 97318524510375) (lf 97318524510375)) (node (lf 1071971074416656582) (lf 7674701293364533772296) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 16040927441)) (node (node (lf 14295441557) (lf 878301993096364056) (lf 14295441557) (lf 14295441557)) (node (lf 16443138197) (lf 1008911881190768684) (lf 16443138197) (lf 16443138197)) (node (lf 5973385289) (lf 9003074038853966594068) (lf 5973385289) (lf 5973385289)) (lf 70926621122617)) (node (node (lf 2080579601) (lf 116561320345684) (lf 2080579601) (lf 2080579601)) (node (lf 94905178124558541550600218) (lf 1117009268706312276) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 942181) (lf 6789194546121779052586) (lf 942181) (lf 942181)) (lf 17249050817))) (node (node (node (lf 7305658333200028598407) (lf 3359035) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 102816082649227) (lf 9298059812248247402512) (lf 102816082649227) (lf 102816082649227)) (node (lf 40136939708425) (lf 7231763262812585050120) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449960491) (lf 8707746009480191049784) (lf 7449960491) (lf 7449960491))) (node (node (lf 113810124955783) (lf 3162479) (lf 113810124955783) (lf 113810124955783)) (node (lf 105015105872015) (lf 864785697058684958) (lf 105015105872015) (lf 105015105872015)) (node (lf 12396576851988690042896) (lf 6125057700878335901710) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 1153052362330144944)) (node (node (lf 10671546503) (lf 878304192522305566) (lf 10671546503) (lf 10671546503)) (node (lf 93696104703966975552176150) (lf 105564793831470) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 16711885001) (lf 6567833613938326896676) (lf 16711885001) (lf 16711885001)) (lf 8389615731)) (node (node (lf 10773348923200854310916) (lf 116561319460940) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1423205656064114732) (lf 9298276022413756923988) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 1925283) (lf 882798990016872490) (lf 1925283) (lf 1925283)) (lf 3219847)))) (node (node (node (node (lf 1204357) (lf 3375385) (lf 1204357) (lf 1204357)) (node (lf 100617059360903) (lf 8264825971336519286800) (lf 100617059360903) (lf 100617059360903)) (node (lf 105015911243935) (lf 116008409333780) (lf 105015911243935) (lf 105015911243935)) (node (lf 16443613413) (lf 9003074050948594499626) (lf 16443613413) (lf 16443613413))) (node (node (lf 10268844169) (lf 3457353) (lf 10268844169) (lf 10268844169)) (node (lf 130304007577771) (lf 8264852997332330070040) (lf 130304007577771) (lf 130304007577771)) (node (lf 8560262138234951729288) (lf 6789167505832317108232) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16980484325) (lf 1071984262045827132) (lf 16980484325) (lf 16980484325))) (node (node (lf 11879456911) (lf 3375485) (lf 11879456911) (lf 11879456911)) (node (lf 12953460911) (lf 1008911880251244574) (lf 12953460911) (lf 12953460911)) (node (lf 102762974726248130400632900) (lf 8707745986390446866446) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 16712114419)) (node (node (lf 972878684850667656) (lf 1135001675037114412) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12953526455) (lf 1008906378532192310) (lf 12953526455) (lf 12953526455)) (node (lf 2056347) (lf 8707718976887310499876) (lf 2056347) (lf 2056347)) (lf 114852675792889672121417788))) (node (node (node (lf 2483200005) (lf 3211559) (lf 2483200005) (lf 2483200005)) (node (lf 15637815461) (lf 7600833256674315042832) (lf 15637815461) (lf 15637815461)) (node (lf 1614019) (lf 1044951123436044330) (lf 1614019) (lf 1614019)) (node (lf 16040911015) (lf 1153018270220517424) (lf 16040911015) (lf 16040911015))) (node (node (lf 13624500363) (lf 3490133) (lf 13624500363) (lf 13624500363)) (node (lf 34637904994319) (lf 819738700165857304) (lf 34637904994319) (lf 34637904994319)) (node (lf 12249124504285802504260) (lf 7674674271766769500168) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 16040911023) (lf 8707908145663846449220) (lf 16040911023) (lf 16040911023))) (node (node (lf 46730922074117) (lf 107215269789712) (lf 46730922074117) (lf 46730922074117)) (node (lf 12550856883) (lf 864791195556429868) (lf 12550856883) (lf 12550856883)) (node (lf 1777863) (lf 8560081965106489327636) (lf 1777863) (lf 1777863)) (lf 16712130803)) (node (node (lf 14765211796) (lf 1008913531397734458) (lf 14765211796) (lf 14765211796)) (node (lf 12953526425) (lf 1117002671636545608) (lf 12953526425) (lf 12953526425)) (node (lf 778319) (lf 8707655927592038826022) (lf 778319) (lf 778319)) (lf 16846282943))) (node (node (node (lf 2617368583) (lf 3260721) (lf 2617368583) (lf 2617368583)) (node (lf 58827831877675) (lf 900825488254631952) (lf 58827831877675) (lf 58827831877675)) (node (lf 1630279) (lf 140746078969916) (lf 1630279) (lf 1630279)) (node (lf 15638241481) (lf 1062947375842558002) (lf 15638241481) (lf 15638241481))) (node (node (lf 87420906365067) (lf 3162467) (lf 87420906365067) (lf 87420906365067)) (node (lf 105015240155303) (lf 954846689524023320) (lf 105015240155303) (lf 105015240155303)) (node (lf 1071970524325265550) (lf 9002893888271801679880) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 16040730801)) (node (node (lf 14295408773) (lf 900827138058944536) (lf 14295408773) (lf 14295408773)) (node (lf 16443023509) (lf 9150485875051465343020) (lf 16443023509) (lf 16443023509)) (node (lf 8120967257) (lf 8707610890496253411364) (lf 8120967257) (lf 8120967257)) (lf 113643749955258445950812216)) (node (node (lf 158336117096464) (lf 123158390112352) (lf 158336117096464) (lf 158336117096464)) (node (lf 138001528610987) (lf 1135043458425127032) (lf 138001528610987) (lf 138001528610987)) (node (lf 106994141370981130044981282) (lf 7674638261661448142890) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 2105537))) (node (node (node (lf 40133852274697) (lf 3195197) (lf 40133852274697) (lf 40133852274697)) (node (lf 8633859947400709554314) (lf 7822347307946563190800) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729259970569) (lf 666607515668217864) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906726091) (lf 9445795916415010439224) (lf 15906726091) (lf 15906726091))) (node (node (lf 7600842263877932630150) (lf 3342703) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 7010555477762724118670) (lf 8264916051025648255006) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 15101206735) (lf 8707601871202370748430) (lf 15101206735) (lf 15101206735)) (lf 1153051262549885104)) (node (node (lf 31337759301653) (lf 107212987531294) (lf 31337759301653) (lf 31337759301653)) (node (lf 105015777091751) (lf 1116998272382074926) (lf 105015777091751) (lf 105015777091751)) (node (lf 778333) (lf 7231916400593078714404) (lf 778333) (lf 778333)) (lf 16980599027)) (node (node (lf 15369347237) (lf 954876383787122766) (lf 15369347237) (lf 15369347237)) (node (lf 34638576148511) (lf 116007604027400) (lf 34638576148511) (lf 34638576148511)) (node (lf 8929278100447367282850) (lf 1071950177185005610) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3318163)))) (node (node (node (node (lf 1204359) (lf 3359007) (lf 1204359) (lf 1204359)) (node (lf 11879637157) (lf 7379409277394614468624) (lf 11879637157) (lf 11879637157)) (node (lf 12819292335) (lf 950356289404665892) (lf 12819292335) (lf 12819292335)) (node (lf 16443547813) (lf 8560090987698906873904) (lf 16443547813) (lf 16443547813))) (node (node (lf 7379382255801213173892) (lf 3457357) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11879686309) (lf 864785696656031768) (lf 11879686309) (lf 11879686309)) (node (lf 5302231115) (lf 8560054936911655288840) (lf 5302231115) (lf 5302231115)) (node (lf 1957999) (lf 1099008059235991612) (lf 1957999) (lf 1957999))) (node (node (lf 14026940553) (lf 3473789) (lf 14026940553) (lf 14026940553)) (node (lf 12953460909) (lf 954849988058906654) (lf 12953460909) (lf 12953460909)) (node (lf 134704738771141) (lf 8781713106670514438158) (lf 134704738771141) (lf 134704738771141)) (lf 139104933028069)) (node (node (lf 3959644171) (lf 1008913530592428078) (lf 3959644171) (lf 3959644171)) (node (lf 12953526455) (lf 954868686601748538) (lf 12953526455) (lf 12953526455)) (node (lf 6510321741) (lf 8560226089090658467876) (lf 6510321741) (lf 6510321741)) (lf 141304224719085))) (node (node (node (lf 10000343173) (lf 3326247) (lf 10000343173) (lf 10000343173)) (node (lf 12416589961) (lf 9297933711458680799248) (lf 12416589961) (lf 12416589961)) (node (lf 46734412161093) (lf 1153037514493132842) (lf 46734412161093) (lf 46734412161093)) (node (lf 1908841) (lf 8707746005082144538672) (lf 1908841) (lf 1908841))) (node (node (lf 1417361) (lf 3424599) (lf 1417361) (lf 1417361)) (node (lf 25841409253391) (lf 9150422813661565763608) (lf 25841409253391) (lf 25841409253391)) (node (lf 100948774286038799349235726) (lf 882780298319200264) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16040943791) (lf 8707908152260916215888) (lf 16040943791) (lf 16040943791))) (node (node (lf 1243039678253408260) (lf 954870333050617872) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 16308986035) (lf 864793394579718188) (lf 16308986035) (lf 16308986035)) (node (lf 2023635) (lf 882786895388966932) (lf 2023635) (lf 2023635)) (lf 2023667)) (node (node (lf 86441664369572064459407374) (lf 109964049014856) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1531963) (lf 123158187999308) (lf 1531963) (lf 1531963)) (node (lf 106390194929471084095537232) (lf 1044926379994873894) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 140754267521214))) (node (node (node (lf 10134560903) (lf 3195187) (lf 10134560903) (lf 10134560903)) (node (lf 90068884478223274941366282) (lf 1008911879311720464) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13490512007) (lf 1153025966802100286) (lf 13490512007) (lf 13490512007)) (node (lf 15638241481) (lf 882806686598266936) (lf 15638241481) (lf 15638241481))) (node (node (lf 96216999387271) (lf 3211625) (lf 96216999387271) (lf 96216999387271)) (node (lf 131404458762415) (lf 9150539907251877609496) (lf 131404458762415) (lf 131404458762415)) (node (lf 44535523155985) (lf 8781587002582412951560) (lf 44535523155985) (lf 44535523155985)) (lf 17248919761)) (node (node (lf 3691192343) (lf 954870333587488792) (lf 3691192343) (lf 3691192343)) (node (lf 134152365310100) (lf 8265096202707324796972) (lf 134152365310100) (lf 134152365310100)) (node (lf 8120901657) (lf 7010528450110397169700) (lf 8120901657) (lf 8120901657)) (lf 136905641238713)) (node (node (lf 417827) (lf 138551552901244) (lf 417827) (lf 417827)) (node (lf 1126004372998078618) (lf 8265069196502723313736) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1876163) (lf 9445525692740786323498) (lf 1876163) (lf 1876163)) (lf 17249050849))) (node (node (node (lf 9740205143287027277830) (lf 3211583) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 26941055131685) (lf 8265096187314162008080) (lf 26941055131685) (lf 26941055131685)) (node (lf 99135754527527676485877768) (lf 6272631650169745866760) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16040943787) (lf 1153025966801928252) (lf 16040943787) (lf 16040943787))) (node (node (lf 1187857) (lf 3277173) (lf 1187857) (lf 1187857)) (node (lf 8781505959783715618958) (lf 7379481342685233922078) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14027399313) (lf 8707628892800135020558) (lf 14027399313) (lf 14027399313)) (lf 16846332147)) (node (node (lf 31337759285257) (lf 1116999920575774750) (lf 31337759285257) (lf 31337759285257)) (node (lf 135802505322663) (lf 9150512897748741242926) (lf 135802505322663) (lf 135802505322663)) (node (lf 1007691) (lf 9002803831672416895012) (lf 1007691) (lf 1007691)) (lf 2056427)) (node (node (lf 15369347237) (lf 1135020368882270286) (lf 15369347237) (lf 15369347237)) (node (lf 1432179319744348190) (lf 950340894765252622) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 7047258181) (lf 9445588743135569625130) (lf 7047258181) (lf 7047258181)) (lf 3178761))))) (node (node (node (node (node (lf 90119) (lf 3326217) (lf 90119) (lf 90119)) (node (lf 10847144912192639614982) (lf 1135030264486920288) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 106115691372703) (lf 950356287928270862) (lf 106115691372703) (lf 106115691372703)) (node (lf 7852564549) (lf 8560226092389193351210) (lf 7852564549) (lf 7852564549))) (node (node (lf 10268778631) (lf 3227973) (lf 10268778631) (lf 10268778631)) (node (lf 59927477723179) (lf 6346391613663047041048) (lf 59927477723179) (lf 59927477723179)) (node (lf 128107132035269) (lf 8560027915313891016712) (lf 128107132035269) (lf 128107132035269)) (node (lf 68726792478797) (lf 1098986069003108412) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 5435957263) (lf 3424633) (lf 5435957263) (lf 5435957263)) (node (lf 1369121227842879504) (lf 864791194616905758) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1745107) (lf 882783596854083598) (lf 1745107) (lf 1745107)) (lf 68727597867123)) (node (node (lf 101715094446217) (lf 105564660326444) (lf 101715094446217) (lf 101715094446217)) (node (lf 9076653869361651826838) (lf 9297996782744185028662) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2056413) (lf 882795691481989156) (lf 2056413) (lf 2056413)) (lf 70926889558125))) (node (node (node (lf 1597579) (lf 3178789) (lf 1597579) (lf 1597579)) (node (lf 11879637129) (lf 9150296708473952649232) (lf 11879637129) (lf 11879637129)) (node (lf 106115624272048) (lf 950356289807319082) (lf 106115624272048) (lf 106115624272048)) (node (lf 7986815079) (lf 855780690384879664) (lf 7986815079) (lf 7986815079))) (node (node (lf 1269899) (lf 3457359) (lf 1269899) (lf 1269899)) (node (lf 26941189349415) (lf 9297933715856727310360) (lf 26941189349415) (lf 26941189349415)) (node (lf 59928820162635) (lf 8560081958509419560968) (lf 59928820162635) (lf 59928820162635)) (node (lf 1648378493358686254) (lf 7674728344649111994430) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 3422724115) (lf 878288798419763216) (lf 3422724115) (lf 3422724115)) (node (lf 1466419) (lf 9150593953745941037086) (lf 1466419) (lf 1466419)) (node (lf 9003002017000365523092) (lf 738671706776043540) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16980549861)) (node (node (lf 10671579283) (lf 954870335600754742) (lf 10671579283) (lf 10671579283)) (node (lf 136901614297241) (lf 1008908577555447866) (lf 136901614297241) (lf 136901614297241)) (node (lf 15101305045) (lf 9003074047650059616292) (lf 15101305045) (lf 15101305045)) (lf 1153060609606910172))) (node (node (node (lf 1613957) (lf 3326251) (lf 1613957) (lf 1613957)) (node (lf 1044936280432230564) (lf 7822203192758487072784) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 125908377215173) (lf 116011630624828) (lf 125908377215173) (lf 125908377215173)) (node (lf 1621361843598295112) (lf 9445669811227397324848) (lf 1621361843598295112) (lf 1621361843598295112))) (node (node (lf 17043571204103) (lf 3318163) (lf 17043571204103) (lf 17043571204103)) (node (lf 34637770711055) (lf 1008911879848591384) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912858300559) (lf 1098953083654209544) (lf 114912858300559) (lf 114912858300559)) (lf 16040960209)) (node (node (lf 14295408787) (lf 774708756306296856) (lf 14295408787) (lf 14295408787)) (node (lf 16443187379) (lf 105564659613740) (lf 16443187379) (lf 16443187379)) (node (lf 1108004269683425430) (lf 8707745989688981749780) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 70926621139049)) (node (node (lf 104464276209806) (lf 113262583898190) (lf 104464276209806) (lf 104464276209806)) (node (lf 67624059232299) (lf 1117005970171428942) (lf 67624059232299) (lf 67624059232299)) (node (lf 140752589619408) (lf 8707745999584586399782) (lf 140752589619408) (lf 140752589619408)) (lf 17249050873))) (node (node (node (lf 13355835527) (lf 3178809) (lf 13355835527) (lf 13355835527)) (node (lf 129204361732267) (lf 7822320286348798918672) (lf 129204361732267) (lf 129204361732267)) (node (lf 1646665) (lf 1153055659186454644) (lf 1646665) (lf 1646665)) (node (lf 1925227) (lf 1098979471933276216) (lf 1925227) (lf 1925227))) (node (node (lf 96217938911371) (lf 3195245) (lf 96217938911371) (lf 96217938911371)) (node (lf 105015105904783) (lf 6420241643651337650206) (lf 105015105904783) (lf 105015105904783)) (node (lf 44535388905489) (lf 9003074032256896827400) (lf 44535388905489) (lf 44535388905489)) (lf 15638077617)) (node (node (lf 12282175639) (lf 878297595452440606) (lf 12282175639) (lf 12282175639)) (node (lf 34638441930791) (lf 864791195690647598) (lf 34638441930791) (lf 34638441930791)) (node (lf 15101272265) (lf 8781415881189735350308) (lf 15101272265) (lf 15101272265)) (lf 9445854497302006923448)) (node (node (lf 1351717) (lf 1117002671837872200) (lf 1351717) (lf 1351717)) (node (lf 173726931304492) (lf 1135043453861691468) (lf 173726931304492) (lf 173726931304492)) (node (lf 1892515) (lf 9002839863767970807850) (lf 1892515) (lf 1892515)) (lf 141303956119745)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195157) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15503581351) (lf 7379382255796850196496) (lf 15503581351) (lf 15503581351)) (node (lf 12953575583) (lf 1152999578523033614) (lf 12953575583) (lf 12953575583)) (node (lf 16443580645) (lf 9003056036550084984874) (lf 16443580645) (lf 16443580645))) (node (node (lf 9731907717) (lf 3375433) (lf 9731907717) (lf 9731907717)) (node (lf 59927477723173) (lf 711652309108768792) (lf 59927477723173) (lf 59927477723173)) (node (lf 8560262142083443769540) (lf 7674593206973476683784) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 13429720636300764741676) (lf 1071971067906097212) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 44533509398537) (lf 3539321) (lf 44533509398537) (lf 44533509398537)) (node (lf 11879702673) (lf 105563720089630) (lf 11879702673) (lf 11879702673)) (node (lf 1744981) (lf 1071934784022216718) (lf 1744981) (lf 1744981)) (lf 13724936101522781798484)) (node (node (lf 972861642219094152) (lf 1008900885470511148) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 171527639580696) (lf 954868686333313078) (lf 171527639580696) (lf 171527639580696)) (node (lf 1728667) (lf 1071946878650122276) (lf 1728667) (lf 1728667)) (lf 114852675792889672658419804))) (node (node (node (lf 1409359877) (lf 3309861) (lf 1409359877) (lf 1409359877)) (node (lf 15637733513) (lf 864785696119160848) (lf 15637733513) (lf 15637733513)) (node (lf 1153027620231119024) (lf 950363986388828202) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 6912794663) (lf 1062946276330930224) (lf 6912794663) (lf 6912794663))) (node (node (lf 11476787339) (lf 3391829) (lf 11476787339) (lf 11476787339)) (node (lf 34637904994343) (lf 9150368770466037219352) (lf 34637904994343) (lf 34637904994343)) (node (lf 12249052440094493458500) (lf 9445525674049088651272) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 16040943791) (lf 8707800059272789360708) (lf 16040943791) (lf 16040943791))) (node (node (lf 7748434236364146507923) (lf 878301992559493136) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11289920815357227327522) (lf 783720898263105580) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 974919) (lf 765693304540315668) (lf 974919) (lf 974919)) (lf 2023543)) (node (node (lf 12550627467) (lf 900827140340645946) (lf 12550627467) (lf 12550627467)) (node (lf 1515673) (lf 927851487286640712) (lf 1515673) (lf 1515673)) (node (lf 1810645) (lf 8707628905994274553894) (lf 1810645) (lf 1810645)) (lf 17249034431))) (node (node (node (lf 1105927) (lf 3178801) (lf 1105927) (lf 1105927)) (node (lf 1044936280432214152) (lf 864791193677381648) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 1026930679425286276) (lf 129756532932668) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16712016103) (lf 9003074054247129382960) (lf 16712016103) (lf 16712016103))) (node (node (lf 43433863667727) (lf 3473761) (lf 43433863667727) (lf 43433863667727)) (node (lf 105015240155307) (lf 8265042148516679974936) (lf 105015240155307) (lf 105015240155307)) (node (lf 936862535504150670) (lf 8560145008904202862600) (lf 936862535504150670) (lf 936862535504150670)) (lf 16040927409)) (node (node (lf 10268876933) (lf 878304192119652376) (lf 10268876933) (lf 10268876933)) (node (lf 12416491669) (lf 1116998272247857196) (lf 12416491669) (lf 12416491669)) (node (lf 8120901717) (lf 6272640672762163413028) (lf 8120901717) (lf 8120901717)) (lf 66528306077753)) (node (node (lf 6509813785) (lf 123158187999267) (lf 6509813785) (lf 6509813785)) (node (lf 105015911276715) (lf 1135023667215827028) (lf 105015911276715) (lf 105015911276715)) (node (lf 876647) (lf 792726996932493354) (lf 876647) (lf 876647)) (lf 2105593))) (node (node (node (lf 1122313) (lf 3391803) (lf 1122313) (lf 1122313)) (node (lf 129205167055019) (lf 927820693310636048) (lf 129205167055019) (lf 129205167055019)) (node (lf 57729259986953) (lf 7674485120582419595272) (lf 57729259986953) (lf 57729259986953)) (node (lf 7181262891) (lf 9445615772429915291704) (lf 7181262891) (lf 7181262891))) (node (node (lf 113811198828687) (lf 3211631) (lf 113811198828687) (lf 113811198828687)) (node (lf 131404458746023) (lf 7379472335485979164702) (lf 131404458746023) (lf 131404458746023)) (node (lf 123709085573321) (lf 6272631653468280750094) (lf 123709085573321) (lf 123709085573321)) (lf 1071986469257216176)) (node (node (lf 12282224791) (lf 105564056305694) (lf 12282224791) (lf 12282224791)) (node (lf 93696104730989123407757334) (lf 927847088032170030) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14564270233) (lf 6789194542823244169252) (lf 14564270233) (lf 14564270233)) (lf 8389615723)) (node (node (lf 1315106069256880132) (lf 123156241842252) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 173731159187500) (lf 9298276029010826690656) (lf 173731159187500) (lf 173731159187500)) (node (lf 1990851) (lf 936842186350624810) (lf 1990851) (lf 1990851)) (lf 3252619)))) (node (node (node (node (lf 1335429) (lf 3408153) (lf 1335429) (lf 1335429)) (node (lf 127005338427527) (lf 9150269686876188377104) (lf 127005338427527) (lf 127005338427527)) (node (lf 12819325103) (lf 1062965520469164052) (lf 12819325103) (lf 12819325103)) (node (lf 15906676933) (lf 9445795908718429044778) (lf 15906676933) (lf 15906676933))) (node (node (lf 110511187435657) (lf 3375437) (lf 110511187435657) (lf 110511187435657)) (node (lf 11611234469) (lf 9150296712871999160344) (lf 11611234469) (lf 11611234469)) (node (lf 8560262142083443769480) (lf 765686707470549000) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15906676909) (lf 1099005860212703292) (lf 15906676909) (lf 15906676909))) (node (node (lf 14026940559) (lf 3391869) (lf 14026940559) (lf 14026940559)) (node (lf 11879702673) (lf 1116998271308333086) (lf 11879702673) (lf 11879702673)) (node (lf 102762089264516544363790356) (lf 8560226076996030562318) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 139104664576213)) (node (node (lf 972878684850651272) (lf 1135014320024813612) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1515703) (lf 900825491073204282) (lf 1515703) (lf 1515703)) (node (lf 1126020867216195738) (lf 7674728330355460833316) (lf 1126020867216195738) (lf 1126020867216195738)) (lf 114852565098911132447113276))) (node (node (node (lf 4630683653) (lf 3227943) (lf 4630683653) (lf 4630683653)) (node (lf 12416491657) (lf 7822194185559232315408) (lf 12416491657) (lf 12416491657)) (node (lf 1630403) (lf 1062965521945559082) (lf 1630403) (lf 1630403)) (node (lf 16577781927) (lf 8707718983484380266544) (lf 16577781927) (lf 16577781927))) (node (node (lf 1187979) (lf 3539285) (lf 1187979) (lf 1187979)) (node (lf 61027123601455) (lf 864793393237540888) (lf 61027123601455) (lf 61027123601455)) (node (lf 1695823) (lf 8707691939896383438856) (lf 1695823) (lf 1695823)) (node (lf 1958095) (lf 8781713136357328388164) (lf 1958095) (lf 1958095))) (node (node (lf 1243006692703223812) (lf 107212048007184) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 12282388627) (lf 819749695282135084) (lf 12282388627) (lf 12282388627)) (node (lf 2023641) (lf 8707655917696434176020) (lf 2023641) (lf 2023641)) (lf 2040055)) (node (node (lf 1302559) (lf 1116999922454822970) (lf 1302559) (lf 1302559)) (node (lf 16711688377) (lf 1135017070146060360) (lf 16711688377) (lf 16711688377)) (node (lf 778271) (lf 855775192826740774) (lf 778271) (lf 778271)) (lf 16577847487))) (node (node (node (lf 2617434119) (lf 3309873) (lf 2617434119) (lf 2617434119)) (node (lf 58827831894059) (lf 105562780565520) (lf 58827831894059) (lf 58827831894059)) (node (lf 5302198343) (lf 140751649374268) (lf 5302198343) (lf 5302198343)) (node (lf 1908965) (lf 1153019369732145202) (lf 1908965) (lf 1908965))) (node (node (lf 96216999387275) (lf 3260771) (lf 96216999387275) (lf 96216999387275)) (node (lf 97318524477583) (lf 1008889885857775640) (lf 97318524477583) (lf 97318524477583)) (node (lf 1712209) (lf 9445615746041636225032) (lf 1712209) (lf 1712209)) (lf 17248919785)) (node (node (lf 1745045) (lf 89620398833688) (lf 1745045) (lf 1745045)) (node (lf 101167016476820) (lf 1008900880974053420) (lf 101167016476820) (lf 101167016476820)) (node (lf 6510288921) (lf 6494019616045590200356) (lf 6510288921) (lf 6510288921)) (lf 113643491687329514818043960)) (node (node (lf 303139) (lf 136352328081528) (lf 303139) (lf 303139)) (node (lf 138001260109995) (lf 1008916274136842312) (lf 138001260109995) (lf 138001260109995)) (node (lf 1892581) (lf 8560081977201117233194) (lf 1892581) (lf 1892581)) (lf 17248821441))) (node (node (node (lf 9739988966106397196292) (lf 3244349) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8633913990596238000266) (lf 8265069165716397735952) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 57729796874249) (lf 7674512142180183867400) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906726059) (lf 882809985133166652) (lf 15906726059) (lf 15906726059))) (node (node (lf 7600842271574581174410) (lf 3482023) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 8781505959783715651750) (lf 9150359766565317345310) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14027448465) (lf 747675607495917582) (lf 14027448465) (lf 14027448465)) (lf 1990771)) (node (node (lf 3825410071) (lf 927848736225869854) (lf 3825410071) (lf 3825410071)) (node (lf 105015642841255) (lf 1135012670891589678) (lf 105015642841255) (lf 105015642841255)) (node (lf 761931) (lf 7674638258362913259556) (lf 761931) (lf 761931)) (lf 16980599019)) (node (node (lf 1351813) (lf 1008919577168183374) (lf 1351813) (lf 1351813)) (node (lf 34638576082975) (lf 936823494854443016) (lf 34638576082975) (lf 34638576082975)) (node (lf 1876069) (lf 1098971775351881770) (lf 1876069) (lf 1876069)) (lf 3326211)))) (node (node (node (node (lf 1335431) (lf 3408159) (lf 1335431) (lf 1335431)) (node (lf 12416508069) (lf 711647911062257680) (lf 12416508069) (lf 12416508069)) (node (lf 12819292319) (lf 116009483075620) (lf 12819292319) (lf 12819292319)) (node (lf 15369543845) (lf 8707664940288851722288) (lf 15369543845) (lf 15369543845))) (node (node (lf 1138699) (lf 3490125) (lf 1138699) (lf 1138699)) (node (lf 15906250925) (lf 774702703892070424) (lf 15906250925) (lf 15906250925)) (node (lf 15772278987) (lf 8707628889501600137224) (lf 15772278987) (lf 15772278987)) (node (lf 1648378493627318350) (lf 1153051255569743932) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 14027202705) (lf 3506557) (lf 14027202705) (lf 14027202705)) (node (lf 12953460881) (lf 7822347315643144585246) (lf 12953460881) (lf 12953460881)) (node (lf 134704470204565) (lf 9445804900524521013262) (lf 134704470204565) (lf 134704470204565)) (lf 16980582645)) (node (node (lf 1302683) (lf 878304194132918326) (lf 1302683) (lf 1302683)) (node (lf 106115288719513) (lf 1008911882130292794) (lf 106115288719513) (lf 106115288719513)) (node (lf 8389402717) (lf 8707800041680603316260) (lf 8389402717) (lf 8389402717)) (lf 139104664527069))) (node (node (node (lf 11074084997) (lf 3162411) (lf 11074084997) (lf 11074084997)) (node (lf 15637881009) (lf 864786795630805008) (lf 15637881009) (lf 15637881009)) (node (lf 55531042086981) (lf 116010288382000) (lf 55531042086981) (lf 55531042086981)) (node (lf 1621361843598311524) (lf 8781532981377116962864) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 1417349) (lf 3473751) (lf 1417349) (lf 1417349)) (node (lf 61026049810471) (lf 900825488791502872) (lf 61026049810471) (lf 61026049810471)) (node (lf 100949364644900102929465358) (lf 936823494652952584) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040911023) (lf 9003074071839315427408) (lf 16040911023) (lf 16040911023))) (node (node (lf 10268876947) (lf 1008913528579162128) (lf 10268876947) (lf 10268876947)) (node (lf 16308920467) (lf 837764093791649836) (lf 16308920467) (lf 16308920467)) (node (lf 1728663) (lf 1062930883168141332) (lf 1728663) (lf 1728663)) (lf 16577880247)) (node (node (lf 105014032031887) (lf 109964048269379) (lf 105014032031887) (lf 105014032031887)) (node (lf 34638710399027) (lf 136352327729228) (lf 34638710399027) (lf 34638710399027)) (node (lf 1153045214430691536) (lf 1062940778772791334) (lf 1153045214430691536) (lf 1153045214430691536)) (lf 140753999085758))) (node (node (node (lf 11208302727) (lf 3227955) (lf 11208302727) (lf 11208302727)) (node (lf 90068884532266470469812234) (lf 1116998270368808976) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 15503843527) (lf 1062965523690389572) (lf 15503843527) (lf 15503843527)) (node (lf 16712016073) (lf 936849882932019256) (lf 16712016073) (lf 16712016073))) (node (node (lf 113809185431687) (lf 3228009) (lf 113809185431687) (lf 113809185431687)) (node (lf 131403519221903) (lf 9298113859841822457880) (lf 131403519221903) (lf 131403519221903)) (node (lf 53331750412361) (lf 9002947931467330224136) (lf 53331750412361) (lf 53331750412361)) (lf 17248919729)) (node (node (lf 3691241495) (lf 1008913529116033048) (lf 3691241495) (lf 3691241495)) (node (lf 134152767963284) (lf 9150539918246993887276) (lf 134152767963284) (lf 134152767963284)) (node (lf 15101272277) (lf 7231889378995314442276) (lf 15101272277) (lf 15101272277)) (lf 9445854497302812360920)) (node (node (lf 1351843) (lf 109964249628744) (lf 1351843) (lf 1351843)) (node (lf 1126004372998013082) (lf 9298276015816687157320) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1876131) (lf 828755793951522858) (lf 1876131) (lf 1876131)) (lf 17249050817))) (node (node (node (lf 9740205143287027277828) (lf 3244351) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 33538393350187) (lf 9150539902853831098384) (lf 33538393350187) (lf 33538393350187)) (node (lf 99135754527527676485861384) (lf 6493992579054663139336) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16846250155) (lf 936856480001851452) (lf 16846250155) (lf 16846250155))) (node (node (lf 1140973577) (lf 3309941) (lf 1140973577) (lf 1140973577)) (node (lf 1450033) (lf 7822203200455068467230) (lf 1450033) (lf 1450033)) (node (lf 15101206673) (lf 792711603769704462) (lf 15101206673) (lf 15101206673)) (lf 16443662515)) (node (node (lf 3825410057) (lf 1134996726899245086) (lf 3825410057) (lf 3825410057)) (node (lf 7010591510958326464662) (lf 9298086850338686091310) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 614427) (lf 9445525689442251440164) (lf 614427) (lf 614427)) (lf 2056379)) (node (node (lf 1368103) (lf 1008922877850550356) (lf 1368103) (lf 1368103)) (node (lf 106115691405495) (lf 950349690858405902) (lf 106115691405495) (lf 106115691405495)) (node (lf 7047258149) (lf 7674728333653995716650) (lf 7047258149) (lf 7047258149)) (lf 3211529))))))
set_option maxRecDepth 524288 in
private def p32943 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2c15882b318de3374057867d03e609d2005cf2d043e323c42e87ed106a076411c8cd90c56081402a8c6f015e002c06288610fe6235c42d87eb10e600140ef85fb0df217543338275053232fc66d80c78f1a0fb2062c1d9054a080c102836900aa33341738c6e800b3cc465280050c32336c1468cbe800b09ec7988ca503be2fe465f827f051a326c66d80a90cee09dc13a83bd054a3dd4668800508660fac66f835506a20d2c63b8cb5196207740938f21191e0b841718ccd18de0d8c196885b10ba21843f587ed0fe6213c43e87f106120fec06280c7001d3c860ee82a506ca0cb442e87ed106a3e141018ccd0e2318b41748cdc87d709ec65f8f31194a0a3466d827f193619dc0ef80a904ee0ef413a82a517f23dd4668800507d632d410f823906860d3c6478493196231dc0ec8f4f1ee50fae5fc80a90cee3dd4668860703be09dc1de8275008a0fac3f5883310b63e046588349079e31dc6668f771f0a323c1118f2119b223743a787ed11f61c443c2869a9f0b0a940ec836704060804316805519ba0bac6374f2184460b947904f8183ba1be47c0832e87d72fe405486771eea334430381df04ee0ef443988db1f060faa002c0010006001401b8c7706aa0d241a78cdf196232d430386f90666216c42e87eb0fda236c47c88351f061c343a78cd90446323c1b282009f071e2467086c50dae3c8666e8cd90e9e3c827bac045086a114c34d81570e523dd27c0c36306ca33341708c8e9eff19fc2cb4f7d9eba0c227bdcf610d353de60828c6e9eef143c2898f7119a13dd621a84530d3601342d685610a493dce37c812702760ccc406c80d1037244442d47fb8ff6206a47fc34319611fd63fa88fe8f471e8c2c387aa9ee310d42294f6f80d6151a7b6c77b0e053dae47988fc91cf1a3418288e71ed3244c4284f67854a3cc465281df05660ac4475ccdd18de02bc77047f98ff223aa7b2c911106523663f7883690ab17543fc88d8904b215447988249ec719ac12d4f618ce619d42cb4f5f9936329478a82a906ee33327aec8331222213a7a9c84f060d3d4648988409e6308747984f4b878232fa79fc2cd04e53cc67988cbe9e4b0aec7928c9a9e633cc46668f4b19be3cfc1df8f509e7f3d4c79f8c9a9eb71fcc4304f59834a0f72792c2a505920b1c7924f3f991e0a741188cb51e6233341b38f4b19be076479f8c7703be02a411a834b19b232c43158127065a21743f6883504060a941648f5784ea19f466e4f53846232d47988ccd191e0d9c7a58cdf03b23cfc63b82bb078208d41a58cd9196218ac09382031e8e0cb2798cf4b19be3d4c65f8cdb1eae326c143866b191e076479f8c77046232d41a58cb1024e0d941e1832d10be1fbc4218f3104bd3d5e7a58cdf191e3cfc14e8231196a077c1678045046a0d2c66c8cb106ca02a463b8cb1024e18ac0ec8bf904ea09c42f586810cfa0ef41e98cdd065a21743f6883504061264165804f18de00ac09785430382133407d4f539ea632fa7aacecd026d3d4e7a58cdf0c3a0a741188cb503be2fe436d86df19b233843a88f53193619dc167827304ea0f4c1ea80b50b2e1e7c34d4f539e96337c64781d91e7e31dc1188cb5069632c4093836507860cb41c8885b1222219a7a8c34b19613d2e6478f4b046a33627a5ccbf1e963d263c687891e92336a7a5c231196a1d3c2fd862b1e9618fa026c435009a187c2274f4f8a1e144c6688f4d886a013430f84509e9708c465a874f0bf63cfc63b88dd0fda23ec388850f0a263344409c435009a187c22947f58fea204a7a1c911107d3cfe7a18cdb046a0d241aa8cd9197e32c466f85fb1e7e1e247a4c6df19c13d1e41a8f45922621727a1c34906aa32fc6588cdf0f1a180479f4f41815209da79fc6f903ba08c465a821d046a323c66c83650e9e1c3447c87eb1066216c24c8f3d80120cc279dc01b04e93ce62b784969e6f158479ac5af0a49221e48088869e670b3c1384f31814231bc08a829d013e3cbe02280c09e5b0d4466f4f2b91d23ca6480882a9e4f1a0405a82769e4b31bc66e80af1e4719f413a4f218c4a18fa78fc5a70abe170240ec1db00aa0af410240f99246207207bc0f7003603e278ec0530c56081278dc0b50b2d32ee37f860f0e5932e678d8cbb0e9632e278dc7510e9e33aa78cc3a908613c5e057867704f1225648588f711293c566478ca5054e326a789c56709f61702788c0db1e193c3e2b487e30b853c360cf81c29e170f3c1a085e904f13c2633f82749e0f0f84782c7830f0217d276dcedb03963c0e0d4802a893318ac1034493893214d42494f01886a147c30d84529dff10d430f815708a53be615280c91df13bf633d86790b2d3bee2b781929df32a240668a909def06840d1802a9deb15bc0ca4ef39196191e48c88ae8c8b191c2e486449de324644654eef893a12ba776c1df03c2092a775c7791dd3098c1ef4ee788b2134a772c77f0f793b8e3bc87a89dc319f413c43db84e209d40d2867f032f1a042cb418d832e14e40c643d987b616541ec4edf8cd61a3276ec6250cda1a8a76dc169034e072a76cc2f104353b5e0d581c49dab026c24a4ed38aba0e343aa4ed1962e2f440e88a5e8aeb2c5c5e881cf159114a628285290aea1462767c19f03893b3663b817b19693b2e05380ab0b2d3b260ed82c30782096a763c1d703d9) (ReplayFast.packedGroup 6 0x75c30481ea80af323c652838b064e07940028c8503ae20cc41f8345068e31dc65f8cdf006a0a240f4882b120223a43b487eb19361c041e383c1078a33343f780570f1233843d98cdd0c5a19b44334057800a32140eb803503d220b447988fd0c122fec5fb887304ba173c2e9866f04060814386870f00ae1cc4288836b0b02219448c88c290e70014642860903ae001c10285d10c561c3c66c85130c1a33440238f768fdf00146428609194a0a243f6ccdb0f1a3b7a3f5c005190a075c6528cbf051200d40f4882b120223a430487ed0cfa19dc388c7110fd51fb665f8005190a075c6528289006a07a4415890110ee02a413b829b19b61e341f747eb99b63374334868c8ed3001464281d7194a0a2463b803503d220ac480887707cd1c0641f883304b609642e7800704090f9e1de83e68c0320ac480887707cd095e13c8c9a841715842a341af83ae17fc0f8400b80963c02002c1f30e02002c64d8f31194a001412b82a90c0233347af81ae800b082c0058c9b0e0219b466e866b19b6173c2e5822319b2087c65a80051e62329418286c510a633843f7875111be18fa380c20b044633644c2862519ba32fc3f68873069633343808377077a18043f547618ec214dc3b44985997e082c1118cd9043e32d40028f31194a1fb41a58cdf0bf61d3c4398ccd06ee18044c1c3050c7e23fe42988ef9202237a380c20b06ee180410f8cb50446336466f874f000a077c177863516562ccc10d801d06821c043f287608c03082c0058c9b1e6232940ef860090e7002c64d8f31194a0aa47a587ea8fdb3cc4652800b193632c41e187eb055206bc66647eb9e6232940058c9b03b6001412d8983107d06be0fc81f70416088c66c821f196a002c64d80051e6232940ef82a5055a0aac66e8c6f0c6a019410d837d035e2cf42038aeb0fd61bd43f287e916862d043a781cf19be2a6c1aa818c8fd700144c2820b0c6a07e41118cd9043e32d40ef86710d8a17d4670875116861c543b041af87fe262478381ad835e06b40154601855a0aac66e8c6f0c6a019476c420b84160d0c658800b1e623c54300883f0fd6213c002830519491806647820b04723364315800b1e623c5464d80051e7a076c12d82590ba6001c00682051e8e0cca105c00b1e623c546478c9b03b6001465a8601041632c41b28203106a1fb4420885d197e0f0c3f985d304b5082e300800b1e623c546478c9b000a32fc1a58cdf0416336c335878d10e6219a105cf31049a1b0c66e8f31194a002c78a81f3000a326c64786010cda219c3f5884f060603f41058f2e90cf076c419883f040a001c12e460183e618047988c8f0c5a33742e78cb500163c5464d81db000a3294477825b04ba3d2c00380a1199a080463782f310662cac59487eb080e213c4338ae7060607341c748ef9e6232d43008c8f00163c5464d81db107e21043f587ed10ce20d41c78201000e3cb465883491d9921ce3f5887307dd18060058f311e2a32d42e485cf191e18b466e8367199a326c0ed80050c021fac41f825d014231bc17987b308622caa300ccb5191e0d946588cbf0696337c43988db1e81082e10588ef11fd082e4778cb1196a0d2c65f8cdf041620fc3f5887311b618042e48f41800a0fbc3c68f8319b518060058f41191e180464d420b9e82082c04f800b1e623c546478c9b03b6001412c825d1e96173c3368ccd103a3d3e66e82f318dd3d064778cb1013e004c0058f311e2a326c0ed8005106620d43f587ed11b623e4420825d0b96174c3358cdb0c320d0c1a4834b196a31dc65f8cdf1f063ddc38748ef813e002c7988f151936076c00288ef106a1fb442082591e7b0f0c65f48ef813e3cb4105800b1e623c546478c9b03b60014101881d06d231bc66682f319ba19b412e88410fda23bc3504f2d80163cc478a8c8f1936076c00285cf0ba218ac12e8cd91082210c11c87ed0fde32d441a885f06ca3cf41004f219246240a515c84311b22072105c1f3041521d63368cdc8e231e3466d4601903a0294637420b9e62002c78a80a518de00147988ca5020a0484515400b8152082c666800b191e0b8411181f31e62077c13a86770cfa1bba005c20b199a07cc0058cb5000a3cc465281df0e220d9465883cf069632fc7b38cdf015209dc333867719b618043c688e68e2302a40ec820b199a002c65a80051e62329443a82a505ce31bc3888bf99066260e3f5884f060921d61058ccd03e600147988ca503be09c413a867d19ba0acc59583ff16511e06171806504ea178410d420b81522fe43f588331e420fc40fc81f703e6002c65a80051e6232940ef827704ea0ef41528f85060a323c42888530446083410582e5041e1fb43f78cd90dde21d446f878106c632c41a58cbf19be0fa42fd8f828f03260c01585f506761e02790c00b196a3cc465286770cfa337437782b70446323c0ec83670c5a080a5fcc1f3000a3cc465281df109e02a418282a5056e3d5a43ec2b706091e062f787810056216e0d683dc8fe707641b2832e8e230a947c28055199a1c4410243eb906624447a9400b87d619f400543eb84723cc400586770ddd002e00581f3077a077c7a0400b91fe002c1f547f1920221da1f6c5b10f510fae10f8c8f03b20d441a78cdf18ee1be409383328017087c647823919b218ac42e87ed106a03147988ca503be)) (q (ReplayFast.packedGroup 6 0x27c0068c9a813f02a4799400d83d2209c488883f018e003416e887507a1003604f8cdb03d2209c48880c703ca19bc3648cdd0cda219c647837700ca003243fc011018119be04f8cdb03d2209c488883f000a32140eb8c6f19722cca1bcc1e50cdd027e0f48827122220fc06381e5000a32140eb866b07a20de400d809f014a2ca412e43d1800a32140eb82a505b609740508c6e86f3015c18d837918de045406080431d9a06341908a9c86f319ac12f81e9104e244441f80c703ca001464281d701420f1412e8c8f058a0ddc1148cdd19b218d410d801d07a1097e063831b00ae001464281d7077a0f3c64d8cbf050607a44138911107e26141bc8cdb0cd621fc12f4379818e0f3c64d8005190a32fc14183bd00ae07a44138911107e261418d81d706f2096443fc09f014221fc6374379818e0f3c64d831b00ae0794152837900360294594cc6f058a0af466e8c8f0c6a0ddc10d4379854a00146428cbf050621fc1bc8c6e90ff04540608011008603c42008ecd031a2a721bcc2c51665031e18d81e5000a321476d80c7054a32fc147828319b6326c33b8b28818f0de476d83bd199a0c6c02b8cb503ca00146428cbf051e0a0c66d8c9b0cee02a413a82cd16823cec647883706ce240443f80c69e773b6c18d8057196a07940028c8503ae02a465f80c1051e00b40238cdb19a219dc30582751682114e22988329e4b0a9416683fb19353b6e1bc83bd1db51fc63f8882a9db732fc59ec60103d12cae0b98392884b1cdc2a343c18c6a19f479d821a86f3333418d8057196a07940028425049632fc1b981e9104e24444198321167a26241e08c9b16823cfc1388b2b0fd6006c00980af07ee0de476d8aec884b08a46478cbf03ca0c6c7928057196a0d9c0028c8503ae0dcc0f48827122220cc2128203193618b47c28cdd0cfa09ca79ec06504350dce002837319093cbe33688669e2b33746378cb98cda0b14050825c87a3015c00281e506821bfc3d9835f19c232e479e400d8436019402b81e9105a23cc4088827122220fc2f185e5042618d466e866d1e5e015c0f28005190a075c1a083bd04be027c006802b00863c520f4c005190a075c0f443c580aa0af40eb83c5040a17242e781eb07a23cc21e2c1d7106620d44888913104e21040f585cb1e6107a60f583c503d2181466f83c719b53d06031854690f323cc43c4f3d825607940028c8506821bdc37f8cdf197e18241e28789105a3dac3864f3181420af412e4867857e219a797c12302563c52433c62d10cd3cb631686a09e2b00146428c77006a3d52780c1d703d13b7e40888f310593b262d3852497f715b4332876497ef075c164820296830b341678c8f1f0a333254dc5ab0b891fb605787ec90ef16c43d244539222209c0f74425906620fc22943fb800a321414181d70ed2096466e80a105be31ba1ebc5cf0411031e08a8c6f03760fea02bc005190a015c66d80c702770a3c65f40c7800a321454d805719b60014642834719be182409d83bd03ae07c4415890110ee031c65f43d19e86209a02bc13b00ae069421240578276015c0028c8503ae0f5c1e88cbf193633341a28347050631dc66f80350c1207c44138911107e1da4599c6c919b9222e463888a8fdb0b4413a442580ae0a7c0f284250cee1fb4594c0a904e91fb609d83cf00ae0b4c3f64ae79eca209a3f6c6df1dc910960028c85193610941418cbe884b10940168c9b02760ef43f68056930b001464281d7054a0b7443a825a8fdb001464281d70db61b2466c8cdd130a19b44138911107e096c15f87ec884b109404f8c9b02760ef402b8005190a075c65f82830db61b2466c8cdd0cda097c42189011056261454dc035068a31da4c2c005035e3212212cc9b0276015c65f83df084a030408a8c6f000a321414186c9062e33741628b2a91fb16c42cb48df88b6125a3f6c225191d0f9e2d881b48277015c0f28005190a32fc09d837385060a3c64d8cdb015219dc46f413b800a32141a38cdf0c120d1463b8035197e015c0f281d703e2209c4888833107e0f9c09d834106c20dc41b98ccd191e114c64d82930152237c1388f250cfa0b4466e8c6f0c5a1c4602a820888a70aec1e0825b04b2173c00382088277001464281d70c1200d40f8882d11e620440f28123027600a400a80230a1e144c66884530e22326a229c8df0bb2114a388c51319a2001464281d70c1200d40f8882b120223a438886170fd91c462898cd10a1e00a400a845287cf001464281d7068e337c304834518ee00d40f8882b120223a465f805707ce08fc66c874b0e22338246fc29304ed1c460028c850c121b4c36f87108a23117401543e78dee001464281d70c1200d40f8882d11e623f47a4870c80af329402b8cbf0a2220ac4808877000a321414483e690e7210c480882b03d51fbe38081ea8fd707942f085e9043600741a047698cda3b2202bcca500ae0dcc12b8005190a32fc14485110e0320a47b4830484af079415282570cdf006c011821b0bc60d0212bc2a503ca19bc10d801d00ca0d0463785e90556095a337c2a50bc218d413c8cdd055a326a02bcca503ca323c02b82a505623c5415982af18de337466680af0cfa0f3c13c4057994a015c4888827197e14460028c8505120f141a38cde878f18540028c85005a00e401a8cd118ee10d428f8452878b) (ReplayFast.packedGroup 6 0xeac2184f4b89fe17127a4c7e11e793d1e20c8ed69e7f1f2c79ec5a90b8521ce0cf88729e77052c0c64f338a16165a797c081016e1f9a796c16302960642792c5690e393c8e27b84d29e2b1514788c4011dad3b262838ec89047220c411481992122062778c7390e6a17d276dc1450055337e2d887790f49337635b84cc99b3103c3dd8595038932d62078ece99631df43bd85f4991f142c7b64bf7858a38c25a0c77f08321f0259ec5070a491486283852091a3234c46847a18b621e82599c42116531ae43df465382da11742a343698ca60da24c2c6bd0d7e17d2486c7150e4217d2475c33507b122c62d887a6915f0cd41ee487b8d561ac42fa48758ae20642439c40702de0712420c571108121a62b8836290cf05b47884861835203540e1485f8b5606d242ec56d108b197c3b348418296064405d80b702c20594015466f8ad219ba41fc67704e920de19a83829067035405d802a902f052c0da47ef829a06d23f3c149027e00aa3edc5ab1e1d1c762d585c28e27116424b47119232245a337c5ab0fce170a300c8af093324644484453921222c21fec41102de3b5a1fdc8af1232205a1ebc77f0e6e1f4420187ba84bf15a412f43d182c606421e4c6310f710f1e778891686d31cdc32485f50efa1aac3dc436382ce0642130c7130e3a17d212fc5a90fb6170a104c8d111a62432100c1631dad07b601c81ec83e315842d7852283df02a41728f2283d301e409dc83312221ff2063c6390c6e151a062c77f00af1d0c3dd4003800a32140018ca507fa07a465f860100ae333400681f11961000e02b8ccd054a00346588005190a075c0638cdf0c121be406283c919360b4416682d318de323c66e805506d218b41048833106a2444489882710ba0cc400181ee818b003465880c719be1be40028c8500ae333415281d70402326c0628c8f05ae04ec63780a104c2210c480885f065e0d8c1128cb4818b080464d800d1962031c66f86f9000a321402b8ccd054a075c1b4832f10c223cc41c884504be31bc16f8cdd0cda18b4062425f814201541eb82608403003465880c719be1be40028c8500ae333415281d705a20b341698c6f191e33741b480550c5a0cbc7a38208818f00146428201018e18142ff8cdb0db63362100c057199a0a940068cb1000a32140eb85cf0276323c1b4820119ba0b4c16f8c9b18de0f2402a8209106a244c42083fb197d08060068cb100ae33340f882a5000a32140eb813b191e173c0068cb100ae33341b4866d19360b446378055041220d4489885d0ba60cba09dc2cd05b221d464d40c780ae33340068cb1018e04ec1b48c8f05b23374312822919b104ee02b8ccd054a00346588005190a075c09d8cdd05a60b6416f8c9b191e31bc1e48055014209844218901106e080209dc5d100ae3334152800d1962001464281d70c5a323c16682d7193631bc1e480a104c2210c480885f065d031e12f8cdb0276031c66e413b80ae3334152800d1962001464281d705a60b6416f8c9b191e31bc1e3836900aa210c46c8208818f097c66d8057199a0a940068cb1000a321406389131052210442e83c7193604ec0f8c3bf197d04ee0028c85027600346588057199a0b346478369000a32140eb832d000607c21e3c1d707920a147b140c7906a015c6668005190a031c66c823f196a0f441148c8e818f20d412f8cdb000a32141e38cb5197e031c01a835318ed0f1e02b8ccd054a00346588005190a075c5a08c9b07920a144398f62878b075c0f742ef906e240447886a0818f015c666800d1962001464281d7018e0a0c64d82d1059a31bc647805506d2114c24c425f878e015c66682a5001a32c40028c8503ae32fc063828319360b441668c6f191e01541b484530411031e0068cb1000a321402b8ccd077e0a940eb81f1104e2444419883f04b63c9464d8c8f05a20da43888c6e818b0824003826080af001464281d700ae323c16a82e105de0bb46528c9b19ba31bc13e825f1971015e65f80c5193600146428283018a015c64d40c5801a32c40028c85059e0ba46528cdd0c5a03144198911104e0ff40f4405783d2209c4888005190a3cbc1e28f4e801b00140068057018e091215ac0430055095e1598f2c818f19bc3f781e91052244c46e8827122220fc0068ca500ae07940028c8503ae0ad4666837704ae21a43f5837910ce09e46378c9b014232e412e8cdd0b96173c33580c719b521a615a8ccd0fde07a44138911107e001464281d705c20bbc1768f151935219e1b9824e856b0ad43f7c00d194a001464283fd851232fa15ac00d194a19bc15a836104ae219a15ac00d194a19bc0028c8503ca075c15a82a507fa326c3b48cdb0c0a0a2c3f747698cee02a414d827687fb0ad4152800d194a0014642827d03d2209c4148911122620fc428830307fa0bc47bc43fd994a0014642827d19ba1da465f42b5801a329415a8c9b0552015c65a8005190a09f40f48829122621441818869071e209c488887b039a0ff215ac2b5015219bc0068ca503ca09c413d88678e0207a2415cf6910510ad6337800d194a079415b82b511d519be0028c85001a32941de8cbf05122cf21e8c3670c5a2fda1b9c6331e79097e4218901105607a2063c057196a1b143618ce119b21d4431f40b38166165a006c1e504be00341b98cbe801b079418d80c704be))) (q (q (ReplayFast.packedGroup 6 0x261c4c48b4d1d9a2d3c7f590191f622bb480d8b4b001b055c006501b8aae3f7a80ccfeb153a2d344c389890262073c0068aeca02f3b1c415830a9fd72d344c389891fd62d2c7d88aed202b067c4338fe0a027127425e4feb969a3b345a78a9d0aae3fac7efcfdf2023166c3e2870b0b663bcc28c4feb82f22a727d8c1cf15393b365a68feb1d9a14945a5400d833e02ec43380b71fee00ac0068f7582d204ba766cb4d153a073c5768fb10aae261c4c48ecd1eea3eee0478ff69f73180423d4ecd8a1e2a740988b4707623b340478099168a113421e8e6a9f6301bc54e8b4d0aae05e40e78aed1fd63dd6433819f169a261c4c48b510b3e3cc42d989071fc22d2a798c8670f8619841918f3702421bd437986b10d5616f434d86190491241e46586470a2e241c5a34f0b8a4e01341af4eff895a1a143d14ed9801a00141ac49238c22113a48bc9170ea524663e2870b1da5245e297847892271dcc3dc47258e4a1ee225dc49d097524461a48223070924262a08764920f10ec21e8b450cca124a480c03d0082148a47dc0610a8d23de2d385be91eb05ac01540db8f9e036a3b1c5710ec523ce2cf891691db3ee47dd48e385423dd21edc1e307b50da63e7836891af011477f48d583ca3c2a469c4f11f6107b630581ec8f03078c3c0409f8526027a441c1d91e610f060f183c08b7b078476c433183ba0cc2197c1dd065d0cce0ee8332865b0774196420583b20812101c1d9040509760ed825c84b3076c12c425b83b6096a220c4330881110e2198442888b10cc222451b8a0a146a0f5c1d703d512f62da84bc8a33141428c45158a0a14522d9c5b30b7906f62db81bc898716d426144c18b6a130225dc5b5097512fe2da84be90e3220c438458191a61602400c9011001231e48988fa910b244c442480f9226203a414c9131051028e47b80a2913b23dc44e484b91ee212a404c9091011231648489069177246445d48999232226245ec923117921b6491886c9103220447a48c39102238a446c8811119202e463880a900b231c402486b91e621aa408c8f3102122fe48888be9183244447645d591ae175245fc8d50ba916064628580917b23042c048bb91861602298c8bf0a61202645e85308fef22ec29840a39012028a007c7f7001d403e315820783b2081a7e0c19f02c60712769c7311da53ef62b88fbc90d31f747e043a7874e21a20f8c50703e10dce0f083729973076c65c47ed83c61fb20f7c1e303dd3c5e0f18f169e13078c7844ee183c63b82225c4350895114621a84508e07142c381412f8a1a04ba10dc1e1043509c60f182708a4f141c29345238a0e148a251c4390945113621a844c889f10d42274465886e119213cc1e304f109ce0f1827284ef078c13b427583c609d2642c00519090d060f283409f3b10447ce4fa58ee63e927aac4091ea9323e39e8c8e8ed3078c3b44f2783c63c9a806c0bb016e402e01587e702c2063a7a5c5ab1e9540262d58f62a00f16ac802c56709f21702801c5ab09fe40063e985c49fff1df43bd86b106d224343b04ffd8e6e1d9a292c5630b5e141c0ab85249cdb39cc2898e6c9ff7161c0da4ff9887a11ea7fbc867016e044c7fac02b1fe705a478645258e4614927f8c1cf15d93fbe32f875e9fdb06ac20a81c69fd73f6c54e4fe982ba0dba1e4c74107911c96392871710f53f9e3b985b11fcb1eac7ee87a69fc71c6443d4fe18b5e06d40aa81451fa93e462d7850702ae3e427efcfdb16a13f763488f6c8f571a5439387aa9fb7261c4c481cf03a62bb45178fd9833e219c7ebc3e70286054c7eac0b700553f4e2a281909fa311642a34fcf923e227e469889e9f9b22d448f4fcb88ae3bbc23d8499893222623b1c7370766036e3b187670e2a0da206ac0d501b600aa48bc5550f8a245a7e4c3810f25245e48b87929f2f0e647cb4fc78eee1dd42fa4fc58b123f0e2ca87a8912724244494fbf8d2a3efa7d0c71f1f413eb62d48fac9f8316a47a54fbf8d2217d27d5c77308423eaa7dec73b074e1d9a7ddc6b70f721ef42a087430846039479147598e621d6202bc41f00ad3ee635b80e30f721504791488f9142223a28bc5050a2d3ebe2d48fae9f6f115c23e4fa187663e827dac7c70e6e1d8a7d0c7d91f413ece18b84fd02413ec622c8cdc916b234c45a4faf8ad6170a450c923114120fe0f1883e9f5b1f747b14fab8f923ea635c87bc9f4f14e42a287629f4b1f1c7d1c7370f75080620c82009f431e8c3b186950d223bc27cfc6c30ebd3b9e2788ee6922f1d541c0c381122d3e367c68754856b050c15a4edb82b23b6a7cec16f1f3706ac0e54485890a151a7b3c5070b5e055c7b34381923224121bfc37f0a8a0e027ccc7d508553d563a18f549f2f05340b3856503213d563e68f549f2b161c2c483dc9f27141438585189f231ca42924f8f81ba0482062c41301893e3632389049f171f7c7c4c32508613cde0cf886f82de107c0e248658a0e3cda1e5c36b0796219448c886e9f0f141421e85149f0b00ec0604f219e420daa431c92310c53e0e2d587d70b851fbe2d787ee9f031af47b64f219e42218a7bcc1a507cd3dde0a1802a9ee7115c45cc923117214c27b6c73d0e8217d27b4c32706d53cd62838f349ecf15942924f6389f23d7e2b385be9eaf052c1f348a791ee229a7aac7730f753d4e1d5818c9e9f) (ReplayFast.packedGroup 6 0x10f428b4be58b4616945f250bb91a216ca104c755041216ca54bd0bb152e074457050bb83a6073459350b9942e289c0e78a82a16f10f45a4425981420aac12c50b589ea1712859c29b107d42c613585f4a15f153c38585a320a542b6186842ca15716547fd400f90aa01640074f519ea22142854c45909e2125a0f8c1a520ed0556224815503e1429e26985350b7d42961c68ae8a1471c2c3aa465f8ada197c2474fff8e6e1eec7ff87bea14318cc10d509f802602727fbc54d1fed4276057802a8f0302bc3c0509b8c1a1e8a038c85500e2003a84cc0af1e11425e33e82e504e9425627a86bb0de5424e0548274a12313a42758b52a11f10e42cb508d8c3a1cb2845c3a9049942261ce83210851421e20190858d723b92235c46b0ead420e3f2885c8cb7196c3b0483799621ee21ffc5390a6e0ffc41b50818ca219742fa507f841a091283ec61520f719c42fa5079834a0cd483bc77f07b941d67639073911a20c2838c56b0e394176330876095db185c2274465835203a40e1418588ca151a006c00d030a15ac576871ca0af15ac79f505580764112826c9150f1d402e065901c969b14547fa84b4969316847778ff50a2922f63b888bc95db1f4c0c24921875e0642438c871124111fe411890e830b003423f8185145f15940a685af0a462cf430d83af031a02442274989875e06324c3c0470a45061623f800d0aca05345a6818503222d2482e418588fe00342b2814d0b5e148c2248b4d130e26245768097011206145178ef7018202940e1905495db11fc0068565029a2d344c38989031e05940b1900b15da02dc8264fe78efe1f027eec541092d3f6e22c84cc9697021c0b2818e922f231444989169693025c0c64b458d2a3f723b1c49d117911fe23f9057169a2d143b14b478a6e15140c74b458f862d145a5859b0a96261c4c48b4709ca10f43b98fdb0a2a22b44508b491fce1ee27edc5b10e0a1e92310c6211f3f011c2264b51808e2d3e30d84508ec711fc3e18b4d001a261c4c48b510f8a1d8c5a74b498d3a1adc5a48eff88ae12ea735c5710cc20eec3b3447f9dfe11fa3ecc59b0a96139421e8fda8f43039c075802a88ff415c5a28b4d1696166c2a5800d20e22d1c272843d0b66232c46686471126145438287a1169e41cc0c6806f08fe1d3c048844d1cd639bc36e85b11f851e865a59057168a2d1c21e8b4d0b36152c27285b31196191c28a870520e200342b887d90ee61cdc3dc8f9f0f4116f603285bc9f873f0c1f35073875e0032838d057168a2d345a5859b0a962d445a384e5087a16cc46586470a2a00344c389890e162d3c837c5710766036a7fec7cf1ff9036e39b80da9f6b15c41dd871f1f6941b604a818ca0d71cdc3dc50698cb617d2833c43d1d5d41960b18f0ca0af00345a6809b20ad418e2c181b4a0c30d5c65d835ea0bf15140ca505d82c64154517505b914e233a82bc00d029600342b7818f02c62bb482b856f031e150c24884970c2241660238f70a0af13f48264a9d82962a7282ac1d115d941360e88a2ea00305948054fb98c7a1d4a77fc14b00192a761d9818c9123017c123400d801a28bc54e90010b6241548268fad0fba2d142e185c500ea157c26b84f516962d1c5a485a1087a115c24e8fb908f61c1444888991dfd415654e85570aba2d3412f8b4ea0a73e3428c504d801a28bc54e81d3169940060068a2f153a074c5a685ab209a135c800504d953a414c2a8904ca0a72a740068a2f03a62d342d58b51200e2d148298b4b0abe055c59e85230e56413a829ca9d001a28bc03a81d3169a3c3c5a785a30e163ee4800504da09a2d2a828c1570a45413e023844ea09b00345178a9d039a2bb4825c19f2087055c82150499f9a1e3a823c0ed1e19411605280c0a08716bc0da4fb989ea2d1c5a4843d08ae3ee428a50418a8a071280fc4f1203d40fe0b78f0ca07b12cc2be878ea0770d4c0da503982de1d0c20f8382a06f010404e50358e86107c3e0503380b60272818c419205f1dfc3dd502d892a40ae2a08766a05309b41ef50279d96030247bc55f11ed409624f86ad0999180623f83378c0214520b5c16b066d408e7b687b8a04300ec060801b01393bf677e84cb09451d661c68758a03f1164267501d88ae12f27f8c04108990036801800c9e2716ac78948f582e223d27efc5690fc616fa006c00d09ae2a745a68323168e139426d8b45169202647ef81209de73bcc28a4fdf81c63fc2006c00d09fe3f7a7fbc43d0a2e12b47fac89d11653fae05b80bb1fe93f6e7ed85169fbf2a745a68989130e00340e78d4515d93f6e32388cb0b6535164338d449db3055c3964ecd91323bba24cc479093212b26a2c0bb022e02dc7fa4c7782d200aa59ac5391e1924262b6866512121252483c0bb1ded003654e8ecd0716003480e817f1fd62d3c1c68b351e3e2d2c4c389890b563c4c2e085370a7231dc0a18153120e3b640418fd498ef31dc0478d44920f054c0a1834d070a08447ea400d9d9a2a744c38989169a241c5a5817f039e00345764337866e04ba798c61b089d241e54e8b4d0aae40747ef901d169a2a742ab8b4f039e2bb47ed8907011e261c4c48ff69a8b2d142878b47089a10f46a249078b36241c79885b2a03b3b340bd8a9c9d9b4064766501b8b521f2c2e250198b5640027f5c5691f6316ac2e04ecd953a)) (q (ReplayFast.packedGroup 6 0x9fc74652278f9a1e9a912c14b20d9488e19287e5086142ee85d891ea29b16bc8a652218fae41c22d3c55f0b4e148290fc435243b157c2d39050a4370ee439b87d122f548660f9835e8f331c2c3cc4fc38b62055c3948fc2a42f1f3490b5215a42a24fc0e6895ea42f00640138f8b242e42e43d183532409485e2d88019004e06d42ca90b90f4d48560e781d11249484e3b987a6a3f313f48fc5211864219841264f8b87523e2a907c3d30b2d48362738b4ca417454c15152098ef21e9a903c3a924093b562b78435086e198c76a5205864210c2901c31d086147b63a191eca40316c421c850923ff06943bc8596a3fb38a468382ab1bd927a64f484db09ca27824f4c9e909be277a8a6c565229947ee3b984390a1216c40cf8596919f227446751f9886a10dc04b856f092147de27b91f5887210dc66e465f886a10dc32f51f3881e10aa8f8c5af0a4547be2b88509086e1cec8f6c1670a8d47ae0e78960a3d3074449a51e7839e25c28f2c97b039a24fa250c9c5087a273206cc0d90942133a834c7cf20d541262a585b28f33168c82485188f23169c291451f8a3e1142327c64f20d115e63c885790f3140462aa9010a3c702bc33e916ea3c3073451c4a0b839e074450551df83a628628eec011003603028edc0470c2e3dc28ecca5d177a475e2738bb2a3ab074450651d386920f728e8cbd31632073c5654b25819a2c92859c0a92165473e0f281e307c145ae02a916a9e3b076478e51cd869e06d28e5c22d0ddd47268e083c4a38f02a413851c58df20cca876c55921d9203e03b8137101e1ffa8e1c0792383201441751bf8bca085c01551bd80be016c17c51bb962610f458645cd8b9a0cc28dcc66b04b946de1a183dca36b2dbc0658a3ea36719a4347415182a21cb28d8cae7233546be2a98bb0a35b182437c870ca357014c8c851a986ce080a8d3c851060d46960298206a34700ac8d0c1430369467e336825c97bb13a426e84e717b946763128640a33701541659190a33319a43c5868ca32f0ea412351958752109a8c9c17f00ed46463168204a2e302848b8518f814a03ca8c6c62b0409462e31286a0a31302bc770518786a20e128c2c80110a5460e10291818c8245fe461883ca2fb016c079517b8ae21d9a8bcc0af05c609d28bbc0311d8d0a5633b82950fd945d6026844f0082093a8b9c489009945c633682ad060e3d4412e516d80aa45b28b7c2eb04e945b6315916b85620c1c7ae8204a2d301e44468806a2cf073c56251658626109a359c6b308be13328b1c48b0c2201042284b4d8a9a2d328b0c60d0c2a1d7a8afc55309be16ca8aec55322b7167c2d9515980ca446a8abc14d0b5e15942918b3d0c3602ec05b844f012e4556800818ea2a702a413c515180821844245844ea29f0b4c13a514d829a148a876c4e521d9452e8a58df11b1609f4716514ba29609fc1448d62a29735e41418dd6a29319f484951478d6e140437a514586be450e0958340a28305e403d513f8f9a434a89ec325085944ee3b988b0a273007c0108f6c9ae737446b982831c4d44de89b91391b2a0a346c2513985120a2c73c51379ae638dc1478e26a26b19f413945bd8c6a16f2899c5a70abe170a898c48f04861242897c6c3223944b63de87bf0e8232c2895c663215144a62ce85b2a24f103c06a51258b3a13942d9512381da03a401551218a02447e37a84c90dd944760f081df0491446e10d87410c6a1f0288cc5af0a41445e35b84f70de51c963d387250f4944562b090a8a13342641ee51138b0e16241ef511189fa198c24b510f8d721efc3de85370e82161c2918b3d0c3632c2886c0c70435442e2a1816d099e4426250802aa20f19d425151058ac2125a881c2750cfa19dc37849878086261a06ac1a701a9440664981791a551c963b98b450e4914c625e88a70a6143fe30682489fc33bdc7f040d581aa3c0e0d381c9038e05b478150fd9eda1efa06bc0d701ba00aa87dc1a3034243e60478083005543de3b88792a1eb029407a4833833e219c0d38833038d3e063dd8f810f7943ce27886b70de53eee7dd8120a1e3026409050ef918620c2876c43d08ae166c5a48eef1136226444988cb08f21d2c2d950eb824213f47cf50e98356071a873c5390a861252872c46101be133a40ac0991029069e0d3816903893f5605d8fd49eeb069c7ba50e382d23c42870c75507021e6286fc5b121bb067c0da50db8c82436603c90d7900a238286ac77f1e2a1eea25fc49d097d434e190842ca1a31a643d34c7782da31da867c0e1038d43363eb90cb0b86336629b853919b1432e2c48587081e4104864c40f0f753dce2da8f72a18f1ae437644fb8ace13ec2e350c581de071a861c1a10946165a860c1a503692d362d0843d169942fe39890ae9bfb0fcc1298dfca17b09c413b82eb15b71df43e0490f8d161e5240ac66309fa124a294c27d05160a246f9451b85060a14717446f8aaa2b6a235c50508d622b445b864711721fec482818308de1d5a236c0e5024111ae28285290a3611b40c188150ff622e4487846a88db11b423a88b912061d5a56dc54f0aba2b6a5f5c5a10a312b7656e855717d53fd62d084b31fea146284dc60f2135076e0ed827d03d9209614182891bb91fc60f583ef8fe20fba0eac1d5104a0c2a85cc69901812a5e54b90b89ca7394c0828d208a2f) (q (ReplayFast.packedGroup 6 0x55c9885323893612745e2927981ca49e2987d207173e066c9878b73253a4c86006931fa40e4c7294ec7710b4a4a72487c7710b4a481c388890f26254c760e680bd14b94c6e05e9148a6331dcc3e490d0a62f23d4108808301be118403653159dc241fc0d18596a62702f400652798d6e49e2988c7430d7242ac3e0530f973e0fdc5b9530d8436117c31a84d4a61709141b9824ea6130eac912530787564812982c4d50da2133a981c0a525fd4c0618c80c08bab16dc0cd87710ba94bfe02d80f0a5fb103459452f387520c7c97952fb8752480a97cc11f0b894bde19092d8a5eb1b1c3dc52d987524b62979c7e108613f5e00d81a31fad4bc6279846ca5df06841a052ed815209da78bc2e71e2d45168a28358a5d702940784d3b8c1a093a293c5af0a4e219469d904ea3cb47944af4f0b8b5e055c78552e99d3a393c1448da6a5cf06c42cb4ec98abe3b243c892e58c36413a83fc0b504f132de1448da88aef19dc13b44b5810641fa258c4b10aee12d263ccc79196d4b8e29b853907094a1e3eb8403250e170a491c3a9063e4b62243c48712453e4e2a78f92a56306943bf83dea49f14e429b8385249e4ac2970c45d011612526a6cd4d02f2339a96fc5d90bd21cb296ec7d7085531e60bd817f18f14b6e0bd8d3ea5b31f5c21852d7a46241841ab82470bb60ddc1a0421583c648c42ec85dd015202fc8a9816b0e8623d40158215070d4b561298290a5a70a4c95f50598c364162968c40325054b3e3eb913288ff15740ad875508fe06f2199c5af06a20cca966c7430f7d41363b888bd20994b2e3be82769a77185430b8526996f34ec0bc8cb695770f9455d48bd8b6e22f2964c45d092d2fae3828beaa257158489552c789b644a2962c7d5210d4b0e3ea840322794b0606f8120a4d749ac3aa52bf8152030295ec26907bd206640c81829fc73f8c3dc527989ee1342317c5af0667219493c40a38c2a1cb203fc36b06de0ccc317807e801f057c1f881bb07ba0f7c193825106da028c317800ea40f1f5490346558d6e195295dcdf91bba0a246b552b9875239a295bc5af10ca149c193804d06b94ad62d78596a5670f941298ddea563084401552af880610b2956c899095d4aae1928f18a04716bc2934a0f89ca13a4507465591a643cc2c8849f0caa408a954c4031dc94a9e19d802a9123224412744a5894a22d428a529da54a0f94129929ca177139485d92a58ee2243a951c6930be92246448809ca28f451c376416b834205aa18ec5870faa100c3de842d22261ae418e9148a5431c2c779529f8faa100c215529d90e20f32487c3e5121d4a6e385903ca5331adc3b98fe50f714a5e34584b2a52b058c65a5293808a4a460f980c0a51f41147865211833e4844767528d81c63c32908c1c7014a4842419c40f10650e8e06184d483270e8c0c9528ba4e2476c24952878a6e40ba7a9c14b1ea50e7e3a1840902ce0e7c943818ca51310f47595287884e089c1c3527f82964a1a2eac7110c8e16942a7870b0a2a49fc2ea52298d1648a2779c4e5087a3bcc2d952878aca28bc3f7923f1ded4a161ca840925070c7c21352818efe3c6c1ef4f0b9e162cf293fc4a90f1d3c2e2b08f0aa07b1c4444c85a50d1640f293ec14b248149ee20181a50efe0f7c0a583ab1fa6109c0548fe7052641e293cc04d0a4d49de04b856f247e403293ac1df06ad10162029164a49311749245273a476011401d824e920f241c7eb52718ac23e42937c253079949b6108824c9d7f004400980f09a933afc6a485131d5d49ae1c0878ea4d3192c32b8cb0a4cf295455f81cd161949965838ab3039a293a6eccd7b0a363762931ce151d3a0a0c6d34cfd882e1dfc67e5239829648e2774cb19159607345304cfd834a3ba267acd0d19ea0a0c67e526192a225bc0e68932a4bf254c49a81cd12e1497652c8ac324b707345885259886e14242a350c3804614348615257956e2c2c0e68a50a4ab204c1275237a29a15947989236a00314e4800525382c204ba6bace291aea0a3c71e4fd38a6e3f4a928c31709ee11b2927c1e503c20e12926ce291c66144c699524b88ba01b2924c497092218447b85247882e1ae47f352458ee61ae43e487b8a48706840f283410bde3bda2eac5050b4222ea19bc33708f101fe7ad85d480fb01f4000807e917b066c45e47998a9e1e62920c3af20d925ae1af83570dfe0d024b4c96912d600aa4bfc97f130200aa91fc1650112063a91ec1a5102d48ee1368263018148e604d8988a46f053479a49218296248276bc4151dad0ad615a83e6a46b16bc0d28157036913be2b384ef0b8148be2d2843d1df93bae3bc8eeb07be09b40604fcd9f9a145220dc16f08363b3a878c4fd21e1145e2d08516a42305b4094802aa17b02bc85e48e38c2e238a8dfc55d245d45be1db9210a29f07848df50d58832435228dc27d0a352b762378adc8eb315743ac50498b36412228fc61b0a3d41e633e914e87ff02bc8b743c1872a0ffa0f6c41320f1075e0eb81ec813f078c04f42e585ca0f02919c1631e211e462af8790a213134c268846122113e363a0873d196221ec3de420b8a0e082a77ec70b1f1a1452058c59701623bf2918c35f06ae1bfc396522f8e620e343ab522d8356070a828c4350b5e4142915c9dd0f8a2762212c509086e15c421250cf833e433a914ce091c8a) (ReplayFast.packedGroup 6 0x1c0c0da819915ae2ae454f8ab50ee20f94398815f07ea23cc3b783ca8e0703f42a4856102ae02f4851932d0b5e48d429b815b265e06d40cc81cf13e227bc5d38b57172a1dc41f2873107ea0f2c19385af02ae06d42ca8703064a1f5421887b9066621ec395835ca65f03f42a48561017a48bc996d2350a62073c90390bb8b4a003455f90bb156d4ace05b8271039e2e9c5ab92b316f1428e05e8561246a1524851932d1cb72b0455c8a9f08120e541f284051cb60fdc555532da50a48be0e78bbca14702f491a80fd0b4a14c40e790a309ca16cc4658711240e00343ac8ab6a1474a1455f4bab80b600aa5d4c54f21452e962ac922e829f2e945d58ba8812302440a7818c8e372dfc0658a4c8b031d0c20e85808e071c6c381436387320d8a995c5ab21814ca676584a2a64f04c4857532580ca03c2277c4ef0d6e13d42c28587099a15043dc4eff89b23bfa991c9851e351fbe0d287ee9f27168c7c95321910220c298fc59f04131554104531d89fa1bd2988c4ff1f61240635b890081f310f4988400f81f2003c98bc7d320e148661d79218a623153c2d08514a4cf499c2cb4b7b8d6e1ae45bd52d7a0b2439a956c297257d0e8e13d9026842b07dc0f9902681f303e490389d113aa064e3b9870881f3003c91c920717a6169429880fd001e16dc0db8bb30ab2052c0c98b910e62057c5178bcb0a0a10f4385922f255a14541c58bc5115a22e422a86b701f22e7c860858509aa3f4c0c69247260503e607c815f03360fd445e81bd09360e8a0c9d207001e2ecc2ac8bd30b4a064c5e5843d0e161454229891b042a07b45cf4215a40e2f4c5e5870b001e0e640a5816b0b4a1d141de8771254a1e3c006868503e60c6c15192d7042924063a184131fcd064e2d78565029a48dc48081928897185c22545318a624c3e9038a5c8327059c0c95157a29a10d48ab52b78f9223b2870c73121c114c693e800fa40e14c40074aad81922ab2393c7270e3217d223cc5590b4210f428a874f08f12ab60658aac8a63129c298877312a2254c38452ad8b42137424e843d181e4ab44514eb39f3e3aca940c5ab0fba42d2933c77f25020f7c932c6810945421626e8eeea01710ec90e4fcd8b5613ba2bccfcd0af114c680384a71596400c9328ab7210a14c2607c4e7093a402a298c4a7141a2afc273855924ca2adc2d585b7036e2aa406487d309de031456180f71566127422b8c0f0e62057c2985265a00e129c50685ab157e139c3e984ef158612740658457097a228c2ea9261a2662b1292ec91f113e12ca868c53d0f71421620b87d321093f9620b90848a2310dc2884b8d8fba4342253d007094e07b40db90031fca2e341c692649fcb07347f24b8d894e414c0f6900324ba06dc93385ab087a16842ae8b8d0e6248bc53084ef09ce01d47e58bc8971b10f45278b93171a139c3858b48a4bf07cc006525d839a296a829c1571d912e363e984ef018a2e327f1c773138e272438444a7894e400c3e587730b561e9c0db8fe28e0f27044de87069fcb1dcc49989350e113f8e92f92610e0d2eae21e8baa9e371d0c20e87c09bfb1d0c20e8b2899fb1f4c59447998d761bba253c4a7036e400c77444ef8fa642d2254c7430f71129e2d2855d0b5606dc0e68c5d19fa0e2c0bd817f2006495c52d87710a0a1c2c7c9879909de22b400688bd017e07cc25484a7200e0c6c44892670c7a180267ec1b7039a31742d5900324ae296c38585d5120a3b4c932900514b6499c7cf843d0fa60e5c73744ef8a0a16940db868b0eb2413448f849d116a497428a84ef087a499a62ec7d32265316e33186ee93a709f46c949cf9e360f6a485c811026d003e903800f158d1dbe38292b68edb1ae417c47598b4a4a92384c5b10f921e9c383cb45026509561af8615246106e63858792801f481c12a800f071a06e45c846c5a62e00aa12ad207001e0e345c881ed001e481c5e9930f173e1dc41c68b9102f64c74006868b0f322f2c0ab841d262109461068248801f003c1289207246a2f2c2d08f79026215740f68b910e62414c38287c919bd0946128800f0b62481c4ea89d104a915f606e820d061e1da417c42558ee61f247f2924484a3481c1288b91036e108c5b9800f173e27544e881cd14ba3f5c989827b04e21f246fe4251a40e003c0dcc9d513a21d0c099c7730b621f243d58fe310ed01fe39387191309003e9038bd304a22e44007920704aa2e7c39885a513a6273c0ad855d0b6e073491a8a5d1796141438590af1dfa04cc769843f120602f443188b9001a1a2c935876d0ede01fa007d20717a609445c88255173e06942d289d513a20fc41fc8b730efe33f40f8924707be003419e874104de1a2c2fa85f7001d04d63958f34801f1dfc0d2873113a6273c0ad855d0b6e06e491a8bcb0a0a1c2c85781331da649ac09a8903121615f43b6876f10c6003c45c42558e62169490389d3139e056c2ae819b0ee20fd498f800d07ca1a2c95290e1122a246c384870701f2218c43688c5037a0dbc1e687590c56095442a883d103909460f6920717a6094498745818d721f02128d2072642481c5e98b9f039a2974487881f0ee2066c2d2815b0b6e0f9434592a5122a247c4369325037a0f340618251083a4c8c2c08c5d18b61b1436f82faa64b481c5e98b9f0ee2066c2d285b707e24c8c2c085051796))))) (q (q (q (ReplayFast.packedGroup 6 0x2d048f183dea0ab058c7a98f0d0226415297ac4cd09a2118407852f180aa0ac410252d1833e071a0c2c0c703094ade3b985a90f961e92139c67f04e548262d89208a56716d42ce8762a54f1d0c3e05285818a1d0c13c867f0f7149d62a181c28af715ec0de526b8efe1ee292ac4750881490e1e78ee0a47f0edc902522f8e6e1f3c73551cf8d0209d282dd05b06b50e7e0a5839e8cb332c4991464d8cb219346585165803e0094078515f834a490a7d4c40d1f513f262a58fc88a2f153428b507f8ade48fa1bcc68120fd0dde1bb82e1079e0de43f5c7eb04f111ae2ad846a9fc302ec7f0510b82d2442a7ffc7cf1ffd244611c89108c0315343004fcb89b23f2a897c7370fa24bf2878c45f09a940ae29a902a96fb032c0648b7ca177105c7f350a98d7241a225ac20f04990c3e18784b49f531f547d448cf919e12c2384c7730b621f2438487a7004a005c85c50a3808a4ab2847c3f7170542363bf81a507be273c8a4853d1fcd417e284908e8f2b167c3ca505ba11a0d5a826ce9d1bee0a0471950298dba4bd277dc1e524e902260448efa9fc708ec37a4889902222227e4c59b0a293ee6286850b06813e3e106824c9f1b198c2474f419cd239d41438de894f7033c53d4f3b8a8201b2799c88511b905ae0a1816a9e1717d47828f329dbf1d0c20487be9cb713dc66e4beb861e3e3a5d3c3af01212e560a6818c9573416c2d94957991e21ea48bc3991e7523ce29b905e8f572294449847e8eab06b4814802a81b349f406c472f8ee64ada383cf8d0f7511f62728b6a88f307940ef835706b204c45f54133839e2afa06cc0d9080a255c23787730b6216dc55a83230f922cf43aa87a71fc60e2c1e6870708ae137c55c88c911962334323889302661d2423e850508f222e40ad8ac088fb1dcc4e689cb0e1104ce44988c50ee61f2443b87050b621e9c23e89170ea601bc250872f026644bc3dc475592ae2ad406c840508de02ec3b985b10f921eac43b87a71ee21c1440a8707167a3f8c55c88cd118a1d5439781cf11e52cf63e487730b6247dc4769299159b06948e74ab9a2be166c8b34ab5801e2ef24abc86901b123ce4a98951026521c6018851f8c0a0f12025c04b0a3d0846108806c8edf220441e472b8a463cc459e447989ca11e2394c1371dbe3b1a381c8150cc60c8c8ed86f48a9320a41e2453183ca07841c4452d9db62192293c32321e112960f281e307b111a61ba87ba880b055c39485271f85036620280d924fa2b2a06cc40501b211a4560856b262111fe22b84d908f511a606c85b9001d115630b86150a41101620281cf20062f4a202d00301b10f063dd87b90d72108a09ac1cf1581036693e813507160f0406c840525a22b02202c0d9026a0e2c96880fd0a62169406c923508de0f0409a838b158a1c2c7798abf079b026433188150646495206cc3c101b22b5c09a83c101b22b041c5859f07990ffe2b980671e810f361ff840507990ffe1ff8405881a45921e6c0bd15722aac54f8ad503361dc41fb825307ca1c2c1e643ff82ae16bc05e81b503322ae45558f0b153e1dc41fb82530e0a0f941e6c3cd10e21e4a06cc3c1240e03f429885550b4a2adc0cd83ff158a036405e8ab3001a42ec1fa92a5253a026448f8aa911a20c3c2d992f109b62b0a1ffc5550b4a141438585d51196412405e800d0d164a9482684a5123d036655b895312a215542d2850702ae02f40b5800d21764a9443281550ac2247c48d870511a223142d984d709b62b0c22c80d911ea00ac7e880850e5e3ee485443c1826a0e342a4922f039e4a145ca41358b6e0f0409a83ff246a11bc2028ad712ae2b044ac8ad50b3e07b4282870b156a1cc40af8efd0eaa082421d890309ae22e405d80b708aa11a45668403092207c404292a6880b0ffc09a80fd0a62481c2d2923508de2b143858ef3157e07b499843ff826a0ffc56b83c1026a0ffc202847f2565126e34287710f1d11fe09a83ff214510160ab8f35017a1c1456b8e5b11e50ffe09a83c1240e03f429885550b4a0ffc56287030e163bcc55f43ff956e1dc407e85310aaa16940ab8f35017a1c1400690bb0d164a9493589150a5a22f424d849d11a62b0a09ac135246a152491781cf03da4ccc7e441358782152420281cf0ede10140ab85af20a23cd409a85230e0a2ef405d81b5209e06645ca8ba713de1cc41fa8ef708fe021406184fd064a04821e5c4db17350f061e583c107fe1cac9968ab515aa2b0439890af266704c418ec31d21814cb61e583c107fe1cac3a2857301fa14c4996920726631c2c2d28ab30e6242bc104813109b64304561932f8b0a234a996d2c315891cae3958ad725672b5438588f3817a2ae455a8a9f0ee21cc41f288f28e571d1439543ff87821d141e585730a7214dc95981a50a92073c5de89ef13e23f2409880bd2182161c05d80b7080607c47f383df067619f41ff82e50056021492552b387820f2c2a481cf0edd3f265ca90bf17c51dbe05e8b95174e2f8c5ab87710b461c2c1f28fc91da50f060f683c10ede428e05e8e5a8edf0f043a283cb0e5715cc903870381fa14c42d28ab7158a141438585d51196412405e84db001a2b0c34588d3093641321e0c7030782152491747038a9210169178395080a02f4959454981fa073c29843cb8a9203f491a81570b5e158405e90a3265a) (ReplayFast.packedGroup 6 0x161c341507d8e7219243b347358e721cd437a907d0de5282e50591df150d4e360e88a3ca15b00cc856538b8d561a0a326c7370ada19343b3538984360932902c00d0f864df490253879b6233fc15e8dcea70b07240e385450b2a4322516c1cd14594a3e0cf928f008606d29c1c43d1f9518062d08600a703073451d43fb87f6060a9bfc4d715351c962d687730e494df61d4800c903b014423a807921ae1912068c2bd00aa2074068880b901620ea056c1bf015a4dee97a80f6a6f3184482753778e9e11dc322537582fa00bc03d517f8c4a190446d8f65057e3c72387c62b0c8245fc40e44458a26180c093870f0d1611129b9c8c10d454dc61de8340a30318ac23a860323023c72996c1272659460e315805523054dbe2448a2f0139471609391c490cb011c22788651ee115262a488dc9a2f18ac68b536d80822bb29b5c64321ae01ea9b4c5e90d354d96233809ca6c7219c7ea502d8ada40b2839c56d0e760e9442240738c16110c83981d680e301cc038535f8076027294ed29d0a2d4d0e3a18386a5fb15c497e53298d1612c294bc49d252d4c6605290b8a5fb0eec0ca52bd8b624c6294ec8ad11423bfa937c737205d49567a384190efe4d92916c595038542de2ac870b216d1f1e38f87730f8e21da33dc67b0945489e20c92d0a42315b43b34fd18ada3f42871c1691fa942b62fe92549bff06ac3bf841907bd17462e882069a3f18b433682bf2685345e102917f0c7d344e68d86d51a3d31be68b8c6f08ea344a64dcdff08ea326a841c4751b2d411e7518df9057e37127a4c42101de1f042c8859509aa150c0e54ef58faa37f243ac3af01363bd20a0c161028221d2799c165208d3c567b692449d2f0ec482e4c4d83ca078c1f14c4988423f025b4ca1b001e295a4c4c14b13112d9e2d292969503067c4b8896f1ded29fe21e8bb494fb4ca42cb4a75815a067c0794a2f945e1132538c1e103c60be2533cb6915f60fd45b3416782ce3c34211416782ce058c2114a5b834a0f544e74a53818a09cc89a87b8946f04540e1451b946e14a428d8dce946f35c46c682811ab506a60d481c29447288c3a8874d1d2d288e752874f1d31284e83a8440927b00ac0d692bc8c03139c21e860092771ab47ed4797805e17ec23a851308863ccc321431985661a8a0e2c163245902c63b985b1033e3cfc3e585330a6e14e43dc80b11e1905b618c8a5b0806296c869831914b649ec0b681c514f905b618c8a5b142624f449d81cf144610040d5816c838b1f5c52d416da5a2438c78a81c5014a05b401580bf25f90c6652d831914fa1f5c97d831914fa296c3cb8a81146e3d22523c40b215928de18c8a7d0f2e2a042d490830f86171418c8a7d0a6e1e5c54085a914b61dcc81492268f2f420c3e18a37063229f45298a5b0ee20f949088a7f219a288c2db819b0b561c7480390b50b8a14dc5338a7114ea135c34585a5093a291c451871111761e5c626874b0db23122523c49d08ae296c77f84bd0d3a033c3df840d148d484652d831926c5420e18c8a7d14b6420c3378a7ea107420c5118a710632003a841ca5b0632433453e431994b624f449d87d50632284c0e78a231f63103c0cf90cb036a10ae0a9921086333ec452d87d5075610ac1f8840d0632291a7d8c93d1276420c7d8926ea107296c49e893b21060eb4937ca7f0f8a064c5405083927a24ec0c98a810f8a420c06d8a7ea107284c52d8537253a420c53f87c515023d5c937529d942616e452d893d127615cc7ff840f24dd0f1e2a984e50eb20f1c894526f839e288a18cca5b06324a545114319a6be296c7a9803b02960eac93782a5127a24ec94e80b926d200ac0b5831903e648c483085d726654da652d80871ea54a76529819b24de2a0451b929d14e14d7e52d8f530076052c1d5926f1502294c49e893b0ae24d7c1e8816100ba288c015819b14e202e494e8a36a4df49bc1d58a5aa4df296c3e68a5b0b6224f449d84310ee6489c7d0cb450d92244a454c77107ca49ba411c5711f41202602b859510dd15ee2db88a511522024411857aa6cf3d1c20c877f0a7e4d962a292d101621f021b4c3690ef641a29b1c66f14f93ec649e893b20dd15ae2b58fb0a6c3058c9afc14b10eb0ecc43a535d82de3b3a9adce9f1b260a146fc53598e4218343b052b389b644a495988c894570c1442988d92335220e5158882a6af1cdc3df53558c2211429a9c4ab08e611028ccc035233113b625c84eca333181414791991e563b1a9a8d22b13a94d3e5bb8b730f8a2dd28d8d1b107894d36316916aa3af475c52e531f8f8a4c7a9a5c5bb14b94d269a48035007234f29a4cd27006e361a9a3c609006a0f128e0c033238201e29a2c5ff07894cb61b2932c908f20f44239343840a001c12e53418b2a072a93fc6b71eda20da89fc40f22793d5e207913e9113016c87a47f5833e3d5a257c899095d05560aa927e8e1f049c28986f902721fd4387444582722224222533f824e04da8eaca8b23aa2b1a99eccc908ea3a2299dc0270032030299cc025002e030299bc49f09a94b0600e802301e947068e081d689e713cc9605335815e09e2999c24f048e017c10d5331883206ac8178ee50a8a478c0e5532d9eca206c8d285d106614c8e0578270895f10f425753118bf218ac23b86408a93182c2a452678efe499a97ec1ab0efe)) (q (ReplayFast.packedGroup 6 0x844b2892701e633544c0872d086a45344bc870b262e1f544bd87c51a42394c066831499ab4af466a4315862a259a66ac5b1003214243b990268bcb3b541dc82dd072a006428489450aba25942f289810b621dcc95e90268bcb25142ae8965124e074c4bd89750f0a249c4a28435003217bc2ee80210bca487c4b9809d12f21cb421e80750e1633524b2d00312f625d42ce8f8b13021f1496388cb0e224a9405e89649e3f074c4bd4dd59bde37541448d6088170ee401085ab0fd21c742e2853908153bce06689669dab0ee40138021081e4b441d48427063e0c3407a4eb187724c242124dad8ac24462635c56f23d92a064a081cd12f927f66fc8e3505023a7a4fdc157204527e621080e105f50bf611782fc927f24fc49a44a18ac241421dcc3b9126a128493e895289430ee449a82dd072a10d440a89c113f227544e284ff13b210d42f785dd09b221a44ee8f1f139a1284396870b1d6127e64e291e7086a20544e091fb13ba48ac1e3931293eb1e441aa85a693cb03644b849a183a627522f2c435086e26821dcc3b90bca27524d0c56709f23e322f2c7d320e2254c07e8019004e00842f281cd12e21c7429b8539166603d40e145e5839a2a021dcc2dd072a138c1dc893f1daa27042f289dd23f624ba2f2c9d9086a17743c287c50ee245744658711075e45340a589cd0e161e4c1f2925f24610ee62ce89c48743107c02b816f26810b761dc82dd0742179449f48458f9e37f22f2c2dd01fa0ee400c8021108a02742f2912f1342086c8b749a18fa222f62049088908b1cdc3e8884487431cdc3ed89d50fa20e84422c56d076e21121d0c7db05ba03f439b89d5072a0ee445e840f0fa24d5c8648595074226a44af8019004e008404e89e500ea44bc07a899d019a0fcc63543a1804e00841d0816f070e072c4bbc2f101e924fe0e98952924b152c77948bd81fa4792217c1d312c50b7645e83ad117a25dc3e887db077224940138021127e249c2079357085e4b4416e80f4927f073c49f4977917a0eb49114313881a0c4c21648bd926a1f6c4ea83b912a6479c3ed89d5138a16741ca865f13821cdc1dc8953077a17ac01385e500423cdc3e78b33133609e410d89c5086a14944bb89cc884b058c4d043b9884a22f44fa814b07720ef401485ef06c20d040c6823b06ad27d690d84249343009c01090a4884b10943ed893513ea07444ea48bd884a15c43ed88bd13aa24d44d08feb125f07444b848bd8fb622f48f789a8917b109400c8029004e008445e91ef125e07447e08968917b00640148027004247bc49781d112d2058c85044258fb60e5479584251f6a2772212c9c5093a275426d8435229a27344fc842502c647e44b888bd138127e621a914d139a152c28287712566066c4fad36112e1278624e89a2917b1694282843d0a9a22f444b88ad095a27263c38514934b058c2124977893a115c26c843d0f5612bc45184bd058a0b2c6d647ab887a154494e8eff02f21eaa32fc4fd0cbd256e39b87cf166524e63bf85ab034a417a1cac395139111ae0d5905e872b0ea494f921713fa3d544fd8395134a1cc401485ef068216dc4ad838d13c211ac4bb904b13ea4c9c49c446b9eaa00a42f783950682485c2db895b08d6073c4fc49e1a42e27f47aa89fb0f8a27e423590cd12ed24e690b8f550bde0e540148341127116de21a85ef075645340a5905a88d7485c4fe8f5513f610d490e89f50e1617bc2d58395134a057c2db873100520d0498b87d712b63d8c1c689e108d604c449cc3a920b5102e7678f0d0816045c87a4395872a256c87089f910e6073c4bb4395a1c227e41ca8938a1c30e5420492dc92734894439893912ed42967e090a19e1a102c07a4f55875a3d544bb90578fa247ca7aac66f1ea93fae39d816f24b124e60e889389eab27e40e781d112b624e4795c3b924493b3633486050d1a3cac8bb46a78cee45e2352c6a50b9e1a9a737c697254511ee21e8ff7095a226c449817908f534e60e9816c96cb14e438e4b6386a21d7a5adcca1111f0414634487f814a21fc87a447f88ae10f424e847f111e12f25aac6610dd921562da84d908ae14142d0843d1d9a1fda0ecc1d90c5a215259bcb371a7205fc63a4b3782f605e46594af190ce3faa553c2452142093a51dc31f232928667ec883284bf097c05888328fc3003c59b425f84be20cc979800c84bf20cc82b8833154e097c2dc800d0fc228ec50c47e18fc2097c5788b55150d2bc68998aef08ce48140e690a515e63e7c5788af9887a0ea47374aa790663d540064a3d80ea265e2d093828eab2b343aa49958e7619841d2876690674384553920510662be40e78b630fb62d940078b5a906720cc5b190cd001920ce8708aa7132e26540e9800d106628f2870d0e115f2415400650e1a62e2d8c93e938c829b15947b3814d0b5e067c81d83d09e6b0ec412645638ac63cd2867c09b25f928ee9028a33001e28ea76bc1631dad3e0e21090ce85bf153c38590e085bb0b7c16e92d095df003457785671f052d562dc9205153e19bc0078aa495df16e4902866f16aa4334577800f16a54e4e20f92cca72322e445680f8a7030c7c9c050a595ee42945434f6f83c2077c1234a71803e00940798a70830b3dbc0c243378a9a10f426c8457066d4e3e1689322a123424451984e51461065e0cb83e2a3bf) (ReplayFast.packedGroup 6 0x20862d188208a4700e4291446b8b4a11aa19bc5a1066d25963be938a92c3103c9c247df8fbe421a039c03900e5257e3a18a5292bb180c9a944f3810a13ca4a6c7e5247d1e460138790924b167449244bd850212f24a0c113260524ee24f893a92730ba492140b5816a499249bc0b5239d24c68fa80c2923347dc06148bb8cfa4c52453c7c9253120862a78efc8f2300947eb47398b423fda32fc099222117960418bea8b4f16a45c6433382ae0cca2cfc7390c6645ea2ccc17d00f514be2d78f708a47182c50944c3808e476c8828aec897f181476344bd855602848dc44af941e28542738ace894318148bb446b89ba4a5a049c56f0126063a213c4271b960ae467c442785660ac468e4425820a0c0c4298f2911b23b1c2e492f088170bac8c4440382f60e3a200cb1916261c2c58b43958d823d2218ec42121890c363b987c90f7907160f990608187481c06141bd8a9e14142da84572721030e0de80c312722752061c1c50e8a0c3491580c301b247a2186d20103790b7629b8912837b0c3416e80c3038a06f43eb87cd136a0e543a285ef0052148a186c1bd13590b760de89ad018606f418689b505ba06f418689b501860c744d791f9072b073c4a7431d838a06f418689b50aaa030c21a81cf129e0c7490b89b9229a167c4d892a113650c760e281bd061a26d43e2921713710c3649180c3037a41c449881cd129d0b760e88930818706f418689ad05ba06f4061830d219a26d2186c30d01860b740e2893912be4804503839510e63c444d485390e620e3482889ff063a04c420190ae863b0c741cac9390186275218ac79106a6169a186c2dd0402030c0de93171369030e16e846b01864c2421280c3837a0c344a780c303a60c5449840c3872a030c0de830d135e137c22b894f095e07142aa85b51366141482488c909860ee6398815d11710c3620090e90772009c01080f5061a4652061c40b0772030c38284351b5a102c21380c3038a074c0b6870b114d109e061840b038a12fc4ae870b2402258a061c4a10816100425781c5072a0064439920121d2030c4b1895d129a167c398895909b640441048131071643042139113022a4b4a061c40b240221cc25781c5072a030c4d38a030e620e342cf820909b627b2061c40b08023b3c29c81c521d221cc25783950b36155406185190c8e24144658ed3258e268a061c1d30b36030c0bd859920920824464852f0e6222844f084bc8b3310d421b84d709b612440898936881712bc0e281bd072a253c2058f571372167c439899f0e620e3410484db1361130e439899e881706f40e284bf13661c2c20544bf8e0a10d46d6446b85ba06f44d681ab095e10d421b84190efe11ac2cc8f47038e14e42a280c320622d0434e86d10d96123c0e28555097e27a455c44c189862d0225fc39513d212fc260845713bd12be0de87c3095e26b42dbd031098715147a344af838a1f140de840308173d5c4dc44038f86435216ec1c5037a25b416e897b08061f142054403872a0b744bd84af098606f44b6877f0042009c4b88fa901f61f5420192a90d3a0eac9418429124e16dc68944c389c6137c49391f912e512be0e282dd037a25b41ca802900320084013897b128a48044c084af03da25a2257c59f0f8a15542f285b3119a231421a89191da625e438289fa881748044c042dd837a24e44b641c585ba071433781bd127226b20e2c1c513aa07140de89b507ae0b720e2c2dd038a102c19281bd135a103c1db9282881706f416e81c5095e14ac20544af837a102c25783d712e112be25783d7138912be32f859d072a127434e89e9086a073c1eb89c112a63bfc8a688a3095e2732205c96d039e102c4a741c585ba06f441081c509860f5c497452b8e6e1f3c93541c585ba20840de8027004214ac4d681d3038a254a40fc56d092914ae410881f037a1094295481f804e008420090e9103e03d2453d201128520860de893107ae24d240fc7e5148d16de0658ef28a57074c4a744c383a225b2205cf2b13590c9639b87cf20610b7616e832526122762192c395037a26dc16e83250816281223dc5131a7d102e4b082dd037a26dc0e7897d13b20ee62008a3a864b25844f9849d240202f47898a09243e264c4f38be514021a2c22b84d90ab611ea16ec1bd136e24e416e89611282074c50242dd92820b744be832503a22812192d22113b10b760de89b7004e00840e2c1c51dae03d20dece53037a0ee416e8325140a130c4be8eb112c2102c3ea913e898706f416e83b9077a17bc01484c312c2148e1cf83410b6d130e16e81bd064a073c502440b83a62502192d317037a0b744b083b9037a0b743f4840b1e962a0218ac4350faa103c94190cb19b214841a98522837b0ee40de87e91e960064013930125b10c4e2068cfc837b394c7a78d21062a066c1dc83bd072a257c503815b0ee2485419289f1093a003c2d287c312ca0c4c0db83950b6a17ac013802104f203ec4ce80cf037a207c41088bb114e14ac6008c05055a130a7a7c3b9242e15542dc8d21062a0e540e7921512c625643e292c711961c443ac80bd12913b5600789f09ca7485c1dc4d2187720b741de85ef00520e7c1a0814b1ea616dc3e68f4f04660eac4b5496587ee0fd44ce8ef51351179626d8974862b3b5421a85e5229a25e42a783b905ba0e542f780270bba))) (q (q (ReplayFast.packedGroup 6 0x884611838506ca2e121f7c05918360fa41aa8c3b185a1e3461b878907271b5c61e4391986a308c6158059183614f429f853306aa0d2461d876518520e143a7836516750c2e22182b307d50c0e283853b0a66204c24a4187830e2fcc02c8c1b06060d54609802f043a08c411a8c23185630d4029862b061630c423a85990ffa3d941038365069630a2185c05300b2306c1aa8c13005e141c7a68467069616644d18c288607061c02c8c1b0a0e30ec181821d046208d46118c2b186a17ec3a78813186a18ac5f9805300b2306c61884750c86236c7b2820706ca0d24614430380b2306c181823118550c0e0c38bf3182600bc02c8c1b0a0e05f410e8235184630d4029862b0bf61d3c3cb8c311e9a119c9b5418780b208cc60d405980b230ac185823d0b92304c02c8c2b061600f40c3850706a630ec6168425186a17fc181827b03ce14ec29982a3017a0e4c8ed83ef0f1230f41c88c0320661b74898439180b230ac185830303ce0a8c1c98425186a309c1c888271eca17441158c228ba318ac97845c982620fa223cc5ff0a0510961858059048630aa1f4c58f20c50c2e1f4830b184e016411f8c2a87d32fcc61a8181186a2fcc01883911062230c2ff83e91866109423c43e997e600c41c8883111860c2c613830300b230ac14f8c3726220fa2212c30b0daa309a185cbf3084a30cc0878031072220a4428830304f60c2a212cbf30b92060421245c997e61724212cc350d9a30d45f980310722209c7b284248b9300c41c8882f100a05dc6018831118617fc8ce8c3912ee308c281c62b0c8111e68ce8c38884b30e402c8c2b084a110e15991aa884b08b46114391860609ec780432f8c621092196c82926890606283818086070cbc196860906060164615847917e600c411f8c3508860f1441888c3072111e61818059047a30aa221c62b07d30894611432f985a30f490289af0b1a0c0c29e86c90f710cb661d80591856163c2c1903a8607309c616828900b24df4615405980b2308c19683e9065e08bc5f9817f0605109628585090c1a41ea197cc2703c21094601810b065d1096080822f17e50fa61968c27185a0a2461a85ff03d620a44288059184607841f48bf31362300c082830a8727141c01c839287d30cb41c581e700de093a1c9d1db18610cb602c8c2303c2142c284832d187218d41138bf300620fa433885f50bee183430a83c5186a30ec416874f10d605fc1c943e980b2308c11480591846089c5f98031185a26bc780882d1ed621e44358c370a16143461a84251862110c61d874f0f1a46b41f48c288887141c82c442580b2308c1968c39044e2fcc0188c2d135e3c04417888b186e11d44ae8c3312ee300c02880ff2381100e23a8bb4865b01646118227045230d4312832c87bf163486843918c821ba423b8c32865b17fc2838bf300624d1441888c30c7e19043a7846708ea30ec5a88c3086072fcc0188c270716079c127832d186e21c4145882f060620140278076865b00c428391db1862182c1e2882f100a01f423986d918650c0e1c581e71e0220b4414886b10a20e3c1818361054a2a9a0c0c46708ea3e7c618417780a2040403c40598a0e17241ef882f100a1744618803900b20d9461481e502ee26c45f98053232606040bf810d00f630cc23a86e7186906061ef882f100a1744618803900b20d9461481e502ee26c45f980532326042c6134177985a0f7c2e88c310072300c0bb818102360e420c0c17707be17446188039180646c461c832d185a20b443581810723309c14482b1084906062c7853f0386160c29987b30b86090461e838b0a7a14cc61a87670ea22cac54b417787be1744618803918060154417880517e603fc8c94059985a0f7c2e88c31007220b443588271eca07fc1c581e708060e441c78c130e8a05cc0bf818102ee010c5f98059184e0a243f882470f0a079c285844118760d643c681e5186e26c43068623180511063078ed880b3046c02c824118690166417888b104e3d941c58bf10a06403c3a4804f00b2015404e87f71806119c32389b1088211e422146238a16142402a91b1040e30e4311907a90371e3441945d19062230c41788050a0e011c2e88c3522c64d545f984670062014c0bf807a8ba3141c023862b0c8218fc233874f169e30ea1efc50707be141c2e4432d8a0e0cb42e4c60b0c0a30c48ed8c36865b0cb441a88290a0e0f7e1e281eb007230c48ed89af18590cb661783670a0e0cb440d882707be403c1038c350b920f1401c80311862458c5f943df8a0e000402983c5268a2fcc3058c3522c630c2196c32d18590cbe4d88bf2865b30bc1b3853d071614fc0ff83870b1e1634285850d07be0d0461483bf065a0cbc00485d0936300ec284850d014a2eaa4d7c28f050630da4d6c5330b2d13b608184ab09d926a6316919b134f1dbc35149a3a65a1ff24cfc507256903c6010802701e126762a68f868f6f15043db84cc933710f45f64993815e03c2254c4a9084526065db843d179d22ae3a18422910f075c25f8e8287ab0f5490744ed92ba11cc44388ab09d925e60d590768e371c6c0648a7a925b030c4b38931133a13dc49640f98e1603e24b3cfcd0185252e23a8cda925b24b44cd81d303a2252c94a896687df0fbc76343e987220fa41b0937092ef029408b84c900ca25da4b4c7c91f41) (ReplayFast.packedGroup 6 0x152601a854894570ac451544a782e6129a1dcc55d0771034605080d0986b17fc8c140ad8b2602b2619c4d9216d30c62888496985f12e4616c2cb135115ee2bd8c1696fb1cf41e04b2388421d220a3c4210d72443c0a38b5096072df458180cd164530ae0d5925495c30cec7ba426b8d5a09ac570449f893e49fa60bc49d182d21ee3a1816f083e14c443d496992d21b8449849f988421ae40708b5093db1ae44fc499d989a27b432b899c8e4b3db481441598f921c920a3c159028e1e82614c43708722b423a4c7491f01309e7328ddf058a340a611d13302d9306e06184f70a51305e26c901c9827243474b4c058a8a2fea601c6d51d213006647898497ef1adc8344bf3a2a61d92267c4cf01852fc629c81c288ff153426c847e81af030c06b4bed887a3a223b1c5b50ec5031e06382469143115c26c88a120252fae331931c97cb1adc7734be39496289c3e98fcd01ee29e40678d109777175c32b933295cb0c6c57249b788420e540d380c3136d0e56210839501de15140e44bab8f7a2e363be933496772cec5a04b8799fe2fdc6e74b8588323b925a8c7bf0f7a15149a04b4fa0622cee20c85451f350f8e20c81ab07c503c621c80f0802f007c0f0801703be3bb4123832301392cae658906a963b1b0485d4ae58d2e195c37a4ae1893e1a0a1c1c73f07052b762c8859307b91c1e731828b1b011486290870680af107c290805690f7195c934887b254d2b56859882495a3135406149ed849a46dc12449eb979e1f145e6492392462f8c4f58b1d039e074456a814b248205b24f5cbbb12462f8c2078fc115aa27ac05d8d3893d727b44918be313d6103c7e08ad5224e34e2491cbbb1246433458e4acf8d7210843de492392462b5483887d71775248e5dd81cd124605b21bec0b507a90dee1bd837d03092af600b801f0ae215b404e4ab993720c8c87c812095031adc07184f709a23c8c2c9927494f713945a64a678b120f824ffc27d1bed274e6ea89ff0506274a4ffc9ff1b11294e05d80970ade40348ab9248948f1de41a583e094770ac47be85d0942b014c31590da942732841418c92941f34cc13e8d2e941314d429b863a940737d415c8cfa903b00cc40e49b9887226e2500c239086127fe6ea827f1aed274e6f7827d1c55209695d882513a638d2412c82504fe35fa294c43708721334061451b8a3614a44ff827f051a35924ffcd7b050e355a294c51b0a520a3c6ec485b8676216a4f9c0a913e31da496587a693d308dc21847df84ea1f7c13b499d8c9617d23bac5a113391c5e38b8d811bbe09f471047178e2e37341448d588e2f0a0c13f8d6e8b5b16b43ba87170f4926e621b89b90185279e7be8194930b1aec061898493c3192c7e349df856236aa4dcc4f7099d26de3d08f028e771cec0bc817b19291cee639817f1a590e1e39d8fa7070d192632482608e73127439c46bf8d7e1d0485d49b58e6e484216ec2dd1e7926ce0c8816112d505961ab896b036a00748af408982ca02224d7c5910f6a13524d1c5870f7125e63bf8706922300441d4831f03ee2a9a47cc70b1249231e0b1818e9037475440d81d3039a2c5245fca67117e0fcc1fc8b0a917f423c583488b9bce37a43a58de290f315b439b87cf1fdd21de2d88ee290731c9c7e388769037475452e81cf14351fde20c897882330bac02d84c902321fce05780f4827701dc09d91aa8fe3045487a47cd808e14ba3cbc28102020aac25e8f51060d11be56e846f0a96154457047658546146c90247498ef61df44c290fc8e1b331c66487871985190e0f081e305ed14863bd877d10f643f2078c4370186246407886b709a9115622a86ed0c22183c29046238c3a32c2304c5bd1b89172615e82c51b81166630c90fe8a130b9c991442582f204f21f7c2e3264506561598194872712247f8439185720c1a181cc1718ca144c62f41dd85660772157c2af2351080e31285fb0e9e18fa0eec365032b18b4101418786ca080a0c0c2ad233d016602c8c1b03e6016460d83e906aa30ec1a48c290df20d3c6158c2d030e309c0ef850707de10948ed8c310c0e06541f28181136208ec1108c03186a308c2e8874f106a231c386418183ba016460d83e9069e30ac1aa8c3b17e60e4461a83030e9e06040a5817f15a10e462c6858300b2306c1f4835507221e9436b84248723016460d83e906aa30ec212834f18560e443a7874d072630d21c8c1dd07de30b40ca83e500b2306c1f4834f1856052c0bf8ae483bb30b41f7819507ca016460d83e906aa30ec283842523b630c43038433069230a437c81dd069e077c28585090a7a14cc3a287650c9e1c34111832f0cce23e46118c390c5a22fa0cac05918360fa41a78c2b06aa30ec283853f0a6600349028c3d07222fcc0ca817f1542166438587e5154916663e688328723016460d83e9069e08ec1108390884b016460d83e906aa30ec6168187184e16342c18c370f520a3440d43ef87de016460d83e906aa30ec1a48c290df20d3c615858d0b1e0f840c38c2703be14f429f8583084a08ec111891117e6308c1b287f3170e3d6c3d48839065e110c61c442580b2306c1f4834f18560d5461d853d0a6610921f7c05918360fa41a78c2b06aa30ec29e853307de109661a87650e9e016460d83e9069e30ac2c6858f06920f84614853d0a7e052c55e817f17e6)) (q (ReplayFast.packedGroup 6 0x4672347c467050a37e4054827b20f23a8c302803109ae1a3c6888051020601e43fe88071eca230c8cd919d1b8a08a474c468f815241e408a87ed05a21a047ed887e89433a7c30284a11d22047c9698043008e350c7448549062518464148870894302a483c81e309ae14a42508e89008e113c22692d30bb209d42f28fe08943096474f84d712ba223419186eb100e4b4c30880431a850bd66c9860519920bd4748811f09421a3c41388311872011c46088c31d324b4c6fc871308ce467436a8ea28e2719ac74885b90a021b5425b8ea30c4a1a7a347ce891d22181466481d71062230c1894611845208fc6e28e6900a64dd2189c6e70daa3a64751847523390bd66c98a1d1d12011c26b8605199200c4250882f106220143fc88c305ea1a3c308861b1d323a9423b9377062639a2347c0471992413c7b884670ac201e4027805100a634446e2822905ae1c4c3f842f581fa13a496982f50d1d28766c98605199200c483a895c84bb28741838853109e23bc7a1825d0b96173c3204a1d854e08846e24a1191de24568ce85698d8e3a8a1eec23b223d0bd63358df884b7185c827425988ee11cc74c93791d11051e2338241044e3a6423c8dc48197032c2d581471e261c742e28539022e3c346968568828f032c2d58147034a315c48a83111e322874006825b13fa20947b08259008a1864775869a84b70c4471a8f19001a096c74f8c570b56284413781e31ec641c40d2902126760bd434d877919be165c1ee86ff016a3efc325909485eb48ec02383110cae166474c927305c64cf417a8a5484b70a2c6c98045247509662d581a518ae3d841de8a1104b2186434d8a4719bd09666fc8e35054a364c412825f0f0a1a6c30b8e8903ae209c7a1825904b5284617382e906fa13d48534961814a344248ac961122a3c647e68a10943b16ac7b1896125f615a248ac9610642245212dcd1104b60bcc3368ea28ad341c42d58568942303dc5108d1092c316ac62b8c2a876b119c28040cb828e16dc0a383b5019521ce2e88dc490ab153442a40cb819624643bf8acd143a14ac381c6ab0d62304a1dac1472586032e7f280ca85eb38d46888101199200ec115923b05e9032e1da8b150196344407b86b70a5628421dac70310e610c41d683b490e72c0471a8a2506024bec57a40cb8196033c0648a7314ee1adc29540cb96f2292400780cb0a562e02381c321103648bc7688ab5162907565de8bcb087a2eca0cdc4210d722d420a3c19b036e067c0a3871d0b5641c47a590070a7206d478680a5008603040da8043206609ec664831b1c6a042c0ea41478336051c4338919227e294c4e884fd1fc21c0a18ec27b0181051e0cd814710e637f420f83a1272639f435b840b14ba37e45b98bbd178a0aa426e8c031c69051e0cd819f12c22ccc624831d0a8a030c65a8fab159e1ae44ad8ac713a22e445e88bd3071a051c188926917961bb434282de8ca715b432949618336103c5b98a5d12c238d4304810b020a37e46648d11266a102c02d85e11d46086c1598dc492c32dcc5cf8b9107e639f44b0831b2646287a4b0cd11019a03fc5e28cc90d6e027c1139046881f067c4b090cb081e06d42168043014a4c02541d33d1d31202e05d8f7681a7202c0694a53977a27444ea8bb31fc23e7c5574313847e08f411882251d3233246c98dc50bfe45dc877847883370c4c0cd4a21944246d406480cf14b1288650d8b11019a2bea0cdc19b122b16ac83890070ad344cc7878f9f1d1215a466d419b943a315439b8b15144242a492285870ed616442ca81b514a649e405e8b9f03362ef45e98bc5001a16943b189150eb1294e0a5881a94432874549922f10362e7c05e895f143f37e45b982530019287658a8a11956a2f424a6c4fd14a50ed61da8a8e881302f434d4313929a102450e8fcd20e23d2c38e8537062603dc6888a11039a287c0078be2943f290c0678a6e9423284477c8a96943b3f3483890091e961c749678f9f0a6e3a241898a8d01ee344450e83211c692876082816d143a288450f8a8305721eaa541cafd087a2bfa204d30708124aac5474409a60e2a545938a831dbe102477a86b7227a2c0459080f715ae2892541cb09071a4ae2539ca83001e29ca56bc0cd1a2115a650b81cd15ae15a452f4ad7801e036452b4a179582003c5644a11942e003c5084aaf97da2f2a555c0d90ae92a5e555800f155d182615382ab055a1822547ca8f001e2a5a549c8bf084639f2547ca73039a2b5a546ca8f152610f45464d399582073452b456989f644cc38e8f9f0ad23a245da8bbf087a2f32696cf190b564be2690c2a3241634761bc8f7e9a272e8406c8b0a99fb2f5406c8b1899f303645454cdba3762c3a66ccb9d17421c2c5d14c9584f63b8c3d492cb0a35305e01d889096f7176c9b44b4f819a305a572c1f3063609220fac1f51775182675186091a21032e06480cb16f5267633680530c5a0afc222c2ef040900de01b844492f3076441e41198efe40c45c28b4f018a10640d589791bfe1cf435585bd15ca04644ce4c738c160f1218cc62d063131969008192989b14a48844beb86462faa276c03309d91cbe7c5872e967b3e2c59e4c3d8a1242f21f1c77f07c50b763e582dc987700c40d7495d8066257261cc047090d24ee278893a986f1ac435586b7018617d216fc5a305bd) (q (ReplayFast.packedGroup 6 0x3324003829f18ae4cec99c825d0926011c30b84c30a5e409c22d86731f8e1a6a12ec47704b61b247448ea30c4a190446e8885215a13a41908a5483931b6c00340a18dc2001e66485b918ae001c05080fd03920974154849311c619c437942a983923a4466480fd04ba3a6423b86190542077c0268e89006617f450a8dc50de619c431a869b1f16270441c425d9c6a088c6e286c31d46096622182b31ef9072671a81171a221b6474c86c71d46072427e804c83933324744933d028d028630c80450542077c71a8cc9255a4cec0608df90346029468881010556028474881c91d321bcc23b86710d364a2c41c86b51481072671a8045255a37e415080c1014a3444155810104461b0c33182f904b22902050c2ab1992186462b86c70db23a8c74c80a108ce051c74488130a5e49c47bd4147806617f40bb90d72339028602685011d124cf425b85fd142223c476e40079992315c6c98031000e03f405d80b7017a051c748825d1d3211dc2ff8a151b8a07840508493086a476c30b84c30a5e150c22d845d0a223bdc76d852d1ec204bc37f85f48143097474c800701fa33246c98031017602f40a38e9108ee17fc50a8dc504b63a2405081c91a221a9c412425d8cc6183400380bb017a051c05b8d931992315c9bc8e890392209485986770aee1a6c0d285b10ef2165c23680b48393182c07e8e35030300c480b414781fa045c68886d91d32028427e8aec8143364c2ff8cc900a238d40188e89267a05dc8e087fd100e20947b288c30ba246746e281ef1d45001e6648e351b2600c462b80a11d22043c0038e9908ee17fc50a8dc503c2051c2498435008e476c30b84c30b5e116c22c845d1dee3d842fa85ad0d3602e4288852d0dfa430a0a3ce991c6a3324748810f1b2600c42ff8477142a371453186f3049e136c53286bb216629046fc860905520dd473e40078cc6183471a8e91021e364c9bc82590d863a24751800704f6209495f80a90cee15dc0218f790d35001e3059177238228c4413800705363d0c0c08df8814333246c980310db23a642ff80a108ce0f142ff883111862452050cd930bfe332471a80310d8e3a8c12d8e89267a467446d88dd11c23d94414880503ae05dc13d88251a221a9c2218dc480e7032c17a80730466364c74f803b02364b4c6fc82850142072401d811b25a637e41428605028e237441481ea83933a4408d831b2121028601d811b25a637e4142866b014105d641888c3233902863738e990daa3a8c312803b02364b4c6fc822706363714060888312c101ce17a80cb00e616e47f18e35007604749568df913fa05d4233848d108e3a6468880a1020a09720bac03b023a4ab46fc8e351d3e14041ee8d11047612f474c884311b2088443940739d3e38d46c9828b0c0a0bd4039811d0226344437a8e3522a21dbc74440739d3e38d46c9828b05ea032c0e4846700e63a440928e8922a21bd2092c4ab0a4501ce233828b0c0a315462c84d7091212347448e990072075c039882d1062152c82488110ff2230c46488cd0c82191446285cf0c4e18a434688b920222ea40ba8125026d072674f8e351b260a2c0e48e910dea18148a88e8903ae12ac41885230ff213ac26f91b314de1adc75141c99d3e38d46c9828b007616e428084b7063222343768d110d76072495f90211bf228bc8a682ab1d122cc4596843d165d07262dc85011d3e00ec71a8d93096e0c6437686ad098a1aec4468c570546482c46b8e89089a28bc2d7809d07aa224402e81c90752206a46bcd111d3e38d46c9828b0c0a1dbe01c8105202d0c6614591510d9a3a2475181d70cd2209c4608319062708bc6e242f581960bd43b7823503be332474f85b90626235c08f8493086a204c2b092c91fc1235e74f82351d320a7402292d3018237e40528d11043a371415e91811d12187c022852f0182068c46b81b486270c4c07e811f022a3a44688805112b90c4e0268e89046a3a642fc829d008a4b4c0608df9014a19ac688805106263a44081895c8627140436a8313096e3a8c46d8625058a4dca3b7c2f501960114664876f04f627f495f80a901fa23fc98e8e9f1d3217e44fe827b19920134744933d006628545128dc491ff27f4022827b257e03f474f82390446371402988ff1d22198c4aec04d04b23a24019916912b923fe0298e6901fa38d461c81171d12344401982b110af05fc03b880510ae0c223b7c5b90ede1bd474f8e990bf238d46648a1d08ce211c688810122da1e5c6e28df901520a5c84b8ea3233a23fc1c848479d3e3a642fc8e35008a029408b80c1052e37e433588471b8a25dc3764847854e18ac32088c3108d287671a8e9f1d3233244468d11020245b450e87971b8a02dc05e8df9144b425c376488d822e44823b7ce3519923a7c3b78e91021e198c4464a1f814a4a4a446c04d04b23a242558b53017a298a3b7ce35143e16e4664888d08ce30e474480330d9a3a8c3b78053088620ec402807b03a601e250fc0bd047210c40064a1d808a1e5c9568df8911b140436684b71d4619a4347876f84463712347c4430ede0c6217accc901960bd4347471382fe01f2347cd931d3e38d414585498c0a00c4250c10b202d0e46080839085eb3a7c6c982f5050a37e4054827b20f23a8c3028cc90942119c3478e91023e4b4c02180471a863a243738e990a92) (ReplayFast.packedGroup 6 0x2e00586f084af23043524181845610c2050c2b32321002e039800b1b1e060466280a11a1e1bb461c822f1d0a37040eb82b1105221440828306814301cc0058cc500b6001c08e8765015200ec0c08d8f03c61bb461c848d1d0a40cc32586610cae090c01c81d702e641c4218882d105220444288305054a02842f5802b0fce048c09b8d408143078c13c920905e9002e0038073014203f408b811d18d2320466182b9051619a430288e7202e1e1c01c8035198e32f40058c748143001c03987650142481495f803b19020a2c66140a1800e01cc13d80a11b1a320412b8cf3057218246c585f9097e360411585ce8c1308bc2e7ca2b1aa5095e03980a1190236343348007017e09ec3b286ed053e12346a990330c5a0acc8388501096e0c14351888110b1028613d807304ae028437645498c4a18b46de44bf8c4a1d444c140a19872152425f80a11a1a3a0c2d6d19b15ce075a050c2b30c5a30e405081d71a0e15a6082916a897f36e425f8cf68a9330e41178cbd18d212fe0eb82b90e01095e12b827b000e1d94376829f187236fc74182b30e02075a189d0ef03ad095e13d800700e61d943768c39053e095c2a482a505ce0c4c31680a103ae12fc73b800110fa3d748c840a18cd2028441343139b720c4c6db4257987219a413d85b10b5e06cc9a48887104e230412b8c8d048619840e24549987202fc3b280a903c6152465e8db925fe123402d82b3206624b43f390dc8a931814334827b03ae209c41888c10ff21a343c28257184a02fc3b280a903c6323497f848d00b6067c81980f5036a42d4690866124664d443f3429f853e1bb2291c43715a1144679483c4898b3a3474984770bfe0cb68ce832d11b9051e23a8146897b3a34749817588ee17fc0ba8c3a89430b8c99244798142213a039c6ed00e61bc2236c46708e64de4741445b821e040468443dd824604da0c0ce9b0516363a039c18103fe001c037824500e60f746b88e2f1c6200c4302845b236233fa22dc3dd1c5e38c43348765022e4afc22d862d054a0bbc8d5445ba38e2e1475f44278c5a269c8d5440783c63c1496543dd87ba07fc2038d0d084e3a6c0808f7d2335101e902828b1b1e33cc22182b302023df21eec765022e4afc0088043080e12dc33183dc880f48142038e9b08860acc41e842591021a92203c28b1b1e19a434743dd8a0229d442f4073987209ec0398d711c5238bc7188031110e18142198669105a20c40ec8ecd10221fe437b878505a6183c3ae872d06a6143c2128d3280e709ec0398e9b1b1a110c0188ae7110d01ce1ee8d8f0cd201ca1eec27b0a910c667e388b08303001c0c083dd1aa630e46c380331b1e35c43b28319045a33cc6c080510202116a1eec007030248141ee8007240a1d941168319080e11b47178e2101fe0144018817f00ee18443ff446d80a200c490281010516398c74d845b8572215a203ccff051634321eecdb1051636fa18cc0a905c64a143c0431383ae20ac43e42d39c5e38c471986690f0e1a320c0c27b030236c46a985491b7d060613d8c39045a0b4c0c08d711b0e363c6c08cf3020200cc1c8805110a620048c9418184f606040188e831c52341c3028318830309ec0eb882f100a182c018831300a203fc03b8181076b05fc71041818c160602189c03104f60c4a18cc101202d0c4e2508cfe85eb14049a8927e85a7001c3b2829f81520b8c942837284bb101c21441db85a619f406541c9807246c2069c47722fd032e1499092814323043504079851618148d982b311ca23a47b28f292322000425f4073888618b415982ee800f032c0398079053e001c01d811b018202949698df901421b247488d111d4612e433682c51352089c6e240a18dc201e60038e3500f208ec1108e991b8a028407e811314763442050c00700f20a8411d8e990442371471a803b0b724ab40608df9014a0a9c68885d1107a3d94440884f01423a440848308814308ec74c91730d8e3a2475185fd1dba1c3c25b83b480f3001c0508099000e02840898d11017a01e47488d931c6a16e49b68e8901a61b0c74c847103b637e441282ab0391076e85981ef054a30d46e240d38de63a8c0898d1101fa034c71a8df9104a45c2069c60d1d22044c6888ea3097238d415c8529017a02dc07e81e30cee15dc7dd869b0fbe337c7bc86491e5e08bc5558dc52336015406940a1800e01e47488e350076028495f80c1104a029405590911a22042451984db203e28d2050c00700f23a446c98e35007609ec14d80b91bf2028474c85ff0de6076c233825d1d1210d48ed86170a5e0c4c17a8dc486270a9c15442f583c2017c77b8edb03690aa62ff862b08f2236c46e8f65105208140008ec684bb38d401c852309d2405a0edd36d1d1211c429184db09d21adc53240a1853637e413d91511d1202843618ea28393076c291882909d2469a050c1db104e3d947a18d1f062501e66c98e35007616e408e80a1257e01e2050c5b9023a0a6c03ccdf90ad21b6474c85ff00f2119c244919d1d12237441481da80f30ab436c8e990a024db425b8e891dba4c840ed4007800e0a7c03c821d0d921b8474883231d46371402292ad018237e482380a50cda344425c89a880f3001c6648d930062028474881c91d3211dc2ff825d01fa04546888051239201e212ecd9303923a642ff80a11d22)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d967f286f7a5961ef224fc2150dd6032c08f829323ba4b4c021803b0eca011c37b849f0bc2089410d902d132a140429a93368ecb471c0d280a91e1224dc772899f079e1c3e96f835c8def0a4c8e3811f23ba2e14975449f8762092a10ac323042a3a6c24f83211be60c4411486611b7e0afc9a7449fa5a6010c188829301523c24387421586421d9437b86e70a520c6c90293390b52198432b86630c96144410a87b90f7a127c3db47df9b7632340818cf68ecb4b4c02186f70e1e0b3c3de470f8526471c49b81a5047e19844cf90608b9317246e08dab058a33da37bc6f706364ce237bc6e70a5249a22e4c6f70b920afc68746f79bea0b2c67d46a59b0e0a146f645a99bde0a146c4421597ba20ac27584e117c103266a982851b55002e064800b0b52484a0ecc2e90e91002e06487db0016032435286f509ea13e427f81d91c5a001c35886b9018630fc71787f90b561c3c02691331c521bdc719861d19620852387c7650fbe06941be92668def1d2c3c386f713362f9a37bc74b0f0e2f7a352c00b0d4a0322304c81d19410326003800b0dee03221c2c38520e61ad2246c10d1941032600586b9019103360818cfe81933c640ec8c3f000e1fe400586ab22761adc358935101921bd440388471c6618741a58f6d19621484066931d0c12123402280b71a8a04741e08351049a05ac927837a819b44ec28886b701924d444038e2d269e182442f8e210ea22f1c066870f19fd217e10f870f270d211e7168e2f0e961e1c5ea48078d6e30fc3fc87650fbe02a48a481a50efe02fc05e9147016a165c0d985b71036026c2b79154819344ec9a886b70d5638bc3fc86570d9a198c7b685211c56201c064823b1942013471484ab08e620ae5eb8bd90f8a2f6a064d13b269e38bc3b287df229240c405f80bd01ee3cc42888cff1c52032406684ab1635201e3668e2b0cc6195c35b8e2f0ff238cc4ab8787100e08e4710874d17d22f7c26f8bee900f1d941e787de9003047412447f983be078c3b247df8eca19f45f941d9a27607621ddc3bb10351e5e062840a8edf067c40d470387aa22ea0ecc00b03b2001c37bc6f70cc21bd237bc6f703be1adc06187028def1adc06186b10d561d940f186f7121a21e237bc6b9229202f436687db228d1926324816c8d4731dc7864609852e45220e5cc7703950e163568fbd0d69076678c800b0d46076400342f586860d444ab41d98dee076408e8fe283b31ae437b8f4b269e02f48a48beb009a0e1415391fd0eba088c10f81d905ea11d43a88bb4870b1adc05b867b008a2fac7a580c30d56077c08b86f50c2608e49348223186e3db4285927d070a165c4cf81b30c4e2cdc3048ac8870b067c0d28ef70782018c1c242e592be0b9237bc6b70d72428c3b7822111120a9c9a785ab20e23d8c37b476fa1461dbc35b86b90e1e07643cb82f5043e0a9c9a785ab1ec644cc25f816d148a290c5208a4b186629323cbc751097e297a387c6b70d721c3a3b7c6b70d721b3411d822321461c3c22d8a3f054f1dbc67d82a719ed0e1619c83848edf0aac4ef475d98d20aac64b470f83e621fa37bc1f320411a8e00580070eca19f435186b922924abc905445b88b632fc0848c688d6b091c31a93328d471a8c2d58765015219f435c86b72292482c33d877f034a26b42e146ad982e093a352c6cd15351a8e3b280a90cfa4d4435c86b72292482c33d80bd0d461d9433e86b92292482c0f183af26a2046440d46a3834a031435886b9015219f40f18bbb0a423c2c49c81b306ad0c1647a838480172d54182800b14021bb2182c00b0dda0c1400382390d463d2c376823b044632847188db1008a4ab44ce8dce8d471bb43788e2f227608ec65082231b62014c33186131c6219a40ef93510a4249a44ce87b91b9e15047b686810d46140422282cb022e33fa222c62d08891a8e71882231b6208ec650899d1b9e18b40298e21096e135434f82e711e2236410383651c360d2c1e783490c5e071499142138efe1df465890fd0426083c211468d949629343e28a4886670ccc409441d883a4b32335c5350a6e18ec41b44a1815e1282324cdc31b72144c69443198aa228f2182c6ed060a08ec00543058dda0c1400580070c26077c11c8223063118a63348c2e863302dc37884fd183613dc27f864b022e351421883190cc2306c93e92690f7215142a0806d0c233f8440586110c4f2f4c5ea8bcf176e2f248768bc08c2315d459b86098f8a2b1a182c3050016001c3768613143e30a40ef864b0632011495686f1187219843318a1f04720a7c17c860909ea3c645b78b6d16d62dd45bb8c3313ea2dc2304c66108624d3a2f5c0a52521173e6298c470a2630522d6cf431a3d14465308a5f0f8a2972182c305001512fe085888e891b0694783430584461bb217accb31a06398c3cb8dde853f280c15682ab1a1d07666f88cc11d261e5c685407385163a4a005c00700e6002c65081d904f60a7a169c51111e10a7e01d8765257e047437841d98de201cc0058ca11c6235c40ec8cff0dda30e41178e290b5a36c20ecc0730016328402d8007023a00ec7178e311ae21814334936f1c52075c41887f905a61a343c2800b00e63284003803b023a016c3b2936f1c5210cc6b88e2f0c0a38c433486ed053e12343078db1206619840ec92370dee1cb2158c1111d19) (ReplayFast.packedGroup 6 0x20de20e8005015a200602287df8542411220ec40f185210723dbc5bb09091726348861903be045c2e486f28def011498c440f8646103a266c4cd0f6e117c41b46238b62409a207c0ad000a1b84119832106220b0c43e86f70c4502b6056840f0fbe198440086f290bf047437947df8fbe02b478c47df881e02b40028c1b083a045c089859908b51d9e2dd89d088b71bcc3318c1b000a116c05e92050d361d9c2f686750ce644b43db87b88ecf274c2dd8bbd090b2ecc26c8bc488b7306c002869912262d1490289d3167a16ec4fb89e309b227ba20ec005054e0be447d934e881f02b420e88ff015a10748cb840f015a224420e440f815a107449c800510be09242cc86d90a52116c05287670d26223c207916488b70a9c34687df08b6373c718899d19411076056841d0cc241a491786f3049200ec4438485206643cc44444858b221cdc1ef8005054e30a44ab88e70ada1212473c09d0a02018426a488780760be44ad91bd014a40cc87980f2883b1074056800512ba4d3c28882a7110e239c121803b1112016c879896091cf23a412486230db2043c43e441d800a02b420e82f708420be405288e7048600ec8de86f301e613c44b0c3af0139239e002842112ba4d444b086970d26144412486d9111e239c715810b0005223e7b6888e92c3257405293390182477401d80f30492166436c92690d361ee42a0902492bb1a64489933926762d1220ec2f708420be40528fe5083a0914123803b237a192c33186570db203cc04e8529014a00ec85c915101824534349927f0be21cb48a24887815a23a400282470db2221c43e48ff8cc20edc123485f8d3223fc90293392676004c49685b1204e217c8cb47678ece030247fd0b90ecf00ec1d482448b93192c41c40ad864602b21d2cef71ec10b0e9a7899912d102b600286e10a521b6c05683b10ecd02b61d280a5063600143708311064223fc161887d015a1724288810d1f0a188a2e4d0b900860f9a1d2c0050dc214a436d831106360c842e488ff26ae14ac83489570ece25741d2842292bb48b483447678e6e092c9ac8767157a19aa4abc7370a72150c8b0863b133232c247fc8ff269d24e620682f6925b307c61f827d00b124565a2891291ff4ce44b448fb922626645a248e99b62373c15f8e3091cf1bac27489d0853f0a7c5c348e5845a10c2471c74b17a923766b88ca11c52235c8e0481d994233fc7108e291c5a1d4440e48d79c5211d4716475d8eba3282066c45b019a3282464c4bf0a211e5e3cb85bc8b3f3ef42cf821a9177151479d48b19a1a0a0467d4891848610c2447d2690f7112fe25f8b5a824b38a42398124911b1ae49a740cd819a38aa25fc4bf01fe33fa02ac5f900aa1d441658d1680bb017447d42a7854e4e1a443c5bb0222297237bc10d269519362898d408bdf1cdc326409f83b64aa404f92a90ded0b662f78439130a148a16ac2d905aa4d5a442cddf1cc60a146c0487d9b7637bc15f8e8e900f3b6477d47f180ca1fca271c4e309d613845e244e3975e138c5d94623992e201c66245cb83be188a257c9b710350af66c782851be9085665c8cf2801701943f8400580160c840024007800e3a0423b8cbc805b138c5dc400788e211cc6604005842a002c10e8007042a002c14e802d03b6077c89d86cf0daa08cc11883230622001482e861d05771c5461b4005808a030405580a503be4cec8ee8ef7269e144415d82bd10fa1ed4813899f0366204c375818d166e124c257800501fe342210ac00b0642001c005802d03b60c6c90286d50b520c4419186b710fe0854083934a858f172c74942c18b762dca15ec05918120af461242bb858233dc15d8cfa85830b1c1608daa910732046618285192d21f66828db7057a37aa439c04321bd16a62d48e8c805b44ec016485fa13627823decdeb1b0a0a1473c46eb977a2efc3e28bc0805b002c190802d008a002c14e82350dd6047c06080a526764b4c005823503be001c3de821d046217249a786238e6e41ac3b0902b0c76188a3dec31100151a967728baa8d1314ac5c6906a8c9b1ee493582728bef3b9413987bc805b002c188802c819303246df45cb9b160a146f8402d80160c84016449f8e362c12169c1b51fa6268a10ac14f1a1900b6003800b042a1bac08f885f23ba4ce499d9205093e00b4169922f20d64d5c40d841f0b9608f432690208b971cdc9ab906b0e8a1bac2fb850110ba089435285c9029e032434480550b9617e42228e948bef16444d7930d08be32c42fb86890d4b3a6c6f98cc3133a36fa344c5c9029e032402a8d171d2a33044ce8df08c0741f410d42d3842a1bac08f91dd014a4bac060819f00863fec835402d90be127c0058007269e00b41698e9b1be60b1468642d3893e001c005885f005a4d3c10a86eb023e1724113882b0a22481407f814f99e60a1467d402da69e0854375811f0a22477490280a510fe4bac06084b709e2067c5c29393005a010c01d804710e606d42c385af0f722d1c43e814f1b7e3a6c15f8df2829f1a94301868b0d12053c1298df51ab61524169869e90fb2ef40e98ac090e7086c31b8ffb0f71217e18d800a908f1a8c40d482b992e33141628c68900f0afc64642c3900e0b0c6e082bb1be9201e6f58e7b057e36da161c2c9058636aa3fcc4d5103e140224fc00b000e0a4c054849f059e)) (q (ReplayFast.packedGroup 6 0x34605680d10155060605680ab05e2060411681170de5060605680ab0226039406182ed03c200143a486191a75056605680ab05da0bc49ab40d185da10b2055c0ad02b2089c055820f054e03440c0934f053e42cc00240d182b202b41158221045e034439b83a4854f0564056822b044208bc055820f01a2001435a86c7054e0604288934f0d6e0e84859881b0136138c7158def05563422153c0ad02b208bc1078221045603441c240ab815a056411380ad03c2001417280050d2a0564056822101a2078431a86c7099e3f1c34c840f007602aa0c0c159030202b210ac5d7054d0566160820f01a202b40f0800502b208a411283b71852102418d86e106420b0c288837b07be42cc613875123ba0bd4415849308060852204c3b7185202b40ac8225045207840029359064241ac7fe859517e2084a1dbc1590d9200121bdcd0b1982040c74541598582083c06880052166056414f837b097e1a321bdc20f000a42cc0ac829f18520b0406880ad03c241ac339877b0c9e103412783b7097e28fa0acc20f000a42cc16080d1015a18d420486c30d8e0334288868d0eba0564218839d043601ac261849323fa11d4534837b14d510260568635000a19c40f086c7099e304a1bdc7c514d90b0605681e1000a25a406880050d324cec05681e1122a0344002869923ba4cec34a820f015a078431a86c31f7e3f1c20e821b049e1cfc234415982b238b2107c311041d02ae34c90b9240a02ac053892d11f9083e10782c1054a0344056800506f610249a8888d0de63f940cd8599044208ac3b48577240a452c38b87511da115de34b86930aed166606888c88aef07841098724881b1864150869a88131034869437b815a078400286b905cb30a448a426185ca452c23a837a841f0b0406880ad03c20014107822104564d64815818104c230a437983a50a8a3bc499b85011e1a433c40d43a59cd62174356426184561d8410681e10d8e133c39a8e6b10ba4d7a107c0ad041e0b0406881e1000a1ae413086f285eb185c023852f074a1a6a130cc2921522cac2c8861704c21fe2160c0d1015a07840028229045e0b0436186d90cc230a406689150a210b962048ca0858302b411488e4854f178434d4215842a3a12068c32301a1085668382c51bd90346056800513720344153822d0de613f410a82c104b60bd417290b31fca1da2172d2050456087c11680fd03c20a7c8a5837b05ca1d143a5934f041a0c1c30a869b1fc24b7a183ce3313fe364217ac0d1015a00144dc81e112290b9618388c310b20c243048cfe85830ea4153421581a202b4153822d0de613f4115821f01fa001413d829b04b60a7c10a82e4854f034405682f5054e26e405681e1000a15dc1278619058219dc8598f150d350b0600280ad03c226e406882a70aee093c37984fd08620b0407e861922ea207427b829f0612213c4608599269e1a6c10686670c8a3f84375862703aa1f1453f89ea8c8b3a148c58e808b3302b40f0891500090b0630c87c70d3617841604577800a1b640904485890a139426d8bae8813325c13e8c8086f7361c2bb8e28860f17f4322863f08ea189466242a781a202b415382f5845e217a153c0050d261a5c06889b9015a0784150888f049d0856429884f1e523d0c10a81d71d0a341c65c8dec842b363c10a8d5a81a302b400286c7054e0342172c30719fe328402888dc81a3001436180ad0d7210c417a86b5049e0e8404a80d1017a4814172914b0e2e1d442ba40d1800a02b4068867126b210220accd0b055637c2068c6b70d721b0c31a86711372078434a81591f7e0344290850b0b32476c35a824f102a0dec04a85728b3318d4338868885eb001405686c704420482160d35916550a9e115812084c314d42a0916081a309843b040ad815a1adc35c80d10d820bd400240d1800a02b436486b921660a9c2cc86c701a248144e9887d0d720b02068c599015a001436186c9049200ec35c90b3054e034436389310d3221f44468999245e19322ccc0ad0d72001485986c712621ac435b86c90ce2077c20e82f518261b0411b82a70862223223ec4dd09d22f12068c005015a1b2435c90b305ea044c1538095013221f407e86c70d862dcc554847d039e034217ac6c712621b0c36482490b32447417a824c88fb2db423e8b7290fb02b400286c30d92465c4f4908a81a336ec7458d091bde18ac06846c1822622220ecc6c10186078c0ec48478b6206842cb4839958e0e345c848379bda34bc2898df68e071ed438147b79d1632fc23a8e7e8d1318640ef88388c9b02e4423457784fa37b2267c4370872133a266c60d111d02b600284cd0159148e291857726a2184634482e726ad15de33b81e31eda44b49358f16815b001405680a9107e3f942bb452383c6245434c830d004e10e429182e7107d172e00d909e8b9316c48ff44cd853602b2207c0a91f090386742864d1d4102b605684cd01c2001430c81df0e6e172460d8369081d17268358591007e08ec11b922f0b9626d48198522899b13340708f350cc20382266c0e1015a001430c81df0e6e1b6c3708529081f19ac5b185ca81c303842078f18883b18640ef86911071038605681df000a186441b8c1b0a42107420781170226172405286f30472198c44792690cea1ee426688f30dd603849a787b710f9038607080dd0c21) (ReplayFast.packedGroup 6 0x23e17287d7117a4334337808f071610c412f838d15d20c7c516425fa7022bda047c2e50fae4024967808f15de19bc902825f16b23e7c57c425f85ca1f5c45e90cd240a097c3f08ae884bf0b9412f92cf011e1c2c19387d70e3a14dc29985ab240a05743988ed3217e0e04481813110c606d42c985950f721eec33583f106d60f0c1d48de8864f0b942d59287219a19bc9028b4315d6003c59f42e5801a0f5c9028b6105ca20ac57a42e5864e04c41728a3910ce172c551898f132248147ec8157101620cc047886102de11ac59c432785ca28e44c789910bae0b9451c88670b962a8c4c78991240a3b3c43083f1143218dc05d802b02d63dd459c832702ba0e343988f211da518de1728a39131e26443859015011d172e2e582e5801a0b9431b8aa287af263c4c887d11f620f5c57a42e585ca415457a42e5a40a0b945b0882b801e2d5a31bc98f1322073457a85778faa3ec215dc7cf1d2e14ac2bb82ba87af1f441d682e515463e248f042e587ae0eb43e8814b1ea615c421882330c6d023e0478b5d001a43341728af2811f20ac579898d131621140b68f371f0600340479126908b21140e98aa0908b0034415905515e520ae00681d1105605b2172d20516ba19bc1728b5e9057263405d898b224e2bcc0e79309154120764fe827f051a385a401d35b100636a41438d6a90070a0c1478e169003078c85847f98ff2353c1628cec8ff30b2c15f8cee8fe30a1c677473b8e7631e41438b368e0f02bc49b8f090b2d1af63838e2081cb146c05491c704ee4b2c35e8f1a81af039406b47df83e605923cbc3a90f2d1f1e3ea84308f6f347413c47b598ce31842898c188f43022c96447978faa480a3c1c35f02560d62275c4eb22b908262ce82088b3716742cd89228ebb189c74c47558c4e395a39fc78b19cd1cd66758cd70a2631ea392cf6d205d14662a885188bbb009c00d80130046129449e42d9894a1dfc16c885b0ea90b6606180e50bba0b6238bc1e503be0d62381c9f310491bde4698a5880af05bc06287430d1a015a356c1f306b91a9e27e86f08d2b0ec41af438388220e0a153c419054d0e0e0d588eb1f3a0cd484c433986720e0a346c5d903fa1a5c9054689944639a2153c4c1054e37fa335c2e90e05196e3e489148c9f01049b744cf899e442a14fc38d053d027e149809e8c9b143442346118f9e1842108c5f9233905c60b8821084d71e0c1354317862e27b2322c2e30fe118e608e8113099e2bc20b2d0c102c918de1b189b2832f1e0c0cb463581de030c3d04005800a38d2313c7c3000910a64af8423085118262728a54861b1f243b984a90619023e04789108c0721ac40145d790ce438a16dc2db05e61bba294c5291595172e93e8a388aef0ec4390865a842741bc3e78737076215dc298866107821c847fe85210f6a084a2bbc6610aed167e69b8e3d0a26393a2ccc54b235d0f8e0f281e307c626aa2bfcab107ee2a622bbc3970e861f3c74b885d002e3ff442287150e4203c461b821320d514c63e78e968a53074c530452394c22f4c0e98aca89c72f4c58c81d114c10a46129868b05222124426886d113e22a42bf8b66895b13ac2748bac88d71cc41c690ae80af107c298805688d310848208b32813f02a404f445b80ea3f2a214d1350bed10764508896881310f455f4403893a115c26c88b9112e12b21dcc54d132d0e862da83a0876f1c7429c8f0d022e2a6a1d2c55b00ea139c7fc43a188ae0ee2109c2130cd50e0638585a317520e0487b439d82ae05b21c2c0c1204e029429f8f0c803f007c010935e803f4d7c2e58011003e016c351437b8fc62b22183ccf915910bd60e68b1685cb003c49142d398ee3b3a161cb6914bd0b0669c8b0e854f478c874429f8e623fa2130d05302d909760cf936683731d647e7846a8303285c54541598b4606e2068ca5f162e073456440ad8b562cd42e040ab94be2ed42738bbe801711dc8e18c3a800b001406886c902b202ac05682d700ca0c8c18d92eb2726086c2eb86390dc20b5c00590250d35056600280d1015a02ac16b806506460982068c0ad015601940f0800501a205640c0822f045610c4089803b014a1b0414f935121e61adc015903303421f9c169418182b2034405680ab00ca0784002818104ba029497590f5053e4d4435b939306e6086c37985d70bc218dc896869b205206fc2c380bf23450a7e0328261a5d6029443990b884bb060413080d1015a02ac032825c8303098406880ab015a001414f82a7014a045c0c086f30c1a116a0c0c06503010a9e35386970f2e148a14fc117086208b41ce85bd0de5097697583a904ba4c2a130c0d1015a02ac0028223008a1f7c0528065022e1bcc0c0c5bd10121adc07d415981a202b405580650cc20604110822b0b3e05642b681130d5906061d886610156001412781811001083e338840c8303198482e800526b202ac05681e1022e0aec3794159932a180a003c0070f6d034605580ad03c2001417882ed030203441158429007602949ab90b926a2030434b874881a302b405582ed05e20b8c0f0800501a20564107822d043e0c349a887bf0e9214dc2a086170c2a1a5c24a920522960984183874b1769083e05580ad05e20bb4068815903020784002820f049e183436c85290e91083e05681e1000a186410793510a41083e00286f70155))) (q (q (ReplayFast.packedGroup 6 0xdbe399862b06dd251e3e280d8928b04bc01545038bf2140a4a1c67d04ed22364a1888d1c6e09fc6fd488d851a22324a1ce791bd60a047134911922237fa49fc67d04e924f630986ee927318ec277493786aa0d2c7ba4935869e0d0c7ba45fd8bfa11d450a48918f86431c9a7426984d20b4e05f82d284f709ec448493184f627c2497c27b25d9023e13d808e870b09ec1c242a784f60a9a400c27b16f50b9613d82e48e0f09ec38340e584f60392006c801001907d60fa800c8bbb177400647978f2e0032356c6ad00190e0e13d8382842b09ec10a492d84f64112346c68d001910a613d84288e0709ec381405780ae00322fbc27b0bed24ae13d91dc8c4709ec31145ef84f617ba207c27b081d1d9613d8764880f09ec203426b84d60032494cae50019249e90c800c82330464006483f84f620fa48cc27b238d245613d938e8a1309ec28443ef84f60fba0e2c1c5001920ce419800c90ff09ec43f491384f64a3a488c27b2661243613d92ca84e709ec139490784f64c8a47fc27b126d23f613d933891f709ec84645a78b4e003247ac27b139d23ce13d92be91d709ec8a448e984f645e2473c27b23c5239613d910291bb09ec61e478184f61e023f6c27b0fd907be13d81ee919309ec79348bd84f63c22150c2a1001907ee0fd800c852f0a5c006429d853a003214dc29b001902fe05f800c85330a64006429385260032133c26700190996132800c83e707cc006427184f609c2349c69300190c6e18d800c8d3709ec34d427784f609da13ac27b04e91a5e34b800c83fb07f400643db84f60f6a131c263001909a6134800c917307940ef814b07660d5a148c3e506020a42454c6271cd1229e01d8043198605e469f48a18856437a44fc16310e900a61d98028835306a4015489780b2225c13f827d183d225e61f8283183920de64a80a901e111ee9268837050211ec74148918086409a447ce630e9e3a4a446c2871ba1222644688891c91223613f828d1c1922261438dd68b5b3d942d648878c4e3a7a43ec1b325cd21ee7468d89051638aa439c17d10db472403d486b8faa1e5c95492c50d5609d2430c67d09dd006600c927690bf00649b14859803240520aac01902a9200600c8800909f0064891472580321c9232cc0190cb1084e00c821280af006402b484d80322532266c0190999196e00c865a880f0064203430580320c12351c0190d45072e00c81ca9093006459548478032304a422c0191645210600c887a8233006408c4521803214823a4c0190e9120ce00c8e6e9057006487c472780321c9a411c01918ed14b600c852c903b0064411436980320da2405c0191fb11f9e00c927e8fc300647ea470980321c2203fc01900fd1f7e00c8f0a8faf006448347d1803243ea0c9c01903251b1600c86c48f8f0064453465580321952215c01908551eee00c90008e87006493442b580320ad238ec01911e906b600c81ac8d3300647f040d580320352337c019210119ae00c8ffe8c6f00646a24635803241ba06dc01901b5180e00c890c8beb00643f345f380323db22ebc0191961172e00c8ef68aef0064782455380323c1a277c0190be900ae00c802a887310e46d182831c1910e614782871ac501ce21c8d8b00e638b221cc43905120a3c72444399b460a346bc443784fe31f221ac2871ba510c66c88da7051a35f2169c01905a510be55d8ae2871f01dc301838e87af1a6400643c3a57a00321c4c74303c2079420f816f07110c7e3bf8acc815b045408f80ac854726b42e040f18546146c00640c38ef22b3205cc0b9001903062d590dc817b00640f1909c811f1de4139402980322102013c6271cf9008605e800c803310c400c8553243e27542a98435229a008400c893e804300640478553018610d48a69051243e14e494683d6803300640478553243e009c1e140198f2e00340478553086a45348288561003200844aa8959078e48d44a74021804e00642a990510ac214e43cb800d0aa610d48a685b9039e0c7c0108972804f412c2a94021811e154c061928d12ea0f1c91a896c8033154c8288435229a258c29c80c3003200a4013802103a6250c94681cf12fd023e3e184ef011e03042a980c3086a10e421b8a071cb6250c8a6842e81831e14060855301e2487c9a844ef89de030a2a9c967086203c4061843901824d442a989dd13b227344e2870b124a234c4e0455381822752235c4e520cd03063cb80c3003210e421b80271cb603021ebc3d7078510c690b808f23f633544b880f101b227621ebc9e501e247ac4be43c381e2281476a897a811f1f0c06185b1216a47ec90b80c3167a023a1d4cca908ea38f2078c91901e10c9e2a9912481e30ea4078832712a50ea63ed83a8875711c466743a9864e24d419389a0873f0a3c6bf43278cde03c418f83ad20ad0c7e90a89271e3e251212fc81d13fa37741438e5081e347bc00c8027018203c42d583b302961f7a078c0f104be009c00c80c10f2e023a12fc019005217cc31a906481e32694078408f926a24bc4ea400d811e0c9c18f825f001a0e7c0e98929125615da1cfc327001a097c4a489470aed0c7e00683a9063e1f1a193c00d24fa052c93d8f5307560e7c01d80c1004625ac11987c685cb1dfc0d281f107c2105c52d425f9416023e00682e5219a19bc98b9205011e2a1c552800f153d) (ReplayFast.packedGroup 6 0x206c00980111266067c1e382b514c10f1e52e855702a6067c52e81b50b0a02fc153868b14a21dc41f286270f2a0f1c48f8a5511a2234c9638a58873b0e7409887450a2229843858f930c8e24140a5843310363b4c0cf886f149d25e60da89870b951f2e3e592128fbb1f743d14883882e4ac23d3c0451259197e32f82bd050e0a3c6b347798ef22432344c8830d120a3c1418c9e8d771aec07784d287670ecc3d34977a47a206a4b8c6030ec124c6313893092db16142c383c912c91ace2c886b30bad25962eb89650be61ee2498ce9f0eba3a246e291811991244e3138d890dd2364a15ec2bd0cbd22de2c291de91671b9c3748760915b16c49048930895b12b48ec489d86422f52281c83d118611d42814861a62e1e323a6c4ff0de91be6138854d050e222c707874d1c21181e4b984328a9b15347a08e730e9639c22a6c54d1d8a1d3c761454d8ea21d3476044d58806125633e867101e10eb61d68f9884d337fc20c82a704d1124621581b48867481c50643e99e6e206a1b5c399014a02440c6832f80b600aa0cec54d0a0a16947b9836b115a272202ccb93071a2b2a024c0490a0e204a024c1f307d201240ef853b0a6601640ce8975214602a42488117023a1ce41118494833b14ec299819c80b314ec2998059033b08d4119849480b30fa41a4835503be142c02c8c4718a630fc62184330c0e1be40ce823b065e19bc1118bf518a2199c6128979088506761f4834f00b231141aa8c530a7a2fec02481df0b1a162c29d85830a6612542478c4b1362047411086c70e9e0e1460484d521460be40ce405987d2481c02481df0b1a162c29d85830a66198c24a848f1362047411086c7070a1354851805905f209fc5108c06903302e401544918a7614cc248823b091d1fee2f6869a8fe3124c8ed84c308ba1a6238dc71b0fc110de4bb8289086d09f613e87fb0fe205e421bc43718fd09f640c827d02f2283a13eca1304fa325a40ccd2702f232023fdc289050644023f8cd2504fe348a3f4c69b0cea19cc4cf47bd8d3616bc7b0471b810a01762b9805c893f127c38d8a288f4f052c1af4765829609523b1cd9d051e3af23a3c90d0b2d1ce629f853b0a1a25c2343c5350a7201b22acc5590f79053e67a814f051e1a1a2d4c5a90e720a1c1478d608e7338241418d9e8d1331f41438c888d0f1fc467a465f9c263a6c1418da48c6310ac0604439a4c60a1c1478d68858f10e4163462394da1a2c531449989321d1c1b545fd9002028a139c6770c321a6a138c689144639843a58e66816723fc13980b304e116d60118015063915ae1448d5c8ab3156414382831b2915666ae828f1bf5023e2d8808f0f4d146e4c286ec88b702d488380f0887f07844b6441d86361a320fac31b03e90b6620b82d88807454c07843b9806617f21d0c4d90e710dee0f0886086df078c318426b8d2609aa061c0c318c90a860ef80450542096c18e91db0ac23e4432f845d0b5e186434d86750a0e19cc2e5859686d716d420142bb8c460f5a08cc31b0231084e15d821286571ae43b2432989ba10f41dc8101083a3bba18cc10b07710976459889d087a1684842419d960629e451380cf1495060e2c38a668157177c0ef85ed0d36146a038c0710b561e5c3f48b65122501c62d58f0f200e25f40388bb5030602ac5ea4183977e1f747d7928122662b245e38319179902ae2d58f0f00e2067c0559043179902ae2d58f0f00e22efc2d29007176a275c055897d0182010c098850f0a2e10f422688b3113a4ca477780b9178e1a8c27a90b501da15ac1bd935f00ea3342038c0c10262116c4be85591f2622b4282900700e22eb43e98fcd262e20245dc8ac107422e2a038d00712fa116c2ac870b00e2060c906843d200e0304021897d08b61564287844d0fa63f3498b897b003e32f43c58cd683073f345d74071818204c42ac8f930c8e241445b87fb115a218c38585a30a9e141480385ab09ba30cc24e8b49137e26ec4de8ff5087e1f4c12e9317101210ac3438b97157e2e241f88771071a0574398836b237e1d8c0c1836f06560ca40ce80708ab3067c82180c10262401c0cf892317621f4c7e68469262e20242ac8bc316e22b145c78b4f00ea0e340ae88191149116e22d80b118ba2f3a22dc97d200e153c4c180b117823f3498b85a1087a2f2422d8aca930702c45db497d92fa02c4530497d8b563c3c52f900714aa067c4be897fa08605b24beca5718663f3452c497b975e01d45614977942631fa4bac05912ea09fc1438c4092eb30fc1408c4e92bb2574651449f81fa127c38d8b2492e73be45568a8892e301b4015496da5822182442c88512da35641478de492db0a0c1438d828f1b3ba41f292568e7f1cfc60e8c21051a307a39fc73f05120a3c620473f989e0a2c61f470d8e1a1e3439f8cea8f1b1e243c68ce892d323fc49f92f492c7258c722496782a6050c015496192ce25a44b08c7e92d30a2c1468c8092cf32a464482891985258e1478d7692c30a3c650495f851236624aec289190525661448d96927b186449e4861814a019401541e980a607a422141ad835a0f8225ac64b096918c6318886092af05b452a843d14ad25562f9926a92a713dc88344cd8d861b5c266494f80ca4432304d1d709d218224a6c16d162607445e54135826a2ef24a4c6c1031d1cce7b086170d35)) (q (ReplayFast.packedGroup 6 0xa200fc2c5003e1ba4369802511fa16d404f92d3125a197c2d4814f189a12e452c801f013e4b4c496814f058a1ba408385a8813f009400f82c50dd21b9418880470076124c04f89190d1216a41638477021a295204fc02500860d7c04f88fd04d20ebc40d401f858a1f0c04f8025003e10c441b80e5059616bc15383208597009404f80e501e21cfc16590c1073a06cc21589768597069405488f9079e105c47a81b306b9039607880a911f21cfc46480e510fa0d742da8408858b0b2c16280f101521cfc7f28dfd11f224bc46485e9060616d41a043219da2253438587aa85970b1407888eb05950b1616281db06220b2e05488bd11fe0b2c48c430390fa0d72165c3df0bee21f41e7835c858b00943d1809f003e200c288862708721e241628689021a16a437388e3058d0b1611e8241110a0b1c3a8889c813f1f4c9bf85ab0fa63d8c8998f9f125601c43ee8025058a0c4419092eb013e248c18185a909ea0b2a181c0a911e60f6c02185cf0f6a1e2c18143218b560c4419085a90b7e02a429983da864301c4495831125d616ac27a86d5093e053c05488f307b6010c5fe8c09181630345ff91991821027e2d587d3004a24ac038868b013e13d48c782c506221b5416580a907be0f6a165ca21029d0b162d587d30b6a03c439f80a911e60f6c021835d06be2654195409f8b560ad42d48c63062202a41ed4025804a23cc01280a90faa027c00a804306be0d744ca842c813f00943ea809e804b009407887d510064bdc31384390f121e8c19086e70b5200ec34485bb021a2a12012c32101e20c4437386cf0faa1e8c97b88030c4e10e43c4831d0cbe16a40788013004600940528229189a053c25c8b7f0ff20b2c162828f1b5d0c861d9832101e10ece3ea809f01521bb447590871285007e34a801f0cc21bd43f286610fb6007c1d980f101521a5437788e711d6250c7f683ba87671f3c82e401f8d2a0ec41af878320ba010c3f187e507664b4c2d488851036007c344810d11a1007e38b832f003e301478640b38b12163c0d280b28d2b1a541d888b28d2b03c40548695132f010c18e499586e20f3c204c3410bd209da0eaccdb03aa073c204916693272f2c5e184db1245264618d824e8e930c44863432f8076029419747258cfa1c92005c03100151bde29b8fdc8cf334dc699828f1a49156602388f289233d2c2da43f59e9623ca1d6c6e10dbe23da1c3ce2304fe378216ad083190907f63e193570e6e2ca41c3926f05aa07f418d84d483fb077c0fe852085ab1f0c1c38fa30b2a161c1d682d5239a19aa1d6c38703be0b521c3c7c31f464d5c33c86c90ded0b563e18fa326ae19e4937892f0fb6189c7d287c324de03c42ac83ad0966124416a8ba30f161e2493187210a410b569378fa509660f9458c83f707ea2ddc5c9874905aa0e6c390838689233e8c2ca8587092112ce4d583e513b50eae1d58ccd1d4e11d475643ab8756332c23b8ea8875711cc1d540ab83c602aa258c4b1096612745e1843d175d0b66054898d04ea103c497811d0076179416c498f8bca259a4c6c40f0236047433e82430ddd1d1e46487468edf1dbc090498b90fa0d5a4c3cc5f051a311a4c1d043102525fe13f8e0292f30a341438d2a92c725e44b1497d84fe327a4bdcd3104fe34da4b1d04d12c6393a4bcd04d051a09fc70a4963850e376a4abc11305ce016c4c9493980ca4baa218c43125d1247e76792d1054e151446e48f98efe243241bc5b1106d10c6218828f051638ca468c17f086521ee43d8b12916b09e47708ada90f7459c5e5484792461a2c56f47c78a76142c49c447d88fa2ef23d5ccfd09c51dbe47386ee8def0ec43e786610d623dbc42342e985d2072a329c6c10319180e42786a280d7151c035910d163a061201bc179006d16362008b0f161a2c4c4928b1488ab14dc22a85f28b07160c145828d1b1d160e74d82891b4907660ec87b88a370c4428d43c7890a04d609a8b0e873b077c0f180f0871b2e7c0e88b0a856b21ec4b1828d0512367a0ccc5650f0a29744998a57056a297c288839d033205b40aa876f208506662aa8a4f0e621414385892514aa06642c288d314b2136c98f838d247210ca0ccd0c1036a29440cc85930ee24acc37b42b594ae297449987370a4a18d40b6881b078e09a415a8a5107ca1f1c3c4878b0b76160c301858d0172259c5a686528c0724cc31a843317ee41a452c869d0d621aac3d5860310f229522c1c19f0e6e24cc0da80b90b062d3401586538ca629523e3c933056a067c292816d0f9e1cdc52b8a5d0f8e06d405c85830b0e00ac5fb865312ae18242808eb28acb297449986270aca297c292816d0f9e18d42198a570f8e350c0bd83b111511f1e3e7873702621f6452a887906a621722b2c7c714a21e141ce8a4f0e62189c52e85650866206c1c6819f070225fa2b2c933116a16bc2b28b4b12f122d63b88a4f0e6205b41c0870b02b20e2c48f818d116a026c4ab8fc88f8f189c52e893304d248d440d816d14ae1c2c492923914a905567b3914d02aa4b922abc7ef10350ad6011801d033e24cc15a819f028606d47f98015003a24cc2ab89b701e9155e5308a570b5e05b452e85870aae29545fb8a5f0a2223e22abc1690a1a155c52f819f0f8e0e7499781b48f8f24cc2d887c68aaf1cdc7e843858ee60e121e3ca570866) (q (ReplayFast.packedGroup 6 0x4260e48e2f1a1a042402f8dbf0c5a15a401d820a8213042401d81c901e202a46868e2f073a3634005802b09223a4c189851101390c4e2ff800b08ce12248ce840f06263a0a288c39d0076363407880a90056048c0b985f51a7e00d49a28035121620b2248c6e3045e221c6df8491145504260e480f11c5e0e746868d8d0d3a3a3437781090152002c20791510a22017c9a68dbe8a233a0c30580390076002c0158123099e05cc2fa87291a7d133e01d86630139082e07880a900160c720e4cd0d0416330c0e482931be632e442188d9044e133a272c2411d2507261058cc31a1a07241138e8d1b7e30bc333866d1be60c4406541c98416330c6868d8d0016090474982270bfe36fc495864f03923a0a105c06f1a1a330c07f8d8d00621a7427286e90dca082a272c00b110e4c5c2198887201244cc0bf8f9f1cc63a0c11f82251d260ee46df44cfa33636fa24fd1b11b7d04ee02982b302750b6638585a30af10aae54d888684173a6c7468e9308ee18942ff8a150c8236fc4708225100a1c4c7314177809a204c37b820a80170c8c0bb800b1d26198c32b904f1d060aac74682d9198611cc6c680390cc203c4717839d01fa313c090802111ce3a6c0f48dbf045a0b8c03283ef11d223fc34c85c9013d0b6600580e51d25002e19181770c7a002c08e86ef05b200821c8c22b1b7d0b6607881ef05b2091a005c63d099e3434191817701e202a46c68e2f073a03f466182490016127c0f784fd1d36051c741904f21d6176434c820d04e9002e31e84cf1a1a01440bb8d8d00620c8c71780fd035e002c4148e8d10a213fc1c888870da23a6a267c32302ee03c408981170ede0082155c4ff0dc6221a0bbc021064638bc07e84e51d2605dc66181130442343451d8dbe82ef139474980fd05563a0c1dc81771b7d0aae2728323073a204c02684fd0ac21e8434c417789ca3a4c1918e2f02ee13fc08b88871a1a1b442674177806613947498475008a0c8c71780fd0dde07bc6f981771a1a0dec0b585bc82ef0aac0bb450b80de3a4c0ff862b07723c741268e83107a0134461846706a219042fd8e9c89cb088c6df823b19860c8c71780fd04b23a6c3658f4b110d133e0a38e9a82ef0c248c28176893f00c47468e930dde11dc2ff8a1503de36fa234c30b1b7d10c61b389e6885b4bdc3ea8886841f097c10788248577010c4798967131e0474128427b86aa185413d83c908d20aec13d86910e4d0aee15d861506aa09ec1e485ed015623f42d881b10f3613dc53e42bb8c2a0d5413d83c90862010c24f81e3104a274c21692070f360aec4348766885b127c2f6842c893f18541aa827b079210e430a827b09de1c6434d43c98a16225c0f1867709dd09ee10a879f0f36010c1aa861507921b1c36c849f04f63b2c4a9887c893f179c2f0853d0a1a225c3e380a9229e42ca1e4c431093e10c410a879b0791127e35886f288630d5430a879d0862225c234c69b087319cc33a887c886319dc216c6150d35105e31386dd0d8e1b6408e8e891c6a34443ae8ea3028e33221ffc1df03250f2e36390f10a010eee6b9827f0ad50ece5cf83cb17310c9e3b483d70d2216c43b987c9061a1e9436386c90d621c9c3e485b103be23f44e9870320061d9a151c1b105450a0e6d08e910506382a190c8e702410c0e6ff85df0606206c31a8326860703c444b877f034a0f849588dff0bbe0c0c3e187cf0642455c42681338b1a03640998bcc860703c43bf8dff0c1a185488b830320d21cdc43c875f0d8e15c4195c3c713a50c0e41286271bfe0c0c08343279bfe03c430b861513f6206c1d787648607177c1939157109a0c0c06c858c864f1dfc0d283e1256203c430b8615112e27ec181832110490c0e078860d2296185c30a874b060635f41418dda8643185c30a833b13f6177c3f0860d0dba1ec438d87f107fe048206ac7c3085a1f0c29086190c261bb435b80450e9218744b187a303fa035419087a70c62218451088b119fd0c8631388890f12238a06ac7c30e9a035431388890e96041a181c62704fe0a246b48d5f0dd620543c4898085fb0e7437680f10c262592162c6f90a9a1d44143888a8127275c5e88bbf012602ec17e84d709b60b1217ec09313ae02ec06a880b17aa2f440cf9043179a2efc18182fd20910c0e4eb809310162f543e186270b6e2e84165c3e50041024e5e8819f177e410c5e68a5f03a613a456487f520ca052c40b8bd5014a161404987c30c4e1e2c3c48469169a2ed483f88d301e9024e52f81d315921fd45ea814b02c6067c5df84e920862f3482482cb11961c1444c8303017e024c53f9328860741940a5892d124d0b2e0cf9043179a24945da82cb14be074c44f8ac88597067c8218bcd13ae02ec06a82cb05fb232c388841900421d645d042cb8a96275c82492c709ae0b165e3928d01c6133a099cbd517a23b442ba89d70296008400c8bbf176a1a2c19384e5087a233a083c9d703262f442dd86271da2275c2ba9157179a2f543c58789029600643758b4d1769039608d8021023a08ec07880b701ca239435c86f081cb1984010823b023603c4072898d004208ec08d873f01e219fc340887d023a0e7408980b713160d7c55c80830c9a1a6465d40e5804208ec08d86cb01e2044c05b8275125e105c17e409f8cfe4b7c43e835e805304cc58640259172) (ReplayFast.packedGroup 6 0x1c498b87db0b7200e40c082f5058500e698b80710fb64bdc06892f71f9a01c498b85ab200a00043e9913b1dd20b04345831b0f0e00e452c8a5509b2115c01e88a509761a74376863d066e098201ec4530eea308a01cd2f71f9a01c498b85ab200a00043e9913b1dd20b043c3803915162b0c55f8c0f1146191c3ba926080734bdc7e6807124b6000403887d322763f3498b92f70b56401477482c10f0e13740e68b0d00ea00e42ae87d325ee1d246fe863d160e3edc44a91be80734bdc58693170582288423f800ba2662c4a000c00b007201c40008e9b085a3f3435c803c807f16ac3e5403d81ee28846864039910e1f54443803900023a6c0058c4f12661ecc3d68e79007a3f0450d81bb1a1a00fc2d887a900fe286c51f80f707ee132c2e48a50807f1ecc7e087ad09c615942c086b701ed00f6499881b07d222842b285228073000474d803f00721b444434039807238bc01e803f007238bc1ce80011d36132403b80c10856042c17986c1198501de01f80011d36132401c8e2f001602948be810b198500fe01c82b11c5d00f60828d0c8073000474d86d50da60aaa01ac2b30861000601a8039007a330c717810b000208e410f8dbf0566142a01eccc31c5e042c0058e6302fe26242194039800207cc000803900161e9a01cc0350072000401e82211b7d00f66868e2f1be60ab4336862d05de4bc201cc001052e000401a8e2f04763a4c31282370442398c6df80391a1a00f474e820311b63d9415781dd1cf239541e78508807b000401f823b1d2608dc73182211b7e00e468680af00b602f4159862500160d541a58e551eea061c8be883d096e109201cc2b30c4a00042e88835107a3d14461888104063a741aa8d3f069639541b281270662174c3504035800200d400590a2806b37cc0008045006a330c0058231046a087473185491b7e05fc02982bf040a20ec4028039086601dc03e8b950066119c7a68e828073002c07f8d0d014a0c7414e40358466000601e80f1006a04240058c4f0072000403d8dbf027202fc1bd41398c8a131c49c81a706ee04e40d98f7480f7000401c81090276330c03d8940827700f471780351b1a110c573820a80f700f401c800102120e74717807b1cf20acc31680f1006a36340058c4f00b60cbc36084b7098e04e432781b31d063dd40eb83cf104e4cd446086670d5101ee1f8807b19860cbc0d38940800300e401e80f11c5e04246c682a505c60b9c6df8e7917f238bc03d8cc30c5a0abc0508e630002090c7498701035d01ee085830a8073042401e80a501e238bc6c6800b00f63a0c01c814705c636fc2078cc3021604ec453831c828f3634005810900f63a0c01c80f11c5e241c49592eb07fa1e04496840f1b7e229c661810b027504e605781bf07aa1eda01ec03d006a042418d800b0dd2221c27a887e807b363401e8cc3006200d4084800b054a0b5c6df91ab106a20a4105831300f7011c496403d89ca0424005803d014a012e01d831c807b36342ff81eb104e089c6df85ad039100d603d8cc3006a08f403d8cc3006a0e44084807b198600d471782431b1a3a4c01d80a500160acc1d7903308ce0c741544035821201ec6618e6300b63634005803d1a7e3bec01a804b0272051c9a383c51d3a182c741848b22c6010481b851d017a05840c8414780f6330c0848d8d1a7e00d4416881125b60cbc1ee8d3e8273012c6c6803d1a7e00d4084807b1986016c746800b1d2617fc3129345105a20c41af88111186190423384711d06010430d8451206e02f42878173024604e2025cd8d007a34fc01a8efb021201ec6618e8d001600ec197812303d23a4c2ff8625268a20b4418835f1022230c320846708e240cc74181730c3611442878138807b398c03d8cc300963a4c0ba882703d201ec661803d0212016c11780bd1b7e048c0958e5506ca09047178195106a051c7a285cc82eb012c749807b19863d941178dbf1cc604240ba834d1caa07741208e2e83d3090407841758e2e1e0c197404b821201ec6618e8d1b1a18f42ff8625028e20c4461863f0c82223c0258e9c828f00f46c6800b125a07aa025c46708e2012c741407b9b1a01ec25e807b028e38bc6c682291b7e05d40e4c2931be505d601885ad104e3c0203dce8d028e38bc0ba807b02120b4462789150d3a002c05788ff26f606ac38387ed0bb208a46df80531b1a00c43e68e830c1611cc11f8e6302fe21b203dcd8d045236fc0188df300f605fc11f8e6280f70afc8d5883b100a19b4029807b00ee138421341759b1a00c426241478d3a0bfc377814702120bfc078800b02ea36fc25083ef07fa1e020bacd8d1d1a043c018846d03d1051e17f80f11b1a3a34087810902ea3a4c2348e8d021e0bfc34e82e3028e0adc73c82e30016128420f8372828f3a3400586ef0cc611b452041099b1a07240848cc30062051c7178e8d1a1a040412b817f1cc612246df81e908ee11b474944898d3a472a12bce8d0972040402882b900ee095c3fe41479a1a07247178109198604046c6803100a203c4005814702e601dc3ff882904161564189cc731d05051e68681c91c5e042466181011b1a00c4078800b08660c4c2ac8e830c1605fc731849f039238bc68681091986002c07885591d06051c1168e92862738bc08082b9041620a48d3420b9876075c7498c391d05))))) (q (q (q (ReplayFast.packedGroup 6 0x16640e98a5515022eb410982610596189a130d2c7121e232a012d207034e09040128b0c8053481c0d389bd04c220740144261a40e069c120826904c22952134d207137a202a130c1d326c22afa012c1d10052009452a41a78fb6481c98b8abf175a069c5868bb5094e1f0c2d581cd0b8a13fc52a41a780e2481c06089bd034d095e33083b103e62642074d0651e66437407485f48483481c5d9423f82d641940a5836a844f02fc40c4217863e09a2109d207175d0166903805884171b5c36c81ca840b38ac65084731c5107c61d88ffc83d7274c8a58477086e001a0c2c1a525dd009e9038215004e007444b81e1002a172c0f487830456086c2da85d90ce619c433a8f6110fa267c93c85ab0a5e0d7413e8815025a0c5c93e85750ae606140f58117065507ae903831705f604843d88417104a10bc3e291d083d3200430a87bd0145009e400834103d609ec30a80a303d21a6c3389207014e16542c4835703c2067c0aa8027008e02ec18a881a804f481c1ab822b112e07841bd83a3005615f42938121015e108c76486dd004d07ae903880106820d74021837b06b208540f0814b03d613bc32b822b03e2006c49582510d462ae405784230dba13fc013c3bb004d07c6903804306f6078410d87e1136e12bc034878d097d07ae44b843883d318543f480a283bb24bc07841d783ae0be431d845f231d075e23182170c75072e7448cc908e63a420e4c19f039506fe2e58944805b481c23e84e9005900a69038029176506be9038212834f219c0cac0b712cd064665080fd1c5a00043778e3109fa045c0268cff1c520144019847521b208420c5cf9f209e176491a892e830f053c2d484b90cbd05f62ef87fa820f481c0834175970a10643928dfe82cf481c40d415b8b2a161c40b4147a40e474209dd207159504e61fd851881db02f40be810e81a32b54068409f813e034607680d10272364a068c0d1196d03b600280d11ca1038613882c50a9a0384076874f0df104e61458000821304240008d2f050234ca092c3e50afd043e087897d1951043e143828d192504264bc897a81db0a1c70c40e1858a3d0205ec0bd050e09fc71240d1851a0e7a05ecdcd051a3792057c3f107b222fa04fc8250ed23f9456a4087904a1da433b860d0d36337c13d8f7880fb18541ae407b9c8209fc70240799c8e09fc7054069a5ee1f4c03440778ef62df2035c0a30dfa1bec1e040698fb63f3403486850b563d8c98b843300e216e452b8a5f14b2286c1618a550aba056c035406980d216ac7b19317086601c42dc8fcd0fb6002c52b8a6114be296450d82c314aa15740ad878b00d701ac61140698b5601a43e5406b89b2127422b85050b4210f424c406980e23f3406180690cb60c341888a7080d3030c03886b9064d01861ce86f10dda19bc280405d8f9e2d52025c99f0e59003618d801f001a076c02e400d8636007c006800b0c4e200c36986e90dca0af42d482c70c4a0004334887f029e12e4617869f11e223bc108846708ee11c49728689044e36e2006c00b0c4e1adc0258be5001a0c6c00f88fd0b6a4b9402e8803029e1f2437486e5189a00ec2d480010d12001c081862280bb02a406588ff123222f405985d90bd2267c29580c30e5900360258be50d6e002c1ce80f10152017403089010efe00347f38ee50a6e15043a0873d09a64c1499b84ef0dc6161447f8add03ea09241a2911b00221cac1a38620801b002c025805d01e20e745f286b7001a15043a0873d0f624cdc2778657228d0036054806110d61adc2958b3b17ca49ac00684d3260a1b8c2c2858b0492093c03580690a8e43040c592350ae501ae40d85f52181003635b80a900c249ac1e783d312022cec5f285350a8614ec22f846100d62a9c12486570dc625a426880790019018635b827906f219fc99b84d10a8211843dc88b50dc6092412783752619017607880a917ca1adc01d840f0f2e017413c83790cfe4cdc29a85410a76118445a887d013a0d8c0b3405d81e20e7435b807704861bb402e83cf068a3f9c86085410b0a4c1202ec1a50d6e14ac5f281f100f61ec40158061010e4c142c5904300b901ee00e809d0bea494a03bc26b0efe240435b852b07862f940fa85f312aa1f041e7835906ae3b642f193330dc6134c6268461027e0272025c6b7014a012c18d839d01e201dc03d84c125fd01ee480807d06364c2c03d824880fb1dfc8ac8419094101ee135877f014a1adc32586570fce17cc27786e316821f049bd83d3079e01e62c2903b191d01de025831b01e21e5c05286b7171a0de403b894112724dec12486e309521a9203bc04b063603c499a85e106f22e3420e86b701da40d410d86b701da24ec333831b01e218441ce84b70016189c00080bf033e0f0c427844f133e143496f809f10fa0ebc04e824900ee01e437180051d4633243478dc480f332fc7478dbb0d1e38aa03bc07700f6043c03c80e102d901ee0928d7080f3043c347864880ef33146468c81194232f425580788097029435b84b70016189c0008077120e0af407888030cd21ba437285a9058e189434f88f111de084423b804b0d1101de05282a71d7e0c7201ec2b3088900e635c83110de1002e01c85ab200a1f4c89d931700e23f343ed92f70b7200041618ee905821a2c2d2831b1c6a00f40078b11161a0ca4005403da5ee) (ReplayFast.packedGroup 6 0x4ec0e3c337067a13141ec4187804200a4031806501a2019c2278919058625d42a380c90042258c1b08065009e044c07e8917072e4b8c1a4862f02121cec40980e3000203b623d884681c7043c05e802f071d03462d88079089e0b0c90987af07da03261a5918680f321dc1aa8f7880b313f40124029833e00847c182a7123201640f081df00f200a415580ab02fa0fa400080c9023e04540a781c70f660af40c38669185900a603c8059005217b40ef8f83033e00842d880e30f920342071c773054e28dc29f872f14f901e602c80290bda0084153819f016e1f0c3138a810556128c2d883e70ee644ec3d2859704f614fc51b405980423e0c1538919016e02ec351863701c6045440580790f860edc313805913a616ec1d983e506d5016643380b70042202c03c87c3076e189c153896701761a8c08a863910be3e0c48c819f10de24dc49a818d01da10344b1905d017a1e2402c809281db219c05b8021101601e43e183b70c4e0a9c4b3863910be24d40c68699102602ec351811501c618dc7c18919033e21bc0db85d90bc21aac42488150126118c1e2846900b20e1a03cc0ed00f10fee32584ee81db217c0108f83054e246443386990c6e18e405b80bb0d4604541fb893512ce067c43783ef0e7624dc4b1818d102603b423d839087ef008407886d723b607aa076c867016e259c05d86a3022a18e442f80211f060a9c48c819f10de24d40c683ef021203b41f8c13b07ca0c5a1f7c021042a1b5c9c44079816e02ec351811501c618e442f863710ce1a640108f83054e24641db825f01a2476c4b38937102a00940e5807900f612cc239873487d3077c0f1817d10050f163e187c50c4e0bd41f285b706290e9e2b385c683533fcc0d4419988ea00920b6c0f10e7e23d2034c0690862064a045c08b004901a626883f107de05b41fb80690b72136c24283c503321164469858b18d610ca0b6c3f7074e05b4034c069261d05b6205855507de1f1489488cb0b72066426883f103da0fec2ea816d1f2e10ca1d3c7db261e13441f8843307d2134c1d383fc87d3134c1fe87db02960fa2269c7db07de0d840cc44d187de13441b0806903310b4e0cf81b50b0e106418f82a70bba0b4a268cf3707f9132e22c80248867073c21944c98ace009203fd2b700fe0b72263cf5f004912ee6f68def08e611c464b8df104761b5c25d44c589b648a225ec1e3014a0194171824f065e25040f1896702d60d5c57087ea8977046c07844b9a00e0092160c0fd058112de188879883ab481c0ea4093a40e024a259d207132504ce90381328767481c1d944ada40e12b2160d207058101de90380768963481c43d40afa40e02ba035d20700d50c0e9038302895f481c25844a9a40e1632253d207095d0f1e90383c6871b481c1c64135a40e04d21f4d20707d106669038198893f481c2714499a40e1e32248d2071dd1122e90388908913481c4a34485a40e18221f1d20707c511fe90385288853481c214447da40e2602183d207060d0606903818088db481c41c4469a40e1212231d2070dd511869038cd888bf481c6894401a40e1002228d207117d113e90388aa8887481c9a743c1a40e0f0206cd20701b110e690388ec886f481c4e34431a40e24ca217d20712dd10b690389d08857481c4a84425a40e2e4a211d207161d105e9038bbc8823481c4e1440ba40e297a1fed207149d0fee9038a5087ef481c52b43f1a40e286a1f7d20714c10f769038bc687b3481c56143d5a40e2e6a1e9d20716210f169038a58873f481c5e2439ba40e2e721c8d20715890de69038bca86eb481c4e54373a40e2f221b5d20717a50d8e9038bce86bf481c5ea434da40e2f0219ed20715810ce69038ac8866f481c5634331a40e2aca195d20717410ca69038b82864f481c5cc4317a40e2ada18ad207173d0c4e90389aa861b481c2ba430ba40e2dca17fd20715510bee9038b1685eb481c58a42efa40e2c4a174d20716150b5e9038afa85a3481c58c42c5a40e2a2a161d20708450afe9038bd0856f481c5d142b1a40e2e42157c23b04860d7c3308243047632ec1ab42ad867a06b2155d20709650aa69038556853b0c8c14e839d0e850a7637a87ad0ddd0a5e4b381b48527189c5414279a40e148a04bc097004909c6205867d05d209e20f5c1eb04d7124c0124269813600920d5c1ab082222ba120c4d50d861ad2109c1f3049d054654186dd000d005e2ef85f1002e1c5c77d922f02a1082618d81f3034f20cc078416f883e05bc18d839703e6093c19c88408163107c1cd866a815b400c0384029815a008405880aa804b481c0d38241137a00945da8029161a074452a894703262eda014d207175a481c0d38241005229540e98abf029a2ec41008c4920ca3cdc0128bb504d2084c9608209176e21fc1e14209a40e069c12084e9172e2e2439887c50e1640440dc820902620e2c0f9896a84d3481c0d382410052295427481d3157e05345d88c4902c600945da8f3717121cc42aa89bd1e66119407485f50b622edc3e2870b22b60824465838b207a07d4130c1f3246100a690381a7175a00a454084848053481c79b89bd0052202c5db4029a40e2eb44de8859176200945da8b890e62069c12087c50e1640441048131071605ec8368abe804b481c0d38241137a00a45db80250c6a0c942928abf172e)) (q (ReplayFast.packedGroup 6 0x88c72f8dbb00a60acc42b412f997a32fc255927d005204d2076c02501fa00041ce8007021a00dc08b86d1051603b40b88669031a087c31b803d025e33046348625057211e4184412f804a04bc7308e81208626240bf81d5067904be23a8d071cba014415c8857061200bc4298d3d11de0d541018e8682032fd462384751895038e3bc87a8819b03f40668fcd00e224ac8c784be819b189c07e80070216332436e800112c20a0402288f3192d00160348627000a332404f81010f4e3442006c2a50dc20032050c0690f4e12fa01bc0cd0dd21b4409780fd022e13f40128249009a038c0768549006e0284650916b18d100de37481170da213f4124804d004a13dc27f86dd00020e740c68637006d063600081910502040c64b4037873a092402280b70e7202d401b818d121a21f44c483e701f5063603c8145a4fa03ea097c0cd0dd2092403480cd0dd201142f584be821b235c65041039be211d46f640a180a6028471683b91c51028615983eb0141033606980cd0492001c02688130ac21e8488e8698819b034c0038069019a011c05281030542077c30f86ef009a204c88a8561092e30c42a1845d03420514960812f0a5a1bfc4c241038492034e19180070636034c023804d15da3cc400f40d3800e0c6c069881323b6416400f40d38ac2237c0038449088e141c18d88fd063a14bc2eb8eca80170c441c5811500160c8c034818d000e043436986df00020c6c1258813009a44ac2b084670f42065443f805501a6040c6874195997e36ec7478e8b042217e446d917f1eca37bc8cd87f31a110436034862719920434748418d8016189c08a838b0dd21b8436a875d199237140008ea300a618ac125818d0422236c4708f65100a46949ba83651a860d243aa418d88ce0134149400b8646002a069c069020633dc68585f901a6011c9698cfa80ab32346628cbf0c5231a2005c7d31f9a4c5c2d580711ec6009402a800b075a112a02ac31101ee01a408a80071506038c37086d5000203b402a80750c0e342c23a8d0680ab330402a8c68822b045436d86e51e96002a08ac6db00021b9436786e70c4e3a447518cc91b8a19a46178d11022a1b9431386e71d2204340344187830e0c2a030c69700c1061e17f81cf05ad05de161844f060905c64b0807308ea361a0a8c01b014a06a2088c11102a1058615a828b08e6361a0a8c48d1c550446088810b197d04b61058150825300f41ce80d081f704d4345814681a3011405481b5063a00a42d788130b5616c4068870506a20d2c0c68c79026a051c1c882c5066e122419c80fb14f6009207dc665103e439c22e81be81a3000402280a9036a0c7401485ab0b5e16c4068835b01f626241d8814707e20c341f28d4d0e160e6a07dc1b50b6216bc2d580d106b60114054831d0052204c1de812924fa204c054831d026a03ec0ea412999a63ae472c8179005e4714406933e81f708e405490e7092606fc08b821f24950346000804501520c7401488130686063463c8135028e0fc41c882c5066e0f3c19d83351cda1224198833901a224240ea40d19d5606ec1b38d1506f6371a027c663004900f60d181a5006e0114059839d0b9606844a185950b1e16241d1820d01ae179445d86e30f7100de0d18045034a09dc2ec898901660e742e5820d0cce06844a1804f054a067c2ca858f0b1203441268409069e0d441d883a301ae219434392e1004a22ec0ec87c301f600dc146803d1a9604a4671403d807a11d46a3812982f20c1a01ecce5007a324201bc037025211148c68cab1c7e140c7264129991611d46d940379c9638746538d351c7600dc72440fb81c61114076ccc51d0a11d474a40e3991a36e423a8dbc819306940d0819f0b2a164c1ce80f103ee07e44c485cb0192034406e820d049a0d0c1a88c01191e0be434180d72272075c27740c9873a172c02781b1021203c40d081a30472088c39d80fb06c21c7409480fd0d8a038c033800102421a1c0b8848723e2150406489631f8a03b2094c58f0b2a16241d141259c5210d471e40fb8b1e16541ce85cb034a06840cf858901ba0e8c0788223073a035c2f286cd05f103761618451111903461cb926c80cf077c05b80bb00ce035c06e81a1052e019c06882f305ce077c06e80bb01ae044c08b8029016e00842d885ab036622dc07d81bf05e6077c49e833f068612d427740fb8b0e0b9c17981df01ae044c08b854502c21ee43e182db06d208e4186873b01b2071c54c40d183be019c05d80d7034200840688545025204b40da8f950b0e03ec46e86b905ed03ee17887c081a3077c03380dd0d3202ec06b81a10226045c01480b7004203440df81b50b6216ac0bb40d183be019c06e819480cf044c08b8029016e008407d806700c601940688125036207848e98919030d078645e8187911a0d241a7837f015d049685581251eb23de491a932b02ef0d0c1a58813031a04d40a3868b18f20f641c8833709b63522092c919021222342288917268608e41a8817707da04920bbc177000f124c0038024824b043c0bc8125062d03460108029016e03ec031806501a20074089811703be061c3bf8413246a078447f88d5127e09d42f482bd049a09ec0d9887d054601241ef87c3035e04ca15ec113022e008411c876e84f70d6c82d875b0bdd07860d283e106920d0c995873b031a) (q (ReplayFast.packedGroup 6 0x140b38fb301db3e7c0ea80ca81b3059c0d29043102604d40ef80d9036a04742c2858710b61f8404290e503aa0f1c75740d982ce050c05b80dc81a3059c1aa80c902ae0d3c09880d102ce03ec0a38813066e0b14244830d12120e4419b8001026a00940ea87d90f123ae2068c16701f600040a3834f06aa034402e80d881c7051c1f283f101bf0ba40e7831481bb077c415816680bb012403c805c81b333a40bf8e7481a300043e187890e1a05fc73940c98b621e44071408f869e0d5409883070fb224240124067807a410c409813509fa012404780fb028e075475d80670f120d5475c4079864613f408e8117016e13dc26b8079021e04d40268025019204c41a78157017a05fc0ea83d90722049414683a08193043c0848179016a220c1f840b581920f9a03cc135009a01140ef80b5007a01e4486904301a20f9c07d81d501a704a46a340d190fa259c106873880f300f409a804d004a01e407d81470b4a48d40ea84af1136114c03381310a2e12c2033c1df00cd0176024832300ba03b411d86b90ddd02be1e380fb1b92391475e8a3b1a310176928823b096d01263e18323009202bc85980d112324c6c03c86ef246a0174331813281a3012447f83230e7e02dc05d8919026a02cc2e48275117a0f6c07d85d9133e14bc065881503a9032e0658d74815f012447f832309fa1b743718025015e01cc39f811d123217244b0818b01f611d400480cb8512366a057c6e30dba13f40248323009a009447f811d016e246401e88bd00f248d405780fb001102be0268025051a032c057813503aa3ad2065ccd303aa04d2057c1e308ea261c43e806781a2351a024c323009213f436e86e3004a03c4444811d009a043c23a812504fe0a3470140498f860c8c02489d3026a1f240a383e500ce0c8c078874501b2117c17a92350606136c254869b12760f4a033c7cf061901260ef80bb016e1f0c19180cb0092088411b80830fa2026441586990fae06d40b5858700ce0d2c298813280cf0d6c0d680dd02ee19ac2fe404981960c8c090806704720e5c1a18333015e012416187af034a0f82033c1df01760c8c03387e10b961f5c0b581b507de161c06e833b07c1019e191806501be093436b80668197077c05b8323069e050c4b3882b1572019406f824d0dae03b2050c493004a1d8c050828f05a902864a58eae80ab124c0128c6f08ee11c46364049875609aa01bd26b05861efa019c5510271003607d8020801708540be869b0cee154a004c3a91c91001e71c84751c850016002800d001208d4003821d046200cc00584f9196639740cc8e60801b001400686cf000a003400486d5000d0036006800500120154003811f006a0b3411280cb12321784479892b0086086c19a8356801b00140048055000e047c01a800d000a002400380a90622012401b89310b5613e41ed8101004901560028229022900d60248055001200140008689050a00d46fc86e900020a1400280090d1200d46fc86e5000d00d63e18627014200d41d380248143189c05080cd89f20092050c6e7020501566c780091b0e012405080051902000437386e51b12200c27684730c4e33cc01284fb00a902860048d87009232040028007058e135c23a802509f2244a024c009000a1b8436d8006806708741188235006e0122004c047006623f449585cb13060022024c00b115100260238033125a23cc03480090d1203fc0a7403386460012004c00500121b8436d84c28013096c00284830902034a002c0090066476c283825b008e012405580a1000a198c2614005801200cc12d84fd0009028630b852f08ba172c3994049801200cc12d927123b500ce0198009009213fc7a586d7000d012601980090c4e04b4024403380d200cc0884055814a3f34038892b01e500ce00486d9001201a4066810d004a001636e84f900090026004803301410026019806912c2042c019873f01e2015409b8d33024625846b8803100d204bc4168811027a386c99f8075001104f60348377097e12849ae8780826f02a403481b3097e0b8c1ed40099ae200c4699812f105a204411680011ae2181401886bd076a21cc0048136825f000428f8d7082470004078805503de38c401985591ae218144b08031021a0cb40394055806603c42ac8055004a04344b08db10152265c034802500ea34cc0298d71006203c40008871104e20b47b28811027a4cfc09b924d1c36048c30786ff06de38c431691ab040e0a94164836111aa44da02ac9611b62014c0008d71006200cc07880a908ce0c740218d3310e220bc4029140809320540124033825e00cc62d804901e204bc1904049806604bc1ce804500922054409861f2256158433186ef0f4202dc29785cb0cf60a742cb4033825e00040128055008a0134019820503960a0431383f5006a325a02ac02512c20ad402a847726f201ca097c4fd09fe189c09780f1013e062c019412f873a18dc05b84ff0c4e13f4000804d0066097c456814480ab25840008161040900d66f684731bdd00ce01280fd000200d427f8fcd000e0814365828b00aa00cc6c380ed80ce048202ac0011902088c0338054806b009407e800101da1b8c365820505160a0425d812f006639fc7428d870cd208e41118e5d1b720acc2138035185e136426f8e771a0e0b9c5bc403388e600cc74782b50472) (ReplayFast.packedGroup 6 0x34059c3af02cd014e02982fa815f052c5a3815b078100d600b813b066e1f1419c400d8c4e1f0c00680c51e6e00841cc80e2801b189c006803506d60b2c18a403580421f0c313800d002e028c3e28425056e00d44fc80170c4e028c3e283af028d00d60068627064600d400b87c308860fcc01482c3085203541dd40a386560f941af400d8f86005c2db800d011f041c00b87c30b6e189c01a805100ba3f9422187c50aaa1094168873102be0fe40678463010a00944268146810b115c2bd405d87a60dcc24483dc801b1f0c00b8627006a16dc02882bf001a0e7a028cfe506461adc88b84f7006e1bc42a090250999003615887310042005c23182b105ea057c3138323006a006491a837910aa0094426800d23b62052024c3230d6e445c21c84f70de218343594019872e017419187c3023a006407286f4803301743e1811d010a1ac4355803b00a20c8c31390b3011e020c01a80490031023e02e802900a2189c11b87690646114416183bb0041021619182430de5014602e83230f861ae47f28113023a00e43798769045e014202ec23d075e01740b340738e921354376405d80ba005c032847f00cf1f14049406580761f0c21689b701721a8c36086552065017600b816704f2024c0db83c480a71f1417a405186221db200bc3b1002d01260d2877f004223ac181834307c100d618f82ab0041005e3e1873710ba00d43308016806b19843e18049006a1ac483485950b0e036c5048539038606d403280a512cd01263e180350d6241a42c880db14121d8439087150e6e21740fe8049006e0c44176851b0de60f2c10a802080931f0c01a86b101b62824917821902d61f840b340358ec21c844b886ab109100c62f486930a35009e0108068803f0dac1f28314803313bc2bb82ac802300442f685e10bd2069a008c88301e21a443398675092a17b42f085d9079221f400893170b5606d400c803504fa0fc200cc03b237a172a008c0f10ce617642f083c90cea21f44418011092a17a42f680190682007c19782f904560d5a00fc883002217a400c834101e219cc2ec85e1079219d443e8691092a00d41ae827d0bda0fc40aa8a9d0145006607886730cea17642f083c910fa220c34884950bda008c00a81a1063a267c0149279003e045c08989d3006a0fdc0718825003216ec2348416803f03c433988830d22004424a82f92152009a008c5e90bc217642f6865880031cfc07880a9000200bc01880110b62007c3a3819f1312059a00fc0f101521cfc00885b107b632541ce826f0d7e1c9a008c0510092052c0188001246a2a745a3801f002101460248031000203c40ee8a9d0ab2453400fd2df003d01260188961000a00bc00080690e7e03c40548049121a232413c810b10fa0f9433c8179062d0126000802f02ce03c402488eb098101260788001005e059c20a891e8063000420780f0805f000449580f101520e744b380c10b564c5c2dc800100d206d486085cb007600144b0810b0cf205e41f88c95115a1c7c3e18180802303c405481dd248e09d2000c73f01e202a493e80290002020c008800d0b560f6c27f85e48023000439f80f1015216c464a83db061e0d4c1a3802e801b00340088030800300a493e80bb01e202a41ce87e10b96259c3eb81b5005e16ac19d800d01c60002017d27d005203f41ce8357072e012401780830fa21f5c0da85ab01f500be078800512c20a341478d6d0cf200bc047805300a235443c08cf0809303c4054873f06ae0ec4042927d009201742f284ff005200c202ec02901760e742e581b50b5600c2024c001073a0474041809904860ad434c80251fe201cc23880ca806300f4078816700421cfc05b839d017600c412783b1010a094415d8699037e0d7496b8048806300f40b3802112c203c439f80b7073a03f4033822d00ba36d470f8d7b00a600c40478d3702ae06cc0d8896700921d1c279865d0ca20df456e81970fbd023e0bc8127101d021647f80b3123222f413a90430b9221f4387406781e20e741ac8357048a183c0d981b112ce0834319840702d901760b3802100020a24078822d1aaa01740c3931b0566160a02ec16700420004144822d1aaa03c40b3802101fa198c12c80490b0648d4357892e809300040b3813501da008201ec167073a01243eb808302ce00f47e18813026a0084002810f016a0d541a787a3017a1f0c0bf8337011e0e4201ec39d0fae007401080b701920d54415803d07cd01260b380b7004203ec000805d00ce08e411b876f00f20122033c167004203ec00080e3246a017403390c11f2a204c09a80fd010a08ec4ab80990442075475a8d151c7a28ec6e3408582ce204c09a802101a60f340ea406782ce02dc010814301ba034202ec0e312ea060c1724011802203c407d834b06860d240008963017a18bc084881302f60e442cf851312fd00460b380b7073a02ec00880b3208603ec00080e3079e0cec3f0810301b201260b3804900ce2392008c39d02ce02ec07d800101c609b419d802b02ce0794008801d01ae03ec00080e3034a410c1e780fd021a017408080f30b0a039408e808500be49e4057410d81f600047f280e28207006c07d8001026a059c98d82750bb23dc408180cb03aa012435341038646059a080c0fb0002038c19d84a502ce43041a287e111f60c3c0b340f3826a)))) (q (q (ReplayFast.packedGroup 6 0xfe18d86ef04e203c2001c003216607aa00ac0150e1100d6006809e8063326c2388477193100867038e0108e63272003c493004a00840188007194900c623884771945008624980310049000e2498025000a000c010803508e6329c1448c86806b257c71d4003892600940028003006a11dc4ac8006806b2574002400388e211d400140319c86329c2398e3a804336741448e42802b0ffc00a8869001a1f2404f4015864600c40548015115a00fc0028021063a428c02380350dca028201ac0310152005437488ac802b00c401f80a90ed200d408f8014807f046c207403580621da40548779107e0b3c7ac82cd0cee0a540ed81e30b6200d401880a9002a1da201ac1a501761ce47bc812b189a29f2018c3230062010c80d4031801a0124496800d00d2010c010804b0dbe16a4018803f03ce08cc01a8c85009a03fc02a404b80d20a0c68d81e7046603fc64240498086008402282830dbe16a2021c6e10b621ba4909403f9c0e3af41438e8a806308d42d4402180620c8c03484ad06460082018c03100730c8c0344035846a124c9388812806303f4018819f0b6206d40218384806303f47d684d702ce198c04d8f390a8621d2011cf690d590046133801080434064010803f0d8e0b72010d00720a6401c3ed8071262e3f34010802500d20cf4248839107b20ce412e80f88043401c01287db00e201a47e6801d839a0bec21182d107a630cc17740198032042c07f8d00803331c40828cac802b265c7bc400d801a030c0068709001a1cbc00a87c3001a1dcc2d887a50e0a44ec3428323080a064c0ef81e3085a10441ba843709b6274c5a68058802f0c6c0f98402802b0f0c006c00d002e024c083400d8096003400a8311003a006419187c508fe41940a586528033007402587c5002e003400c801506461f0c35b847f02c603a479984650b0e17d47e987b8803b012c3e280150646127a00cc5df0be2201c38b4015801a005c3e180151bfa3f9400c801d03be1c5c0358efa803b006400a87c31fca1ae43138023006200e401a877d0f7214dc2a2801d124201e424c401d806200d400a86b90f86178400b82a50916008c00e81fb04ce008417e896d0b26005440b84a6806b005c00a82a50062122c00e87c31fca37f400c807707f500c60118031099a006400a87c31fca37f43138693047602bc0714031803a006400a87c30d723f9402580170c4e1034018877d0f7214dc2a280a30f8a24840a340238f86005400e8fe51bfa006403b800d002e4514396806b06ae0614821401d8f8600547f28dfd003201dc152800d002e00748a286150c1e122a00ec015054a005c30986190915006600a87c30d720f7c7f2800d002e067c4fc842116662b3c1ca819b0c861cf43a085870b221df407380eb108a115400c874701aa259c12a82fc80331f0c0304015802a014c024804b0042006200ac049001a1f0c2db8015207200743bd873d00ba1ee200ec015009200a4034801d029600d200ec00d002e008482d8069029a00d200ac7c3009216dc00b800d03ca014420f8fb900ae450c1a0801d004600540b48064806b012c0e9803480cb0084346819f03e648c455385af029a1edc04e8209099e1584063405d83e6090202bc77b0f861cf43dc800d009216dc028841f048201240f9405183ca1a342904049802e110c028806906021f0c02489110096189c05187c5056e094c2318057113e11fa02bc057029a074c1f840579f3e11f448c8dd280a300a4024c62700ca005c02587c300a6015c231804900ba01440518489039e00d48ab884d06c643b401240518096005c3e180c5011d012602480c500a1019618f82aa80af014c00c804b8c4e019c00f831b00e61f0c216804b0d7227e4060404b80ce189c00f801706361a343e1807300ae10b40cf800d03e6090403282470c961d0c3dc873d0be645141048681009501963138067003e005c1b581f3062a1f0c039831b00ae0ac422183f30d1a0afc3988789033e00340ff806520ca11b401a855d053e218c48187570c7a4ccc2f1914520861cb2032c7c300ce0034313801f063601cc00b805703e609041ef842d0d1a14840cf81c12616253c821802900ca062491840579bfa015a039c0670c4e0c541b583e50636019c18a80850f86005c1b5862707ca003405f807703e6451403581650b5e48c412a81c50e9207d2035c07702ae11040358072810b019c1b58627062a0f940138067002e0dac313816b062a014c3c4878b07ca10b400681cd006a089c0a58f9708c602241bc920d0049019e03387c3018a3f94006842d00a624440fa817480cf005c3e180c506d60ac40af86270f1206dc7f281070e62019c0b382a906f202141cf86b7006e14dc2a28920810b059c00b8107002e48e423181bd0049019e00b87c3018a0ac40db81070e6210b40af8fe508860fe40068051073e033c231923524fa11bc1e68085004900660e88068801b00343e18019077a014c1f189110231003600681b7016500661d7801906d6003423f4019816a189c033831507ca10b400687c30636006435c80c1908a0e542ec85db00c1006605a86270f12005c033842d062a0f9405f80b91046118c0cf878b001a00640e1831b017e067c21680690f86410c1bc920d004a198c32a843f125102f62b7802480cf005c03380b480a7005c02982d0816b) (ReplayFast.packedGroup 6 0x5c00080cd0026303c0568b4f05ae0c4498b82c500ea000c3f1852505de0c6421e8caf0726390200bc001019a004c60780ad262e0b142ad80070abe000403a8f3f05a216948058fca80274c5c05685b90006004c00887db0301004e4528893019a115c98b80ad00020b141d287d322660bba008c1cd00010036000808b0d6e037c06280cf01ce0132005c31b009e0282003c42300020bbc2d0843d04ba145438292b70801000e001800d0f86001c0058067008e03241ce877700fe005a005c00d1f9a001c00185ab01721f0c2e1853303e6116c00580cb019e165a005c00303e6002c00380bf001a16ac05c87c30b8614cc79291331536023498b800101c6004400492310db206c407a80f08023000c0f9800d1f9a02b4000800b0162001c05f85ab01721f0c2e185390a6e14d42998a9b072e004407886c7006d00463e181e301a6034407a86ed0b96090c116806c80171ae400181f3000e000c05f800d0b5602e43e1808d262e000400886ed0536002c8de80b680174474128800a8023000c0038011001a1f0c54d80ad0cae192c36c839d09de03c403b80808017172c8d0802a8013093c123805f016d001e18d8003801a16ac3e185c30a662a6c0469317015a3f340008065000a000c37386e10622001c009804507b601ca003c00d262e00543e18f25226616ac05a80a7015206d4039834f06aa038400e833880071f0c00685ab011a3c942e18015000614cc98b80010f120f9406581b502a602d400d80a5016e006402a8355005d000e00680310003009c000807d00ae001400a80490052051c1f280d680030004022807d00ae012401480391026000c005800700b21b4437180af013612c4004803d0686008421e8134804300a400280990136025475b8d151f1e0ae40c340078092015c03e80010006204c014803900d2027c01286ef000e0bac010402590260054330804f01fa051c09a868b08d612c2005c00310260034014803904be026c09a84b11d7610f402c81010de20bac0344003902601140068005002a00e4038802900f203fc03d81350962026404f843d00160164080804f0049000603e800d00ae001400a8049005200e401a814707ca035c00080870dba476c001405780ae01f6055901880af00540248029028e015c1f2803b009200e40388083012a027c005c0cb002a00ac4b380b3036a031c005807900f902560388029000200f404f80b30055015e00a80490052051c04d8029009204d401d800d007201c404180570b96410c258843d012a06bc1864101807201640138015013e0034472820f009e1bca07ec0fd05e901c6038802681ff1b7436b8006810f021c00040fd801a03f420b404b80a2012a07ec00f057d01de6fe807681b7073417a406383e6005c2f492df01b50136031804c807f0ef401f4017877a005a00fc3bd003d03ee169804c8017002c0264099877a026207bc1ab009901de1de807681eb0ef43db40f3842e0132076cae1009903ae3f7804c81d30ef420e40e78bba0132072c3830099038e1de868c81bf0a9c02640dd864a013206dc3bd228903666ff804c81af48d402640d583da0132069c3bd0ed103461de8ee0819f1dfc02640cb834a0132059c33b0099018e7a3922700c602ca010d0b3127e1bba003c005000e09fc01040c9a4120132045c4c10099014e02d80b2804b014c045820d0049031e0c1804c818b106402640c38fee0132051c3d9039a0f4a010c02104d500c698b80ad02760734168402180620082050c3af04d2084a04ec2010099025e92e878e8103098c0264073862202347e680b1029e25cc03a868900cb00ec05b801b0169015600a81e8804b0094135824900aa204a026c0650fb60132030c4cb00ba3372026c32b009a018404b82e9010201ca04bcf37009901863e1800d10120ba40308096809b0ca41958731009a057403582b70142020418a87d3015a3f34174832707aa003c0e6809d015623dc1cd40a189720192040c04d03a6020204bc0ab1535023606684c680e7003c1934065809a0c540e9807280c30734026404180820192026c317009a4c5c18a404d809a0c5a025c04b00c1013602685b9071a0534189800d0fea08fc9b0814b056e0ca419584610e620c9c04684e9017a4c7c1c583d0810300a40e782e880e7013418b802901bd013698b800d062a009c00a80730102025c0518071009a0232039c027002a028404f814b262e0c540068a9d000a01cc02687bb018602361cd832708c22492040c8b9011a02040a0809f0055030e05e8097031d0126024898880c301742658060818318f4300804a8177067c40b40b781fa4d9205ac0fd063902ce07e80f4816303f407b4069824201a202cc05900d1015e02b8068812f025c03440af822e01a2055c4ff00d1028e08d80688107020c03440a1817601a204fc0b700d102060408068811b02340344029805201a204ec43d0339026e00a80fa801700540054099802a038a03dc07b1d1102562a782d8810f1b5c043408f8026054200fc015003d022633081f0810b0e24058407984e60a62039c015055501c600a80aa80d700541e14067802a0f5a032c4670899009624b802480c3123c012405d89e2009202bc099004901562b0802480a7117401240518ada0092026d15700d1012e3328024809302540344047802a169a021c1cd0301)) (q (ReplayFast.packedGroup 5 0x24145d2815d009e09ac26b929b03e60c6c494824f03fe0d1c14f836d01860efc1c04011800e03f406a816f003e0012006c0070022002c00080db000e0044009837900d60dac0058173000614c415f870b002e0c2c00c8f37001a0ac423683f302ba1cc476990bf120604c44318022803301ac003801106d6105c345801306f2002c0b980031e6e037c158846d003e0b7a00bc06b000e00441b5801306f21c2c20b800b0006106c1588ed3120a1c4400b875901e5005e0038011085a02fc4db401382ae16bc00380110ac6437407e40118002074c005400f833e0f9c157400980020c6c05f81f30011002e007800b0002005c19e84e900d604ec008895b010a037417f833107e60a4405f831b03e6198404483b100250046005819f2086003c00b833d0b3a000c00084e9067215542d988cd118a232c035813b0856002c1c8901125361c2c098801106621cc45d48753071618f418d81f3048e093c918825501e200ec0fa826505c212f40e44017802e002c0a6816320ca003c0018001029602ec3fa8585014a0d341b18c49003224943828ba7016a249a00bc017001602743b88c49245e003c0a6859b02c6419400380030002052c05d80930b0a006427588cb0e221e4c0ac87950e0a248c3458926802f002c04e8c49245e1e140a683e5029603a400b4019817a01844a44017875e0982007c007001e0cda009c00900a1004679b800a801f002c0078007057e004400980bd1e59004e0a6800706f210b420b90650002004c0988149027e145c427825d073d004e0038001057e00440a68379085a105c832816321ba16c4047809106d630cc05a870b073e483407786851e6e018c07d4011829a001c1bc841700060e2c0a590dd002216c405e836b174a1cc479b82b080230e2c0a6800706f210b420b8fc102c6419400188c721ba016c2c285b1011e00ec1b581bf06e20ac44db87310d822e94030400fa6c2002e0078007001648bc07e400b80020744008842f02aa004c00b88cb0c8e108c177922f00160bea00bc001084613a42178003209205541774013802a0b44000842309d21674001922f05f615542d988cb0e2240f43ac80eb0801002e07c800a802301ac168400f800e0cdc00081d10589001e00185b9015a16ac98b80131fbe06042d580131fbe000498b80ad0b72000c02185ab00263f7c05682fb0aba004400785ab00263f7c05684c90abe001a008c5ab00261702007c013015a3f340018001001e004458d84b909ce01d43e988f719c22c7c020928880230044007c5ab00263f7c98b80ad1f9a16e40018a9115a6003c56c4013a62e02b400082c1262e02b47e680010146) (q (ReplayFast.packedGroup 4 0x1bc00384170e0a002c0b980010182012c1d880088007001c20b85a10016143c00a800d0e0a000c15f80190eea146402e8131002e2414388801b00d6003c24d836a8037004405f80b9002a001c21680ed0c05005e00382bf000a10b400687050016000c00b4019800e10b4002800d0e0a002c0018647120a005e76980170561005600380010016036c0038011017e10b44db8007085a001400880bf0172000402986a2801f001c20b83790b420044002806f085a0034382800b02e6005c158846d02ba00cc098800f03e6005200bc16b065e40fa00ac19f002202fc05c8007085a00fc07940138e46004a008c007082e0034382800b0006000400a836b0b4a1a2c00882bf01fa006400b802d073e40f424e81b9120a025c769876b01ee0ac200cc001000a002c0b98064802f001c00880fd082e00541b5800300ba132c35d80170eb2036447f8060802f0004003830b0602004407e82bf082e00541b5868b001a1c14005800312362474462884b1da60ac4072801f25a900460038417002a0dac345800d0e0a00042928379241a01440444005800e002c0008011002e001400f81cd01ba0bd200bc2570023001c00883790027412c07e4011800e03f415f8417001605cc035836b00220ac4236800d0e0a000c0058ed31206218c39888210876) (ReplayFast.packedGroup 1 0x400581d3001a001c001801306f1000e0038005000603f2002c00d0a1e416400a8011000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32943 : (runProg 6 (evenMask 217) (s32943,get4 s32943 0) p32943).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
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
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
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
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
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
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1597 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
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
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2174 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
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
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6117 := (m.poolC false [6, 20] [40] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [40] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6165 := (m.poolC false [6, 63] [40] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6581 := (m.poolC false [29, 51] [40] 0 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6613 := (m.poolC false [30, 53] [40] 0 0 (by decide))
  have Z6625 := (m.poolC false [30, 63] [40] 0 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h32 h70 h78 h84 h90 h94 h102 h120 h127
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u20 := (R u84 Z989 84)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s32943 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3353,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z957 u20 20),Z4684,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1601,Z6117,Z1601,Z1601⟩,⟨(R u49 Z2527 49),Z7613,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z172,Z3613,Z172,Z172⟩,⟨Z1099,Z4892,Z1099,Z1099⟩,⟨Z1864,(R Z6784 u94 94),Z1864,Z1864⟩,⟨(R u113 Z2726 113),(R Z7777 u94 94),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z359,Z3854,Z359,Z359⟩,⟨Z1204,Z5230,Z1204,Z1204⟩,⟨(R Z2097 u102 102),Z7116,(R Z2097 u102 102),(R Z2097 u102 102)⟩,(R u113 Z2934 113)⟩,⟨⟨(R u16 Z584 16),Z4248,(R u16 Z584 16),(R u16 Z584 16)⟩,⟨Z1408,Z5578,Z1408,Z1408⟩,⟨(R u45 Z2312 45),(R Z7444 u94 94),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u109 Z3150 109)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3464,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z1018 84),Z4777,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u127 Z1618 127),Z6334,(R u127 Z1618 127),(R u127 Z1618 127)⟩,⟨Z2574,(R Z7643 u94 94),Z2574,Z2574⟩⟩,⟨⟨(R u1 Z206 1),Z3680,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u70 Z1140 70),Z4960,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R u109 Z1931 109),(R Z6820 u94 94),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R (R Z2809 u56 56) u63 63),(R Z7794 u94 94),(R (R Z2809 u56 56) u63 63),(R (R Z2809 u56 56) u63 63)⟩⟩,⟨⟨(R Z404 u80 80),Z3879,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u120 (R u84 Z1245 84) 120),Z5293,(R u120 (R u84 Z1245 84) 120),(R u120 (R u84 Z1245 84) 120)⟩,⟨Z2202,Z7172,Z2202,Z2202⟩,(R u90 Z2987 90)⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4476 u32 32),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1446,(R Z5714 u32 32),Z1446,Z1446⟩,⟨(R u45 Z2334 45),Z7478,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3205⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3519,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1034 84),Z4817,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1754,Z6478,Z1754,Z1754⟩,⟨(R (R Z2651 u20 20) u56 56),Z7672,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨(R (R u70 Z296 70) u102 102),Z3733,(R (R u70 Z296 70) u102 102),(R (R u70 Z296 70) u102 102)⟩,⟨Z1162,(R (R Z5013 u32 32) u102 102),Z1162,Z1162⟩,⟨Z2021,(R Z6851 u94 94),Z2021,Z2021⟩,⟨(R u127 Z2833 127),Z7844,(R u127 Z2833 127),(R u127 Z2833 127)⟩⟩,⟨⟨(R u90 Z488 90),Z4040,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1306,Z5459,Z1306,Z1306⟩,⟨(R u107 Z2238 107),(R Z7262 u94 94),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u127 (R u107 Z3042 107) 127)⟩,⟨⟨Z767,(R Z4556 u32 32),Z767,Z767⟩,⟨Z1468,(R (R Z5766 u32 32) u102 102),Z1468,Z1468⟩,⟨(R (R Z2483 u80 80) u111 111),(R Z7536 u94 94),(R (R Z2483 u80 80) u111 111),(R (R Z2483 u80 80) u111 111)⟩,(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3559,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1068,(R Z4866 u32 32),Z1068,Z1068⟩,⟨(R u107 Z1828 107),Z6650,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u120 (R u84 Z2672 84) 120),(R Z7736 u94 94),(R u120 (R u84 Z2672 84) 120),(R u120 (R u84 Z2672 84) 120)⟩⟩,⟨⟨Z334,Z3799,Z334,Z334⟩,⟨Z1185,Z5048,Z1185,Z1185⟩,⟨Z2056,Z6873,Z2056,Z2056⟩,(R u120 Z2882 120)⟩,⟨⟨(R u107 Z542 107),Z4112,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1360,Z5500,Z1360,Z1360⟩,⟨(R u107 Z2270 107),Z7417,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3100⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4596,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1517 u94 94),(R Z5818 u102 102),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u113 Z2511 113),Z7591,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3306⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3366,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z962,Z4724,Z962,Z962⟩,⟨(R u127 Z1605 127),(R Z6134 u94 94),(R u127 Z1605 127),(R u127 Z1605 127)⟩,⟨(R u49 Z2531 49),Z7619,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z176,Z3637,Z176,Z176⟩,⟨Z1106,Z4923,Z1106,Z1106⟩,⟨Z1876,Z6789,Z1876,Z1876⟩,⟨Z2744,(R Z7781 u94 94),Z2744,Z2744⟩⟩,⟨⟨Z363,Z3861,Z363,Z363⟩,⟨(R (R (R Z1226 u20 20) u32 32) u56 56),Z5253,(R (R (R Z1226 u20 20) u32 32) u56 56),(R (R (R Z1226 u20 20) u32 32) u56 56)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7139 u94 94),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z2957⟩,⟨⟨Z606,(R Z4332 u32 32),Z606,Z606⟩,⟨Z1412,(R Z5663 u32 32),Z1412,Z1412⟩,⟨(R u109 Z2317 109),(R Z7455 u94 94),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3171⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3489,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1022 84),Z4782,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R Z1673 u94 94),Z6406,(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R u49 Z2578 49),(R Z7653 u94 94),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3688,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1150,(R Z4969 u32 32),Z1150,Z1150⟩,⟨Z1949,Z6825,Z1949,Z1949⟩,⟨(R Z2813 u63 63),Z7798,(R Z2813 u63 63),(R Z2813 u63 63)⟩⟩,⟨⟨(R u65 Z434 65),Z3990,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1266,Z5419,Z1266,Z1266⟩,⟨(R u43 Z2211 43),(R Z7206 u94 94),(R u43 Z2211 43),(R u43 Z2211 43)⟩,(R u90 Z2991 90)⟩,⟨⟨(R u109 Z659 109),Z4496,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u90 (R u84 Z1450 84) 90),(R Z5730 u102 102),(R u90 (R u84 Z1450 84) 90),(R u90 (R u84 Z1450 84) 90)⟩,⟨(R u109 Z2358 109),Z7485,(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R Z3209 u94 94)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3527,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1038 84),Z4821,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1772,(R Z6581 u94 94),Z1772,Z1772⟩,⟨(R u120 Z2659 120),Z7678,(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨Z308,Z3758,Z308,Z308⟩,⟨Z1166,(R Z5018 u32 32),Z1166,Z1166⟩,⟨Z2032,(R Z6855 u94 94),Z2032,Z2032⟩,(R u120 Z2870 120)⟩,⟨⟨(R u78 Z496 78),Z4064,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u90 Z1341 90),(R Z5466 u32 32),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2242,Z7279,Z2242,Z2242⟩,Z3061⟩,⟨⟨(R (R Z775 u80 80) u111 111),(R Z4564 u32 32),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨Z1477,(R Z5772 u32 32),Z1477,Z1477⟩,⟨(R u49 Z2490 49),Z7553,(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R u127 (R u120 Z3292 120) 127)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3582,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1076,Z4871,Z1076,Z1076⟩,⟨Z1838,(R Z6739 u94 94),Z1838,Z1838⟩,⟨(R u49 Z2682 49),(R Z7740 u94 94),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z341,Z3813,Z341,Z341⟩,⟨Z1189,Z5210,Z1189,Z1189⟩,⟨Z2064,Z6880,Z2064,Z2064⟩,(R u120 Z2886 120)⟩,⟨⟨(R u107 Z551 107),Z4206,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1371,(R Z5532 u32 32),Z1371,Z1371⟩,⟨(R u107 Z2274 107),Z7421,(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3104⟩,⟨⟨(R (R Z904 u20 20) u26 26),(R Z4624 u102 102),(R (R Z904 u20 20) u26 26),(R (R Z904 u20 20) u26 26)⟩,⟨(R (R Z1541 u26 26) u32 32),Z5850,(R (R Z1541 u26 26) u32 32),(R (R Z1541 u26 26) u32 32)⟩,⟨(R u113 Z2515 113),Z7596,(R u113 Z2515 113),(R u113 Z2515 113)⟩,(R u120 Z3310 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3417,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z970 84),(R Z4743 u102 102),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1610,Z6166,Z1610,Z1610⟩,⟨(R u113 Z2551 113),Z7626,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u84 Z181 84),Z3653,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R Z1119 u6 6),Z4930,(R Z1119 u6 6),(R Z1119 u6 6)⟩,⟨Z1885,Z6802,Z1885,Z1885⟩,⟨(R u120 Z2762 120),(R Z7786 u94 94),(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R u16 Z373 16),Z3866,(R u16 Z373 16),(R u16 Z373 16)⟩,⟨(R u120 (R u84 Z1234 84) 120),(R Z5270 u32 32),(R u120 (R u84 Z1234 84) 120),(R u120 (R u84 Z1234 84) 120)⟩,⟨Z2174,(R Z7144 u94 94),Z2174,Z2174⟩,(R Z2972 u26 26)⟩,⟨⟨(R Z614 u80 80),Z4352,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R (R (R Z1435 u20 20) u26 26) u32 32),(R Z5667 u32 32),(R (R (R Z1435 u20 20) u26 26) u32 32),(R (R (R Z1435 u20 20) u26 26) u32 32)⟩,⟨(R u109 Z2325 109),(R Z7459 u94 94),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3180⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3496,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1026 84),Z4804,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R (R Z1677 u80 80) u94 94),Z6422,(R (R Z1677 u80 80) u94 94),(R (R Z1677 u80 80) u94 94)⟩,⟨(R u113 Z2602 113),(R Z7657 u94 94),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3710,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1154,Z4977,Z1154,Z1154⟩,⟨(R Z1966 u6 6),Z6833,(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨(R u127 (R u120 Z2818 120) 127),Z7821,(R u127 (R u120 Z2818 120) 127),(R u127 (R u120 Z2818 120) 127)⟩⟩,⟨⟨Z459,Z4008,Z459,Z459⟩,⟨(R Z1278 u26 26),Z5425,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u43 Z2225 43),Z7223,(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u43 Z3009 43)⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R Z4524 u102 102),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨(R u90 (R u84 Z1454 84) 90),(R Z5755 u32 32),(R u90 (R u84 Z1454 84) 90),(R u90 (R u84 Z1454 84) 90)⟩,⟨(R u109 (R u78 Z2365 78) 109),(R Z7503 u94 94),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,(R u127 Z3244 127)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3546,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1042,(R Z4849 u32 32),Z1042,Z1042⟩,⟨Z1781,(R Z6590 u94 94),Z1781,Z1781⟩,⟨(R u84 Z2664 84),Z7684,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z321,Z3762,Z321,Z321⟩,⟨Z1177,Z5026,Z1177,Z1177⟩,⟨(R Z2046 u111 111),Z6863,(R Z2046 u111 111),(R Z2046 u111 111)⟩,(R u120 Z2874 120)⟩,⟨⟨(R u90 Z501 90),(R Z4082 u32 32),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u90 Z1348 90),(R Z5471 u32 32),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u43 Z2246 43),Z7399,(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3070⟩,⟨⟨(R u16 Z786 16),(R Z4570 u32 32),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1505,(R Z5780 u32 32),Z1505,Z1505⟩,⟨(R u49 Z2496 49),Z7570,(R u49 Z2496 49),(R u49 Z2496 49)⟩,(R u127 Z3297 127)⟩⟩,⟨⟨⟨Z146,Z3596,Z146,Z146⟩,⟨Z1089,(R Z4877 u102 102),Z1089,Z1089⟩,⟨Z1849,Z6746,Z1849,Z1849⟩,⟨(R u113 Z2708 113),Z7759,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z347,Z3821,Z347,Z347⟩,⟨Z1193,(R Z5214 u102 102),Z1193,Z1193⟩,⟨(R u120 Z2081 120),Z7070,(R u120 Z2081 120),(R u120 Z2081 120)⟩,(R u120 Z2890 120)⟩,⟨⟨(R u107 Z558 107),(R Z4216 u32 32),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1387,(R Z5545 u32 32),Z1387,Z1387⟩,⟨(R u107 Z2278 107),(R Z7425 u94 94),(R u107 Z2278 107),(R u107 Z2278 107)⟩,(R u45 Z3115 45)⟩,⟨⟨(R Z908 u26 26),(R Z4632 u102 102),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1572,Z5903,Z1572,Z1572⟩,⟨(R u113 Z2519 113),(R Z7600 u94 94),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3323⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3434,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z982,Z4769,Z982,Z982⟩,⟨(R u127 Z1614 127),Z6230,(R u127 Z1614 127),(R u127 Z1614 127)⟩,⟨(R u113 Z2555 113),Z7632,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u84 Z186 84),Z3672,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1128,Z4935,Z1128,Z1128⟩,⟨Z1889,Z6811,Z1889,Z1889⟩,⟨(R u120 Z2775 120),(R Z7790 u94 94),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨Z386,Z3875,Z386,Z386⟩,⟨(R u84 Z1238 84),(R Z5275 u32 32),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z2178,Z7159,Z2178,Z2178⟩,(R u90 Z2979 90)⟩,⟨⟨Z618,(R Z4382 u32 32),Z618,Z618⟩,⟨(R u90 Z1442 90),(R (R Z5709 u32 32) u102 102),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨Z2329,Z7469,Z2329,Z2329⟩,Z3184⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3503,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1030 84),Z4808,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6438,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2617 113),Z7667,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),Z3716,(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨Z1158,(R Z5004 u102 102),Z1158,Z1158⟩,⟨Z2006,Z6846,Z2006,Z2006⟩,⟨(R u127 (R u120 Z2822 120) 127),Z7828,(R u127 (R u120 Z2822 120) 127),(R u127 (R u120 Z2822 120) 127)⟩⟩,⟨⟨(R Z483 u26 26),Z4024,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u90 Z1284 90),Z5449,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u107 Z2230 107),(R Z7248 u94 94),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u107 Z3033 107)⟩,⟨⟨(R u16 Z727 16),Z4548,(R u16 Z727 16),(R u16 Z727 16)⟩,⟨Z1458,(R (R Z5761 u32 32) u102 102),Z1458,Z1458⟩,⟨Z2435,(R Z7532 u94 94),Z2435,Z2435⟩,(R u127 (R Z3258 u111 111) 127)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3551,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1063,(R Z4861 u32 32),Z1063,Z1063⟩,⟨(R u107 Z1815 107),(R Z6599 u94 94),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2668,Z7714,Z2668,Z2668⟩⟩,⟨⟨Z330,Z3774,Z330,Z330⟩,⟨Z1181,Z5039,Z1181,Z1181⟩,⟨Z2050,Z6869,Z2050,Z2050⟩,(R u120 Z2878 120)⟩,⟨⟨(R u90 Z505 90),(R Z4092 u102 102),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R (R u90 Z1355 90) u94 94),(R Z5485 u102 102),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨(R u43 Z2250 43),Z7413,(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3077⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4580 u32 32),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1513 u94 94),(R Z5793 u102 102),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u113 Z2507 113),Z7574,(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R u120 Z3301 120)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3602,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1094,Z4886,Z1094,Z1094⟩,⟨Z1858,Z6760,Z1858,Z1858⟩,⟨(R u113 Z2718 113),(R Z7772 u94 94),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z351,Z3842,Z351,Z351⟩,⟨Z1197,Z5220,Z1197,Z1197⟩,⟨(R u120 Z2092 120),Z7091,(R u120 Z2092 120),(R u120 Z2092 120)⟩,(R u49 Z2902 49)⟩,⟨⟨(R u16 Z576 16),Z4232,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1400,(R Z5561 u102 102),Z1400,Z1400⟩,⟨(R u45 Z2300 45),Z7429,(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u109 Z3141 109)⟩,⟨⟨(R u90 (R u84 Z924 84) 90),Z4656,(R u90 (R u84 Z924 84) 90),(R u90 (R u84 Z924 84) 90)⟩,⟨Z1589,Z6006,Z1589,Z1589⟩,⟨(R u49 Z2523 49),(R Z7604 u94 94),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3355,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z958 u20 20),Z4688,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u127 Z1602 127),Z6118,(R u127 Z1602 127),(R u127 Z1602 127)⟩,⟨(R u49 Z2528 49),Z7614,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u84 Z173 84),Z3620,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1100,Z4895,Z1100,Z1100⟩,⟨Z1866,Z6786,Z1866,Z1866⟩,⟨Z2731,(R Z7778 u94 94),Z2731,Z2731⟩⟩,⟨⟨Z360,Z3858,Z360,Z360⟩,⟨(R (R Z1222 u20 20) u32 32),Z5232,(R (R Z1222 u20 20) u32 32),(R (R Z1222 u20 20) u32 32)⟩,⟨Z2102,(R Z7128 u94 94),Z2102,Z2102⟩,Z2942⟩,⟨⟨Z589,Z4324,Z589,Z589⟩,⟨Z1409,(R Z5653 u32 32),Z1409,Z1409⟩,⟨(R u109 Z2314 109),Z7449,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u109 Z3151 109)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3467,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z1019 84),Z4778,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1619,Z6350,Z1619,Z1619⟩,⟨Z2575,Z7646,Z2575,Z2575⟩⟩,⟨⟨(R Z218 u6 6),Z3682,(R Z218 u6 6),(R Z218 u6 6)⟩,⟨(R Z1143 u94 94),Z4961,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R Z1939 u102 102),Z6822,(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R Z2810 u56 56),(R Z7795 u94 94),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z406,Z3881,Z406,Z406⟩,⟨(R u120 (R u84 Z1246 84) 120),Z5295,(R u120 (R u84 Z1246 84) 120),(R u120 (R u84 Z1246 84) 120)⟩,⟨Z2203,Z7189,Z2203,Z2203⟩,(R u90 Z2988 90)⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4484 u102 102),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u84 Z1447 84),(R Z5715 u32 32),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u45 Z2335 45),Z7479,(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R Z3206 u94 94)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3521,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u84 Z1035 84),(R Z4818 u102 102),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1755,(R Z6498 u94 94),Z1755,Z1755⟩,⟨(R Z2652 u20 20),Z7673,(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨Z300,Z3735,Z300,Z300⟩,⟨Z1163,(R Z5014 u32 32),Z1163,Z1163⟩,⟨Z2022,(R Z6852 u94 94),Z2022,Z2022⟩,⟨(R u120 Z2867 120),Z7845,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z4044,(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨(R u90 Z1335 90),Z5461,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u107 Z2239 107),(R Z7264 u94 94),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u127 (R u107 Z3044 107) 127)⟩,⟨⟨(R (R Z772 u80 80) u111 111),(R (R Z4558 u32 32) u102 102),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1471,(R Z5768 u32 32),Z1471,Z1471⟩,⟨(R (R Z2484 u80 80) u111 111),(R Z7537 u94 94),(R (R Z2484 u80 80) u111 111),(R (R Z2484 u80 80) u111 111)⟩,Z3264⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3572,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1070,(R Z4868 u102 102),Z1070,Z1070⟩,⟨(R u107 Z1830 107),Z6658,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u120 (R u84 Z2673 84) 120),(R Z7737 u94 94),(R u120 (R u84 Z2673 84) 120),(R u120 (R u84 Z2673 84) 120)⟩⟩,⟨⟨Z335,Z3800,Z335,Z335⟩,⟨Z1186,Z5049,Z1186,Z1186⟩,⟨Z2058,Z6874,Z2058,Z2058⟩,(R u120 Z2883 120)⟩,⟨⟨(R u107 Z545 107),Z4116,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1361,Z5501,Z1361,Z1361⟩,⟨(R u107 Z2271 107),Z7418,(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3101⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4602,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1518,(R Z5823 u102 102),Z1518,Z1518⟩,⟨(R u113 Z2512 113),Z7592,(R u113 Z2512 113),(R u113 Z2512 113)⟩,(R u120 Z3307 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3388,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u84 Z967 84),Z4736,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1606,Z6154,Z1606,Z1606⟩,⟨(R u49 Z2532 49),Z7622,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u84 Z177 84),Z3639,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1108,(R Z4927 u32 32),Z1108,Z1108⟩,⟨Z1879,Z6794,Z1879,Z1879⟩,⟨Z2754,(R Z7782 u94 94),Z2754,Z2754⟩⟩,⟨⟨(R u16 Z370 16),Z3862,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨(R (R (R Z1227 u20 20) u32 32) u56 56),(R Z5258 u32 32),(R (R (R Z1227 u20 20) u32 32) u56 56),(R (R (R Z1227 u20 20) u32 32) u56 56)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7140 u94 94),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z2958⟩,⟨⟨Z607,Z4346,Z607,Z607⟩,⟨Z1413,(R (R Z5664 u32 32) u102 102),Z1413,Z1413⟩,⟨(R u109 Z2322 109),(R Z7456 u94 94),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3173⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3491,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z1023 84),Z4799,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R (R Z1674 u80 80) u94 94),Z6410,(R (R Z1674 u80 80) u94 94),(R (R Z1674 u80 80) u94 94)⟩,⟨(R u49 Z2579 49),(R Z7654 u94 94),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3691,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1151,(R Z4971 u102 102),Z1151,Z1151⟩,⟨Z1955,Z6826,Z1955,Z1955⟩,⟨(R u127 (R u120 Z2815 120) 127),Z7799,(R u127 (R u120 Z2815 120) 127),(R u127 (R u120 Z2815 120) 127)⟩⟩,⟨⟨(R u65 Z440 65),Z3992,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1267,(R Z5421 u32 32),Z1267,Z1267⟩,⟨(R u43 Z2216 43),Z7215,(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R u90 Z2992 90)⟩,⟨⟨(R u109 Z660 109),(R Z4514 u32 32),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u90 Z1451 90),Z5741,(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z7492 u94 94),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,(R Z3210 u94 94)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3531,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1039 84),Z4823,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R Z1778 u102 102),(R Z6582 u94 94),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u120 (R u84 Z2661 84) 120),Z7680,(R u120 (R u84 Z2661 84) 120),(R u120 (R u84 Z2661 84) 120)⟩⟩,⟨⟨Z309,Z3759,Z309,Z309⟩,⟨Z1167,(R Z5019 u32 32),Z1167,Z1167⟩,⟨Z2038,Z6856,Z2038,Z2038⟩,(R u120 Z2871 120)⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z4068,(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨(R u90 Z1342 90),(R Z5467 u32 32),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u43 Z2243 43),Z7283,(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3063⟩,⟨⟨(R Z776 u111 111),(R Z4566 u32 32),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1489,(R Z5774 u32 32),Z1489,Z1489⟩,⟨(R u49 Z2491 49),Z7561,(R u49 Z2491 49),(R u49 Z2491 49)⟩,(R u127 Z3293 127)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3585,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1077,Z4873,Z1077,Z1077⟩,⟨Z1840,Z6740,Z1840,Z1840⟩,⟨(R u49 Z2688 49),Z7748,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z343,Z3817,Z343,Z343⟩,⟨Z1190,Z5211,Z1190,Z1190⟩,⟨Z2067,Z6883,Z2067,Z2067⟩,(R u120 Z2887 120)⟩,⟨⟨(R u107 Z554 107),Z4208,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1383,(R Z5542 u32 32),Z1383,Z1383⟩,⟨(R u107 Z2275 107),Z7422,(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3105⟩,⟨⟨(R (R Z905 u20 20) u26 26),(R Z4626 u102 102),(R (R Z905 u20 20) u26 26),(R (R Z905 u20 20) u26 26)⟩,⟨(R (R (R Z1542 u14 14) u26 26) u32 32),Z5854,(R (R (R Z1542 u14 14) u26 26) u32 32),(R (R (R Z1542 u14 14) u26 26) u32 32)⟩,⟨(R u113 Z2516 113),(R Z7597 u94 94),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3418,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z971 84),Z4745,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u127 Z1611 127),Z6182,(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨(R u113 Z2552 113),Z7627,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z182,Z3654,Z182,Z182⟩,⟨(R u70 Z1124 70),Z4931,(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z1886,Z6806,Z1886,Z1886⟩,⟨(R u120 Z2764 120),(R Z7787 u94 94),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u70 Z380 70),Z3868,(R u70 Z380 70),(R u70 Z380 70)⟩,⟨Z1235,(R Z5271 u32 32),Z1235,Z1235⟩,⟨Z2175,Z7152,Z2175,Z2175⟩,Z2973⟩,⟨⟨Z615,Z4360,Z615,Z615⟩,⟨(R (R (R Z1439 u20 20) u26 26) u32 32),(R Z5670 u32 32),(R (R (R Z1439 u20 20) u26 26) u32 32),(R (R (R Z1439 u20 20) u26 26) u32 32)⟩,⟨(R u109 Z2326 109),(R Z7460 u94 94),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3181⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3498,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1027 84),(R Z4805 u102 102),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6426,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2605 113),(R Z7658 u94 94),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3712,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1155,(R Z4992 u32 32),Z1155,Z1155⟩,⟨(R Z1967 u6 6),(R Z6839 u94 94),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨(R u120 Z2819 120),Z7822,(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨Z463,(R Z4010 u32 32),Z463,Z463⟩,⟨(R Z1279 u26 26),Z5428,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u107 Z2226 107),(R Z7229 u94 94),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u43 Z3019 43)⟩,⟨⟨(R u78 (R u70 Z715 70) 78),Z4532,(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨(R u90 Z1455 90),(R Z5756 u32 32),(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7505,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R u127 Z3246 127)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3547,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1044,Z4853,Z1044,Z1044⟩,⟨(R Z1782 u102 102),(R Z6594 u94 94),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u120 Z2665 120),Z7687,(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨Z325,Z3763,Z325,Z325⟩,⟨Z1178,(R Z5029 u102 102),Z1178,Z1178⟩,⟨(R Z2047 u111 111),Z6865,(R Z2047 u111 111),(R Z2047 u111 111)⟩,(R u120 Z2875 120)⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R Z4084 u32 32),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨(R u90 Z1349 90),(R Z5473 u102 102),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R u43 Z2247 43),(R Z7402 u94 94),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3073⟩,⟨⟨(R u16 Z795 16),(R Z4571 u32 32),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z1506,(R Z5781 u32 32),Z1506,Z1506⟩,⟨(R u49 Z2499 49),Z7571,(R u49 Z2499 49),(R u49 Z2499 49)⟩,(R u127 (R u120 Z3298 120) 127)⟩⟩,⟨⟨⟨Z152,Z3598,Z152,Z152⟩,⟨Z1090,(R Z4878 u102 102),Z1090,Z1090⟩,⟨Z1850,Z6751,Z1850,Z1850⟩,⟨(R u113 Z2712 113),Z7764,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z348,Z3823,Z348,Z348⟩,⟨Z1194,Z5216,Z1194,Z1194⟩,⟨Z2082,(R Z7073 u94 94),Z2082,Z2082⟩,(R u120 Z2891 120)⟩,⟨⟨Z565,Z4220,Z565,Z565⟩,⟨Z1388,(R Z5546 u32 32),Z1388,Z1388⟩,⟨Z2294,Z7426,Z2294,Z2294⟩,(R u127 (R u109 Z3134 109) 127)⟩,⟨⟨(R u90 (R u84 Z920 84) 90),(R Z4640 u102 102),(R u90 (R u84 Z920 84) 90),(R u90 (R u84 Z920 84) 90)⟩,⟨Z1583,Z5978,Z1583,Z1583⟩,⟨(R u113 Z2520 113),(R Z7601 u94 94),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3324⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3439,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z988,(R Z4774 u32 32),Z988,Z988⟩,⟨Z1615,Z6298,Z1615,Z1615⟩,⟨(R u113 Z2556 113),(R Z7634 u94 94),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u84 Z187 84),Z3674,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u70 Z1131 70),Z4955,(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z1890,Z6812,Z1890,Z1890⟩,⟨(R Z2785 u102 102),(R Z7791 u94 94),(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨(R u70 Z391 70),Z3876,(R u70 Z391 70),(R u70 Z391 70)⟩,⟨(R u120 (R u84 Z1240 84) 120),(R Z5285 u102 102),(R u120 (R u84 Z1240 84) 120),(R u120 (R u84 Z1240 84) 120)⟩,⟨Z2179,Z7162,Z2179,Z2179⟩,(R u90 Z2982 90)⟩,⟨⟨(R u45 Z634 45),(R Z4384 u32 32),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u90 Z1443 90),(R Z5710 u32 32),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u45 Z2330 45),Z7470,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3189⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3505,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u84 Z1031 84),Z4810,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1731,Z6442,Z1731,Z1731⟩,⟨Z2626,Z7668,Z2626,Z2626⟩⟩,⟨⟨(R u78 (R u70 Z284 70) 78),Z3718,(R u78 (R u70 Z284 70) 78),(R u78 (R u70 Z284 70) 78)⟩,⟨Z1159,Z5007,Z1159,Z1159⟩,⟨Z2017,Z6847,Z2017,Z2017⟩,⟨(R u120 Z2823 120),Z7829,(R u120 Z2823 120),(R u120 Z2823 120)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z4026,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R u90 Z1286 90),Z5451,(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R u107 Z2232 107),Z7253,(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u107 Z3035 107)⟩,⟨⟨(R u16 Z732 16),(R Z4553 u32 32),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u84 Z1459 84),(R (R Z5762 u32 32) u102 102),(R u84 Z1459 84),(R u84 Z1459 84)⟩,⟨(R u16 Z2455 16),(R Z7533 u94 94),(R u16 Z2455 16),(R u16 Z2455 16)⟩,(R u127 (R Z3260 u111 111) 127)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3553,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1064,(R Z4862 u32 32),Z1064,Z1064⟩,⟨(R u107 Z1818 107),Z6613,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u84 Z2669 84),(R Z7733 u94 94),(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨Z331,Z3793,Z331,Z331⟩,⟨Z1182,Z5042,Z1182,Z1182⟩,⟨Z2051,Z6870,Z2051,Z2051⟩,(R u120 Z2879 120)⟩,⟨⟨(R u43 Z519 43),Z4096,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R (R u90 Z1356 90) u94 94),(R Z5486 u102 102),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨(R u43 Z2251 43),(R Z7414 u94 94),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3089⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4582 u32 32),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1514 u94 94),(R Z5794 u102 102),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u113 Z2508 113),Z7576,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3302⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3606,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1095,Z4887,Z1095,Z1095⟩,⟨Z1859,Z6763,Z1859,Z1859⟩,⟨(R u113 Z2719 113),(R Z7773 u94 94),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z352,Z3843,Z352,Z352⟩,⟨Z1198,(R Z5225 u32 32),Z1198,Z1198⟩,⟨Z2093,(R Z7098 u94 94),Z2093,Z2093⟩,(R u113 Z2921 113)⟩,⟨⟨(R u16 Z577 16),Z4236,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1403,Z5567,Z1403,Z1403⟩,⟨(R u45 Z2308 45),Z7430,(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R u127 (R u109 Z3143 109) 127)⟩,⟨⟨(R u90 Z926 90),Z4664,(R u90 Z926 90),(R u90 Z926 90)⟩,⟨(R Z1593 u32 32),Z6007,(R Z1593 u32 32),(R Z1593 u32 32)⟩,⟨(R u49 Z2524 49),Z7608,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3357,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z959 u20 20),Z4700,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1603,Z6121,Z1603,Z1603⟩,⟨(R u49 Z2529 49),Z7617,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z174,Z3633,Z174,Z174⟩,⟨Z1102,Z4896,Z1102,Z1102⟩,⟨Z1870,Z6787,Z1870,Z1870⟩,⟨Z2734,(R Z7779 u94 94),Z2734,Z2734⟩⟩,⟨⟨(R u16 Z361 16),Z3859,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨(R (R (R Z1223 u20 20) u32 32) u56 56),Z5233,(R (R (R Z1223 u20 20) u32 32) u56 56),(R (R (R Z1223 u20 20) u32 32) u56 56)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7137 u94 94),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2946⟩,⟨⟨Z599,Z4328,Z599,Z599⟩,⟨Z1410,Z5660,Z1410,Z1410⟩,⟨(R u109 Z2315 109),(R Z7453 u94 94),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3158⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3472,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z1020 84),Z4779,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1656,(R Z6366 u94 94),Z1656,Z1656⟩,⟨(R u49 Z2576 49),Z7648,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3683,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1148,Z4963,Z1148,Z1148⟩,⟨Z1944,Z6823,Z1944,Z1944⟩,⟨(R (R Z2811 u56 56) u63 63),(R Z7796 u94 94),(R (R Z2811 u56 56) u63 63),(R (R Z2811 u56 56) u63 63)⟩⟩,⟨⟨(R u1 Z408 1),Z3976,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u120 Z1247 120),Z5296,(R u120 Z1247 120),(R u120 Z1247 120)⟩,⟨Z2204,Z7190,Z2204,Z2204⟩,Z2989⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4488,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u84 Z1448 84),Z5723,(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R u45 Z2337 45),Z7483,(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R Z3207 u94 94)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3522,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u84 Z1036 84),Z4819,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1756,(R Z6534 u94 94),Z1756,Z1756⟩,⟨(R (R Z2653 u20 20) u56 56),Z7674,(R (R Z2653 u20 20) u56 56),(R (R Z2653 u20 20) u56 56)⟩⟩,⟨⟨Z302,Z3739,Z302,Z302⟩,⟨Z1164,(R Z5015 u32 32),Z1164,Z1164⟩,⟨Z2025,(R Z6853 u94 94),Z2025,Z2025⟩,⟨(R u120 Z2868 120),Z7851,(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨(R u78 Z492 78),Z4056,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u90 Z1336 90),(R Z5464 u32 32),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u107 Z2240 107),Z7272,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3052⟩,⟨⟨(R (R Z773 u80 80) u111 111),(R (R Z4560 u32 32) u102 102),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨Z1474,(R Z5769 u32 32),Z1474,Z1474⟩,⟨(R (R Z2485 u80 80) u111 111),(R Z7538 u94 94),(R (R Z2485 u80 80) u111 111),(R (R Z2485 u80 80) u111 111)⟩,Z3276⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3574,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1071,Z4869,Z1071,Z1071⟩,⟨Z1833,Z6694,Z1833,Z1833⟩,⟨(R u84 Z2674 84),(R Z7738 u94 94),(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨Z336,Z3810,Z336,Z336⟩,⟨Z1187,Z5054,Z1187,Z1187⟩,⟨Z2060,Z6878,Z2060,Z2060⟩,(R u120 Z2884 120)⟩,⟨⟨(R u107 Z547 107),Z4196,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1362,Z5506,Z1362,Z1362⟩,⟨(R u107 Z2272 107),Z7419,(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3102⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4604,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1528,(R Z5825 u102 102),Z1528,Z1528⟩,⟨(R u113 Z2513 113),Z7593,(R u113 Z2513 113),(R u113 Z2513 113)⟩,(R u120 Z3308 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3412,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z968 84),(R Z4741 u32 32),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u127 Z1607 127),Z6158,(R u127 Z1607 127),(R u127 Z1607 127)⟩,⟨(R u113 Z2549 113),Z7623,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z178,Z3641,Z178,Z178⟩,⟨Z1110,Z4928,Z1110,Z1110⟩,⟨Z1882,(R Z6797 u94 94),Z1882,Z1882⟩,⟨(R Z2756 u56 56),(R Z7783 u94 94),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R u16 Z371 16),Z3863,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R u84 Z1232 84),(R Z5268 u32 32),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7141 u94 94),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R Z2968 u26 26)⟩,⟨⟨(R Z612 u80 80),Z4348,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1423,(R Z5665 u32 32),Z1423,Z1423⟩,⟨(R u109 Z2323 109),(R Z7457 u94 94),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3176⟩⟩,⟨⟨⟨Z35,Z3493,Z35,Z35⟩,⟨(R u84 Z1024 84),Z4801,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R (R Z1675 u80 80) u94 94),(R Z6414 u94 94),(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨(R u49 Z2588 49),(R Z7655 u94 94),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3707,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1152,Z4972,Z1152,Z1152⟩,⟨Z1964,Z6827,Z1964,Z1964⟩,⟨(R u120 Z2816 120),Z7803,(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨(R u65 Z446 65),Z3996,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1275 u26 26),Z5422,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u43 Z2217 43),Z7217,(R u43 Z2217 43),(R u43 Z2217 43)⟩,Z2993⟩,⟨⟨(R u109 Z663 109),(R Z4516 u32 32),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u90 Z1452 90),(R (R Z5753 u32 32) u102 102),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u109 Z2361 109),Z7494,(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R u127 Z3239 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3533,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1040 84),Z4824,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R Z1779 u102 102),(R Z6585 u94 94),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨Z2662,Z7682,Z2662,Z2662⟩⟩,⟨⟨Z310,Z3760,Z310,Z310⟩,⟨Z1175,(R Z5021 u102 102),Z1175,Z1175⟩,⟨(R Z2043 u111 111),Z6857,(R Z2043 u111 111),(R Z2043 u111 111)⟩,(R u120 Z2872 120)⟩,⟨⟨(R u78 Z498 78),Z4076,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u90 Z1343 90),(R Z5468 u32 32),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u43 Z2244 43),Z7288,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3065⟩,⟨⟨(R u16 Z782 16),(R Z4568 u32 32),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1490,(R Z5776 u32 32),Z1490,Z1490⟩,⟨(R u49 Z2492 49),Z7568,(R u49 Z2492 49),(R u49 Z2492 49)⟩,(R u127 Z3294 127)⟩⟩,⟨⟨⟨Z139,Z3589,Z139,Z139⟩,⟨Z1082,Z4874,Z1082,Z1082⟩,⟨Z1841,Z6741,Z1841,Z1841⟩,⟨(R u49 Z2694 49),Z7750,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z344,Z3818,Z344,Z344⟩,⟨Z1191,(R Z5212 u32 32),Z1191,Z1191⟩,⟨(R Z2072 u56 56),Z7068,(R Z2072 u56 56),(R Z2072 u56 56)⟩,(R u120 Z2888 120)⟩,⟨⟨(R u107 Z556 107),Z4212,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1384,(R (R Z5543 u32 32) u102 102),Z1384,Z1384⟩,⟨(R u107 Z2276 107),Z7423,(R u107 Z2276 107),(R u107 Z2276 107)⟩,(R u45 Z3111 45)⟩,⟨⟨(R Z906 u20 20),(R Z4628 u102 102),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R (R Z1544 u14 14) u26 26),Z5860,(R (R Z1544 u14 14) u26 26),(R (R Z1544 u14 14) u26 26)⟩,⟨(R u113 Z2517 113),(R Z7598 u94 94),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3432,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z979,Z4746,Z979,Z979⟩,⟨Z1612,(R Z6198 u94 94),Z1612,Z1612⟩,⟨(R u113 Z2553 113),Z7628,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u84 Z184 84),Z3656,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1125,Z4932,Z1125,Z1125⟩,⟨Z1887,Z6808,Z1887,Z1887⟩,⟨(R u120 Z2771 120),(R Z7788 u94 94),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R u70 Z382 70),Z3873,(R u70 Z382 70),(R u70 Z382 70)⟩,⟨(R u120 Z1236 120),(R Z5272 u32 32),(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨Z2176,Z7154,Z2176,Z2176⟩,(R u90 Z2976 90)⟩,⟨⟨(R Z616 u80 80),Z4362,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u90 Z1440 90),(R Z5682 u102 102),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u109 Z2327 109),Z7464,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3182⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3500,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1028 84),Z4806,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6430,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2614 113),(R Z7659 u94 94),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3713,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1156,(R Z4994 u102 102),Z1156,Z1156⟩,⟨(R Z1969 u6 6),Z6842,(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨(R u120 Z2820 120),Z7823,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z474,(R Z4012 u32 32),Z474,Z474⟩,⟨(R u90 Z1281 90),(R Z5444 u32 32),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R u107 Z2228 107),Z7233,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u107 Z3028 107)⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u94 94),Z4536,(R (R (R u78 Z720 78) u80 80) u94 94),(R (R (R u78 Z720 78) u80 80) u94 94)⟩,⟨(R u84 Z1456 84),(R Z5758 u32 32),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7508,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R u127 Z3252 127)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3548,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1051,(R Z4859 u32 32),Z1051,Z1051⟩,⟨Z1784,(R Z6597 u94 94),Z1784,Z1784⟩,⟨(R u120 Z2666 120),(R Z7701 u94 94),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z328,Z3765,Z328,Z328⟩,⟨Z1179,(R Z5030 u102 102),Z1179,Z1179⟩,⟨(R Z2048 u111 111),Z6867,(R Z2048 u111 111),(R Z2048 u111 111)⟩,(R u120 Z2876 120)⟩,⟨⟨(R u78 Z503 78),Z4088,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u90 Z1353 90),Z5478,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u43 Z2248 43),Z7407,(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3075⟩,⟨⟨(R (R u16 (R Z801 u14 14) 16) u32 32),(R Z4572 u32 32),(R (R u16 (R Z801 u14 14) 16) u32 32),(R (R u16 (R Z801 u14 14) 16) u32 32)⟩,⟨Z1507,(R Z5786 u32 32),Z1507,Z1507⟩,⟨(R u49 Z2505 49),Z7572,(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R u127 (R u120 Z3299 120) 127)⟩⟩,⟨⟨⟨Z159,Z3599,Z159,Z159⟩,⟨Z1091,Z4883,Z1091,Z1091⟩,⟨Z1853,(R Z6755 u94 94),Z1853,Z1853⟩,⟨(R u113 Z2713 113),Z7765,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z349,Z3825,Z349,Z349⟩,⟨Z1195,Z5217,Z1195,Z1195⟩,⟨(R u120 Z2083 120),Z7078,(R u120 Z2083 120),(R u120 Z2083 120)⟩,(R u120 Z2892 120)⟩,⟨⟨Z568,(R Z4224 u102 102),Z568,Z568⟩,⟨Z1391,(R Z5548 u32 32),Z1391,Z1391⟩,⟨(R u45 Z2297 45),Z7427,(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R u109 Z3137 109)⟩,⟨⟨(R u84 Z922 84),Z4652,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1584,(R Z5994 u94 94),Z1584,Z1584⟩,⟨(R u113 Z2521 113),(R Z7602 u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3326⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3460,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1016 84),Z4775,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u127 Z1616 127),Z6302,(R u127 Z1616 127),(R u127 Z1616 127)⟩,⟨(R u113 Z2557 113),Z7638,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z189,Z3675,Z189,Z189⟩,⟨(R u70 Z1133 70),(R Z4956 u32 32),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨(R u45 Z1892 45),Z6813,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2787,(R Z7792 u94 94),Z2787,Z2787⟩⟩,⟨⟨(R u70 Z392 70),Z3877,(R u70 Z392 70),(R u70 Z392 70)⟩,⟨(R u120 Z1242 120),(R Z5286 u102 102),(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨Z2195,Z7167,Z2195,Z2195⟩,Z2983⟩,⟨⟨(R u45 Z638 45),Z4404,(R u45 Z638 45),(R u45 Z638 45)⟩,⟨(R u84 Z1444 84),(R Z5711 u32 32),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u45 Z2331 45),Z7474,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3195⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3506,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1032 84),Z4811,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1742,Z6446,Z1742,Z1742⟩,⟨Z2628,Z7669,Z2628,Z2628⟩⟩,⟨⟨(R u78 (R u70 Z287 70) 78),Z3719,(R u78 (R u70 Z287 70) 78),(R u78 (R u70 Z287 70) 78)⟩,⟨Z1160,Z5009,Z1160,Z1160⟩,⟨Z2018,(R Z6849 u94 94),Z2018,Z2018⟩,⟨(R u127 Z2828 127),Z7833,(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z4028,(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨(R u90 Z1287 90),(R Z5454 u32 32),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R u107 Z2233 107),(R Z7258 u94 94),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u127 (R u107 Z3037 107) 127)⟩,⟨⟨Z750,(R Z4554 u32 32),Z750,Z750⟩,⟨Z1466,(R (R Z5763 u32 32) u102 102),Z1466,Z1466⟩,⟨Z2456,(R Z7534 u94 94),Z2456,Z2456⟩,(R u127 (R Z3261 u111 111) 127)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3555,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1065,(R Z4863 u32 32),Z1065,Z1065⟩,⟨(R u107 Z1819 107),Z6625,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u84 Z2670 84),(R Z7734 u94 94),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z332,Z3794,Z332,Z332⟩,⟨Z1183,Z5044,Z1183,Z1183⟩,⟨Z2053,Z6871,Z2053,Z2053⟩,(R u120 Z2880 120)⟩,⟨⟨(R u43 Z522 43),Z4100,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R (R u90 Z1358 90) u94 94),Z5494,(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u43 Z2252 43),Z7415,(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3093⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4584 u32 32),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1515 u94 94),Z5797,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u113 Z2509 113),Z7577,(R u113 Z2509 113),(R u113 Z2509 113)⟩,(R u120 Z3304 120)⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3608,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1096,Z4889,Z1096,Z1096⟩,⟨Z1862,Z6780,Z1862,Z1862⟩,⟨(R u113 Z2720 113),(R Z7775 u94 94),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z353,Z3847,Z353,Z353⟩,⟨Z1199,Z5226,Z1199,Z1199⟩,⟨(R u120 Z2094 120),Z7103,(R u120 Z2094 120),(R u120 Z2094 120)⟩,(R u113 Z2924 113)⟩,⟨⟨Z579,Z4244,Z579,Z579⟩,⟨Z1404,Z5569,Z1404,Z1404⟩,⟨(R u45 Z2309 45),Z7432,(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u127 (R u109 Z3145 109) 127)⟩,⟨⟨(R u90 Z927 90),Z4668,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨(R (R Z1597 u32 32) u63 63),Z6102,(R (R Z1597 u32 32) u63 63),(R (R Z1597 u32 32) u63 63)⟩,⟨(R u49 Z2525 49),Z7611,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3359,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z960 u20 20),Z4704,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1604,Z6122,Z1604,Z1604⟩,⟨(R u49 Z2530 49),Z7618,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u84 Z175 84),Z3635,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1104,Z4922,Z1104,Z1104⟩,⟨Z1875,Z6788,Z1875,Z1875⟩,⟨Z2742,(R Z7780 u94 94),Z2742,Z2742⟩⟩,⟨⟨(R u16 Z362 16),Z3860,(R u16 Z362 16),(R u16 Z362 16)⟩,⟨(R (R Z1224 u20 20) u56 56),(R Z5248 u32 32),(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7138 u94 94),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2947⟩,⟨⟨Z605,(R Z4330 u32 32),Z605,Z605⟩,⟨Z1411,Z5661,Z1411,Z1411⟩,⟨(R u109 Z2316 109),(R Z7454 u94 94),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3169⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3488,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z1021 84),Z4781,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R (R Z1672 u80 80) u94 94),Z6402,(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,⟨(R u49 Z2577 49),(R Z7652 u94 94),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3684,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1149,Z4964,Z1149,Z1149⟩,⟨Z1946,Z6824,Z1946,Z1946⟩,⟨(R (R Z2812 u56 56) u63 63),Z7797,(R (R Z2812 u56 56) u63 63),(R (R Z2812 u56 56) u63 63)⟩⟩,⟨⟨(R u1 Z414 1),Z3984,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1254,Z5304,Z1254,Z1254⟩,⟨Z2206,(R Z7193 u94 94),Z2206,Z2206⟩,(R u90 Z2990 90)⟩,⟨⟨(R u109 Z657 109),Z4492,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1449,(R Z5727 u102 102),Z1449,Z1449⟩,⟨(R u109 Z2356 109),Z7484,(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R Z3208 u94 94)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3525,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u84 Z1037 84),Z4820,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1771,(R Z6574 u94 94),Z1771,Z1771⟩,⟨(R (R Z2654 u20 20) u56 56),Z7677,(R (R Z2654 u20 20) u56 56),(R (R Z2654 u20 20) u56 56)⟩⟩,⟨⟨Z305,Z3756,Z305,Z305⟩,⟨Z1165,(R Z5016 u32 32),Z1165,Z1165⟩,⟨Z2026,(R Z6854 u94 94),Z2026,Z2026⟩,(R u120 Z2869 120)⟩,⟨⟨(R u90 Z495 90),Z4062,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u90 Z1337 90),(R (R Z5465 u32 32) u102 102),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R (R u107 Z2241 107) u111 111),Z7274,(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,Z3057⟩,⟨⟨(R (R Z774 u80 80) u111 111),(R Z4562 u32 32),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨Z1475,(R Z5771 u32 32),Z1475,Z1475⟩,⟨(R (R Z2486 u80 80) u111 111),Z7548,(R (R Z2486 u80 80) u111 111),(R (R Z2486 u80 80) u111 111)⟩,(R u127 Z3291 127)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3581,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1072,Z4870,Z1072,Z1072⟩,⟨Z1837,Z6710,Z1837,Z1837⟩,⟨Z2681,(R Z7739 u94 94),Z2681,Z2681⟩⟩,⟨⟨Z340,Z3811,Z340,Z340⟩,⟨Z1188,Z5208,Z1188,Z1188⟩,⟨Z2062,Z6879,Z2062,Z2062⟩,(R u120 Z2885 120)⟩,⟨⟨(R u107 Z548 107),Z4200,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1365,(R Z5522 u32 32),Z1365,Z1365⟩,⟨(R u107 Z2273 107),Z7420,(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3103⟩,⟨⟨Z883,Z4612,Z883,Z883⟩,⟨(R (R (R Z1540 u14 14) u26 26) u32 32),(R Z5835 u102 102),(R (R (R Z1540 u14 14) u26 26) u32 32),(R (R (R Z1540 u14 14) u26 26) u32 32)⟩,⟨(R u113 Z2514 113),Z7595,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3309⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3413,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z969 84),Z4742,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u127 Z1608 127),Z6165,(R u127 Z1608 127),(R u127 Z1608 127)⟩,⟨(R u113 Z2550 113),Z7625,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u84 Z179 84),Z3652,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1113,(R Z4929 u102 102),Z1113,Z1113⟩,⟨Z1884,Z6800,Z1884,Z1884⟩,⟨(R Z2757 u56 56),(R Z7784 u94 94),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z372,Z3864,Z372,Z372⟩,⟨(R u84 Z1233 84),(R (R Z5269 u32 32) u102 102),(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨Z2155,(R Z7142 u94 94),Z2155,Z2155⟩,(R Z2971 u26 26)⟩,⟨⟨(R Z613 u80 80),Z4350,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R (R (R Z1434 u20 20) u26 26) u32 32),(R Z5666 u32 32),(R (R (R Z1434 u20 20) u26 26) u32 32),(R (R (R Z1434 u20 20) u26 26) u32 32)⟩,⟨(R u109 Z2324 109),(R Z7458 u94 94),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3179⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3495,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1025 84),(R Z4803 u32 32),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R Z1676 u80 80),Z6418,(R Z1676 u80 80),(R Z1676 u80 80)⟩,⟨(R u49 Z2591 49),(R Z7656 u94 94),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3708,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1153,Z4976,Z1153,Z1153⟩,⟨(R Z1965 u6 6),Z6828,(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨(R u120 Z2817 120),Z7819,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z455,Z4004,Z455,Z455⟩,⟨(R Z1276 u26 26),(R Z5423 u102 102),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u43 Z2222 43),(R Z7218 u94 94),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z2999⟩,⟨⟨(R u109 Z664 109),Z4520,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u90 (R u84 Z1453 84) 90),(R Z5754 u32 32),(R u90 (R u84 Z1453 84) 90),(R u90 (R u84 Z1453 84) 90)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z7497,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,(R u127 Z3241 127)⟩⟩,⟨⟨⟨Z88,Z3545,Z88,Z88⟩,⟨(R u84 Z1041 84),(R Z4839 u32 32),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R Z1780 u102 102),(R Z6586 u94 94),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u84 Z2663 84),Z7683,(R u84 Z2663 84),(R u84 Z2663 84)⟩⟩,⟨⟨Z320,Z3761,Z320,Z320⟩,⟨Z1176,Z5024,Z1176,Z1176⟩,⟨(R Z2044 u111 111),Z6858,(R Z2044 u111 111),(R Z2044 u111 111)⟩,(R u120 Z2873 120)⟩,⟨⟨(R u90 Z499 90),Z4080,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u90 Z1347 90),(R Z5470 u32 32),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R u43 Z2245 43),Z7398,(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3067⟩,⟨⟨(R u16 Z784 16),(R Z4569 u32 32),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1503,(R Z5777 u32 32),Z1503,Z1503⟩,⟨(R u49 Z2495 49),(R Z7569 u94 94),(R u49 Z2495 49),(R u49 Z2495 49)⟩,(R u127 (R u120 Z3295 120) 127)⟩⟩,⟨⟨⟨Z141,Z3591,Z141,Z141⟩,⟨Z1083,(R Z4876 u102 102),Z1083,Z1083⟩,⟨Z1847,Z6742,Z1847,Z1847⟩,⟨(R u49 Z2700 49),Z7753,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z346,Z3820,Z346,Z346⟩,⟨Z1192,Z5213,Z1192,Z1192⟩,⟨Z2080,Z7069,Z2080,Z2080⟩,(R u120 Z2889 120)⟩,⟨⟨(R u107 Z557 107),(R Z4214 u32 32),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1385,(R Z5544 u32 32),Z1385,Z1385⟩,⟨(R u107 Z2277 107),Z7424,(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R u45 Z3113 45)⟩,⟨⟨(R (R Z907 u20 20) u26 26),(R Z4630 u102 102),(R (R Z907 u20 20) u26 26),(R (R Z907 u20 20) u26 26)⟩,⟨(R (R (R Z1545 u14 14) u26 26) u32 32),Z5866,(R (R (R Z1545 u14 14) u26 26) u32 32),(R (R (R Z1545 u14 14) u26 26) u32 32)⟩,⟨(R u113 Z2518 113),(R Z7599 u94 94),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3322⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3433,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z981,Z4748,Z981,Z981⟩,⟨(R u127 Z1613 127),Z6218,(R u127 Z1613 127),(R u127 Z1613 127)⟩,⟨(R u113 Z2554 113),Z7629,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z185,Z3671,Z185,Z185⟩,⟨(R u70 Z1127 70),Z4934,(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z1888,(R Z6809 u94 94),Z1888,Z1888⟩,⟨(R u120 Z2773 120),(R Z7789 u94 94),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u70 Z383 70),Z3874,(R u70 Z383 70),(R u70 Z383 70)⟩,⟨(R u120 Z1237 120),(R Z5274 u32 32),(R u120 Z1237 120),(R u120 Z1237 120)⟩,⟨Z2177,Z7158,Z2177,Z2177⟩,Z2978⟩,⟨⟨(R Z617 u80 80),Z4364,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u90 (R u84 Z1441 84) 90),(R Z5708 u32 32),(R u90 (R u84 Z1441 84) 90),(R u90 (R u84 Z1441 84) 90)⟩,⟨(R (R u109 Z2328 109) u111 111),Z7468,(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,Z3183⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3501,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1029 84),Z4807,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6434,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2616 113),Z7663,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u78 (R u70 Z275 70) 78),Z3715,(R u78 (R u70 Z275 70) 78),(R u78 (R u70 Z275 70) 78)⟩,⟨Z1157,(R Z5002 u32 32),Z1157,Z1157⟩,⟨Z1996,Z6844,Z1996,Z1996⟩,⟨(R u127 (R u120 Z2821 120) 127),Z7827,(R u127 (R u120 Z2821 120) 127),(R u127 (R u120 Z2821 120) 127)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R Z4020 u102 102),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨(R u90 Z1283 90),(R Z5446 u102 102),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u107 Z2229 107),Z7234,(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u127 (R u107 Z3031 107) 127)⟩,⟨⟨Z724,Z4544,Z724,Z724⟩,⟨(R u84 Z1457 84),(R Z5759 u32 32),(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7531 u94 94),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,(R u127 Z3255 127)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3550,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1057,(R (R Z4860 u32 32) u102 102),Z1057,Z1057⟩,⟨(R u43 Z1789 43),(R Z6598 u94 94),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u120 (R u84 Z2667 84) 120),(R Z7704 u94 94),(R u120 (R u84 Z2667 84) 120),(R u120 (R u84 Z2667 84) 120)⟩⟩,⟨⟨Z329,Z3771,Z329,Z329⟩,⟨Z1180,(R Z5031 u102 102),Z1180,Z1180⟩,⟨Z2049,Z6868,Z2049,Z2049⟩,(R u120 Z2877 120)⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R Z4090 u102 102),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨(R (R u90 Z1354 90) u94 94),(R Z5483 u102 102),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨(R u43 Z2249 43),Z7411,(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3076⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4578 u32 32),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1510,(R Z5791 u102 102),Z1510,Z1510⟩,⟨(R u113 Z2506 113),Z7573,(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R u127 Z3300 127)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3601,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1093,Z4884,Z1093,Z1093⟩,⟨Z1856,Z6758,Z1856,Z1856⟩,⟨(R u113 Z2714 113),(R Z7769 u94 94),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z350,Z3830,Z350,Z350⟩,⟨Z1196,Z5219,Z1196,Z1196⟩,⟨(R u120 Z2085 120),(R Z7086 u94 94),(R u120 Z2085 120),(R u120 Z2085 120)⟩,Z2893⟩,⟨⟨(R u16 Z571 16),Z4228,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨Z1397,(R Z5549 u32 32),Z1397,Z1397⟩,⟨(R u45 Z2299 45),Z7428,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u109 Z3139 109)⟩,⟨⟨(R u90 (R u84 Z923 84) 90),Z4654,(R u90 (R u84 Z923 84) 90),(R u90 (R u84 Z923 84) 90)⟩,⟨Z1586,Z6005,Z1586,Z1586⟩,⟨Z2522,(R Z7603 u94 94),Z2522,Z2522⟩,Z3327⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3462,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z1017 84),(R Z4776 u102 102),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u127 Z1617 127),(R Z6314 u94 94),(R u127 Z1617 127),(R u127 Z1617 127)⟩,⟨(R u113 Z2558 113),Z7639,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z194,Z3677,Z194,Z194⟩,⟨(R u70 Z1137 70),(R Z4958 u102 102),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨(R u109 Z1930 109),Z6814,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R (R Z2808 u56 56) u63 63),(R Z7793 u94 94),(R (R Z2808 u56 56) u63 63),(R (R Z2808 u56 56) u63 63)⟩⟩,⟨⟨(R u70 Z395 70),Z3878,(R u70 Z395 70),(R u70 Z395 70)⟩,⟨(R u84 Z1244 84),Z5292,(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨Z2201,Z7171,Z2201,Z2201⟩,(R u90 Z2985 90)⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4472,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1445,(R Z5712 u32 32),Z1445,Z1445⟩,⟨(R u45 Z2332 45),Z7475,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3201⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3517,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1033 84),(R Z4816 u32 32),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1748,(R Z6458 u94 94),Z1748,Z1748⟩,⟨(R (R Z2650 u20 20) u56 56),Z7670,(R (R Z2650 u20 20) u56 56),(R (R Z2650 u20 20) u56 56)⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),Z3721,(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨Z1161,(R Z5012 u32 32),Z1161,Z1161⟩,⟨Z2020,(R Z6850 u94 94),Z2020,Z2020⟩,⟨(R u127 Z2831 127),Z7838,(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨(R u78 Z486 78),Z4032,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u90 Z1290 90),(R Z5456 u102 102),(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨(R u107 Z2234 107),(R Z7261 u94 94),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u107 Z3041 107)⟩,⟨⟨Z764,(R Z4555 u32 32),Z764,Z764⟩,⟨Z1467,(R (R Z5765 u32 32) u102 102),Z1467,Z1467⟩,⟨(R Z2482 u111 111),(R Z7535 u94 94),(R Z2482 u111 111),(R Z2482 u111 111)⟩,(R u127 (R Z3262 u111 111) 127)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3557,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1067,(R Z4865 u32 32),Z1067,Z1067⟩,⟨(R u107 Z1827 107),Z6638,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u120 Z2671 120),(R Z7735 u94 94),(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨Z333,Z3795,Z333,Z333⟩,⟨Z1184,Z5045,Z1184,Z1184⟩,⟨Z2054,Z6872,Z2054,Z2054⟩,(R u120 Z2881 120)⟩,⟨⟨(R u43 Z531 43),Z4104,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R (R u90 Z1359 90) u94 94),Z5496,(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨(R u107 Z2269 107),Z7416,(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3099⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4592 u102 102),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1516 u94 94),Z5814,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u113 Z2510 113),(R Z7588 u94 94),(R u113 Z2510 113),(R u113 Z2510 113)⟩,(R u120 Z3305 120)⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3609,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1097,Z4891,Z1097,Z1097⟩,⟨Z1863,Z6781,Z1863,Z1863⟩,⟨(R u113 Z2725 113),(R Z7776 u94 94),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u16 Z358 16),Z3848,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1201,Z5229,Z1201,Z1201⟩,⟨(R u120 Z2095 120),(R Z7109 u94 94),(R u120 Z2095 120),(R u120 Z2095 120)⟩,(R u113 Z2928 113)⟩,⟨⟨(R u16 Z582 16),Z4246,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1407,Z5570,Z1407,Z1407⟩,⟨(R u45 Z2310 45),Z7433,(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u127 (R u109 Z3147 109) 127)⟩,⟨⟨Z936,Z4676,Z936,Z936⟩,⟨Z1599,Z6110,Z1599,Z1599⟩,⟨(R u49 Z2526 49),Z7612,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3352⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32943 ok32943)
