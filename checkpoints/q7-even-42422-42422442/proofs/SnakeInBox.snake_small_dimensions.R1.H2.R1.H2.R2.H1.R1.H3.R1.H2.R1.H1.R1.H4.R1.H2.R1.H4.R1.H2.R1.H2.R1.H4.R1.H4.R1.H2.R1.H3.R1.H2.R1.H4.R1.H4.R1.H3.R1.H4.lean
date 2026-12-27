import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3_R1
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
private def s12893 : Store4 := (node (node (node (node (node (lf 57349) (lf 1630279) (lf 135256306680024) (lf 8264898036627138740254)) (node (lf 1187973) (lf 53331750363153) (lf 3162411) (lf 116556554731564)) (node (lf 122058542669974) (lf 6510321741) (lf 3219847) (lf 1144037459111149664)) (node (lf 26941055115281) (lf 1908905) (lf 1008918479804039244) (lf 114360350015526))) (node (node (lf 1409359877) (lf 128106595147913) (lf 115457101795695841518534718) (lf 8265060166213724373022)) (node (lf 1225023082331250696) (lf 1745107) (lf 3260741) (lf 123151745286202)) (node (lf 10847144904496058220550) (lf 15101313232) (lf 1008913529116033048) (lf 16376291444)) (node (lf 1499191) (lf 15906676941) (lf 756683906530738192) (lf 127555160834096))) (node (node (lf 10134560903) (lf 15772278987) (lf 3318163) (lf 918826688061112360)) (node (lf 1243039678052057092) (lf 2023641) (lf 3359067) (lf 927853678659469376)) (node (lf 57728185999369) (lf 7852564549) (lf 4496818220) (lf 91268994875406)) (node (lf 35738356244511) (lf 16040927409) (lf 711652308303462424) (lf 114362363281476))) (node (node (lf 84122371432581) (lf 100948774286038799349235726) (lf 3375385) (lf 1144006672785571880)) (node (lf 10330573011789929414664) (lf 1777877) (lf 3260777) (lf 9371873840927309676616)) (node (lf 128654337392778) (lf 15638257863) (lf 109962102112320) (lf 93469494558756)) (node (lf 1441187619047669808) (lf 16443662549) (lf 918817891968090136) (lf 1441187619047669808)))) (node (node (node (lf 1106053) (lf 15503794375) (lf 8523849851) (lf 819741997895434270)) (node (lf 43431850270731) (lf 14027448521) (lf 3309875) (lf 100059853570102)) (node (lf 352291) (lf 8389369933) (lf 3359103) (lf 11006533668)) (node (lf 1450153) (lf 7449960491) (lf 1008922877850550356) (lf 97867943788586))) (node (node (lf 4630683653) (lf 128107132035209) (lf 1148555360443547838) (lf 1008893186271871006)) (node (lf 114908697059465) (lf 102762974726248130400632900) (lf 3457353) (lf 109959484866618)) (node (lf 15503532199) (lf 1892581) (lf 89620801388574) (lf 91268592222216)) (node (lf 1107989974220062870) (lf 1648378493627318350) (lf 79169132642320) (lf 107764085456946))) (node (node (lf 22541666230281) (lf 59929625468997) (lf 3211529) (lf 92367298756648)) (node (lf 3691192343) (lf 1630359) (lf 3375457) (lf 1144026463994478656)) (node (lf 97318121824393) (lf 15638241445) (lf 10939760684) (lf 11006148628)) (node (lf 69823350956063) (lf 130857723101360) (lf 756688308603781144) (lf 129757942218856))) (node (node (lf 110512261177481) (lf 8781650092566125265038) (lf 3408159) (lf 123151745237036)) (node (lf 118757524684936) (lf 15101272217) (lf 3162479) (lf 8265096220299510841420)) (node (lf 59926672416805) (lf 9076870068535266164902) (lf 116559171977280) (lf 104464611000356)) (node (lf 1663171) (lf 2023543) (lf 83571205734424) (lf 1663171)))) (node (node (node (lf 1138823) (lf 57729259986953) (lf 17114816755) (lf 1008893184392511518)) (node (lf 10671497359) (lf 14027432137) (lf 3391803) (lf 1008906378532094006)) (node (lf 1400995) (lf 778271) (lf 3539327) (lf 14161362986)) (node (lf 11289668611578869858322) (lf 16846282987) (lf 123153624596547) (lf 127554758180906))) (node (node (lf 1351813) (lf 8560226109437932765320) (lf 8523620417) (lf 1008898681950535720)) (node (lf 936845489248256136) (lf 134154915848402) (lf 3490125) (lf 1144037459110920250)) (node (lf 31338833174565) (lf 1990851) (lf 107212987924510) (lf 9127264264)) (node (lf 35737953443865) (lf 17114718439) (lf 79173159223312) (lf 134152364916786))) (node (node (lf 79790579942186610048679940) (lf 13758980293) (lf 3457297) (lf 8265060171711282511912)) (node (lf 10268893319) (lf 6510288981) (lf 3490145) (lf 1008922871206674496)) (node (lf 128104447385737) (lf 16443547845) (lf 1008913531129298998) (lf 11945787412)) (node (lf 69823216672799) (lf 111830139851395719213236274) (lf 83571205570584) (lf 882802288551723056))) (node (node (lf 7379454317793297612932) (lf 53331750412365) (lf 3522847) (lf 116553870213164)) (node (lf 14496768136) (lf 761931) (lf 3424627) (lf 9371954907919625748556)) (node (lf 12819243151) (lf 13282128667113555558440) (lf 10939760704) (lf 129753378816036)) (node (lf 97926681079912863791333380) (lf 2023607) (lf 918817895189413912) (lf 97926681079912863791333380)))) (node (node (node (lf 1204363) (lf 57729796874249) (lf 14020088513050675347548) (lf 86869740617758)) (node (lf 1187857) (lf 14027399313) (lf 3506497) (lf 9371954895824997842998)) (node (lf 11342749829) (lf 1826975) (lf 954870333050617872) (lf 14161428530)) (node (lf 1466533) (lf 59930162339885) (lf 139648916504700) (lf 97868346441776))) (node (node (lf 1006706695) (lf 1663051) (lf 3195139) (lf 92363272175656)) (node (lf 46730922074131) (lf 679959) (lf 3391829) (lf 954873077803057216)) (node (lf 57727649128485) (lf 7047258181) (lf 1008913530189774888) (lf 134149546344456)) (node (lf 11585104751532957909018) (lf 1958095) (lf 9371900831738748370960) (lf 15570108472))) (node (node (lf 79791760605869320014209030) (lf 61028331806735) (lf 3195157) (lf 8265096200508301541416)) (node (lf 12282224791) (lf 6510288921) (lf 3195235) (lf 1144037459110920256)) (node (lf 1044931881915941000) (lf 7449944167) (lf 123156241842234) (lf 15570108436)) (node (lf 17114325151) (lf 68727329415253) (lf 83567179153432) (lf 17114325151))) (node (node (lf 1171595) (lf 53331750412305) (lf 3326245) (lf 109959484866604)) (node (lf 10551960982613777399822) (lf 2056403) (lf 3342709) (lf 1144027563506499662)) (node (lf 1071953479747289230) (lf 1908967) (lf 1008916280780783688) (lf 96768163708966)) (node (lf 7822338331541218279556) (lf 16577896681) (lf 1008889887736987672) (lf 7822338331541218279556))))) (node (node (node (node (lf 548869) (lf 5302198343) (lf 16510681304) (lf 756691607138664478)) (node (lf 1679505) (lf 114912858317001) (lf 3309873) (lf 123153624596524)) (node (lf 999903581552427150) (lf 8389402717) (lf 3391869) (lf 14966439950)) (node (lf 35737416605713) (lf 15638012073) (lf 112163273277516) (lf 127554489745446))) (node (node (lf 2483101701) (lf 128107132035269) (lf 140204578824383) (lf 8265069173412979130398)) (node (lf 9731956873) (lf 1728707) (lf 3293509) (lf 8322023482)) (node (lf 88859811120682653817520134) (lf 843877) (lf 89620399226904) (lf 16376389748)) (node (lf 34638441930803) (lf 130307833233612) (lf 8264898028930557345808) (lf 129754184122416))) (node (node (lf 11208302727) (lf 1679437) (lf 3326211) (lf 927833887450071080)) (node (lf 1243039678253408260) (lf 1777815) (lf 3391835) (lf 954875276826345536)) (node (lf 97318121824421) (lf 7852564517) (lf 13086752812) (lf 93468018163726)) (node (lf 69823350956091) (lf 16040730801) (lf 8264852997332330070040) (lf 129755526299716))) (node (node (lf 92918464454789) (lf 8781650092566125297862) (lf 3424537) (lf 100059853537324)) (node (lf 10330573028832560988180) (lf 14564368537) (lf 3309929) (lf 1008916276016054344)) (node (lf 26941055131685) (lf 15638257831) (lf 109964249595968) (lf 96768029491236)) (node (lf 565315) (lf 2007283) (lf 927825091357048856) (lf 565315)))) (node (node (node (lf 1138821) (lf 15503843527) (lf 8389615675) (lf 8264961087021922041886)) (node (lf 43431850270727) (lf 114912858284177) (lf 3326259) (lf 1008906378532044854)) (node (lf 417827) (lf 794719) (lf 3383707) (lf 14161313828)) (node (lf 1450129) (lf 16846266603) (lf 116561319788628) (lf 11408965674))) (node (node (lf 1122437) (lf 128107668906121) (lf 1148553160883421374) (lf 9371954882630858309662)) (node (lf 11879456905) (lf 102762089264516544363790356) (lf 3375437) (lf 1008922871206674490)) (node (lf 15503646887) (lf 1925349) (lf 107212987432990) (lf 93467615510536)) (node (lf 35737953558569) (lf 17114718443) (lf 900799095143661584) (lf 114361155321906))) (node (node (lf 40133852274697) (lf 100344827939109294114947140) (lf 3260681) (lf 1144006672785080360)) (node (lf 3691241495) (lf 2023575) (lf 3408225) (lf 1008919572671742016)) (node (lf 128104447402121) (lf 16443613413) (lf 13087244332) (lf 11140382740)) (node (lf 34638576148511) (lf 130857454665904) (lf 819738698689380376) (lf 134155988795496))) (node (node (lf 6198790635083801870468) (lf 8781650092016033906830) (lf 3440927) (lf 109955995140140)) (node (lf 14496768150) (lf 1777865) (lf 3244399) (lf 954875279510765644)) (node (lf 12819243175) (lf 1908841) (lf 116561319460928) (lf 107763145932836)) (node (lf 1613893) (lf 8523800631) (lf 1143997876692058136) (lf 1613893)))) (node (node (node (lf 1204359) (lf 57729796874309) (lf 17114816747) (lf 86869740568606)) (node (lf 13892722831) (lf 15101206733) (lf 3350935) (lf 100063880151094)) (node (lf 1466531) (lf 1843423) (lf 89619861864464) (lf 14966669354)) (node (lf 11289920813158002606098) (lf 16040943819) (lf 123158389555296) (lf 129753781469226))) (node (node (lf 1613957) (lf 8560262138234951729288) (lf 8389402689) (lf 92367298592808)) (node (lf 1204243) (lf 134154714497220) (lf 3359055) (lf 139646433460282)) (node (lf 31338833174537) (lf 8929278100447367282850) (lf 1144021518340046878) (lf 107761266884616)) (node (lf 1405154423445192728) (lf 1958119) (lf 1143993478645547024) (lf 12751192120))) (node (node (lf 79791760533807327459983364) (lf 14027432133) (lf 3490065) (lf 918826691282436136)) (node (lf 12282175639) (lf 5973385289) (lf 3514795) (lf 116556554731584)) (node (lf 128104984289417) (lf 16443547813) (lf 100066497888310) (lf 458772)) (node (lf 12819292319) (lf 16846332147) (lf 819738699360550936) (lf 1062946276330897456))) (node (node (lf 7379454317793767399558) (lf 44535523155985) (lf 3178789) (lf 123151745286188)) (node (lf 3959676955) (lf 761883) (lf 3195253) (lf 1144026463994871884)) (node (lf 16040468623) (lf 13282128667113555558440) (lf 13087244352) (lf 130852890460196)) (node (lf 97926681115941660810297348) (lf 17114783987) (lf 8265069170114444247064) (lf 97926681115941660810297348)))) (node (node (node (lf 1597579) (lf 99135164195684672269221896) (lf 2089087) (lf 1144001175226941470)) (node (lf 44533509398543) (lf 15101206673) (lf 3547567) (lf 1144014369366966326)) (node (lf 15369314469) (lf 12986944728738600517712) (lf 1008913528579162128) (lf 14966734898)) (node (lf 2007219) (lf 68726792233005) (lf 139651063988348) (lf 11811618864))) (node (node (lf 2617319431) (lf 5302231115) (lf 3260675) (lf 1008898681950650408)) (node (lf 1243006692703223812) (lf 581655) (lf 3473749) (lf 1008916274136809536)) (node (lf 31338833158153) (lf 7852630117) (lf 92369916493864) (lf 7674701293364533772296)) (node (lf 11585104751532957843482) (lf 17114718415) (lf 1008885489690476560) (lf 16375513144))) (node (node (lf 79791760605869320014209028) (lf 61028197556239) (lf 3277077) (lf 954855488301465640)) (node (lf 6715326495144419672198) (lf 5973286937) (lf 3178857) (lf 139646433460288)) (node (lf 1400875) (lf 7047274535) (lf 123158389325882) (lf 15838576660)) (node (lf 139650796011678) (lf 1675407238955417700) (lf 1008889885857628184) (lf 139650796011678))) (node (node (lf 1663115) (lf 53331750395977) (lf 3162407) (lf 112158508154924)) (node (lf 10551960982613777367054) (lf 2056395) (lf 3252619) (lf 1008922873085821012)) (node (lf 1071961176731369614) (lf 1908965) (lf 109964250021960) (lf 97867675353126)) (node (lf 8412634141899923931268) (lf 135256306680024) (lf 9371954879332323426328) (lf 8412634141899923931268))))) (node (node (node (node (lf 155655) (lf 5302181895) (lf 16376463576) (lf 86865713922078)) (node (lf 112159850840196) (lf 14027448525) (lf 3162419) (lf 1144037459110920236)) (node (lf 303139) (lf 6241820749) (lf 3416479) (lf 1728532)) (node (lf 35737416572945) (lf 15638012073) (lf 1008919579315667022) (lf 134151559610406))) (node (node (lf 4630585349) (lf 114912455598217) (lf 140204310388927) (lf 8265096195010743402526)) (node (lf 11879456911) (lf 1744981) (lf 3408201) (lf 139646432968762)) (node (lf 10847144912192639614982) (lf 942183) (lf 107212585271320) (lf 9126969352)) (node (lf 31339772796967) (lf 1957999) (lf 79169132527632) (lf 134152230699056))) (node (node (lf 13355786375) (lf 59928551710789) (lf 3350935) (lf 954855485616947240)) (node (lf 1237015) (lf 1728711) (lf 3440987) (lf 1008918473160097856)) (node (lf 92919941079177) (lf 15906709733) (lf 123156241842220) (lf 114358739402766)) (node (lf 35738356211743) (lf 15638077617) (lf 711652312329994264) (lf 134153572876356))) (node (node (lf 92919001391241) (lf 8191291231262545068174) (lf 3473689) (lf 100063880069164)) (node (lf 10330573028832560988168) (lf 15101272265) (lf 3342697) (lf 9371954905720602493000)) (node (lf 59926672416811) (lf 16577781927) (lf 112163272884288) (lf 97867541135396)) (node (lf 1614019) (lf 2007269) (lf 954846689523925016) (lf 1614019)))) (node (node (node (lf 1335429) (lf 13893165191) (lf 8523833459) (lf 819742001921966110)) (node (lf 43432789811215) (lf 15101206735) (lf 3178809) (lf 900819985864589366)) (node (lf 1351843) (lf 778319) (lf 3441023) (lf 11006631972)) (node (lf 11879653521) (lf 15906726091) (lf 123153624596515) (lf 107763548586026))) (node (node (lf 11074084997) (lf 8560262142083443769540) (lf 8523849825) (lf 1144001175227432990)) (node (lf 14026940553) (lf 102762974726248130400632852) (lf 3391821) (lf 116556554731578)) (node (lf 8486322021408760414342) (lf 1990885) (lf 1008913529518686238) (lf 96766150443016)) (node (lf 35737953558553) (lf 16040943823) (lf 954842291477413904) (lf 127555295051826))) (node (node (lf 40134926016521) (lf 12249124504285802504266) (lf 3293449) (lf 8265042157312772997160)) (node (lf 10268893331) (lf 9076798002143725928598) (lf 3440993) (lf 113258019799104)) (node (lf 97318121808009) (lf 15906676933) (lf 100066497396790) (lf 11408850964)) (node (lf 69823216705591) (lf 129757943038128) (lf 83567179038744) (lf 134156257230956))) (node (node (lf 7379382255801213173892) (lf 1712209) (lf 3473695) (lf 112155286831148)) (node (lf 118757524684936) (lf 14564270233) (lf 3285391) (lf 9371900864724097204300)) (node (lf 11879637135) (lf 1621353597059760200) (lf 123156241842240) (lf 114360215797796)) (node (lf 46734412161093) (lf 2089207) (lf 8265042148516679974936) (lf 46734412161093)))) (node (node (node (lf 1335431) (lf 44535120437257) (lf 139654823035114) (lf 900806791725056030)) (node (lf 13892837519) (lf 14027432081) (lf 3375425) (lf 1144014369366474806)) (node (lf 1351717) (lf 1827023) (lf 107212047908880) (lf 14161412144)) (node (lf 11289920815357025861650) (lf 15772246187) (lf 1144037461594194016) (lf 130853293113386))) (node (node (lf 13221798021) (lf 8560262142083443769480) (lf 3162371) (lf 1144006672784916520)) (node (lf 3422724115) (lf 729111) (lf 3457359) (lf 918844280247222336)) (node (lf 57728185999399) (lf 1876069) (lf 92369916002344) (lf 114358336749576)) (node (lf 34638576115755) (lf 17114718415) (lf 8265096187314162008080) (lf 13153894456))) (node (node (lf 79791760605864921497911300) (lf 44535523139655) (lf 3522833) (lf 8265069178910537269288)) (node (lf 10671546515) (lf 5973385241) (lf 3539297) (lf 1144030862041055296)) (node (lf 1044931881915957412) (lf 15369543845) (lf 10939269178) (lf 13153894420)) (node (lf 17114325175) (lf 16846315699) (lf 8264961083723387158552) (lf 1044939574134423608))) (node (node (lf 7379454317793767399556) (lf 53331750412361) (lf 3260709) (lf 8322023468)) (node (lf 10551960965571011592206) (lf 614427) (lf 3277173) (lf 1008919574550937678)) (node (lf 12819161231) (lf 1621353597059530792) (lf 139648916504640) (lf 134151425392676)) (node (lf 97926681115943859833552900) (lf 17114783975) (lf 8265096191712208519192) (lf 97926681115943859833552900)))) (node (node (node (lf 1597587) (lf 99135754527527676485877768) (lf 8523735103) (lf 8265042151815214858270)) (node (lf 1225023080250851336) (lf 8265082710607389065360) (lf 3178821) (lf 109955995140154)) (node (lf 1026913085091496068) (lf 123709958062288) (lf 107212048400400) (lf 14161576004)) (node (lf 2007205) (lf 13429788191944845590604) (lf 684626312492679184) (lf 107763951239216))) (node (node (lf 2617368583) (lf 13893214411) (lf 3285391) (lf 92367298707496)) (node (lf 1243039678253408274) (lf 103367511432038938879508502) (lf 3359063) (lf 109959484866624)) (node (lf 57728185999397) (lf 7315693637) (lf 4295327779) (lf 9529622542)) (node (lf 1564735) (lf 16040960209) (lf 9371954874934276915216) (lf 107764890763326))) (node (node (lf 84122371432583) (lf 61028197523471) (lf 3293461) (lf 1008898683830009896)) (node (lf 1253401) (lf 15101272277) (lf 3211625) (lf 8265060189303468556360)) (node (lf 32438613270539) (lf 7449927719) (lf 10939760698) (lf 16375513108)) (node (lf 4362592313) (lf 1675403390463279188) (lf 83571205685272) (lf 4362592313))) (node (node (lf 13624500363) (lf 44535388905489) (lf 3309863) (lf 113258019799084)) (node (lf 86441664369572064459407374) (lf 137453853360330) (lf 3449251) (lf 9371954912317672259668)) (node (lf 1450033) (lf 15638241449) (lf 954875282128011340) (lf 11140530214)) (node (lf 8412670170696942895236) (lf 16510779624) (lf 1143997876692549656) (lf 8412670170696942895236))))) (node (node (node (node (lf 77978150488493595035746308) (lf 13893181639) (lf 2056315) (lf 1008893184392396830)) (node (lf 1171471) (lf 114912858316945) (lf 3195187) (lf 139646433460268)) (node (lf 319523) (lf 8389369941) (lf 3506557) (lf 1826836)) (node (lf 1369129474381414440) (lf 7315742763) (lf 113262784905294) (lf 96768432144426))) (node (node (lf 2483200005) (lf 128106595131529) (lf 1148555360443678942) (lf 954849990743326750)) (node (lf 14026940559) (lf 64327135043605) (lf 3424585) (lf 1008916274136809530)) (node (lf 12282306727) (lf 106994141370981130044981282) (lf 1144021517937393688) (lf 90169080578056)) (node (lf 1107986125593821334) (lf 1648386740300103782) (lf 819734301314039824) (lf 11945836594))) (node (node (lf 1122313) (lf 59928820162629) (lf 3178761) (lf 1008898681950699560)) (node (lf 2080579607) (lf 2023623) (lf 3318163) (lf 112158508154944)) (node (lf 128104447402149) (lf 15638241477) (lf 123158389325868) (lf 134149948997646)) (node (lf 69823350956087) (lf 130857723297968) (lf 8264898033328603856920) (lf 134154378182736))) (node (node (lf 110511187435657) (lf 8781650092566125297806) (lf 3359007) (lf 4295442476)) (node (lf 10268885128) (lf 1843417) (lf 3195245) (lf 1144024264971616328)) (node (lf 59926403964965) (lf 15503777959) (lf 113262784528448) (lf 11006312484)) (node (lf 1630403) (lf 2007253) (lf 1008889885857677336) (lf 1630403)))) (node (node (node (lf 1597573) (lf 1646665) (lf 8523833403) (lf 86865714036766)) (node (lf 87420906365063) (lf 14027448465) (lf 3277113) (lf 954863182198341686)) (node (lf 1368227) (lf 1040479) (lf 3506559) (lf 14966620196)) (node (lf 1466419) (lf 15906726059) (lf 123156242071648) (lf 114360618450986))) (node (node (lf 13221568645) (lf 7969930299079227113608) (lf 8523849793) (lf 92363272060968)) (node (lf 14027202705) (lf 118761551708356) (lf 3457357) (lf 123153624596538)) (node (lf 1384489) (lf 1876163) (lf 89620801880094) (lf 97865662087176)) (node (lf 31339772715033) (lf 1958123) (lf 1008885487811166224) (lf 129754318340146))) (node (node (lf 40134926082057) (lf 12249124504285802504260) (lf 3326217) (lf 900812292772921384)) (node (lf 10671562903) (lf 1777753) (lf 3473761) (lf 1144027563506122816)) (node (lf 128104984289445) (lf 15906676901) (lf 107214598045750) (lf 11811553300)) (node (lf 69823216705567) (lf 7852679219) (lf 1008889885857513496) (lf 134156391448686))) (node (node (lf 7379454313395251101828) (lf 44535523156041) (lf 3490079) (lf 113254932676652)) (node (lf 118757524684936) (lf 1777817) (lf 3482023) (lf 1008918475039309900)) (node (lf 16040468647) (lf 1621353597059760168) (lf 123158389325888) (lf 127554355527716)) (node (lf 46734143692805) (lf 2023655) (lf 8265060162915189489688) (lf 46734143692805)))) (node (node (node (lf 1597575) (lf 57729259970569) (lf 8389566573) (lf 1008893184392560670)) (node (lf 7600770206283894702214) (lf 15101206729) (lf 3440961) (lf 1008906380411404342)) (node (lf 10773348921001831055364) (lf 2089183) (lf 954852740864573456) (lf 14966718512)) (node (lf 1089971177395601554) (lf 1941613) (lf 1144037463741677664) (lf 134151828045866))) (node (node (lf 1105927) (lf 8560262142083443753096) (lf 3187075) (lf 8264961092519480180776)) (node (lf 12013723795) (lf 680007) (lf 3375445) (lf 927851479636181056)) (node (lf 57727112241161) (lf 7315726437) (lf 107213658521640) (lf 127552476479496)) (node (lf 34638576050203) (lf 2089199) (lf 954842294161932304) (lf 13959299128))) (node (node (lf 79791760605869319544422404) (lf 61028331806791) (lf 3178773) (lf 927833890537193512)) (node (lf 10671546503) (lf 6510288969) (lf 3162467) (lf 123153624596544)) (node (lf 1044928033423917192) (lf 1892455) (lf 13086752826) (lf 13959299092)) (node (lf 140200551833759) (lf 2007157) (lf 819738703387082776) (lf 7674728344649111994430))) (node (node (lf 2885804043) (lf 44535523123217) (lf 3309861) (lf 139646432968748)) (node (lf 10551960982613777399830) (lf 104576584825608356753915930) (lf 3309941) (lf 9371954909019137376334)) (node (lf 16040583311) (lf 1621353596925313064) (lf 139651063988288) (lf 93469628776486)) (node (lf 8412670172896167502018) (lf 17114783927) (lf 954846692208443416) (lf 8412670172896167502018)))) (node (node (node (lf 7158066364012550996100) (lf 99135754527527676485861384) (lf 69826975227967) (lf 900806795214782494)) (node (lf 10035389090457605750792) (lf 696403) (lf 3195205) (lf 112155286831162)) (node (lf 10847144912192706764834) (lf 15101313240) (lf 107212584779800) (lf 14966882372)) (node (lf 16376021156) (lf 15906726093) (lf 8264852992934283558928) (lf 114361021104176))) (node (node (lf 9597689991) (lf 15772262603) (lf 3293443) (lf 900812289283194920)) (node (lf 10182981044251920580612) (lf 1777863) (lf 3424599) (lf 1144024264971190336)) (node (lf 57727112224777) (lf 7315693605) (lf 10939269164) (lf 90169483231246)) (node (lf 35738356244535) (lf 16040927441) (lf 1143993478646038544) (lf 134153170223166))) (node (node (lf 92919001325703) (lf 100949364644900102929465414) (lf 3326229) (lf 9371954888128416448552)) (node (lf 31337759285257) (lf 14564368585) (lf 3228009) (lf 918844283468480584)) (node (lf 10994736881380117200906) (lf 16577798375) (lf 13087244346) (lf 91270471270436)) (node (lf 4362543153) (lf 13724936101522781798484) (lf 900803493190172696) (lf 4362543153))) (node (node (lf 1187979) (lf 53331750395921) (lf 3326247) (lf 1008922871206674476)) (node (lf 122056462221454) (lf 6510321749) (lf 3187075) (lf 1144030862041382996)) (node (lf 35737416605737) (lf 1908937) (lf 954875284275494988) (lf 107763280150566)) (node (lf 8412670172895966150788) (lf 16510779608) (lf 756691603112132638) (lf 8412670172895966150788))))))
set_option maxRecDepth 524288 in
private def p12893 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x132c266866b06ea129c23182ad01c20f5c15d821c846319cc17f85cd05b20c6c0eb8047046213be15287b703ae173406f873500c601a4335808309dd13c611e826289df19b40fc87c085eb0bd4130421b8972086a118c4cb06ea0aac118882a89db0d1c0fd44e9824e06a2273c43508ad045e11d811689cb0b1c200421d8cc60872118c1eb03da19ac1c2823082370e5c1e3411983ae04640ac8385068e07da08cc11b023207fa26cc2b10ce110e601080b900aa10e422444d7840e08b2269c1af0c69011602282cc85170c34145441d85de206a18ac359083909a618a826883230c2c3fd410b82160642210c1370fc503e618880f88327042c0c9419582160652090c10702410496083812482bf04240af41f183c607c20f9c1e303e507d60f181f484c30c3413042ad853e0ab2154c29f055103f618880fc81eb0c4407a40fb862203ea12fc30f0841045e186825e820b041408b445389a6114a260c501098110e62808438898f1404279449f8a02127a22cc50108b1131628084e6895f13bc257445189de11421e8c4fd07a10af627e82bc8887141422144bf8a1612fa249c49309c91136263844c891f13b4247445b89da116a193c4ff064d10d627f8434898713fc27443d189e20f42193c4d7064d130626c832685ef131417b44bf89820bda221c4c305ed0af625f82bc800f110c003443b8876001a419c35b0247041c0914831819603de18880f690170b6418dc30b06351fc606781008fbb0c443ee450f85de202a190c2890a1d0c4e01487f0811f0c6404740ff863203fa0fbc1e503ed07f60f281fc823b043408e412d821e04b2159c31306410a8615082b2855f0a8415741f983ca07e20fdc1e503f5099618a826484cf0c541334263862a098a135c31504d5109e18b8426832f044c0cb410186320402214c317085110ae18b842a80fb044403e40e9803e033407441d78726075a14dc3130535198e1b583fc83af19cc2e6839103ae198c41843b1882610441d8837b09a20ff2418c6730b9a0e442d28049106620be00487308207074c18c810283af19cc1c881d70cc706bc3318675085a19dc1f0c3f1062e0edc0ea842a83af20cc335804f03ae19c41f0867483af20cc33582ff1062075c417483385d60dfc20183ed106319dc216867485630b8415082b089370c5c24d482f86ce20b613d882b810619b20ebc0c7019218140eb866290530a3c14a866f0cda080c0f6821a904f0c64047807f0146007c06a80fe851703d417a8260846b081c145823485630f9c158463581920d9e16c830b01ca18d41b341d985d60dfc1fd41d7862e075c0ec4825805601aa411c07f003d20861f6881f885a19da1f0c2e10a7e150c216867707da0ffc20183e106f512c61f98468895b134c25844a584361294256481d81a603b240dc3ed10330ffc201881787c60dea40ac311018e03da25ec2750979204e027846e894f13f4253481183c2203e03080e48a1f0ee4287480b87e2100a3edc317076a109c163809304d1143e18c80950a1d0aae14f82aa897b080c10e443f800e131c21f44b3862207443ed449b84da09e413f866f101619b222ac49b08a9124628584b280c3118c24b405d80c2017400f42df85420b7a1fac2ed01d50fce2828490863b142c25e82bc85cb0fcc1fa8332852f0c4c14b82e5063912d627784b4901b012c072480b876a081c11e826285370a6c1904269851e09a2400c3f107fd1ffe02580e08f8307b43e047fb85ae0a0418d4471893611c231ac4cd08c713f423144679002119a319c41308220cca318c2a1056118be06587fe83b303640804075818e1ffa039c3ed062e07641db842a801301cc004807486f70dec3fd43ab875613461f183e506650e462688635062e18bc1c886308c5f18cc317480987560ec4199480785de03aa319c4330c65200628584c881af0bbc3fc408f81ae023a268c8010c65126626884d3093120161f8880385d60dfc20145098a161422400c42f0c5d0c7e189831e8a07141428147ff8622070407980f6897312e4252c50509491ff606780ea8fc31f8428147fb87da0c5c1bc833308260eac21347f981a603aa3fbc4670a16125227dc3e705c20ffa1b3c2d906350d961b38365059913e60d081b28947131c251425184a20bf220ec41d074d11160f182a703e5101622284f887fb0ff4160840489bf13ec26f441b88360e9a21ac435000d10e621c80068feb13cc28084dc8fe70e341d147f183c60d0415381f4890b13fc24247ef87be0304220c44109ed07fe0f281fe89eb0f3c21ec4a1087a13d41ee447b89fe11ea1c6c38b071a0bf2243c10d06a6121a0c8c0b50321123624284ff09191fb60f2803506aa07ea3f5c1e5006a0d540fe443788f610dc22ec4db06dd047e083811e8883110422e47e9821a0d24243c0310239120627f8480872b14042434237821604d40d28237000a064a16fc2df05610586086803506aa047203ec39500fa05823f3c109007a04823f2c50b08cd1f8e01d835b024112a627784a8811f023c07f439386260e46173831e846f0d6c0914231846e0afc118437787260e4417e43758a0a12e2191c37706460dd23f0c5050995055e086810f02ad143e103826888df0394233850b08c103c623784d30a1d039e07882c301cd1f7e1ac838907511f760e287db819603da3ecc07b05f9) (ReplayFast.packedGroup 6 0x1b9a145c279011a0b5c0c8820309920984248828a87df0de41f7840285eb012417a4717809e134a17ac1af01c90aee24887e5011a03ec07c82bb05e90a1e049828704cf08f4133463188b6128229ec183030a0e42253c23d094d12be11e84ae896b127c26e42f180961cd2103c23d0506081a130c46d0fca12d426482f104c1133e14283b90791075e13c8301063613243f2849103ad0bce179831a83af08ec04681d6851308f41444385847a0a141c240f181e203f2258c023067e0412254c35503f90abe157821d0c6109a604983b904d111f625484ce87ef12c40dd41a980460412093c12707ee07540d4410b890a042a1bac37509290f3614c83cc83a3074429e4311869a07da15cc3b904cd0a6e046823b06120c4407981c1081603e414d84690572110a16ec2dd0c610ade13e80a0845b0d341a2822c85370c4411d808d04e60a6c07a82b7088611a221cc23b00b108461088438887f10fc23e44bf894607ca08bc23b092212fc15b811689db13b435081c90d6113b60e081cf0db10d961b2812c884f0ef421342f7857a0bda111c22309d91c4e01f806a8e07031c14b468786960d3415041d38622074a33bc2df0ced0e0e1dc809304cd09361cd824c85130a241c146778fda0a82171c2e30c610a6e11d808d01ea0a6c130467583ce0a8c166409d85860272155c2c105550d9e0c5828f06cd069e089810f034d19ce01f802b00dd016e1db842680b30a7c182844280030164000805a87070ee410341d381e60e0a081c0d90205040606c81d3020114160e385048ce30c5c338449b8292126a338c2a303ce0bbc1f682cc8cdf053408e40678532019a233c3f708cd08be17182ae80cf07940f3806705da08ba336c28f0cd707a40f38384885307940f384288ccf053c3f4466381e603da31ac2ef0546079c1f8846781a60b3207bc46701ed0ece1d983af0665108609381a6820f041c210449b8156126a2e6c5cd0e1d181622c84dc8b9b1c5c0b18712832b0f3c0ca45a58d0610c4343436381e620521a4c34902a200b408e414b82960d8a2a1c5770a8315cc216856e8a7f023438145018a02186a29ec1cf0d110d8e1b18043025914362d9842d0b5d142e12c87de80ab00e402a450583a20734307450183961a92091c03b02450f461e882f689ff00f409044fd86b60482279c4c9075b0b441d6447f86e2124c23f44ef85de100a26ac2250fd902a616980a888ab115426a446785a2119a274c1670eb50bc6178831a86c30a041b044e5816202044134007800e0dc20dcc4b103711366040882281530c140f680a886cf024c058436180960d9a070c20301c10d7e1b0835f0599038e06480e2899b0ed4278446788ce0eb2214c2eb06fe08b21d8c3ed08520ec421544bb812a09aa08cc11906e512e61dc83ca895f0ee4253c28504cd126e0218824800f124c003404d809a027a241c3b708550eb617f831a870b0ed4131437d86fa0ff218fc633084d0ba60938154852f023407a408b81e6022a127c04909a5018e14b806305d20c7a054c2a90152093a1c1c40b097d075e0eb80f486eb1f9407c435186a207da167c0d100dd081e1038262858b019c07342ad85de0a4c155c2cb01d50a5e33980630a7e150c33a842d083a19da149c2ef051b0e04201421b87da100a032c06501cd08261f6842683df0d540ff41d785760982074c1cb01e620c204ec0d101d1022e0e7881480d300cc0fd40638cea01a41368063056619ca031c06304121692034c5cd00d20b3c16c831f0ce501a603484d8811301e404240698cea02741838297011619ac03482b305260a34336866f03da080c10d82a880d319d4045866b013a0aac3028297060e018c2d281d7025e17342a0853d0ce60c6c26584d506ea115415482ad03de07b405c866d011201a2155c2ab072619ca155c307063613243f285cd03ae14fc2a18381085a199c1fe867701e60f8c1f283ed101220540de842a852f075c118c3d7030f0e041fe409d80c616942e6804b0cd6022e14b808b0ce5022614280890cdd022e0eb838305d608c2044c09d0142022c0448187087e120a14dc4b508d909060e984e8847f1f64042423584820eb4131421f843e12e4154423380560214008806c846320842014209850219ac24d881e80d319cc33a81d707020c0c2e682d90636018c2d2853f0a8601a4335804b07fa1cd41f183e5085a19dc1f6880910320f2c21382bf02920da4319411989821372034c1d70702132c1ba83030632173416c8069103d00be01781f880d30bac29f854307da10041eb82a903d608b4162820907ca1344319823f05f9018e14d867303ae018c1c081190cde01a4416866a80d301a417582348233018c138882a815b06740ac40a9895e12ea053c08f014e01fc04080a880c70a6c03140a981fe035400f40638ce602a403180ad09b2173416c81d705fe0c6c2658375055a0aac1eb81eb023219ac0f6882a82330bac1c284e5046502a633984d90b9a02a406f82d900c60bfc18d84cd094e0a64414866a8153136403185cd05fe046439883670152031406380ff0c090466152804700c6075c0418381053206343dc866b0232085c3da40e1857a143412f406385661d5c0eb85cd0f6e037c39a806900c6038433882e1055e18c4041821d86a207ea070c673046213bc17f85cd05b2075c39a831b00d2)) (q (ReplayFast.packedGroup 6 0xa43a640278016083c002876102c204bc3c580270e560d240a287910eee0cdc1ad837109b606740cc847b090a1e5c3c483cf046d009e3c580050ec20584097800b041e009c3bb81470f220c8c26e84e30e9a1164226802101be086a013c0050ec20584097800b041e00ec3a6802101be015c223802700bf02d40914023833a1d343cb82a700be1112005c0050ec200c40ce87970676002c395874d0042008c3c684a9054a06643c4878b016a0f3c06f824d017d008e0028761033a1e5c19d82a70046017e27a802783321e22011c021000a1d840ce879706760c4c1cd878b0332037c1ef8788801700143b08397005a0d243c88337001606743cb8023025e05143bb835b06de136c26e847b093e13fc3a180a3007e040c03682e3048612a43a683130f19008e0ce879702c21e340cc87890e9a0a9c27a83130486040a005c0050ec200b4060814d06a60d543cb878d0156002c004808501ba090c3a6831300520a9c119401f82e21fc2002c167000a009c3a6400582ce1d3408a81ff02ce008c39581690f0e0cfc1cb80eb08e611d423c847b08b6124c09d8163027a0014107809b06e10016055802b02f205243bb835b000a01b401b8120800b05243bb835b0056037402f800500f213fc3a140058ff602ec3c480b3000a044c00f8833066206840cb4179815600ac0378037008613f43bb413b867e059c0b4878700461cac08a81ff01d611dc25180ab00560e5c0a9813102760bbc167413b82ce008c395833f022a0e5c1078227045207ec3c7824703e104c60158009103e083c113808503f6041612181f081d702ac0158105026204bc09e87770f22052c021849b01a601bc11580ea81370d6c1ac877702de1e52011c11503fe04ec1cb809b03f6008c0b381690f0e0cfc258847508ee116c251844d042a1e3c0bc8339078a1e420bcc13b004605e406f80bb018600140f680568137059c1cb82df013605e406f878a832b02d40ca409b82ce1d340b3833f072e00cc011809b02090b7e09d878a813711d423b845b089a086c10780c3054a07f40fc816304a6026a10dc057000a02ea0fdc1fb0ed507fe3b381670f1507ee3e181670f1905e6274874c82c71e440b387c8827f0d1c09cc03303f60b7c0ff40c1805a19ba04dc2190f1d004608180c10b9a04e404d87f30022026e38a81630e15004604d834d00221dac0b1879c81371d3c0b1874880230d2c1a283350052026c3d287630f420044396813f02f2085c25f4011854e00a401580850022086c406812f0016207c10780dd088a08ce31880c284370a9c014847508ee116c25180c3088a0374107806c81371a1c1a6834b068a0cd40b1876f0eea135c10d818104661c9c015809a846700a410b844503bf128c271832281371a1c1a6834b02c6135c10d8181068a1dbc19a832d0656021411f80790e7e026c3b683bd0ee60e241ac836f09b6130c20d8414827303042e681030e221e1c3b0874d004e0e341d18335068a0d2c1a687910f2e1e3409c82a7020a11d423b845b0946030c22280dd041e085c119872a81830674081834f006202141d1838b0cee07bc060871d0e3e1f62060c0c103321c6c38c87d88183077c06087230e421f620efc07b0e0a1c1c17e41038206077c3c981630ee200c43ad819d0f9a19dc0cc81ef0f5e1f0c060c0b5079e0d0415380290182093622f840507b9077e0b481650ec200c43a6819d0cee1e5c19d81990f12077c1cd81ef0f1a0a9c27a831283bf1d3433b879707f607bc3c641038f0e1e8c0b3876300621d3c12681df073206640ce87990f4a19dc08183fb854e00a43f741df806206640ef86c70f321e6c0d281ad03561de42f88653028a039a126c19d082e1e920efc74f033206743cc87a50cee02d440d848909460c4c081c1ef0f39018603081e081df024408140cd84760932026c455009902760f087f700e90206025844103be027a03fc34707f50176177807f0102027402e80cd100d027604e80ee86730ce42484437886e0482233c27b07590d0e338857683530c5c233404581a201120bcc34303510446087811102f10d8e02482d508de0d8a13ec2ab0f81087e13e81ed043d0efe1df8828891b06cc246881a896b12d41b9421b8b5a16dc21785b9076e145c28c88290b6e16d4173821a90530dec20882088b6b10cc2da4827819e201a0bbc17102ee0f2a199c3a1066520961f6842a83fb0d1c0fe4215848e08540f8443d854e10f422247ef879e02d43f7448b89161014411c41707b512fe23b82a7097d208620b839c80170044005806e903f0044005806a8fe31c4c01f87f1012d206e1e78192901b0d0c013810482470694091413182620412071c1ad01c5110616d880c87d30fa415e42cf81d60b3c07343df816a0a9c1e780bf08820f7a40cc0bf0c6207d23fdc0b50175048e23d848502460c940c947b38f661e2c0da87a681fb03cc06581cb01f91f8e19b835b04320dc23efc26d01ed1f0617783fe89af1dd43a482a70ed50a0e14184d6850f0ee414340f9899203e2248c21703e10a4e1f68292834f034c1f881a685e706f424142b5856a10c421986fe856b1b4c21686d481f7124421684330d7d03e607d80f9056a0bca026c185009919ce0518672843f0b4c10f426185ae0a04046826089e709e415d84f284c3080c13042bb84f20aea248c6bd0862) (ReplayFast.packedGroup 6 0x6943de816b0efd00060058165000a00d40b0819d025e0664012879b0f4a1d3c3cc833b079e02d4000879f004e1e840a881470e5a1de406f802100be00ec223845700ae02fc10782a50951009e05a83cf067604bc013872d028a1de41ad81a506de064c1ca84dc804f02d410c80df00420c8c26e84590175000601a8161025e094c3f681ef09aa004410782a50e5a02641ee80df0002113427b402586aa06640b0812f033a03040a1802500621edc3d587c70e6a1d5c01387808063094c09c402582c2050c0a7835501820664097819d004a1d643e587ad0e6e1ee43c1802781be02d40d2848c804b05840a1835501820664097819d066e00940a487850ef6086419183cf004d009619b812f06b60094398872f005b00c422e402983f2087416e82af053a0afc1e1826a804b1f8c26d847b020d008e0198251047d001e01180470016001400381ff01ce1d2406f81650ec600940f1802d03361d9405a802908ae02ea014c0290e7e05b43af8133024500b60f584d70eea1d2406f82a1082e17da014c10900ee00e421a40078046001c016819d0f961ee4012875901be00a40cc87ac80530a9c19e8028805b008c0058165004a0cf43f4819d029e06643cd874f0f4a1e6406f82a7005302d41ef839b1031008e003800b02ca008c014872d0cce1cda014c349033a1f2c0cc875901721eb2011c0050016059400387630e4e1dbc0a9801f000a001c3b7800b067a05943b1802304521db4123820f02a600ac05581eb03c6042439f8077005a010403580dd01a61d240a580290ebe07c401e849d094210d422d80b50eca066c26b80c2805b001c002876f00160e1c19e81650ec6008c115870b04421c3c166835f0e7e08a43b68153005602ac1cb83c10ee609643a482ab013600a43af813106ba127426183a88047054c0158036800f001c10b820f0016059400280230e921c943a7814d005a00de05580d08047001c1098217041e07ac0f1800b02ca001401480230ec61c9c0ff8055005600dc3b2819b0eea135c0688727005605943b18029025e0524081873f011200fc121806d06260374119410386b60cf4075c03d086d00de393802b021202d407587fb01ba0024036812f029200dc01f835b0e7e1f9c03b843e81d702d4393802b0212115c22d803100de19cc01b873f00ee10ea018c47b025e05241ad81a5023d008e0148007042e083c0f1800b02ca04240ce819900461e9439c87b1029a00b4055806f0ce602d400480370e8e037403b84e70ff5008e0cc80070426085c10780230062015405c872f029a0346037800901a2201a05cc2a700520cf427a81f507360fea02ac0ab015e1cd2011c2a700520cf40058165072e1e6427a8103048607d2003c00b02ca0014090805500160e1c08480b90062121c08e81990652001c00f8105013604541ad803d00461ec43dd81a5026a04f40924023867a078c07587510ea60f3c011409b8156010c24d812d00de034c1fa402386b604d408c4007817201540cc8487000e1cc40118738800f02e402a8487000e044c08a400780aa02e42438199021605ac003809b0f7e1ec40d187ba8137015405c84870332042c19e802301361ecc3d3849d090a0652085c75d00461d4a003c0550172121c0b681050072002c03b816f02d600940cc833d03c6042408587b10f761f3c05a814106b2001a085c0b903320cf4011809b0f661e9c085849c804703ac3928751079e008a08ac74b01d61e12082c74701d61cf205cc00b000a04143af813b017205b439f8077067a0e1c0b5816f0ed21dcc09b8247049209143b68115015e1d243b983590ed202e4384870d03d6078c08481f30136135c0b1816709b6130c193815f081a0e9a0b3c7270ee60d641b881410ecd058e3a483590e121c34387870b0056126c11f80dd080e057c22b819b0ff61d920afc1090902130c193815f074e06d40db841f07a104de19e813703e104ee002800b020a1d7c19e824302d605bc3b48773026e02e40f84137870e045624e84c30629041600281050e4e044e09b8112820b00140058055015604143b3401f805602ac03c867302e6007c1038084820b00ac1ad836b03d604d409e87e70e7e01e4339803f0e26021417687fd0506025a05cc0290e910156005800500aa009401487490172053408a40b982ca048202ac00b02ca001402a832506b604143b18779028a06743cd80b90e59041602a835b064a00140a48105000a01541ad83590ebe05bc3b9410582861df40ce80230f0902e601187a480ab002c0b280050242015409d812f067a02e40a1874106e600c403c80a509ba021424f81048173001402a813b0e7e05b43af4055825e04f419e81e30016042400280770fce058c26d84dd09c6127c22681f303e2090c02a81490072015c21a80b90e96050c3a44055825e002c0b280050ec61de40088145013201543964163825e0cf41b8414982921ca40a18726829305240a6875e827b0cf423f413b825e044c19e800b02ca001408a81210112090c25a81f082431d8c0ce87a501d61d3a044c14d0e7e00ac0558088822b1c9c0ce873901d61c92089c35b042e0cf423f810681d700a419e809b087a128c19284e306d9009e26e84c71045008e19e80250282077c0f8839b07b61fd4191400b804e1e3419e800b041e00140118760813700a422240238046))) (q (q (ReplayFast.packedGroup 6 0x6ac0f040ab819206b40e38810814b0a3c1c1407d812601f40bd406b81e6103c0e7806a81470e7c199409b84d6004a04bc2cb05860e0420040578d86015c37484330dd5015e2bf857d05ce015c37683ed05660efc201402b805602c204ac2b50da101ee0f4807a8113028c088408581020f2a03dc1e700f6004a040c3b900260eca03fc30d087101ee147826480f3103c07981cf0372022a03bc0f307ee03a2035c26304ca0e9404380f104bd01a613a871680cf069c2a94061858e10aa02fc2ef10010166163842504c5015e21786ea80ab1af40f686d280a707dc1a8807e80730c2401c401f8602007a028c66b002501363368012808307240e8403f809a064201cc2730199004e01c83930026156a01cc0130aae10cc2af4025804a10c4219859a802f031c1b140138026005c01f805300a215cc18180550a3e010413c880b09921f9401c854f01d201cc2954039824e00e4062852b01e60a5a02ac51f008209e429b804909a60f842a7405380a2004c012c0250aed014600983930add010e0798702807f00fc00985150aee020c1c980130ade159418080410086158c13a80170a3e0c342b9840b00e614ac079880b09921f9408b8815074a06f4412403f8726004c2a04025885a15ca00dc09101fd005e00b80250726004c020856f0a2a006c29580510ae5006e2b7827903ca03cc06581cb01ee08bc2b54017804a0bbc00980410036005c28a854f0c6a00fc29580970a7d00961c98013008215cc01280830ac90146067842d0685009611d856f04e20794117856b085a0d0c06780670a5601542b1401d84de0152009c39300a60144012801d0082079429080130476164c14d851b00ce15e41378055045e162202ac309053e07b416981d3095612dc12584170551004e00e80250a42014c02880410b02020c28d808d0026165c217859280270bbc07981c10546079c14981a90a7215440d581850025014e012801d104e0e4c2904051804a0e4c296402580a210cc2988053086607040798431004a015407b80c50ce2166a02ac1e5045e162a029c433003a1492028c433003a014429280cf0ce10146218801d104e149a00ec051086210cc2cd8073003901461c98593003a0e4c21780730b2d0096020827504da10a42bd401d80a6009421980510a6614b41f680dd062e0b9c00e4051804a10cc020839300a209b4214857904ee09bc28d80830b010146012843300820e4c029859700ea11b4228846b08c611a4079840b01ba006c00b80550b02020c04b851b011a01443a282910af101561f68317061a08ec02c858905c200761f0801c804b14c403a87e5099203cc0e083930082006c00b859305b2000c2c18083012e14740468024800709c400140258b2609e40eb80250b0615ec148874480a710c421783930b250146063808d0101010e14c8428808301042b384330b0d01061c98584807f0fc418c80d90ce900f616b84bc80770254257403981b20fc4120403787e20a32016c2db0ffd00a6087810d02a900161c98004804b023413082bb01f10016012800500c5009e0f687d0804b00a401285490a960ff41db8828804b00a42a4854b102e00a4013803707da200c2a4854b054a100c27782bf0ba20f8c1f2802d10120da40ea8129004a0e4201bc5490a960ec201ac28101ed009e0148026803b005c00e80db0ce900ce0308440805b0f9431983ab041100a60168029006315142a3841c80530f84014802d8866018a014c0730c0e19a420583b70a8e15141f68209104a20a4201806308260ff415f82e107ae19fc014830709a211a41b4850302d6046c20c402980ea03a42e5402785621a02012c6830cca19e434082ff0e2e09b413a827b0cfa133433d402385b2008606482f4803f09fc1274019860a087a009c37503c1002e13683ca800f078424c83ac800b1694219842f0d09000e180831a800300140058001000e1dac0ff81650ec600943b6800301560294393873f00720264041874901be0084009805100a60504107876f068e01a2009c7490042037c224844f08b2124c3fd8765033604fc3b7821902820c8a001c001000a002c0b2876303fe001c3b580250eda00cc0f2870f0e16000c3b280130ede0cdc0118749033e0f4c00f877306b2006410c80df00420db430287fa803f1c3c3858377082a108c3b481dd036a15541d840198e4e0d6400c873f003e04bc016401986b21c9c00c81490ebe142c02184eb00de137c107836c80330d6c09a80ea80270014005800103fe001c3b581650ec6000c0cf803307ce0fe440181fc800700cc001876f05620dfc0fe4003804a1db40cd877506761d24019870f0e160e1c084802307aa004c013800309b6137406e80df08f61314393849b0ebe0d6c3f3873f00f20214121882080271c3c385812f028204d4393875f0086026c24d806f02560bb40cb80b706c9000e19d8749004e137427084c508b2123c0d981a1032e004c00c80b3010a02ec05e8243000600841ce83d909820d5c1ad8149025a1d7a013c32306de08641ab835b0e4e052404d875e804b00cc387870b015e094c11180850ede006403d80790fb21d24014873f041e089439380df0042050401c80570892112c22c848f0ff61d941ea84f9032d0006003800b02ca00043ce87b5033a1f143aa81990f5202d41e7833b004a122c0c940258346) (ReplayFast.packedGroup 6 0x6bc2d980e5031600c402786cf01d609541f48802808710cc30d403d872600342168057008a102c18180250866201415883f10aea186c35f86d5018e00f41eb83e307ca0204030806f00ce143414581910d9e1324142823d0fca010a033c18b00b5018608487e108cd016e14a83c907960de4051403d88661afc18183fd030e0ffc1b5864b057e013c01e86cf04d214340048181019e0f14396403d84ea00f423e880a80b306241f8838105d2025c06d4057885a102c0068393008a10cc080869500ae143402c827f04f201bc01d86ce80b315d4181880b049e132c32585030312061c1c0803507ae0f8c20c80810235015e2ba802500a302440c580a709c901161c9800d085a0112026c26d04f20a0411a86e0808b02dc2f54031877201f4052401787261a8200ac0cb053e03cc1698203057a0bdc235825b01f900360398393002a00342c78593083a17e400b86af000a0144007c62900d21972006c3ed002a005c1c9800d001e0ac42ac855b0d5610742ed82d500e60144308863b02fe0f841c985db0c7606c4063868b1006071402686a6801f0e4c334400d802a005c0398393008a00c402883ed07c2120c0de800f00ae0bbc0068803059d015e1c985c30b8e01642ea400f87da0e4c02282b1001e01842e185f5100617cc04185ed003a17ba018c0310b9d011602882b107da0e4c1f08483100603040de8005008a015c04e860b0c3a00cc2cf405782fe14f42d1404587260fb440180610106015c02d80690c4a187431180450c41016e30086590caa193400e865080a30fb4149809a808b0b5402781ed04de080c11d80d2806b0f941be4015802e0fb415880730866001400a855d0d5a184c2af804505a2107431e85dd02fe06c406382f303c2125c231803501c9005600b8433000a0ac402881c101e60054044829300b6107429d806d00cd016e33880c500b5022600285230a4a01142e4810300db070402cc0bd0c5d005602880f3002e0704219800505620374063805b002a01a429d801708660014028806901ba0ac40e080f3018e016c00a80750fca132407981c107da200c02c4069838205fc0d8809c80b3016c327865b08ce03dc329827500b2195a00ac3ed07020114401801480b701b42c54051802e01cc219800505620fb4313852f0a620b44022841d0c0605fc1f085c50c0602cc3068803037e032430f804d83c2013c407404587da061c1c080b0806b200c02786a8802f005c1c980350ada15bc20e4035802e0fb402d804d05f20fb4401800d0562209c14982ef062e120c00781bd008a03b40628034809b15542ab841c806b0fb4401804d083a14a42b485610a2603cc01a404d80a214ac2b5826d0cc5003e1db804d0316107404480e6801b0034007841c802f0f84068839307da01a434886d70bce191c0d780730c2e0ac435086d10396005c2d788030d761b4403080830d960074362406987da0ac403485e90ba617642f280730b82032c07981cb1006177c06180350b39030e2ef80610106041c2f0406987da0344039880300d21a8c30786890c721a7418180c7035e0d8406685a901061a7a034c0d107da01cc40182d900d2041432486930c321af406480de80d30fb4158807300b6104440180690a9a153c34786090d1a0dec06380f309060edc0de80f704da0a041e5818b0b4d01a61f680d1056201cc02d841110060e4c08581af00d20364417406987da120c0de80c900c2020c03480c30d72185407d866280d30c0c06680690d81042e06483ed0bfe191429b85350c7e03cc0e5837b01ee09b413a827b09060edc321864102ee099a06fc81301d1034e1cd84a5049502c620183e307ca02c406f820881a30fb404dc18707c60f940ce83811006016c00a8413016210ac0c4815507960f1c06881750135002e1c0800a80c31f6c17d80a480b30edc030823d050a01641d080d282130e6c184841880c30ed40308384820f17642f1801d0bc9041632481af0d2500be39d802f0fad007611d801c81e3012c15b40df81be03c2081c3e10bad00ce0d680c9037e00ca02bc30700ad02862838453014103d620781ba81b7066421040418082140434a40878db6036c30c404180821414304404381e6031c07a808700860ae436740578612015a07fc0ff00dd034608780df01a103fe07f80ea81f703ec13d82710d6d0166131805904160c7a07dc6bb04de1b2a069c0d309e20b1c24140eb81f603aa061c6b50dba10cc36f40958186025207dc0fb020610bc37240ff81fe07b4061410381f61b8a07fc0eb03da025205cc0250b2e164c217854280df02e403740f985621faa078c2bf05820da418f40eb81f61aea037c6c70d9210b4362404580de0024177804481bf04a431940bb81761ac40df869881b7073c0e486a281b303642d0804f0b55036602580490c7d00fe140803e8027079c009408d810e023425386f881a7133c0b884ae80270cbc198801281a30b94213409b83ce07a404d40cf85020bc2061c0c3085e0ad437d40cd84f61c5a061c2b50df903060d681b10c6d02fe1f884fa817b1fdc05740bb838e070c3454013810207a425d8012817302e421784310ddd02e637884330de502de2fe84330bf502d6342817f0cbd02ce2e281b10c0502be0bf80ae80db1f7c0284015802a043c006810d02ae05540c6806c81630eec0098808815f)) (q (ReplayFast.packedGroup 6 0xab432e400b81ae001a004c827000f00041c980030dae1abc00285f9000e1a5c0808017001d001e1c9800100061b5c00280070b76060c2fc800d0e021abc15886fb05aa00cc05586e3008e01241bf865d031202b40c340078726000c00085f90dae003438086af03860ac437d82d5053e001418785910b1a02640c580070c52031c04580f300d211a4235865d07e6118c00b838101ea1a5c0ed815d07d606b40718031057a03943ea86f5040a0842003c18b0726000c00086d7001a0ac400285930b1e024400d80130106139416182cb0cba0a64029817f01fe1e72001c001001a0024003862d0022001435980f30382000c2df80150bfa0ac437f84f30df20ee400c869b00da032c33080f70312002a00cc2b10dfe0bfc1778037103a143c02f88050cc2011c1b583d70dce006401f808d0de5005600680010012001c008862d000a000c2df81830d660704034809d035a198400b869a80070004006800900221acc00280070c5a000c032866100da035c34d4003831600340048001000e18b400886b3000a17f403a80690fca1984264800301061bca001c2d90602000c40586f904da0e0425c4011801a002400086da800f000400680090db6001400885bf03061acc41382b10bfa1bfc080869b035a06fc01980070dce09e419086f88023003400480010b36166402840098862000435180150c3203cc006808700220ac436980090b6213cc36680d70d26032c07b827f05021b1c14486bc80130ac436982ff010e1864351840f058a020c06b80e70d7a1b1c0ed8693008e002413d80550d9a0a3c0174015904e0046218830b0002005435185e90d26103c0e682d907d60324008861901e612cc234846b0fca11c415884c90a221b4c1d6825f053e0bfc13682bd0886080412b823900d61b32008c0010bd2005434985710ae6001415886d305fe00742d8801f0c9206241c08035030e0f8c0ce808102aa0f1c09484d101460e3c008401f803e093c363827900761b3200ec00105621b4c17f86930bd2006c00980830596192440186c7019a1af200ac0010d4617a4080861901161f9440280bf09921af436983ad08ce0a0413a86c70b620a1c36640018726008c00a8001001a008405d86990d0a007435888270c5603cc3ee87e5092a02bc156865e8043035c00ec0010726003401185fb002a1a1415886fd05aa00742de8183004a1a6405d81ad03c2125c23180210cbe06243cd402580020e4c00680230bf600543588685020218ac03480170cbd00760008393001a008c2fd801d002a00341c9800100461a640d6818b05621bf4358840b01061bc4012862b03b601d4079803108d201fc37b402580460e4c0068001002a1a14378839b03160ac437e85950b2e024400984e5016a0a643e986e50622009a00ec0010726003401185fb031600543588685020218ac034865f0702009402c40158002008c00683930db1002616980148003008c014800d0012007415880010726008c177880701ce0aac1648047085e02e404a827d07de00f4401856d0d22185c1eb84d106d61aec16980450d9609a411a85af050a0064037401d81ae0002004c8270003008c014842f0012007420480230726018c2f386910b5e0ac40e686d1060e0b540158617011601dc234846b02b6140c23180010042106411886468057008c0318393003a16bc15886d1060e15bc2b68409005605f40c086470702061c01a83d707c606740408155078e0f2c094839704da028c20c86c50a0e02a425686bb0072010a015c023072600742d782b10da20c1c2b6840900560e040c48187006a0f5c1f1819d010205641e383cb008e0e5c13680a1083100ae01183930bce0024348801d0b5e0ac436882d5053e073406483eb08120c3c3238049004211842328509063a114412f802b0d9600ec19086c501e21aea015c25d04ae027a004c42f0011005e1c080408013008c204801d05620fc4006839300c6005c2f386d10b5e040418380570c2e031c079808b00f211a4235818f07e6140c23180f51006056c35d8001009600b420c82a707ae061c0cf800901f21cca00ec023003a00a621780168027062c1c080290036023c00980d509b10076217818b001a008c00e82b10056076c01883930bce1b4430b86910d960b5402286bb05d60dfc14c818b0106200c1e683cb058e08b41d783a280570e4c00d808f0122035403d842f0ada136200ec0230726013c002802301de00741eb8393001a015c026818b07ca0f8c204842f017215b430b808101e6016c40a86c508d2140c084401d80460e4c027802301de016415883f103b2062c1c98083005610bc36886c50d76185c00e86ca80af13b40e18616809b0e4c026404f885e1a82026c42f0bcd01160e78409060e0052015c28f04d2024c1b3802b041a01c2021c3210d95005606583eb053e0c3c00a80e0808301640c48025833a0ba2011c433085a008c00686a48047001401182ef0562209c00683930ff20aac40380c5059210b4022804301e60094219850d056a09f41f788030aea010407b804d09a101160068023085a0094219857500b900f615584ee8047102c181830b001a10b402b8045007a076c02180f3018e10cc15885750d2a010436a80e901ee0a7c234846b04da110c0118189030e00d41c083e30109008e231869507260b64185864b0046) (ReplayFast.packedGroup 1 0x1c9800d0002000c38086d7000a1abc0e18007001218a4079800b0d2e1f743f28495015e))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12893 : (runProg 6 (evenMask 217) (s12893,get4 s12893 0) p12893).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1551 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1562 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1564 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1997 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2002 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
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
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6233 := (m.poolC false [15, 17] [40] 0 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6235 := (m.poolC false [15, 17] [46] 0 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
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
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  intro h16 h64 h70 h78 h87 h90 h92 h94 h120 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u14 := (R u78 Z671 78)
  have u77 := (R u94 (R u78 (R u70 Z705 70) 78) 94)
  have u80 := (R u94 (R u78 (R u70 Z711 70) 78) 94)
  have u74 := (R u94 (R u78 (R u70 Z714 70) 78) 94)
  have u110 := (R u94 (R u78 (R u70 Z717 70) 78) 94)
  have u23 := (R u87 Z1148 87)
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
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s12893 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1784,(R u124 (R Z3102 u92 92) 124),Z5203⟩,⟨(R u78 (R u70 Z284 70) 78),Z2067,Z3517,(R (R Z5497 u86 86) u126 126)⟩,⟨(R (R Z773 u77 77) u80 80),(R u45 Z2331 45),Z3868,(R Z5868 u126 126)⟩,⟨Z1213,(R u124 (R u120 Z2672 120) 124),Z4632,(R (R Z7314 u16 16) u80 80)⟩⟩,⟨⟨(R u1 Z37 1),Z1873,Z3237,Z5287⟩,⟨(R (R Z379 u6 6) u16 16),(R u109 (R u107 Z2129 107) 109),Z3637,(R (R Z5712 u93 93) u96 96)⟩,⟨(R Z959 u23 23),(R (R (R Z2485 u80 80) u110 110) u128 128),Z4104,(R (R Z6286 u16 16) u80 80)⟩,⟨Z1360,(R u120 Z2772 120),(R Z4789 u96 96),(R (R Z7338 u16 16) u80 80)⟩⟩,⟨⟨(R u65 Z116 65),(R u109 Z1930 109),Z3326,(R Z5374 u96 96)⟩,⟨(R (R Z484 u14 14) u26 26),(R u107 Z2229 107),Z3733,(R Z5761 u96 96)⟩,⟨Z1009,(R u49 Z2530 49),(R (R Z4331 u86 86) u96 96),(R (R Z7054 u16 16) u80 80)⟩,⟨Z1575,(R u120 Z2873 120),(R Z4927 u96 96),(R (R Z7377 u16 16) u80 80)⟩⟩,⟨⟨Z178,Z2018,Z3432,(R Z5417 u126 126)⟩,⟨(R Z587 u16 16),(R u124 (R u107 Z2271 107) 124),Z3797,Z5801⟩,⟨(R (R Z1093 u86 86) u93 93),(R u113 Z2604 113),(R Z4554 u96 96),(R (R Z7294 u16 16) u80 80)⟩,⟨(R (R Z1646 u16 16) u30 30),(R u124 Z2975 124),(R Z5013 u96 96),(R (R Z1646 u16 16) u30 30)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u107 Z1818 107),(R u45 Z3108 45),(R Z5248 u96 96)⟩,⟨Z304,(R u120 Z2081 120),Z3560,(R (R Z5653 u93 93) u96 96)⟩,⟨(R u49 (R u1 Z849 1) 49),(R u45 Z2337 45),Z3880,(R (R Z6233 u16 16) u80 80)⟩,⟨(R u120 (R u87 Z1234 87) 120),(R u49 Z2694 49),Z4676,(R (R Z7321 u16 16) u80 80)⟩⟩,⟨⟨(R u1 Z44 1),Z1882,(R Z3260 u128 128),(R Z5305 u126 126)⟩,⟨Z386,Z2176,Z3656,(R (R Z5723 u93 93) u126 126)⟩,⟨(R u87 Z969 87),(R u113 Z2506 113),(R Z4214 u96 96),(R (R Z6765 u16 16) u80 80)⟩,⟨(R Z1411 u92 92),(R (R Z2810 u23 23) u56 56),(R (R Z4849 u93 93) u96 96),(R (R Z7346 u16 16) u80 80)⟩⟩,⟨⟨Z158,Z1960,Z3352,(R (R Z5380 u96 96) u126 126)⟩,⟨(R u43 Z522 43),(R u107 Z2239 107),Z3758,(R Z5767 u96 96)⟩,⟨Z1021,(R u113 Z2552 113),(R (R Z4362 u86 86) u126 126),(R (R (R Z7173 u16 16) u74 74) u80 80)⟩,⟨Z1582,(R (R u120 Z2890 120) u128 128),(R Z4950 u126 126),(R (R Z7388 u16 16) u80 80)⟩⟩,⟨⟨Z186,Z2047,Z3462,(R (R Z5459 u86 86) u93 93)⟩,⟨(R (R Z613 u74 74) u80 80),(R u107 Z2275 107),Z3818,Z5823⟩,⟨Z1108,Z2626,(R Z4566 u96 96),(R (R Z7299 u16 16) u80 80)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z2999,(R (R Z5019 u96 96) u126 126),(R u113 (R u65 Z1723 65) 113)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z1847,(R u109 Z3143 109),(R Z5263 u93 93)⟩,⟨(R u87 Z334 87),(R u120 Z2087 120),Z3591,(R Z5667 u96 96)⟩,⟨(R u113 (R u65 Z875 65) 113),(R u45 (R u43 Z2395 43) 45),Z3886,(R (R Z6242 u16 16) u80 80)⟩,⟨(R Z1275 u26 26),(R u113 Z2718 113),(R Z4703 u126 126),(R (R Z7327 u16 16) u80 80)⟩⟩,⟨⟨(R u70 (R u65 Z67 65) 70),Z1886,(R u64 Z3274 64),(R Z5322 u86 86)⟩,⟨(R Z404 u80 80),(R (R Z2204 u74 74) u110 110),Z3677,(R Z5746 u93 93)⟩,⟨Z991,(R u113 Z2518 113),(R Z4248 u126 126),(R (R (R Z6769 u16 16) u80 80) u92 92)⟩,⟨Z1430,(R u120 Z2818 120),(R (R Z4866 u96 96) u126 126),(R (R Z7351 u16 16) u80 80)⟩⟩,⟨⟨Z162,(R u70 Z1976 70),Z3395,Z5392⟩,⟨(R u107 Z547 107),(R u43 Z2243 43),Z3762,(R Z5774 u96 96)⟩,⟨Z1031,(R u113 Z2556 113),Z4496,(R (R (R Z7177 u16 16) u74 74) u80 80)⟩,⟨Z1591,Z2916,(R (R Z4964 u86 86) u126 126),(R Z7645 u92 92)⟩⟩,⟨⟨Z191,Z2051,Z3467,(R (R Z5467 u86 86) u96 96)⟩,⟨(R (R (R Z617 u74 74) u80 80) u92 92),(R u45 Z2299 45),Z3837,Z5831⟩,⟨(R u87 Z1182 87),(R Z2651 u56 56),(R (R Z4582 u96 96) u126 126),(R (R Z7303 u16 16) u80 80)⟩,⟨Z1754,(R u124 (R u107 Z3035 107) 124),(R Z5034 u126 126),Z1754⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1856,(R Z3183 u30 30),(R (R Z5275 u96 96) u126 126)⟩,⟨Z353,(R u120 Z2094 120),Z3618,Z5701⟩,⟨(R u90 Z923 90),(R u109 (R u107 Z2421 107) 109),Z4028,(R (R Z6250 u16 16) u80 80)⟩,⟨(R u94 (R u90 Z1338 90) 94),Z2753,(R Z4730 u126 126),(R (R Z7332 u16 16) u80 80)⟩⟩,⟨⟨(R u1 Z89 1),Z1890,Z3319,(R (R Z5363 u93 93) u96 96)⟩,⟨Z463,(R u43 Z2218 43),Z3708,(R Z5755 u96 96)⟩,⟨Z1002,(R u49 Z2525 49),Z4296,(R (R Z6777 u16 16) u80 80)⟩,⟨(R Z1489 u30 30),(R u120 (R u87 Z2823 87) 120),Z4893,(R (R (R Z7357 u16 16) u80 80) u92 92)⟩⟩,⟨⟨Z166,Z2006,Z3413,Z5403⟩,⟨(R u107 Z557 107),(R u43 Z2249 43),Z3767,(R Z5782 u96 96)⟩,⟨(R Z1041 u92 92),(R u49 Z2576 49),(R Z4534 u93 93),(R (R (R Z7183 u16 16) u74 74) u80 80)⟩,⟨(R u87 Z1618 87),Z2952,(R (R Z5002 u93 93) u96 96),(R u87 Z1618 87)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z2058,Z3496,(R (R Z5479 u86 86) u126 126)⟩,⟨(R Z748 u16 16),(R u109 Z2323 109),Z3849,(R Z5852 u126 126)⟩,⟨(R u87 Z1197 87),(R u124 (R u120 Z2659 120) 124),Z4604,(R (R Z7308 u16 16) u80 80)⟩,⟨Z1779,(R u124 Z3080 124),(R Z5049 u126 126),Z1779⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u43 Z1789 43),(R (R u124 (R Z3103 u92 92) 124) u128 128),(R Z5206 u126 126)⟩,⟨(R u78 (R u70 Z288 70) 78),Z2076,Z3550,(R (R Z5501 u86 86) u126 126)⟩,⟨(R Z776 u77 77),(R u45 Z2332 45),Z3874,(R (R Z6108 u16 16) u80 80)⟩,⟨Z1215,(R u120 Z2673 120),(R Z4644 u126 126),(R (R Z7315 u16 16) u80 80)⟩⟩,⟨⟨(R u1 Z38 1),Z1875,Z3252,Z5293⟩,⟨(R u70 Z380 70),(R u109 (R u107 Z2139 107) 109),Z3639,(R (R (R Z5715 u93 93) u96 96) u126 126)⟩,⟨Z960,(R u49 Z2490 49),(R Z4114 u126 126),(R (R Z6288 u16 16) u80 80)⟩,⟨Z1361,(R (R Z2785 u86 86) u126 126),Z4794,(R (R Z7339 u16 16) u80 80)⟩⟩,⟨⟨(R u65 Z117 65),Z1943,Z3327,(R Z5375 u96 96)⟩,⟨(R (R Z485 u14 14) u26 26),(R u107 Z2230 107),Z3735,(R Z5762 u96 96)⟩,⟨Z1016,(R u49 Z2531 49),(R (R Z4332 u86 86) u96 96),(R (R Z7055 u16 16) u80 80)⟩,⟨Z1576,(R u120 Z2876 120),Z4932,(R (R Z7379 u16 16) u80 80)⟩⟩,⟨⟨Z179,Z2043,Z3434,(R (R Z5444 u86 86) u96 96)⟩,⟨(R Z588 u16 16),(R u107 Z2272 107),Z3799,(R Z5809 u126 126)⟩,⟨Z1096,(R u113 Z2605 113),(R Z4556 u96 96),(R (R Z7295 u16 16) u80 80)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R u124 (R u90 Z2976 90) 124),(R Z5014 u96 96),(R u49 (R u1 Z1688 1) 49)⟩⟩⟩,⟨⟨⟨(R u65 Z20 65),(R u107 Z1827 107),(R u45 Z3115 45),Z5253⟩,⟨Z307,Z2082,Z3561,(R Z5658 u93 93)⟩,⟨(R u49 (R u1 Z850 1) 49),(R u45 (R u43 Z2383 43) 45),Z3881,(R (R Z6234 u16 16) u80 80)⟩,⟨(R u120 (R u87 Z1237 87) 120),(R u113 Z2712 113),(R Z4688 u126 126),(R (R (R Z7322 u16 16) u80 80) u92 92)⟩⟩,⟨⟨(R u70 (R u65 Z62 65) 70),Z1883,(R Z3262 u128 128),Z5306⟩,⟨(R u70 Z391 70),Z2177,Z3671,(R Z5738 u93 93)⟩,⟨(R u87 Z980 87),(R u113 Z2507 113),(R Z4216 u96 96),(R (R Z6766 u16 16) u80 80)⟩,⟨Z1418,(R u120 Z2815 120),(R Z4859 u96 96),(R (R Z7347 u16 16) u80 80)⟩⟩,⟨⟨Z159,Z1964,Z3355,(R Z5381 u96 96)⟩,⟨(R u43 Z531 43),(R u107 Z2240 107),Z3759,(R Z5769 u96 96)⟩,⟨Z1025,(R u113 Z2553 113),(R (R Z4364 u86 86) u126 126),(R (R (R Z7174 u16 16) u74 74) u80 80)⟩,⟨Z1584,(R (R u120 Z2891 120) u128 128),(R Z4954 u86 86),(R (R Z7390 u16 16) u80 80)⟩⟩,⟨⟨Z188,Z2048,Z3463,(R (R Z5464 u86 86) u96 96)⟩,⟨(R (R (R Z614 u74 74) u80 80) u92 92),(R u124 (R u107 Z2276 107) 124),Z3821,(R Z5826 u126 126)⟩,⟨(R u87 Z1179 87),Z2628,(R Z4568 u96 96),(R (R Z7300 u16 16) u80 80)⟩,⟨Z1731,(R u43 Z3018 43),(R Z5020 u96 96),Z1731⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1849,(R u109 Z3145 109),(R (R Z5266 u93 93) u126 126)⟩,⟨(R u87 Z336 87),(R u120 Z2089 120),Z3613,(R (R Z5670 u96 96) u126 126)⟩,⟨(R u113 (R u65 Z876 65) 113),(R u109 (R u107 Z2409 107) 109),(R Z4010 u96 96),(R (R Z6244 u16 16) u80 80)⟩,⟨(R Z1278 u26 26),(R u113 Z2719 113),(R Z4704 u126 126),(R (R Z7328 u16 16) u80 80)⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),Z1887,(R u64 Z3280 64),(R (R Z5325 u86 86) u126 126)⟩,⟨Z406,(R (R Z2206 u74 74) u110 110),Z3680,(R (R Z5752 u93 93) u126 126)⟩,⟨Z997,(R u113 Z2521 113),Z4252,(R (R Z6772 u16 16) u80 80)⟩,⟨(R (R Z1437 u26 26) u60 60),(R u120 (R u87 Z2820 87) 120),(R Z4867 u96 96),(R (R (R Z7354 u16 16) u80 80) u92 92)⟩⟩,⟨⟨Z163,(R u70 Z1982 70),Z3397,(R Z5395 u126 126)⟩,⟨(R u107 Z548 107),(R u43 Z2244 43),Z3763,(R (R Z5777 u96 96) u126 126)⟩,⟨Z1034,(R u113 Z2557 113),(R Z4506 u126 126),(R (R (R (R Z7178 u16 16) u74 74) u80 80) u92 92)⟩,⟨(R u87 Z1615 87),(R u113 Z2924 113),(R Z4992 u96 96),(R Z7648 u92 92)⟩⟩,⟨⟨Z192,Z2053,Z3488,(R (R Z5468 u86 86) u96 96)⟩,⟨(R u45 Z634 45),(R u45 Z2301 45),Z3843,(R Z5837 u126 126)⟩,⟨(R u87 Z1184 87),(R Z2652 u60 60),(R (R Z4584 u96 96) u126 126),(R (R Z7304 u16 16) u80 80)⟩,⟨Z1755,(R u107 Z3037 107),Z5037,Z1755⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1859,Z3211,(R Z5276 u96 96)⟩,⟨Z363,(R u120 Z2095 120),Z3620,(R Z5707 u126 126)⟩,⟨(R u90 Z924 90),(R Z2457 u16 16),Z4032,(R (R Z6252 u16 16) u80 80)⟩,⟨(R u94 (R u90 Z1340 90) 94),Z2754,(R Z4732 u126 126),(R (R (R Z7333 u16 16) u80 80) u92 92)⟩⟩,⟨⟨(R u1 Z91 1),(R u45 Z1892 45),Z3323,(R Z5368 u93 93)⟩,⟨(R (R Z480 u14 14) u26 26),(R u43 Z2223 43),Z3712,(R Z5756 u96 96)⟩,⟨Z1003,(R u49 Z2527 49),(R Z4306 u126 126),Z6857⟩,⟨(R Z1490 u30 30),(R u87 Z2833 87),(R Z4896 u126 126),(R (R (R Z7360 u16 16) u80 80) u92 92)⟩⟩,⟨⟨Z167,Z2012,Z3417,(R Z5406 u126 126)⟩,⟨Z559,(R u43 Z2251 43),Z3793,(R (R Z5788 u96 96) u126 126)⟩,⟨Z1042,(R u49 Z2579 49),(R Z4536 u93 93),(R (R (R Z7184 u16 16) u74 74) u80 80)⟩,⟨(R (R Z1621 u93 93) u96 96),(R (R Z2968 u26 26) u60 60),(R Z5007 u93 93),(R (R Z1621 u93 93) u96 96)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z2060,Z3498,(R (R Z5486 u86 86) u126 126)⟩,⟨(R Z749 u16 16),(R u109 Z2325 109),Z3854,(R Z5855 u126 126)⟩,⟨(R u87 Z1198 87),(R u124 (R u120 Z2665 120) 124),(R Z4616 u126 126),(R (R Z7309 u16 16) u80 80)⟩,⟨Z1780,(R (R u124 Z3099 124) u128 128),Z5050,Z1780⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u43 Z1802 43),(R (R u124 (R Z3104 u92 92) 124) u128 128),(R (R Z5212 u86 86) u96 96)⟩,⟨(R (R u70 Z296 70) u86 86),(R u120 Z2078 120),Z3553,(R Z5502 u86 86)⟩,⟨(R u49 (R u1 Z840 1) 49),(R u45 Z2334 45),Z3875,(R (R (R Z6170 u16 16) u74 74) u80 80)⟩,⟨Z1218,(R u124 Z2674 124),Z4656,(R (R Z7318 u16 16) u80 80)⟩⟩,⟨⟨(R u1 Z39 1),Z1876,Z3255,Z5298⟩,⟨(R u70 Z382 70),Z2155,Z3653,(R (R Z5716 u93 93) u96 96)⟩,⟨(R Z962 u23 23),(R u49 Z2496 49),(R Z4116 u126 126),(R (R (R Z6748 u16 16) u74 74) u80 80)⟩,⟨Z1362,Z2787,(R (R Z4803 u86 86) u96 96),(R (R Z7341 u16 16) u80 80)⟩⟩,⟨⟨(R u65 Z118 65),Z1949,Z3328,(R Z5376 u96 96)⟩,⟨Z512,(R u107 Z2232 107),Z3737,(R Z5763 u96 96)⟩,⟨Z1018,(R u113 Z2549 113),(R Z4350 u86 86),(R (R Z7062 u16 16) u80 80)⟩,⟨Z1578,(R u120 Z2885 120),(R Z4935 u126 126),(R (R Z7381 u16 16) u80 80)⟩⟩,⟨⟨Z184,Z2044,Z3436,(R (R Z5452 u86 86) u126 126)⟩,⟨(R Z590 u16 16),(R u107 Z2273 107),Z3800,Z5810⟩,⟨Z1099,(R u113 Z2616 113),(R Z4560 u96 96),(R (R Z7296 u16 16) u80 80)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R u124 (R u90 Z2987 90) 124),(R Z5015 u96 96),(R u113 (R u65 Z1714 65) 113)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u107 Z1828 107),(R u45 Z3117 45),(R Z5256 u126 126)⟩,⟨Z309,(R u120 Z2083 120),Z3581,(R Z5663 u96 96)⟩,⟨(R u113 (R u65 Z866 65) 113),(R u45 (R u43 Z2393 43) 45),Z3883,(R (R Z6235 u16 16) u80 80)⟩,⟨(R u120 Z1246 120),(R u113 Z2713 113),(R Z4701 u126 126),(R (R Z7325 u16 16) u80 80)⟩⟩,⟨⟨(R u65 Z64 65),Z1884,(R u64 Z3267 64),(R Z5312 u126 126)⟩,⟨(R u70 Z392 70),Z2178,Z3672,(R (R Z5741 u93 93) u126 126)⟩,⟨Z986,(R u113 Z2508 113),Z4236,(R (R Z6767 u16 16) u80 80)⟩,⟨Z1419,(R u120 Z2816 120),(R Z4862 u96 96),(R (R Z7348 u16 16) u80 80)⟩⟩,⟨⟨Z160,(R Z1967 u6 6),Z3357,Z5385⟩,⟨(R u107 Z542 107),(R u107 Z2241 107),Z3760,(R (R Z5772 u96 96) u126 126)⟩,⟨Z1027,(R u113 Z2554 113),(R Z4474 u96 96),(R (R (R Z7175 u16 16) u74 74) u80 80)⟩,⟨Z1585,(R (R u120 Z2892 120) u128 128),(R (R Z4956 u86 86) u96 96),(R (R Z7393 u16 16) u80 80)⟩⟩,⟨⟨Z189,Z2049,Z3464,(R (R Z5465 u86 86) u96 96)⟩,⟨(R (R Z615 u74 74) u92 92),(R u107 Z2277 107),Z3823,Z5827⟩,⟨(R u87 Z1180 87),(R (R Z2649 u56 56) u60 60),(R Z4570 u96 96),(R (R Z7301 u16 16) u80 80)⟩,⟨Z1742,(R u124 (R u107 Z3031 107) 124),Z5024,Z1742⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1850,(R (R Z3153 u93 93) u126 126),(R Z5268 u96 96)⟩,⟨(R u87 Z346 87),(R u120 Z2091 120),Z3614,(R Z5671 u96 96)⟩,⟨Z883,(R u109 (R u107 Z2419 107) 109),(R Z4012 u96 96),(R (R Z6246 u16 16) u80 80)⟩,⟨(R Z1279 u26 26),(R u113 Z2726 113),Z4706,(R (R Z7329 u16 16) u80 80)⟩⟩,⟨⟨(R u65 Z71 65),Z1888,Z3317,(R Z5326 u86 86)⟩,⟨(R u1 Z414 1),(R u43 Z2214 43),Z3684,(R Z5753 u96 96)⟩,⟨Z998,Z2522,(R Z4274 u96 96),(R (R Z6773 u16 16) u80 80)⟩,⟨Z1477,(R u120 Z2821 120),Z4889,(R (R (R Z7355 u16 16) u80 80) u92 92)⟩⟩,⟨⟨Z164,Z1997,Z3399,Z5398⟩,⟨(R u107 Z551 107),(R u43 Z2246 43),Z3764,(R Z5778 u96 96)⟩,⟨(R Z1037 u92 92),(R u113 Z2558 113),(R (R Z4514 u93 93) u96 96),(R (R (R Z7181 u16 16) u74 74) u80 80)⟩,⟨(R u87 Z1616 87),(R u113 Z2937 113),Z4997,(R Z7743 u92 92)⟩⟩,⟨⟨Z193,Z2054,Z3493,(R (R (R Z5471 u86 86) u96 96) u126 126)⟩,⟨(R Z746 u16 16),(R u45 Z2310 45),Z3847,(R Z5845 u126 126)⟩,⟨(R u87 Z1191 87),(R (R Z2653 u56 56) u60 60),(R Z4586 u96 96),(R (R Z7305 u16 16) u80 80)⟩,⟨Z1756,(R u107 Z3042 107),Z5042,Z1756⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1862,(R u64 Z3220 64),Z5280⟩,⟨(R (R Z375 u6 6) u16 16),Z2097,Z3632,(R (R Z5708 u93 93) u96 96)⟩,⟨(R Z932 u86 86),(R (R Z2482 u110 110) u128 128),(R Z4044 u126 126),(R (R Z6266 u16 16) u80 80)⟩,⟨(R u94 (R u90 Z1351 90) 94),(R Z2755 u56 56),(R Z4741 u96 96),(R (R Z7336 u16 16) u80 80)⟩⟩,⟨⟨(R u1 Z100 1),(R u109 Z1918 109),Z3324,(R (R Z5371 u93 93) u126 126)⟩,⟨(R (R Z482 u14 14) u26 26),(R u43 Z2225 43),Z3716,(R (R Z5759 u96 96) u126 126)⟩,⟨Z1004,(R u49 Z2528 49),(R (R Z4329 u86 86) u96 96),(R (R (R Z7037 u16 16) u74 74) u80 80)⟩,⟨Z1572,(R u120 Z2869 120),Z4897,(R (R Z7370 u16 16) u80 80)⟩⟩,⟨⟨Z172,Z2015,Z3418,(R Z5410 u126 126)⟩,⟨Z565,(R u107 Z2269 107),Z3794,Z5791⟩,⟨Z1050,(R u49 Z2588 49),(R (R Z4546 u93 93) u126 126),(R (R (R Z7186 u16 16) u74 74) u80 80)⟩,⟨(R u64 Z1632 64),(R (R Z2970 u26 26) u60 60),(R (R Z5010 u93 93) u126 126),(R u64 Z1632 64)⟩⟩,⟨⟨(R u65 Z239 65),Z2062,Z3505,(R (R Z5492 u86 86) u126 126)⟩,⟨Z750,(R (R u109 (R Z2328 u77 77) 109) u110 110),Z3861,Z5856⟩,⟨Z1201,(R u124 Z2669 124),Z4626,(R (R (R Z7310 u16 16) u80 80) u92 92)⟩,⟨Z1781,(R (R u124 (R Z3100 u92 92) 124) u128 128),(R Z5056 u126 126),Z1781⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u107 Z1815 107),Z3105,(R Z5217 u86 86)⟩,⟨Z300,Z2079,Z3555,(R (R Z5508 u86 86) u126 126)⟩,⟨(R u49 (R u1 Z846 1) 49),(R u45 Z2335 45),Z3878,(R (R (R Z6172 u16 16) u74 74) u80 80)⟩,⟨(R (R Z1223 u23 23) u56 56),(R u49 Z2688 49),(R Z4668 u126 126),(R (R Z7320 u16 16) u80 80)⟩⟩,⟨⟨(R u1 Z43 1),Z1879,(R Z3258 u128 128),(R Z5301 u126 126)⟩,⟨(R u70 Z383 70),Z2175,Z3654,(R Z5720 u93 93)⟩,⟨(R u87 Z967 87),(R u49 Z2505 49),Z4120,(R (R Z6764 u16 16) u80 80)⟩,⟨(R Z1410 u92 92),(R (R Z2809 u23 23) u56 56),(R Z4839 u96 96),(R (R (R Z7343 u16 16) u80 80) u92 92)⟩⟩,⟨⟨Z141,Z1955,Z3351,(R Z5377 u96 96)⟩,⟨(R u43 Z519 43),(R u107 Z2238 107),Z3756,(R (R Z5766 u96 96) u126 126)⟩,⟨Z1019,(R u113 Z2551 113),(R Z4352 u86 86),(R (R Z7066 u16 16) u80 80)⟩,⟨Z1579,(R (R u120 Z2888 120) u128 128),Z4947,(R (R Z7386 u16 16) u80 80)⟩⟩,⟨⟨Z185,Z2046,Z3460,(R (R (R Z5454 u86 86) u93 93) u96 96)⟩,⟨(R (R (R Z612 u74 74) u80 80) u92 92),(R u124 (R u107 Z2274 107) 124),Z3811,(R Z5816 u126 126)⟩,⟨Z1102,(R u113 Z2617 113),(R Z4564 u96 96),(R (R (R Z7297 u16 16) u80 80) u92 92)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R u124 (R u90 Z2988 90) 124),(R Z5016 u96 96),(R u113 (R u65 Z1720 65) 113)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1837,(R u45 Z3121 45),(R (R Z5258 u93 93) u96 96)⟩,⟨Z331,(R u120 Z2085 120),Z3585,(R Z5666 u96 96)⟩,⟨(R u113 (R u65 Z872 65) 113),(R u45 (R u43 Z2394 43) 45),Z3885,(R (R Z6236 u16 16) u80 80)⟩,⟨Z1254,(R u113 Z2714 113),(R Z4702 u126 126),(R (R Z7326 u16 16) u80 80)⟩⟩,⟨⟨(R u65 Z65 65),Z1885,(R u64 Z3268 64),(R (R Z5317 u86 86) u96 96)⟩,⟨(R u70 Z395 70),(R (R Z2203 u74 74) u110 110),Z3675,(R (R Z5745 u93 93) u126 126)⟩,⟨Z989,(R u113 Z2509 113),(R Z4246 u126 126),(R (R Z6768 u16 16) u80 80)⟩,⟨Z1421,(R u120 (R u87 Z2817 87) 120),(R Z4863 u96 96),(R (R Z7349 u16 16) u80 80)⟩⟩,⟨⟨Z161,(R Z1969 u6 6),Z3359,(R Z5388 u126 126)⟩,⟨(R u107 Z545 107),Z2242,Z3761,(R Z5773 u96 96)⟩,⟨Z1028,(R u113 Z2555 113),(R Z4476 u96 96),(R (R (R Z7176 u16 16) u74 74) u80 80)⟩,⟨Z1588,(R u49 Z2902 49),(R Z4961 u86 86),(R (R Z7395 u16 16) u80 80)⟩⟩,⟨⟨Z190,Z2050,Z3465,(R (R Z5466 u86 86) u96 96)⟩,⟨(R (R Z616 u80 80) u92 92),(R u124 (R u107 Z2278 107) 124),Z3830,(R Z5830 u126 126)⟩,⟨(R u87 Z1181 87),(R (R Z2650 u56 56) u60 60),(R Z4572 u96 96),(R (R Z7302 u16 16) u80 80)⟩,⟨Z1746,(R u124 (R u107 Z3033 107) 124),Z5031,Z1746⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1853,(R u64 Z3169 64),(R Z5272 u96 96)⟩,⟨Z348,(R u120 Z2092 120),Z3616,(R Z5700 u126 126)⟩,⟨(R Z907 u26 26),(R u109 (R u107 Z2420 107) 109),Z4026,(R (R Z6248 u16 16) u80 80)⟩,⟨(R Z1306 u93 93),Z2734,Z4708,(R (R Z7330 u16 16) u80 80)⟩⟩,⟨⟨Z88,Z1889,Z3318,Z5358⟩,⟨(R u65 Z446 65),(R u43 Z2216 43),Z3707,(R Z5754 u96 96)⟩,⟨Z999,(R u49 Z2523 49),(R Z4276 u96 96),(R (R Z6774 u16 16) u80 80)⟩,⟨Z1480,(R u120 (R u87 Z2822 87) 120),(R Z4892 u126 126),(R (R (R Z7356 u16 16) u80 80) u92 92)⟩⟩,⟨⟨Z165,Z2002,Z3412,(R Z5401 u126 126)⟩,⟨(R u107 Z556 107),(R u43 Z2247 43),Z3765,(R (R Z5781 u96 96) u126 126)⟩,⟨(R Z1039 u92 92),Z2575,(R (R Z4516 u93 93) u96 96),(R (R (R Z7182 u16 16) u74 74) u80 80)⟩,⟨Z1617,Z2946,(R Z5000 u126 126),Z7797⟩⟩,⟨⟨(R u1 Z206 1),Z2056,Z3495,(R (R Z5472 u86 86) u96 96)⟩,⟨(R Z747 u16 16),(R u45 Z2312 45),Z3848,Z5846⟩,⟨(R u87 Z1194 87),(R (R Z2654 u56 56) u60 60),(R Z4588 u96 96),(R (R Z7307 u16 16) u80 80)⟩,⟨Z1778,(R u107 Z3044 107),(R Z5045 u126 126),Z1778⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z1863,Z3229,(R Z5283 u126 126)⟩,⟨(R Z378 u16 16),(R u45 (R u43 Z2103 43) 45),Z3633,(R (R Z5709 u93 93) u96 96)⟩,⟨(R Z958 u23 23),(R (R (R Z2484 u80 80) u110 110) u128 128),(R Z4084 u96 96),(R (R Z6268 u16 16) u80 80)⟩,⟨(R (R u90 (R Z1357 u74 74) 90) u92 92),(R u120 Z2763 120),Z4779,(R (R Z7337 u16 16) u80 80)⟩⟩,⟨⟨(R u65 Z115 65),(R u109 Z1924 109),Z3325,(R Z5373 u96 96)⟩,⟨(R Z483 u26 26),(R u107 Z2228 107),Z3719,(R Z5760 u96 96)⟩,⟨Z1005,(R u49 Z2529 49),(R (R Z4330 u86 86) u96 96),(R (R Z7053 u16 16) u80 80)⟩,⟨Z1573,(R u120 Z2872 120),(R Z4903 u126 126),(R (R Z7375 u16 16) u80 80)⟩⟩,⟨⟨Z175,Z2017,Z3420,Z5411⟩,⟨Z579,(R u107 Z2270 107),Z3795,(R Z5794 u126 126)⟩,⟨(R Z1068 u23 23),(R u113 Z2603 113),(R (R Z4548 u93 93) u126 126),(R (R Z7293 u16 16) u80 80)⟩,⟨(R u64 Z1643 64),(R Z2971 u26 26),(R Z5012 u96 96),(R u64 Z1643 64)⟩⟩,⟨⟨(R u78 (R u70 Z275 70) 78),Z2064,Z3506,(R Z5494 u86 86)⟩,⟨(R (R Z772 u77 77) u80 80),(R u45 Z2330 45),Z3866,(R Z5862 u126 126)⟩,⟨Z1212,(R u124 (R u120 Z2671 120) 124),Z4628,(R (R Z7313 u16 16) u80 80)⟩,⟨Z1782,(R (R u124 (R Z3101 u92 92) 124) u128 128),(R Z5198 u96 96),Z1782⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p12893 ok12893)
