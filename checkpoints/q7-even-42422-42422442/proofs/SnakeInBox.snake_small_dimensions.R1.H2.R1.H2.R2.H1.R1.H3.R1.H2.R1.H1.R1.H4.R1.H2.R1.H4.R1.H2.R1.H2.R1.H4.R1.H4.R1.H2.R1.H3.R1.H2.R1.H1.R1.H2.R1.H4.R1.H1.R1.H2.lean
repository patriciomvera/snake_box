import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s37959 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424537) (lf 7010510423617259749390) (lf 57349)) (node (lf 8191210140627843072142) (lf 878301994572759086) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 103916332548268) (lf 819754091852234780) (lf 103916332548268) (lf 103916332548268)) (node (lf 6241820749) (lf 1117009269242888264) (lf 6241820749) (lf 6241820749))) (node (node (lf 40134926082057) (lf 3506497) (lf 765703206855852070) (lf 40134926082057)) (node (lf 10920940888539839889416) (lf 17047683235) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 13893165191) (lf 7527109338470707314718) (lf 13893165191) (lf 13893165191)) (node (lf 16443547845) (lf 116011094360078) (lf 16443547845) (lf 16443547845))) (node (node (lf 81605370723237347941498886) (lf 3252619) (lf 1098981674178215972) (lf 81605370723237347941498886)) (node (lf 11142328850567594852366) (lf 136352864206864) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8707800064226900869260) (lf 7379481350381815316524) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906676941) (lf 116011631607876) (lf 15906676941) (lf 15906676941))) (node (node (lf 10671562903) (lf 100066497314844) (lf 1071971073140834384) (lf 10671562903)) (node (lf 134702322573477) (lf 1008905282778464280) (lf 134702322573477) (lf 134702322573477)) (node (lf 9003002017000365523092) (lf 1008906384169156660) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577781943) (lf 8707800026287440527368) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1204363) (lf 3195173) (lf 1098981672701820942) (lf 1204363)) (node (lf 1351717) (lf 900827140072210486) (lf 1351717) (lf 1351717)) (node (lf 105015911309487) (lf 123157785034780) (lf 105015911309487) (lf 105015911309487)) (node (lf 123709890896033) (lf 136354475917390) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 900812294652502150) (lf 3375437) (lf 1071950180540858410) (lf 900812294652502150)) (node (lf 90067113590792198824411146) (lf 109955994845200) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 128107132035271) (lf 1008922875367424030) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040911015) (lf 122606687879206) (lf 16040911015) (lf 16040911015))) (node (node (lf 1224988445433233416) (lf 107214061027344) (lf 846774597889441834) (lf 1224988445433233416)) (node (lf 131403384971407) (lf 711652306021744664) (lf 131403384971407) (lf 131403384971407)) (node (lf 113813078204559) (lf 1008916279237083180) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040714415) (lf 1071986468652433516) (lf 16040714415) (lf 16040714415))) (node (node (lf 10330573028832560988180) (lf 17047248924) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 93694038668630720082395158) (lf 1008916277894905880) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1728711) (lf 1117009267900710964) (lf 1728711) (lf 1728711)) (node (lf 958573) (lf 801728703997820940) (lf 958573) (lf 958573)))) (node (node (node (lf 4630814725) (lf 3309867) (lf 1098966279941685268) (lf 4630814725)) (node (lf 8412526040113556504708) (lf 139651064479802) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 516153) (lf 139652204494876) (lf 516153) (lf 516153)) (node (lf 1892581) (lf 122608164077576) (lf 1892581) (lf 1892581))) (node (node (lf 7453250302387237781643) (lf 3490133) (lf 114361827065936) (lf 7453250302387237781643)) (node (lf 59926403964965) (lf 954855485616750608) (lf 59926403964965) (lf 59926403964965)) (node (lf 8560262142083443753096) (lf 7379481348182792060968) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16712016101) (lf 1004396186532397094) (lf 16712016101) (lf 16712016101))) (node (node (lf 46730922074131) (lf 17046200336) (lf 1098976173398360114) (lf 46730922074131)) (node (lf 92487031319406406334308386) (lf 7822131139562495524888) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 14027448525) (lf 7379508373079091216430) (lf 14027448525) (lf 14027448525)) (node (lf 7852679219) (lf 801728703729385480) (lf 7852679219) (lf 7852679219))) (node (node (lf 972865490711117960) (lf 954852741804097566) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 3825655849) (lf 139654620971032) (lf 3825655849) (lf 3825655849)) (node (lf 16711885013) (lf 1144026467752575030) (lf 16711885013) (lf 16711885013)) (node (lf 3285391) (lf 7010528436916257636364) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9597689991) (lf 3408183) (lf 936852086518841364) (lf 9597689991)) (node (lf 6715398561535624495238) (lf 954876383787122766) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 125908377247941) (lf 6862972508620426952734) (lf 125908377247941) (lf 125908377247941)) (node (lf 7852597349) (lf 103363488931852) (lf 7852597349) (lf 7852597349))) (node (node (lf 94567463469188) (lf 3309929) (lf 846768000416923684) (lf 94567463469188)) (node (lf 15906349229) (lf 954862082686615568) (lf 15906349229) (lf 15906349229)) (node (lf 59928820162573) (lf 1117002670025539624) (lf 59928820162573) (lf 59928820162573)) (node (lf 16846266603) (lf 1098994318964588586) (lf 16846266603) (lf 16846266603))) (node (node (lf 117110136283269) (lf 954852741401444376) (lf 1062977062656868408) (lf 117110136283269)) (node (lf 31339638579237) (lf 1008900884731887640) (lf 31339638579237) (lf 31339638579237)) (node (lf 1728659) (lf 1117004869451481134) (lf 1728659) (lf 1728659)) (node (lf 1117027414004498644) (lf 846774595607740424) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 1279072873654468628) (lf 123158389915688) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 105016045559979) (lf 900812289282998300) (lf 105016045559979) (lf 105016045559979)) (node (lf 104576584825608356753915930) (lf 1144026468021010490) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3211535) (lf 1098981672567603212) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 155655) (lf 3391773) (lf 7674611224670521081870) (lf 155655)) (node (lf 123156108132504) (lf 954858789453594670) (lf 123156108132504) (lf 123156108132504)) (node (lf 12685050028) (lf 927840484519739420) (lf 12685050028) (lf 12685050028)) (node (lf 6241755165) (lf 139654621364296) (lf 6241755165) (lf 6241755165))) (node (node (lf 79791760605869319544422404) (lf 3195205) (lf 936839992696242214) (lf 79791760605869319544422404)) (node (lf 15637749927) (lf 810731499300257808) (lf 15637749927) (lf 15637749927)) (node (lf 40136939708425) (lf 1116994972772941854) (lf 40136939708425) (lf 40136939708425)) (node (lf 1892455) (lf 950350790772703252) (lf 1892455) (lf 1892455))) (node (node (lf 113810124955783) (lf 3375485) (lf 846774597621006374) (lf 113810124955783)) (node (lf 11745452175) (lf 123158993141776) (lf 11745452175) (lf 11745452175)) (node (lf 1695823) (lf 1008901985585709100) (lf 1695823) (lf 1695823)) (node (lf 1957999) (lf 129757338894444) (lf 1957999) (lf 1957999))) (node (node (lf 12282159251) (lf 109962102112284) (lf 1071986466303623276) (lf 12282159251)) (node (lf 134702859460757) (lf 7527091320773662916632) (lf 134702859460757) (lf 134702859460757)) (node (lf 729111) (lf 1116994974249336884) (lf 729111) (lf 729111)) (node (lf 136905708437720) (lf 720654015100207116) (lf 136905708437720) (lf 136905708437720)))) (node (node (node (lf 1597587) (lf 3326245) (lf 9002866869972572291086) (lf 1597587)) (node (lf 88255274378863047984037892) (lf 954870335600754742) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 140200551866543) (lf 123158724673564) (lf 140200551866543) (lf 140200551866543)) (node (lf 1013431976714764448) (lf 139653010849876) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 2885787659) (lf 3490125) (lf 936846589766008882) (lf 2885787659)) (node (lf 90068884532267569981440010) (lf 15032614928) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 114912455598217) (lf 139653010407454) (lf 114912455598217) (lf 114912455598217)) (node (lf 1908841) (lf 14161510560) (lf 1908841) (lf 1908841))) (node (node (lf 1225023080250834952) (lf 109964249595920) (lf 1062942977796014122) (lf 1225023080250834952)) (node (lf 1433773) (lf 837753097467166744) (lf 1433773) (lf 1433773)) (node (lf 8191291231262545068174) (lf 1144026467081486380) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9372022478413690945710) (lf 630578718380752904) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 88520954929301) (lf 810737553727979550) (lf 88520954929301) (lf 88520954929301)) (node (lf 105015642841255) (lf 1008918476918194200) (lf 105015642841255) (lf 105015642841255)) (node (lf 2023647) (lf 139654621200436) (lf 2023647) (lf 2023647)) (node (lf 140204310388927) (lf 936836692819181580) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 13221568645) (lf 3457327) (lf 9002749779680795328532) (lf 13221568645)) (node (lf 88858040197222780681601030) (lf 136352865214536) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1614019) (lf 6346436652957855711262) (lf 1614019) (lf 1614019)) (node (lf 1876131) (lf 1004380791624548364) (lf 1876131) (lf 1876131))) (node (node (lf 42333143932939) (lf 3490135) (lf 134153036365940) (lf 42333143932939)) (node (lf 11611234469) (lf 783720896249823248) (lf 11611234469) (lf 11611234469)) (node (lf 99740291179273090748661770) (lf 6715425583125804515368) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 136904835899561) (lf 1062972118746890278) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 46731190542357) (lf 734173610880778264) (lf 1071960077353467954) (lf 46731190542357)) (node (lf 100617462112403) (lf 6346436649659320827928) (lf 100617462112403) (lf 100617462112403)) (node (lf 123709085556937) (lf 1144013273075974190) (lf 123709085556937) (lf 123709085556937)) (node (lf 9224480056519836713138) (lf 936836692550746120) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1946378251) (lf 136352529367070) (lf 1946378251) (lf 1946378251)) (node (lf 3825639449) (lf 819741997224149020) (lf 3825639449) (lf 3825639449)) (node (lf 15101272217) (lf 1144027567264219190) (lf 15101272217) (lf 15101272217)) (node (lf 3350935) (lf 855760899175546892) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10134610055) (lf 3277113) (lf 747687708834709540) (lf 10134610055)) (node (lf 8486322024707295297670) (lf 123159530725460) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8412634141899923931268) (lf 1144009973467299870) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315693637) (lf 1004407179904008204) (lf 7315693637) (lf 7315693637))) (node (node (lf 918828891447050372) (lf 3309933) (lf 801730897383931940) (lf 918828891447050372)) (node (lf 8707709974640019669132) (lf 954863182198259728) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100344827939109294114947084) (lf 1144026466813050920) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040943819) (lf 1044951123972915250) (lf 16040943819) (lf 16040943819))) (node (node (lf 7822230218758660702340) (lf 123158389784600) (lf 936853188714823742) (lf 7822230218758660702340)) (node (lf 64324987412517) (lf 6862972505321892069400) (lf 64324987412517) (lf 64324987412517)) (node (lf 102762089264516544363790356) (lf 1144027566727348270) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1117027413064843444) (lf 936823494652919816) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 1302559) (lf 900814494413422636) (lf 1302559) (lf 1302559)) (node (lf 105015911276715) (lf 139649251344412) (lf 105015911276715) (lf 105015911276715)) (node (lf 2056413) (lf 1008922877246472250) (lf 2056413) (lf 2056413)) (node (lf 3375377) (lf 8707800028486463782924) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1138821) (lf 3522845) (lf 855761998687174670) (lf 1138821)) (node (lf 303139) (lf 123157383241780) (lf 303139) (lf 303139)) (node (lf 4228341791) (lf 918834384642424860) (lf 4228341791) (lf 4228341791)) (node (lf 14832804045) (lf 1008922878454431820) (lf 14832804045) (lf 14832804045))) (node (node (lf 110511187370119) (lf 3342661) (lf 801734202898137130) (lf 110511187370119)) (node (lf 128104447385737) (lf 136349642588176) (lf 128104447385737) (lf 128104447385737)) (node (lf 57729259970569) (lf 7600977379558972555294) (lf 57729259970569) (lf 57729259970569)) (node (lf 7986798631) (lf 950367283447365652) (lf 7986798631) (lf 7986798631))) (node (node (lf 927837190347636870) (lf 3383707) (lf 855787294433984550) (lf 927837190347636870)) (node (lf 16040452263) (lf 136353266909200) (lf 16040452263) (lf 16040452263)) (node (lf 100949364644900102929465414) (lf 1008905284120641580) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 17114718443) (lf 134153036005471) (lf 17114718443) (lf 17114718443))) (node (node (lf 6715326495144419672198) (lf 113260637044764) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1098981675319574676) (lf 1144014371111223320) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 581655) (lf 7822338320538517733428) (lf 581655) (lf 581655)) (node (lf 2056315) (lf 7674485122781442850828) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1409359877) (lf 3260711) (lf 765699907515662356) (lf 1409359877)) (node (lf 125906229469349) (lf 900827140340645946) (lf 125906229469349) (lf 125906229469349)) (node (lf 140200551833759) (lf 954875276826345500) (lf 140200551833759) (lf 140200551833759)) (node (lf 876645) (lf 630578720192692232) (lf 876645) (lf 876645))) (node (node (lf 10403029131) (lf 3457359) (lf 12617777208) (lf 10403029131)) (node (lf 129205167022219) (lf 954849988058529808) (lf 129205167022219) (lf 129205167022219)) (node (lf 119311039013001) (lf 6862963506918730334248) (lf 119311039013001) (lf 119311039013001)) (node (lf 13282128667113555558440) (lf 127558315409512) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 82814444134824463330082835) (lf 116561319460880) (lf 1044938479052324906) (lf 82814444134824463330082835)) (node (lf 1466419) (lf 123155503087640) (lf 1466419) (lf 1466419)) (node (lf 1712209) (lf 1008922876306948140) (lf 1712209) (lf 1712209)) (node (lf 1958121) (lf 846754804398145544) (lf 1958121) (lf 1958121))) (node (node (lf 119307817394325) (lf 837759151492251678) (lf 119307817394325) (lf 119307817394325)) (node (lf 855784546461073558) (lf 1008919576429838360) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 2023575) (lf 1144016572147777590) (lf 2023575) (lf 2023575)) (node (lf 1148553160883421374) (lf 1098966279404814348) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 11074183301) (lf 3227955) (lf 846774596413046804) (lf 11074183301)) (node (lf 88859811120685952352403462) (lf 954875284275494988) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 46734412161093) (lf 1008898686111252510) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990891) (lf 122606285062156) (lf 1990891) (lf 1990891))) (node (node (lf 42334217707533) (lf 3539291) (lf 1098986071956291652) (lf 42334217707533)) (node (lf 95119232770189) (lf 139649519812624) (lf 95119232770189) (lf 95119232770189)) (node (lf 15772278987) (lf 1116992774420742184) (lf 15772278987) (lf 15772278987)) (node (lf 136904835670185) (lf 122608164356138) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 83418980840614172431630340) (lf 819744752580083736) (lf 107764756545592) (lf 83418980840614172431630340)) (node (lf 102816619585683) (lf 7379454317788934766616) (lf 102816619585683) (lf 102816619585683)) (node (lf 1008921229322191048) (lf 1116992774823395374) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 13724904574675183108148) (lf 1098966279136378888) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 10671579283) (lf 878296496611885096) (lf 10671579283) (lf 10671579283)) (node (lf 1531963) (lf 954849988058529820) (lf 1531963) (lf 1531963)) (node (lf 761939) (lf 136354475720758) (lf 761939) (lf 761939)) (node (lf 3178761) (lf 1071933684510556172) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13356032135) (lf 3473723) (lf 103365100175396) (lf 13356032135)) (node (lf 57727112241189) (lf 16644833315) (lf 57727112241189) (lf 57727112241189)) (node (lf 5302198343) (lf 1008905283181117470) (lf 5302198343) (lf 5302198343)) (node (lf 6778560549) (lf 1044957718492545036) (lf 6778560549) (lf 6778560549))) (node (node (lf 43431850270727) (lf 3244399) (lf 1062939679261130788) (lf 43431850270727)) (node (lf 61026049810471) (lf 918836583665713168) (lf 61026049810471) (lf 61026049810471)) (node (lf 130306155323589) (lf 1117009267095404584) (lf 130306155323589) (lf 130306155323589)) (node (lf 9224444023324234301610) (lf 12617244728) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1677910035) (lf 139651064201240) (lf 1098982775300456510) (lf 1677910035)) (node (lf 64325255864341) (lf 1008901984243531800) (lf 64325255864341) (lf 64325255864341)) (node (lf 134704738771093) (lf 136354475655214) (lf 134704738771093) (lf 134704738771093)) (node (lf 16712130803) (lf 936852085713534984) (lf 16712130803) (lf 16712130803))) (node (node (lf 10551960982613777367054) (lf 927836092177694764) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 7010609527555859234970) (lf 139649519812636) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1728715) (lf 139653010636858) (lf 1728715) (lf 1728715)) (node (lf 3490065) (lf 747685508603494414) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1138823) (lf 3473695) (lf 936852086116188174) (lf 1138823)) (node (lf 1351843) (lf 136352529547316) (lf 1351843) (lf 1351843)) (node (lf 34638576148527) (lf 136351656099868) (lf 34638576148527) (lf 34638576148527)) (node (lf 1843423) (lf 139653010784332) (lf 1843423) (lf 1843423))) (node (node (lf 756688309476966532) (lf 3424585) (lf 882798996190953514) (lf 756688309476966532)) (node (lf 32438747504683) (lf 95660598853648) (lf 32438747504683) (lf 32438747504683)) (node (lf 99135754527527676485877768) (lf 7822347315643144585246) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638257863) (lf 90170691575844) (lf 15638257863) (lf 15638257863))) (node (node (lf 9346855575561) (lf 13086457872) (lf 1062952877293404198) (lf 9346855575561)) (node (lf 105015105904807) (lf 139652204494864) (lf 105015105904807) (lf 105015105904807)) (node (lf 100949364644899552838074382) (lf 1008906383632285740) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16040911055) (lf 1062965523690389572) (lf 16040911055) (lf 16040911055))) (node (node (lf 31337759285257) (lf 15033720860) (lf 31337759285257) (lf 31337759285257)) (node (lf 34638441930803) (lf 1116994972370288664) (lf 34638441930803) (lf 34638441930803)) (node (lf 1827033) (lf 1008919578308886580) (lf 1827033) (lf 1827033)) (node (lf 17114816699) (lf 7231790286609372577804) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 2483134469) (lf 3162411) (lf 882793497827508244) (lf 2483134469)) (node (lf 6641602578041397330052) (lf 123157785894970) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1144019321196298398) (lf 123159127375900) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 942183) (lf 950352988990685192) (lf 942183) (lf 942183))) (node (node (lf 11476787339) (lf 3375445) (lf 129753110380600) (lf 11476787339)) (node (lf 8633913990596238000266) (lf 783718697226534928) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 7969930299079227113608) (lf 7822194198753371848744) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15638257865) (lf 116011094540324) (lf 15638257865) (lf 15638257865))) (node (node (lf 12013723795) (lf 16643547152) (lf 8707718980185845383210) (lf 12013723795)) (node (lf 32439284424723) (lf 6641539518842936737816) (lf 32439284424723) (lf 32439284424723)) (node (lf 44535388905489) (lf 139653010522156) (lf 44535388905489) (lf 44535388905489)) (node (lf 1941713) (lf 7674512142180183867400) (lf 1941713) (lf 1941713))) (node (node (lf 7969714099905612644488) (lf 918823944785068062) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1107989974220062870) (lf 1117009266021662744) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 5973385241) (lf 1144024268729286710) (lf 5973385241) (lf 5973385241)) (node (lf 3195139) (lf 747674507715854348) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1006706695) (lf 3391797) (lf 855765297222058004) (lf 1006706695)) (node (lf 127005875314855) (lf 139651667558435) (lf 127005875314855) (lf 127005875314855)) (node (lf 97926681115941660810297348) (lf 1116987276191432734) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990819) (lf 950357387305697292) (lf 1990819) (lf 1990819))) (node (node (lf 81000834017446539126980612) (lf 3195235) (lf 1099005863165591656) (lf 81000834017446539126980612)) (node (lf 12684992677) (lf 123156979630096) (lf 12684992677) (lf 12684992677)) (node (lf 44535388921869) (lf 1144016571208253480) (lf 44535388921869) (lf 44535388921869)) (node (lf 7315742763) (lf 1044951123436044330) (lf 7315742763) (lf 7315742763))) (node (node (lf 117110136283283) (lf 918823944382414872) (lf 130854501072952) (lf 117110136283283)) (node (lf 8929043885775664726162) (lf 1116985076765491224) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 679955) (lf 1116994973846683694) (lf 679955) (lf 679955)) (node (lf 136905641205973) (lf 7674593206973476683784) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 12550627467) (lf 878304193193394216) (lf 12550627467) (lf 12550627467)) (node (lf 11585104751532957909034) (lf 774711497837576220) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 778267) (lf 1117002671233499194) (lf 778267) (lf 778267)) (node (lf 3195149) (lf 936852085981970444) (lf 3195149) (lf 3195149)))) (node (node (node (lf 40133852209159) (lf 3375425) (lf 1044925284241702948) (lf 40133852209159)) (node (lf 31338833158153) (lf 17047486499) (lf 31338833158153) (lf 31338833158153)) (node (lf 13893181639) (lf 1008906382692761630) (lf 13893181639) (lf 13893181639)) (node (lf 15638241445) (lf 1098994316951322636) (lf 15638241445) (lf 15638241445))) (node (node (lf 43432789794823) (lf 3482023) (lf 936852087592583204) (lf 43432789794823)) (node (lf 34637770711055) (lf 139650459451408) (lf 34637770711055) (lf 34637770711055)) (node (lf 121509793800333) (lf 139654621102120) (lf 121509793800333) (lf 121509793800333)) (node (lf 7315497005) (lf 116011630624824) (lf 7315497005) (lf 7315497005))) (node (node (lf 2080563207) (lf 94568939094044) (lf 1071964476071067716) (lf 2080563207)) (node (lf 103915996995749) (lf 7379508360984463310872) (lf 103915996995749) (lf 103915996995749)) (node (lf 9003002018649834406084) (lf 7379517383576880857140) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 17114783987) (lf 1098981672299167752) (lf 17114783987) (lf 17114783987))) (node (node (lf 105014166282383) (lf 123156846370860) (lf 105014166282383) (lf 105014166282383)) (node (lf 9224218816401005428890) (lf 927837185984806940) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1663131) (lf 1144026468960534600) (lf 1663131) (lf 1663131)) (node (lf 3277077) (lf 1098966279539032078) (lf 3277077) (lf 3277077)))))) (node (node (node (node (node (lf 90117) (lf 3473689) (lf 7674593210272011567118) (lf 90117)) (node (lf 8191210140077751713934) (lf 837765199141748782) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12685099188) (lf 837768490630152220) (lf 12685099188) (lf 12685099188)) (node (lf 761941) (lf 1144030867007111240) (lf 761941) (lf 761941))) (node (node (lf 79790579942186610048679940) (lf 3522881) (lf 801732003874881574) (lf 79790579942186610048679940)) (node (lf 11342766245) (lf 17047683267) (lf 11342766245) (lf 11342766245)) (node (lf 8486430125394151096454) (lf 7600896314765679738910) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16443547813) (lf 122608164126734) (lf 16443547813) (lf 16443547813))) (node (node (lf 96217938911371) (lf 3449251) (lf 8707718976887310499876) (lf 96217938911371)) (node (lf 11142328850567594819598) (lf 139651399090192) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8707854109071898132620) (lf 7527055302971760164908) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906676909) (lf 116012436914256) (lf 15906676909) (lf 15906676909))) (node (node (lf 10268893319) (lf 107214597963804) (lf 1098992670905106512) (lf 10268893319)) (node (lf 134702322573461) (lf 1116991673835356184) (lf 134702322573461) (lf 134702322573461)) (node (lf 729171) (lf 1116992775226048564) (lf 729171) (lf 729171)) (node (lf 9372063017957968363702) (lf 8781587002582412951560) (lf 9372063017957968363702) (lf 9372063017957968363702)))) (node (node (node (lf 1335435) (lf 3227941) (lf 7231979438893234110478) (lf 1335435)) (node (lf 24741763391493) (lf 918841538581725238) (lf 24741763391493) (lf 24741763391493)) (node (lf 105015911309471) (lf 136351924568092) (lf 105015911309471) (lf 105015911309471)) (node (lf 123709622460577) (lf 139653010800718) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 900812294652502148) (lf 3391821) (lf 1098971778305130538) (lf 900812294652502148)) (node (lf 90068884532267570048622626) (lf 112155286536208) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 114912455614601) (lf 1117009266424315934) (lf 114912455614601) (lf 114912455614601)) (node (lf 16577781927) (lf 116009886548010) (lf 16577781927) (lf 16577781927))) (node (node (lf 10035389073414974177288) (lf 98966985670672) (lf 103365501976618) (lf 10035389073414974177288)) (node (lf 131403384938639) (lf 756688302966538264) (lf 131403384938639) (lf 131403384938639)) (node (lf 131405532717199) (lf 1117002670293975084) (lf 131405532717199) (lf 131405532717199)) (node (lf 140203773485231) (lf 1099008065611399276) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 84628054252196339615170568) (lf 756694358199435294) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 93696104730989123407855654) (lf 1117002668951797784) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 2023635) (lf 1144030865664933940) (lf 2023635) (lf 2023635)) (node (lf 1711434936395595868) (lf 87970325921804) (lf 1711434936395595868) (lf 1711434936395595868)))) (node (node (node (lf 9463472261) (lf 3326251) (lf 6567779561946705330196) (lf 9463472261)) (node (lf 1368103) (lf 918844288233209928) (lf 1368103) (lf 1368103)) (node (lf 21475344440) (lf 16644833308) (lf 21475344440) (lf 21475344440)) (node (lf 1925349) (lf 1004407179635572744) (lf 1925349) (lf 1925349))) (node (node (lf 1155085) (lf 3539285) (lf 127555966599272) (lf 1155085)) (node (lf 59926403964941) (lf 123156576927760) (lf 59926403964941) (lf 59926403964941)) (node (lf 1663051) (lf 7600842277067709333544) (lf 1663051) (lf 1663051)) (node (lf 15638241481) (lf 116011094556710) (lf 15638241481) (lf 15638241481))) (node (node (lf 46731190509587) (lf 17047248912) (lf 855787295239290930) (lf 46731190509587)) (node (lf 92487031301390908245950482) (lf 1008893188150378520) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 123709085573321) (lf 7527082325669036064814) (lf 123709085573321) (lf 123709085573321)) (node (lf 16443662515) (lf 87970057486344) (lf 16443662515) (lf 16443662515))) (node (node (lf 1269787) (lf 954870333990141982) (lf 1269787) (lf 1269787)) (node (lf 3825655833) (lf 756691601501437980) (lf 3825655833) (lf 3825655833)) (node (lf 14564368537) (lf 7822347328837284118582) (lf 14564368537) (lf 14564368537)) (node (lf 3293443) (lf 801717703244398604) (lf 3293443) (lf 3293443)))) (node (node (node (lf 10134560903) (lf 3424567) (lf 1062952876085444628) (lf 10134560903)) (node (lf 8486322024707362447522) (lf 123159128334414) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 117111747289221) (lf 7822203200455068467230) (lf 117111747289221) (lf 117111747289221)) (node (lf 7047258181) (lf 116011094343692) (lf 7047258181) (lf 7047258181))) (node (node (lf 112159649513604) (lf 3342697) (lf 765702100364902436) (lf 112159649513604)) (node (lf 15906218125) (lf 123157382332432) (lf 15906218125) (lf 15906218125)) (node (lf 59928551661581) (lf 1144024267789762600) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906726091) (lf 103366039068722) (lf 15906726091) (lf 15906726091))) (node (node (lf 810731505810817156) (lf 954870333587488792) (lf 1071986461069115448) (lf 810731505810817156)) (node (lf 31339638579221) (lf 1116987275788779544) (lf 31339638579221) (lf 31339638579221)) (node (lf 1744981) (lf 1144026467215704110) (lf 1744981) (lf 1744981)) (node (lf 1117027414004498612) (lf 7674647250169005228040) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 1279072873654468620) (lf 139651064332328) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 138001528627387) (lf 918826688060915740) (lf 138001528627387) (lf 138001528627387)) (node (lf 1827037) (lf 7822347331036307374138) (lf 1827037) (lf 1827037)) (node (lf 3244303) (lf 7674701295563557027852) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 155659) (lf 3440925) (lf 846774596010393614) (lf 155659)) (node (lf 15033704606) (lf 123156980588590) (lf 15033704606) (lf 15033704606)) (node (lf 1564735) (lf 123157382332444) (lf 1564735) (lf 1564735)) (node (lf 761885) (lf 7822347340931912024140) (lf 761885) (lf 761885))) (node (node (lf 79791760605869320014209030) (lf 3227973) (lf 1044926383753330726) (lf 79791760605869320014209030)) (node (lf 128104447402121) (lf 918817891967762448) (lf 128104447402121) (lf 128104447402121)) (node (lf 57729796874309) (lf 1144016570537164830) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449944167) (lf 950352989795991572) (lf 7449944167) (lf 7449944167))) (node (node (lf 113811198828687) (lf 3391869) (lf 103365233541158) (lf 113811198828687)) (node (lf 16040452267) (lf 136353132675088) (lf 16040452267) (lf 16040452267)) (node (lf 61028331806795) (lf 1116988376642601004) (lf 61028331806795) (lf 61028331806795)) (node (lf 1648378493627318350) (lf 130856850522222) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 10671546503) (lf 109964249595932) (lf 1099008064067895404) (lf 10671546503)) (node (lf 134702322458773) (lf 7822239225953552613400) (lf 134702322458773) (lf 134702322458773)) (node (lf 680007) (lf 7822320306140008218676) (lf 680007) (lf 680007)) (node (lf 1121531563521933528) (lf 639588116658765836) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 7158066364012550996100) (lf 3162407) (lf 8707800029585975410702) (lf 7158066364012550996100)) (node (lf 88255274414891845003001860) (lf 123157517459510) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 140200551866527) (lf 136352864206876) (lf 140200551866527) (lf 140200551866527)) (node (lf 1013431976714698912) (lf 139654621462612) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 2885804043) (lf 3359055) (lf 1044932980823097394) (lf 2885804043)) (node (lf 102816082665643) (lf 16643227664) (lf 102816082665643) (lf 102816082665643)) (node (lf 119310502109321) (lf 139654621020190) (lf 119310502109321) (lf 119310502109321)) (node (lf 1621353597059760200) (lf 14966816928) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 1204243) (lf 112163272884240) (lf 855787294702420010) (lf 1204243)) (node (lf 1433769) (lf 900803493189877784) (lf 1433769) (lf 1433769)) (node (lf 8781650092566125297806) (lf 1008919577772015660) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16040960233) (lf 846753704886501384) (lf 16040960233) (lf 16040960233))) (node (node (lf 84122774184073) (lf 878300893987373086) (lf 84122774184073) (lf 84122774184073)) (node (lf 105015642841239) (lf 1117004867975086104) (lf 105015642841239) (lf 105015642841239)) (node (lf 1826967) (lf 7822257256844736544822) (lf 1826967) (lf 1826967)) (node (lf 1148555360443678942) (lf 1044923083876270092) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 10000375941) (lf 3522863) (lf 765693304271880212) (lf 10000375941)) (node (lf 88859811120685952419553314) (lf 139651400097864) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1630403) (lf 6420223629252828135454) (lf 1630403) (lf 1630403)) (node (lf 1925351) (lf 950340894631034892) (lf 1925351) (lf 1925351))) (node (node (lf 15944059559941) (lf 3539287) (lf 882809991307231294) (lf 15944059559941)) (node (lf 12684992683) (lf 819749693805658128) (lf 12684992683) (lf 12684992683)) (node (lf 13893214411) (lf 1008905283852206120) (lf 13893214411) (lf 13893214411)) (node (lf 16712016073) (lf 950357389318963242) (lf 16712016073) (lf 16712016073))) (node (node (lf 46732801155093) (lf 878288798956634136) (lf 1098981675117740082) (lf 46732801155093)) (node (lf 133602945179827) (lf 6420223625954293252120) (lf 133602945179827) (lf 133602945179827)) (node (lf 14027432137) (lf 6863008546213539004462) (lf 14027432137) (lf 14027432137)) (node (lf 2007157) (lf 1044923083607834632) (lf 2007157) (lf 2007157))) (node (node (lf 3959660571) (lf 139648916766750) (lf 3959660571) (lf 3959660571)) (node (lf 31339638497305) (lf 837756396002066460) (lf 31339638497305) (lf 31339638497305)) (node (lf 16711885001) (lf 1008922876978036790) (lf 16711885001) (lf 16711885001)) (node (lf 3514795) (lf 882782497342423052) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11208351879) (lf 3359035) (lf 765702107344224292) (lf 11208351879)) (node (lf 1384489) (lf 123159530987604) (lf 1384489) (lf 1384489)) (node (lf 8412670170696942895236) (lf 6715425577628246376478) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315693605) (lf 950367282910494732) (lf 7315693605) (lf 7315693605))) (node (node (lf 112161729912964) (lf 3342701) (lf 846774597486788644) (lf 112161729912964)) (node (lf 1433647) (lf 123157516566544) (lf 1433647) (lf 1433647)) (node (lf 100344827939109294114897932) (lf 1117005968560472104) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040943787) (lf 1062965522482430002) (lf 16040943787) (lf 16040943787))) (node (node (lf 954862087049461892) (lf 136350381834264) (lf 1044939579771912254) (lf 954862087049461892)) (node (lf 64324987412501) (lf 7379481339386699038744) (lf 64324987412501) (lf 64324987412501)) (node (lf 102762974726248130400632852) (lf 1008922876441165870) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2023543) (lf 1062924286098341896) (lf 2023543) (lf 2023543))) (node (node (lf 10551960965571011592206) (lf 900827139401121836) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 105015911211163) (lf 783720896249823260) (lf 105015911211163) (lf 105015911211163)) (node (lf 1810587) (lf 1117009268303364154) (lf 1810587) (lf 1810587)) (node (lf 3408145) (lf 720657313769357326) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1204357) (lf 3359007) (lf 1062927584633225230) (lf 1204357)) (node (lf 319523) (lf 123158390014004) (lf 319523) (lf 319523)) (node (lf 4228309039) (lf 927841584031383580) (lf 4228309039) (lf 4228309039)) (node (lf 123160135106764) (lf 1117009269511323724) (lf 123160135106764) (lf 123160135106764))) (node (node (lf 92919001325701) (lf 3293511) (lf 93469226237994) (lf 92919001325701)) (node (lf 15637749897) (lf 139648177471504) (lf 15637749897) (lf 15637749897)) (node (lf 57729796874249) (lf 7822338308443889827870) (lf 57729796874249) (lf 57729796874249)) (node (lf 6912794663) (lf 1044951121959649300) (lf 6912794663) (lf 6912794663))) (node (node (lf 927837191354310794) (lf 107212584452112) (lf 882808892198256678) (lf 927837191354310794)) (node (lf 12819226767) (lf 139651801792528) (lf 12819226767) (lf 12819226767)) (node (lf 100948774286038799349235726) (lf 1116991675177533484) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16040943823) (lf 1044957721847988286) (lf 16040943823) (lf 16040943823))) (node (node (lf 1253401) (lf 113262784528412) (lf 1253401) (lf 1253401)) (node (lf 1098977826827436180) (lf 7379535382582227583000) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 974871) (lf 1117004869854134324) (lf 974871) (lf 974871)) (node (lf 1007675) (lf 720657313635139596) (lf 1007675) (lf 1007675)))) (node (node (node (lf 2483101701) (lf 3309863) (lf 801728704534691860) (lf 2483101701)) (node (lf 99517413499013) (lf 918841538850160698) (lf 99517413499013) (lf 99517413499013)) (node (lf 140200551768223) (lf 123158993141788) (lf 140200551768223) (lf 140200551768223)) (node (lf 942181) (lf 1004379691844468744) (lf 942181) (lf 942181))) (node (node (lf 11476770955) (lf 3490127) (lf 104464342564920) (lf 11476770955)) (node (lf 6862972516324592599178) (lf 136350045290512) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 128107132035209) (lf 7379472340983537303592) (lf 128107132035209) (lf 128107132035209)) (node (lf 1621353597059530792) (lf 129756533358700) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 10134659219) (lf 15033720848) (lf 1062952877561839658) (lf 10134659219)) (node (lf 32439284441139) (lf 136349642620952) (lf 32439284441139) (lf 32439284441139)) (node (lf 44535523156041) (lf 1117009267363840044) (lf 44535523156041) (lf 44535523156041)) (node (lf 1958097) (lf 7674485120582419595272) (lf 1958097) (lf 1958097))) (node (node (lf 119307280490633) (lf 878304192522305566) (lf 119307280490633) (lf 119307280490633)) (node (lf 1107989974220161190) (lf 1117005967486730264) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 9076798002143725928598) (lf 7527172402059630149686) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 9408965512754617893054) (lf 738667308461096972) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 13221666949) (lf 3277107) (lf 8707664924895688933396) (lf 13221666949)) (node (lf 100617059377319) (lf 123158994116684) (lf 100617059377319) (lf 100617059377319)) (node (lf 55531042054213) (lf 1116985077168144414) (lf 55531042054213) (lf 55531042054213)) (node (lf 1925315) (lf 1004393985764278284) (lf 1925315) (lf 1925315))) (node (node (lf 42333143932933) (lf 3318163) (lf 1044949473497514064) (lf 42333143932933)) (node (lf 130303739125925) (lf 810743593928343568) (lf 130303739125925) (lf 130303739125925)) (node (lf 13893197963) (lf 1144014372184965160) (lf 13893197963) (lf 13893197963)) (node (lf 9150634525732254580904) (lf 950363986388828202) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 83418980840616371454885892) (lf 878304192119652376) (lf 114361826410552) (lf 83418980840616371454885892)) (node (lf 133603213631667) (lf 7527028270378879615000) (lf 133603213631667) (lf 133603213631667)) (node (lf 1728595) (lf 1144014372587618350) (lf 1728595) (lf 1728595)) (node (lf 136905641320661) (lf 846766899026231304) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10671579275) (lf 810740302842593320) (lf 10671579275) (lf 10671579275)) (node (lf 34638576115755) (lf 123155905757212) (lf 34638576115755) (lf 34638576115755)) (node (lf 761931) (lf 139653010604086) (lf 761931) (lf 761931)) (node (lf 3211529) (lf 1098955282677432332) (lf 3211529) (lf 3211529)))) (node (node (node (lf 7305658333200028598407) (lf 3506491) (lf 855774099891798052) (lf 7305658333200028598407)) (node (lf 31338833174537) (lf 16644833443) (lf 31338833174537) (lf 31338833174537)) (node (lf 4899528711) (lf 1116991674238009374) (lf 4899528711) (lf 4899528711)) (node (lf 15906709733) (lf 1062965519932293132) (lf 15906709733) (lf 15906709733))) (node (node (lf 25840603766799) (lf 3285391) (lf 1098968476816965668) (lf 25840603766799)) (node (lf 34637770743823) (lf 954865381221548048) (lf 34637770743823) (lf 34637770743823)) (node (lf 114912724033677) (lf 1144030864859627560) (lf 114912724033677) (lf 114912724033677)) (node (lf 1941613) (lf 14966816824) (lf 1941613) (lf 1941613))) (node (node (lf 2080579607) (lf 89620801110044) (lf 936856487249707076) (lf 2080579607)) (node (lf 64324987297813) (lf 1116988375300423704) (lf 64324987297813) (lf 64324987297813)) (node (lf 121510330671253) (lf 139653010538542) (lf 121510330671253) (lf 121510330671253)) (node (lf 17114800375) (lf 1044938476770623496) (lf 17114800375) (lf 17114800375))) (node (node (lf 86441664369572064459407374) (lf 927848737165393964) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 9224227824150620029098) (lf 810743593928343580) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 2056403) (lf 139654621249594) (lf 2056403) (lf 2056403)) (node (lf 3522833) (lf 765699907113009166) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1204359) (lf 3490079) (lf 1044938477173276686) (lf 1204359)) (node (lf 1368227) (lf 139651064430644) (lf 1368227) (lf 1368227)) (node (lf 34638576148511) (lf 139650190983196) (lf 34638576148511) (lf 34638576148511)) (node (lf 1827023) (lf 139654621397068) (lf 1827023) (lf 1827023))) (node (node (lf 900803497552822404) (lf 3457353) (lf 936842191719497770) (lf 900803497552822404)) (node (lf 25841543503883) (lf 98959536390160) (lf 25841543503883) (lf 25841543503883)) (node (lf 99135754527527676485861384) (lf 1008919576832491550) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15638257831) (lf 116009483894820) (lf 15638257831) (lf 15638257831))) (node (node (lf 44531361898509) (lf 89620801110032) (lf 1071960076548161574) (lf 44531361898509)) (node (lf 96218744414351) (lf 16644833296) (lf 96218744414351) (lf 96218744414351)) (node (lf 131405666967751) (lf 1144014372453400620) (lf 131405666967751) (lf 131405666967751)) (node (lf 16040911023) (lf 1062972120760156228) (lf 16040911023) (lf 16040911023))) (node (node (lf 48932092846101) (lf 15033983004) (lf 48932092846101) (lf 48932092846101)) (node (lf 31339772796967) (lf 1144016570134511640) (lf 31339772796967) (lf 31339772796967)) (node (lf 1777863) (lf 1117005969365778484) (lf 1777863) (lf 1777863)) (node (lf 16846315707) (lf 738678309214519308) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 4630618117) (lf 3195179) (lf 936836693356052500) (lf 4630618117)) (node (lf 8412526040113757855906) (lf 123158390063162) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1144019321196232862) (lf 136353266909212) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 942187) (lf 950357387037261832) (lf 942187) (lf 942187))) (node (node (lf 13624270987) (lf 3391829) (lf 134151156957240) (lf 13624270987)) (node (lf 8633913991695749628042) (lf 900812289282998288) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8560226109437932765320) (lf 1008900885805629480) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638257833) (lf 122608164306980) (lf 15638257833) (lf 15638257833))) (node (node (lf 12013756563) (lf 16644595728) (lf 103366038847538) (lf 12013756563)) (node (lf 63225878470707) (lf 6715326495137909162008) (lf 63225878470707) (lf 63225878470707)) (node (lf 12396576851988690042896) (lf 139654621134892) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1908945) (lf 738678308946083848) (lf 1908945) (lf 1908945))) (node (node (lf 972865490711134356) (lf 918841536971112478) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 9076653868811560468630) (lf 1144030863785885720) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5973286937) (lf 7822338321638029361206) (lf 5973286937) (lf 5973286937)) (node (lf 3219847) (lf 846767998806310924) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2617319431) (lf 3424565) (lf 1062930883168108564) (lf 2617319431)) (node (lf 100617059360903) (lf 139651667558467) (lf 100617059360903) (lf 100617059360903)) (node (lf 97926681115943859833552900) (lf 1144008873955655710) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 8929278100447367282850) (lf 1004400582834143244) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 81000834017453136398098442) (lf 3309923) (lf 1099008062188847212) (lf 81000834017453136398098442)) (node (lf 11611185293) (lf 136351119163408) (lf 11611185293) (lf 11611185293)) (node (lf 59928551710789) (lf 7527172394363048755240) (lf 59928551710789) (lf 59928551710789)) (node (lf 7449960523) (lf 1062965521945559082) (lf 7449960523) (lf 7449960523))) (node (node (lf 99516071190661) (lf 918841536568459288) (lf 134153036005432) (lf 99516071190661)) (node (lf 8929061900174174208146) (lf 1144006674529714200) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1745107) (lf 1144016571610906670) (lf 1745107) (lf 1745107)) (node (lf 136905641205941) (lf 765686707202113544) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 837756402512576650) (lf 900827139132686376) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 11585104751532957909018) (lf 783718697226534940) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 679963) (lf 1144024268997722170) (lf 679963) (lf 679963)) (node (lf 3244301) (lf 1044938477039058956) (lf 3244301) (lf 3244301)))) (node (node (node (lf 22541666230281) (lf 3408193) (lf 1062939682751217700) (lf 22541666230281)) (node (lf 57728185999397) (lf 17047486627) (lf 57728185999397) (lf 57728185999397)) (node (lf 15503794375) (lf 1116992773749653534) (lf 15503794375) (lf 15503794375)) (node (lf 16443613413) (lf 1099000914021089292) (lf 16443613413) (lf 16443613413))) (node (node (lf 43433863667727) (lf 3178869) (lf 1044938478649671716) (lf 43433863667727)) (node (lf 61027123585063) (lf 918844280247222288) (lf 61027123585063) (lf 61027123585063)) (node (lf 130305886822541) (lf 6641611587432091074604) (lf 130305886822541) (lf 130305886822541)) (node (lf 13429720636300764741676) (lf 127557509644344) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 3691241495) (lf 107213926793244) (lf 1098986073835339844) (lf 3691241495)) (node (lf 103915996995733) (lf 7527082313574408159256) (lf 103915996995733) (lf 103915996995733)) (node (lf 8117540287063797563540) (lf 7527091336166825705524) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16577880247) (lf 7674701293364533772296) (lf 16577880247) (lf 16577880247))) (node (node (lf 8191075032088930599054) (lf 123158389948460) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 9224227823600260169882) (lf 123156979630108) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 2056347) (lf 7822347338732888768584) (lf 2056347) (lf 2056347)) (node (lf 3293461) (lf 846766899428884494) (lf 3293461) (lf 3293461)))))) (node (node (node (node (node (lf 155653) (lf 3522841) (lf 765690005736996878) (lf 155653)) (node (lf 123705863954585) (lf 878304193596047406) (lf 123705863954585) (lf 123705863954585)) (node (lf 12685099180) (lf 900818886352863260) (lf 12685099180) (lf 12685099180)) (node (lf 6241820701) (lf 136354475868232) (lf 6241820701) (lf 6241820701))) (node (node (lf 79791760533807327459983364) (lf 3547567) (lf 91270202982438) (lf 79791760533807327459983364)) (node (lf 92919941079177) (lf 83564762955792) (lf 92919941079177) (lf 92919941079177)) (node (lf 1646665) (lf 7822257243650597011486) (lf 1646665) (lf 1646665)) (node (lf 15369543845) (lf 1004407180038225934) (lf 15369543845) (lf 15369543845))) (node (node (lf 113810124955787) (lf 3187075) (lf 765703199876530214) (lf 113810124955787)) (node (lf 11745452199) (lf 927853678659469328) (lf 11745452199) (lf 11745452199)) (node (lf 8707854107422429315212) (lf 7600842279266732589100) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906480301) (lf 127557510332520) (lf 15906480301) (lf 15906480301))) (node (node (lf 12282175639) (lf 102265520603164) (lf 1062977068025610344) (lf 12282175639)) (node (lf 103915996881045) (lf 1144013271599579160) (lf 103915996881045) (lf 103915996881045)) (node (lf 729159) (lf 1144014372990271540) (lf 729159) (lf 729159)) (node (lf 1121531563521933528) (lf 9002947931467330224136) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 1597579) (lf 3260709) (lf 7674701296663068655630) (lf 1597579)) (node (lf 88253503491431971867082756) (lf 927848737836482614) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 140200551866551) (lf 139650459451420) (lf 140200551866551) (lf 140200551866551)) (node (lf 1013431976714764496) (lf 139654621413454) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 1138699) (lf 3440973) (lf 97867272749106) (lf 1138699)) (node (lf 90068884478223274941366282) (lf 113254932381712) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 128106595147913) (lf 1144030864188538910) (lf 128106595147913) (lf 128106595147913)) (node (lf 15503777959) (lf 122606956314666) (lf 15503777959) (lf 15503777959))) (node (node (lf 1225023080250851340) (lf 107214597963792) (lf 882798990016839722) (lf 1225023080250851340)) (node (lf 131404458745999) (lf 810731499300290584) (lf 131404458745999) (lf 131404458745999)) (node (lf 131405532684431) (lf 1144024268058198060) (lf 131405532684431) (lf 131405532684431)) (node (lf 140203773452463) (lf 1099008066416705644) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10330573028832560988168) (lf 878294296917508126) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 93696104730989123407855638) (lf 1144024266716020760) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1728663) (lf 136354475704372) (lf 1728663) (lf 1728663)) (node (lf 140204578889919) (lf 103364831576076) (lf 140204578889919) (lf 140204578889919)))) (node (node (node (lf 10000343173) (lf 3457325) (lf 738671706507608084) (lf 10000343173)) (node (lf 30239724216359) (lf 954873085252239432) (lf 30239724216359) (lf 30239724216359)) (node (lf 565315) (lf 17047486492) (lf 565315) (lf 565315)) (node (lf 1990885) (lf 1044957718224109576) (lf 1990885) (lf 1990885))) (node (node (lf 15944059559947) (lf 3359063) (lf 129754989854828) (lf 15944059559947)) (node (lf 59926403915789) (lf 136350716461072) (lf 59926403915789) (lf 59926403915789)) (node (lf 5302231115) (lf 1008901985317273640) (lf 5302231115) (lf 5302231115)) (node (lf 15638241449) (lf 122608164323366) (lf 15638241449) (lf 15638241449))) (node (node (lf 46732801122323) (lf 89620398440472) (lf 1044938479589195826) (lf 46732801122323)) (node (lf 92487031319405306755432466) (lf 1116979579207270424) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 14027448521) (lf 1008905284254859310) (lf 14027448521) (lf 14027448521)) (node (lf 16577880243) (lf 103364831543304) (lf 16577880243) (lf 16577880243))) (node (node (lf 2080612379) (lf 123156242350110) (lf 2080612379) (lf 2080612379)) (node (lf 31339772715033) (lf 783713199668314140) (lf 31339772715033) (lf 31339772715033)) (node (lf 15101272265) (lf 1008919578443104310) (lf 15101272265) (lf 15101272265)) (node (lf 3318163) (lf 846774595876175884) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11208302727) (lf 3178809) (lf 1098981673104474132) (lf 11208302727)) (node (lf 8486285992611741450374) (lf 136353267867726) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8412670172896167502018) (lf 1008901984646184990) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7047258149) (lf 122608164110348) (lf 7047258149) (lf 7047258149))) (node (node (lf 918828891447050372) (lf 3178861) (lf 846770199440212004) (lf 918828891447050372)) (node (lf 103915460010125) (lf 136351521865744) (lf 103915460010125) (lf 103915460010125)) (node (lf 100344827939109294114947140) (lf 7822338313941447966760) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906726059) (lf 116011094655026) (lf 15906726059) (lf 15906726059))) (node (node (lf 954846693886673028) (lf 123156242300952) (lf 1099008059235991608) (lf 954846693886673028)) (node (lf 64325255864371) (lf 1144008873553002520) (lf 64325255864371) (lf 64325255864371)) (node (lf 64327135043605) (lf 7822347324439237607470) (lf 64327135043605) (lf 64327135043605)) (node (lf 1117027414004367540) (lf 103363220275208) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 10478164980977407000588) (lf 810742501865848876) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 103916399648939) (lf 123156576927772) (lf 103916399648939) (lf 103916399648939)) (node (lf 1810643) (lf 1008919578711539770) (lf 1810643) (lf 1810643)) (node (lf 3293455) (lf 8707718963693170966540) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473693) (lf 7010564466812788293646) (lf 77978150488493595035746308)) (node (lf 123156108132504) (lf 123158389964846) (lf 123156108132504) (lf 123156108132504)) (node (lf 4228341815) (lf 136351521865756) (lf 4228341815) (lf 4228341815)) (node (lf 15101305045) (lf 1117005970976391244) (lf 15101305045) (lf 15101305045))) (node (node (lf 79791760605869320014209028) (lf 3260741) (lf 1062940782262845478) (lf 79791760605869320014209028)) (node (lf 11342749833) (lf 954846689523597328) (lf 11342749833) (lf 11342749833)) (node (lf 44535120437257) (lf 1117002669354450974) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047274535) (lf 116008409301012) (lf 7047274535) (lf 7047274535))) (node (node (lf 783713206178758790) (lf 3416479) (lf 855775192826708006) (lf 783713206178758790)) (node (lf 12819226791) (lf 139651667558416) (lf 12819226791) (lf 12819226791)) (node (lf 61028331806735) (lf 1144009974406823980) (lf 61028331806735) (lf 61028331806735)) (node (lf 1648378493627318318) (lf 134153036005459) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 12282224791) (lf 112161125400604) (lf 1099009163579523182) (lf 12282224791)) (node (lf 846776247694688404) (lf 1008906382290108440) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 679959) (lf 1117002670830846004) (lf 679959) (lf 679959)) (node (lf 136905708339416) (lf 846754804666581004) (lf 136905708339416) (lf 136905708339416)))) (node (node (node (lf 1089541) (lf 3211559) (lf 738678309751390228) (lf 1089541)) (node (lf 88255274414894044026257412) (lf 123158390030390) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 105015642808479) (lf 139651399090204) (lf 105015642808479) (lf 105015642808479)) (node (lf 1013431976446263456) (lf 17047683296) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 5033517067) (lf 3408207) (lf 1062947379332612146) (lf 5033517067)) (node (lf 129205167038635) (lf 17045880848) (lf 129205167038635) (lf 129205167038635)) (node (lf 128106595131529) (lf 6641602578033813061672) (lf 128106595131529) (lf 128106595131529)) (node (lf 1621353597059760168) (lf 122608298491966) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 1543675923) (lf 113262784528400) (lf 882808892466692138) (lf 1543675923)) (node (lf 1417385) (lf 918817891967795224) (lf 1417385) (lf 1417385)) (node (lf 8781650092566125265038) (lf 1117005968828907564) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1958125) (lf 7674476113383164837896) (lf 1958125) (lf 1958125))) (node (node (lf 88520954929289) (lf 819744752982736926) (lf 88520954929289) (lf 88520954929289)) (node (lf 135802505322675) (lf 1144026465739309080) (lf 135802505322675) (lf 135802505322675)) (node (lf 2023623) (lf 1008908583326662710) (lf 2023623) (lf 2023623)) (node (lf 1148555360443547838) (lf 1062937482385784844) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 11074117765) (lf 3162419) (lf 846770198366470164) (lf 11074117765)) (node (lf 88859811084653856798556166) (lf 927853686511222860) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1663171) (lf 6641584558137745408030) (lf 1663171) (lf 1663171)) (node (lf 1990887) (lf 1004384090159480844) (lf 1990887) (lf 1990887))) (node (node (lf 24740957921293) (lf 3359067) (lf 1098982773421408318) (lf 24740957921293)) (node (lf 11611234445) (lf 123156845395984) (lf 11611234445) (lf 11611234445)) (node (lf 15772262603) (lf 1144013272673321000) (lf 15772262603) (lf 15772262603)) (node (lf 16712016041) (lf 116009885696042) (lf 16712016041) (lf 16712016041))) (node (node (lf 46731190509573) (lf 756694357796782104) (lf 9003074055346641010738) (lf 46731190509573)) (node (lf 102816485367955) (lf 6641584554839210524696) (lf 102816485367955) (lf 102816485367955)) (node (lf 15101206733) (lf 7822239238048180518958) (lf 15101206733) (lf 15101206733)) (node (lf 7852679253) (lf 1062937482117349384) (lf 7852679253) (lf 7852679253))) (node (node (lf 3959676955) (lf 139651064250398) (lf 3959676955) (lf 3959676955)) (node (lf 3825541145) (lf 918821190502694940) (lf 3825541145) (lf 3825541145)) (node (lf 14564270233) (lf 1117009268034928694) (lf 14564270233) (lf 14564270233)) (node (lf 3547567) (lf 1044912086343680012) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13355835527) (lf 3391803) (lf 801730904363253796) (lf 13355835527)) (node (lf 31338833174565) (lf 136353670520916) (lf 31338833174565) (lf 31338833174565)) (node (lf 8412670172895966150788) (lf 6862999530218191224862) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7852564549) (lf 1004410478438940684) (lf 7852564549) (lf 7852564549))) (node (node (lf 1171471) (lf 3162479) (lf 9002812838871671652388) (lf 1171471)) (node (lf 34637770743847) (lf 136351656099856) (lf 34637770743847) (lf 34637770743847)) (node (lf 114912724082885) (lf 1144027566324695080) (lf 114912724082885) (lf 114912724082885)) (node (lf 16846250155) (lf 12617146424) (lf 16846250155) (lf 16846250155))) (node (node (lf 954862087250813060) (lf 136352529317912) (lf 1062953978281427006) (lf 954862087250813060)) (node (lf 31339638464533) (lf 7600842268271616311320) (lf 31339638464533) (lf 31339638464533)) (node (lf 102762974726246480931749908) (lf 1117009267498057774) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7986896951) (lf 855787292420718600) (lf 7986896951) (lf 7986896951))) (node (node (lf 10551960982613777399830) (lf 918828892922937388) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 138001528610987) (lf 819749693805658140) (lf 138001528610987) (lf 138001528610987)) (node (lf 2056415) (lf 1144030866067587130) (lf 2056415) (lf 2056415)) (node (lf 3440913) (lf 846758103335731214) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 1335429) (lf 3408159) (lf 855787292823371790) (lf 1335429)) (node (lf 352291) (lf 136351521865763) (lf 352291) (lf 352291)) (node (lf 4228309023) (lf 954863182198259740) (lf 4228309023) (lf 4228309023)) (node (lf 778319) (lf 1144030867275546700) (lf 778319) (lf 778319))) (node (node (lf 110511187370117) (lf 3375433) (lf 103365502828586) (lf 110511187370117)) (node (lf 1044928033423917192) (lf 86863432089616) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 99135754527527676485877828) (lf 1117004868377739294) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16040927463) (lf 1062965520469164052) (lf 16040927463) (lf 16040927463))) (node (node (lf 927837191354310790) (lf 10938974224) (lf 936852087726800934) (lf 927837191354310790)) (node (lf 16040583343) (lf 123159530078224) (lf 16040583343) (lf 16040583343)) (node (lf 100949364644900102929465358) (lf 1144013272941756460) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040943791) (lf 1071979319612260414) (lf 16040943791) (lf 16040943791))) (node (node (lf 31337759301653) (lf 116559171977244) (lf 31337759301653) (lf 31337759301653)) (node (lf 1098981675319459988) (lf 7822257240352062128152) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 103367511432038938879508502) (lf 1144026467618357300) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 17114816755) (lf 666609714423037964) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 4630585349) (lf 3326247) (lf 87970862792724) (lf 4630585349)) (node (lf 125906229502117) (lf 927848738104918074) (lf 125906229502117) (lf 125906229502117)) (node (lf 860289795624386718) (lf 136353132675100) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 827459) (lf 950340894362599432) (lf 827459) (lf 827459))) (node (node (lf 13624254603) (lf 3539279) (lf 114359947362360) (lf 13624254603)) (node (lf 8633913991695816810658) (lf 139648580173840) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 128107668906121) (lf 7527046293573482151976) (lf 128107668906121) (lf 128107668906121)) (node (lf 1621353596925313064) (lf 129757338665068) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 10403094675) (lf 15033982992) (lf 1071960076816597034) (lf 10403094675)) (node (lf 30240126951443) (lf 139648177504280) (lf 30240126951443) (lf 30240126951443)) (node (lf 44535523155985) (lf 1144030865128063020) (lf 44535523155985) (lf 44535523155985)) (node (lf 15906709713) (lf 720657313366704136) (lf 15906709713) (lf 15906709713))) (node (node (lf 119307817394313) (lf 900809546275553310) (lf 119307817394313) (lf 119307817394313)) (node (lf 1107989974220161174) (lf 1144027565250953240) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1777753) (lf 1008916279908171830) (lf 1777753) (lf 1777753)) (node (lf 3162371) (lf 846766899294666764) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13221798021) (lf 3309875) (lf 9002812830075578630164) (lf 13221798021)) (node (lf 127005338443943) (lf 136353133387852) (lf 127005338443943) (lf 127005338443943)) (node (lf 97926681115943860034904130) (lf 1144006674932367390) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1925283) (lf 950352989259120652) (lf 1925283) (lf 1925283))) (node (node (lf 42334217805837) (lf 3514795) (lf 1098992669026058320) (lf 42334217805837)) (node (lf 130304812884139) (lf 900815587817930768) (lf 130304812884139) (lf 130304812884139)) (node (lf 8634004080183119200394) (lf 1008908582387138600) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1925227) (lf 950367284923760682) (lf 1925227) (lf 1925227))) (node (node (lf 83418980840616371656237060) (lf 900809545872900120) (lf 127555966140472) (lf 83418980840616371656237060)) (node (lf 6863008549520194945170) (lf 7822176175558769311768) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 696403) (lf 7822257252446690033710) (lf 696403) (lf 696403)) (node (lf 136905641320629) (lf 7674584199774221926408) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 12550660251) (lf 819747502097350696) (lf 12550660251) (lf 12550660251)) (node (lf 34638576115739) (lf 136350045290524) (lf 34638576115739) (lf 34638576115739)) (node (lf 1007709) (lf 139654621216822) (lf 1007709) (lf 1007709)) (node (lf 3293449) (lf 855787292689154060) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1122313) (lf 3522875) (lf 882795697656070180) (lf 1122313)) (node (lf 57728185999399) (lf 16644833347) (lf 57728185999399) (lf 57728185999399)) (node (lf 5302181895) (lf 1144013272002232350) (lf 5302181895) (lf 5302181895)) (node (lf 16443580645) (lf 1062972117002059788) (lf 16443580645) (lf 16443580645))) (node (node (lf 43432789811215) (lf 3309935) (lf 855787294299766820) (lf 43432789811215)) (node (lf 61027123585067) (lf 123157785034768) (lf 61027123585067) (lf 61027123585067)) (node (lf 121510062301325) (lf 136354475606056) (lf 121510062301325) (lf 121510062301325)) (node (lf 7315742797) (lf 116011227922488) (lf 7315742797) (lf 7315742797))) (node (node (lf 1677910023) (lf 107212987154460) (lf 1044942878306795588) (lf 1677910023)) (node (lf 11363716797751741530132) (lf 1144009973064646680) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 134705007206549) (lf 139654621151278) (lf 134705007206549) (lf 134705007206549)) (node (lf 16712130791) (lf 1062952875280138248) (lf 16712130791) (lf 16712130791))) (node (node (lf 88521357582479) (lf 954857689941966892) (lf 88521357582479) (lf 88521357582479)) (node (lf 9224227824150620029082) (lf 819750793317302300) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1728667) (lf 1008918480139419720) (lf 1728667) (lf 1728667)) (node (lf 3358995) (lf 103364831592462) (lf 3358995) (lf 3358995))))) (node (node (node (node (lf 1335431) (lf 3522847) (lf 1062952875682791438) (lf 1335431)) (node (lf 1400995) (lf 837769597188259894) (lf 1400995) (lf 1400995)) (node (lf 34638576082975) (lf 918836583665713180) (lf 34638576082975) (lf 34638576082975)) (node (lf 2089183) (lf 1117009269645541454) (lf 2089183) (lf 2089183))) (node (node (lf 900812293645844612) (lf 3539273) (lf 1044928582776586282) (lf 900812293645844612)) (node (lf 58827026571307) (lf 100059182235664) (lf 58827026571307) (lf 58827026571307)) (node (lf 114912455614661) (lf 1117005967889383454) (lf 114912455614661) (lf 114912455614661)) (node (lf 16577847527) (lf 90170691674148) (lf 16577847527) (lf 16577847527))) (node (node (lf 44531361898505) (lf 107212987154448) (lf 1098981674312433702) (lf 44531361898505)) (node (lf 131403384971431) (lf 17047486480) (lf 131403384971431) (lf 131403384971431)) (node (lf 114912858267791) (lf 1008908582655574060) (lf 114912858267791) (lf 114912858267791)) (node (lf 17114718415) (lf 1062965524495695952) (lf 17114718415) (lf 17114718415))) (node (node (lf 10330428896601853558792) (lf 16644595740) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 34638441930791) (lf 7527172385566955733016) (lf 34638441930791) (lf 34638441930791)) (node (lf 2023641) (lf 1144027567130001460) (lf 2023641) (lf 2023641)) (node (lf 16846250171) (lf 747685508469276684) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 2483200005) (lf 3244331) (lf 1044923084413141012) (lf 2483200005)) (node (lf 8412490009117514285188) (lf 136351925428282) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1144019320927797406) (lf 139651801792540) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 876611) (lf 116007603994632) (lf 876611) (lf 876611))) (node (node (lf 11476885643) (lf 3424597) (lf 104466222415934) (lf 11476885643)) (node (lf 1417261) (lf 918826688060915728) (lf 1417261) (lf 1417261)) (node (lf 8560262138234951729288) (lf 1116987276862521384) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 136904835915977) (lf 1004407181514620964) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 7748434236364146507923) (lf 17045938192) (lf 855781789896474674) (lf 7748434236364146507923)) (node (lf 63225610002451) (lf 6862900447727854010392) (lf 63225610002451) (lf 63225610002451)) (node (lf 114912858317001) (lf 6715425586424339398702) (lf 114912858317001) (lf 114912858317001)) (node (lf 130857723298000) (lf 747685508200841224) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 972861642219094152) (lf 927831144039825438) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 3825655861) (lf 136354475474968) (lf 3825655861) (lf 3825655861)) (node (lf 15101272277) (lf 1008918478931460150) (lf 15101272277) (lf 15101272277)) (node (lf 3227907) (lf 765688906225369100) (lf 3227907) (lf 3227907)))) (node (node (node (lf 2617368583) (lf 3506485) (lf 1098959680723943444) (lf 2617368583)) (node (lf 127005875364007) (lf 139651668533324) (lf 127005875364007) (lf 127005875364007)) (node (lf 117111747322053) (lf 6641611579735509680158) (lf 117111747322053) (lf 117111747322053)) (node (lf 1876069) (lf 116007872430092) (lf 1876069) (lf 1876069))) (node (node (lf 81000834017453136196747268) (lf 3178857) (lf 1099009161700474990) (lf 81000834017453136196747268)) (node (lf 15906218149) (lf 139649654046736) (lf 15906218149) (lf 15906218149)) (node (lf 59928820162629) (lf 7822320299542938452008) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449960491) (lf 1071972721200316458) (lf 7449960491) (lf 7449960491))) (node (node (lf 117108257235077) (lf 927831143637172248) (lf 936853181466918968) (lf 117108257235077)) (node (lf 8929061901273685835922) (lf 6420241640352802766872) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1728707) (lf 1117002670428192814) (lf 1728707) (lf 1728707)) (node (lf 136905641074869) (lf 846770197561163784) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1279038238836817932) (lf 918841537642201128) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 11585104751532957843482) (lf 810740295393411100) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 614427) (lf 7822338323837052616762) (lf 614427) (lf 614427)) (node (lf 3293453) (lf 1062952875548573708) (lf 3293453) (lf 3293453)))) (node (node (node (lf 40133852274697) (lf 3440961) (lf 1071946882005975076) (lf 40133852274697)) (node (lf 57727112224777) (lf 17047486531) (lf 57727112224777) (lf 57727112224777)) (node (lf 13490512007) (lf 1144014371513876510) (lf 13490512007) (lf 13490512007)) (node (lf 15906676933) (lf 122606285078542) (lf 15906676933) (lf 15906676933))) (node (node (lf 81604190059559036492267526) (lf 3277173) (lf 1062952877159186468) (lf 81604190059559036492267526)) (node (lf 61026049777679) (lf 954873077803057168) (lf 61026049777679) (lf 61026049777679)) (node (lf 8707854109071898132676) (lf 6715398563727063498796) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906726093) (lf 129756532932664) (lf 15906726093) (lf 15906726093))) (node (node (lf 3691175943) (lf 107214061027356) (lf 1044949475376562256) (lf 3691175943)) (node (lf 134702859460787) (lf 7600869289869380583448) (lf 134702859460787) (lf 134702859460787)) (node (lf 9003002018649834406036) (lf 7600878312461798129716) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 17114783975) (lf 7674728314962298044424) (lf 17114783975) (lf 17114783975))) (node (node (lf 8191210140627843104918) (lf 139649520787500) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 103916399665325) (lf 136351119163420) (lf 103916399665325) (lf 103916399665325)) (node (lf 9224371956932425629850) (lf 1144027568472178760) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3375385) (lf 747675607227482126) (lf 3375385) (lf 3375385)))))) (node (node (node (node (node (lf 90119) (lf 3375389) (lf 846770197963816974) (lf 90119)) (node (lf 10805821592) (lf 918841538044854318) (lf 10805821592) (lf 10805821592)) (node (lf 103916332548268) (lf 918833285130780700) (lf 103916332548268) (lf 103916332548268)) (node (lf 761933) (lf 139653010751560) (lf 761933) (lf 761933))) (node (node (lf 79791760605864921497911300) (lf 3178821) (lf 103365234393126) (lf 79791760605864921497911300)) (node (lf 11342766217) (lf 783709901133381648) (lf 11342766217) (lf 11342766217)) (node (lf 57729259987013) (lf 1008908581716049950) (lf 57729259987013) (lf 57729259987013)) (node (lf 9003074085041038983332) (lf 1062972117136277518) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 96217938911367) (lf 3219847) (lf 846770199574429734) (lf 96217938911367)) (node (lf 12819226795) (lf 954875276826345488) (lf 12819226795) (lf 12819226795)) (node (lf 8707854109071898083468) (lf 7822203208151649861676) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1067481769849749676) (lf 129756533588076) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 10671546515) (lf 107214866432028) (lf 1071984267280367720) (lf 10671546515)) (node (lf 134702859460773) (lf 7379517368183718068248) (lf 134702859460773) (lf 134702859460773)) (node (lf 974937) (lf 1008908583192444980) (lf 974937) (lf 974937)) (node (lf 136905708437736) (lf 5460875833932270125068) (lf 136905708437736) (lf 136905708437736)))) (node (node (node (lf 1335443) (lf 3309861) (lf 8707718964792682594318) (lf 1335443)) (node (lf 88255274414894044227608610) (lf 954863187500105782) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 105015911243935) (lf 918844280247222300) (lf 105015911243935) (lf 105015911243935)) (node (lf 8302034753247350751392) (lf 136354475966548) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 1006739467) (lf 3457357) (lf 103366039699506) (lf 1006739467)) (node (lf 90068884532266470469812234) (lf 116553869918224) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 128107132035269) (lf 136354475524126) (lf 128107132035269) (lf 128107132035269)) (node (lf 9076870068535266164902) (lf 14966587448) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1225023080250851336) (lf 107214866432016) (lf 1044928579018096682) (lf 1225023080250851336)) (node (lf 8781505959233624260750) (lf 819738698689249304) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8781650092566125297862) (lf 1117004869317263404) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 140203773255855) (lf 720652915320127496) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 10330573028832560971784) (lf 878297595452440606) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 93696104730989123407757334) (lf 7822338305145354944536) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1827015) (lf 139653010587700) (lf 1827015) (lf 1827015)) (node (lf 140204578824383) (lf 882793497290637324) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 11074084997) (lf 3359023) (lf 846766899831537684) (lf 11074084997)) (node (lf 30239724199943) (lf 123158725681224) (lf 30239724199943) (lf 30239724199943)) (node (lf 581699) (lf 17047683100) (lf 581699) (lf 581699)) (node (lf 1876163) (lf 1062972116733624328) (lf 1876163) (lf 1876163))) (node (node (lf 42332338626571) (lf 3473751) (lf 130854501482606) (lf 42332338626571)) (node (lf 1351139264859291660) (lf 139649251344400) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 7181295691) (lf 1144009974138388520) (lf 7181295691) (lf 7181295691)) (node (lf 136904835899593) (lf 1004407181648838694) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 29139004497941) (lf 107212584484888) (lf 1062952878098710578) (lf 29139004497941)) (node (lf 102816619602099) (lf 1144001176971493400) (lf 102816619602099) (lf 102816619602099)) (node (lf 15101206735) (lf 1116991675311751214) (lf 15101206735) (lf 15101206735)) (node (lf 16846315699) (lf 882793497022201864) (lf 16846315699) (lf 16846315699))) (node (node (lf 1946378259) (lf 123158389833758) (lf 1946378259) (lf 1946378259)) (node (lf 3825639465) (lf 810734797835190300) (lf 3825639465) (lf 3825639465)) (node (lf 16711950553) (lf 1117005969499996214) (lf 16711950553) (lf 16711950553)) (node (lf 3326211) (lf 103363488710668) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13355786375) (lf 3211577) (lf 9003074038853966594068) (lf 13355786375)) (node (lf 8486322021408760414342) (lf 139651802751054) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 7822338331541218279556) (lf 1116988375703076894) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7852630117) (lf 950363984375562252) (lf 7852630117) (lf 7852630117))) (node (node (lf 112161729912970) (lf 3244397) (lf 7010528450110397169700) (lf 112161729912970)) (node (lf 130303739076749) (lf 139650056749072) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344237589254090412032012) (lf 1117004869048827944) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16846282987) (lf 950367285460631602) (lf 16846282987) (lf 16846282987))) (node (node (lf 954862087250813074) (lf 123155503407128) (lf 882809993186279486) (lf 954862087250813074)) (node (lf 29140480991253) (lf 6641611576436974796824) (lf 29140480991253) (lf 29140480991253)) (node (lf 102762974726248130400632900) (lf 1117005968963125294) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1103514964915290292) (lf 882780298319167496) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1279072873654419468) (lf 878300894926897196) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 138001394393267) (lf 136350716461084) (lf 138001394393267) (lf 138001394393267)) (node (lf 1810635) (lf 1117005969768431674) (lf 1810635) (lf 1810635)) (node (lf 3326223) (lf 7674728317161321299980) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 1106053) (lf 3490077) (lf 103363622928398) (lf 1106053)) (node (lf 15033704600) (lf 139651064381486) (lf 15033704600) (lf 15033704600)) (node (lf 4228341807) (lf 139650056749084) (lf 4228341807) (lf 4228341807)) (node (lf 15101305037) (lf 1144027568740614220) (lf 15101305037) (lf 15101305037))) (node (node (lf 92919001325703) (lf 3293509) (lf 1098969579281874982) (lf 92919001325703)) (node (lf 15637749925) (lf 123155503054864) (lf 15637749925) (lf 15637749925)) (node (lf 57730333745221) (lf 1144024267118673950) (lf 57730333745221) (lf 57730333745221)) (node (lf 7449927719) (lf 116011094409236) (lf 7449927719) (lf 7449927719))) (node (node (lf 927828394254614662) (lf 3506557) (lf 1062940778772758566) (lf 927828394254614662)) (node (lf 11745419407) (lf 954876376337989648) (lf 11745419407) (lf 11745419407)) (node (lf 61028197556239) (lf 7527082324569524437036) (lf 61028197556239) (lf 61028197556239)) (node (lf 13503516619794991923246) (lf 134154580099188) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 12282159239) (lf 112163272884252) (lf 7674728344649111994430) (lf 12282159239)) (node (lf 1098981675319574692) (lf 1116992773347000344) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 778263) (lf 1144024268595068980) (lf 778263) (lf 778263)) (node (lf 136905574121688) (lf 7010402336126691033100) (lf 136905574121688) (lf 136905574121688)))) (node (node (node (lf 872488965) (lf 3227943) (lf 747685509006147604) (lf 872488965)) (node (lf 99517413531813) (lf 139651064447030) (lf 99517413531813) (lf 99517413531813)) (node (lf 140200551833775) (lf 927853678659469340) (lf 140200551833775) (lf 140200551833775)) (node (lf 843877) (lf 116009886015530) (lf 843877) (lf 843877))) (node (node (lf 9597722763) (lf 3440975) (lf 1098976176351641650) (lf 9597722763)) (node (lf 129205167055019) (lf 837756396002066448) (lf 129205167055019) (lf 129205167055019)) (node (lf 128107668971721) (lf 6715389554328785485864) (lf 128107668971721) (lf 128107668971721)) (node (lf 13282128667113555558440) (lf 122609506451536) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 3422724115) (lf 116559171977232) (lf 936852087995236394) (lf 3422724115)) (node (lf 11678351528) (lf 954846689523630104) (lf 11678351528) (lf 11678351528)) (node (lf 8781650092016033906830) (lf 1144027566593130540) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040927441) (lf 720654014831771656) (lf 16040927441) (lf 16040927441))) (node (node (lf 88520954912905) (lf 878301993499017246) (lf 88520954912905) (lf 88520954912905)) (node (lf 135802505322663) (lf 7822347312344609701912) (lf 135802505322663) (lf 135802505322663)) (node (lf 1630359) (lf 1116994974383554614) (lf 1630359) (lf 1630359)) (node (lf 1148555359906676926) (lf 1071944681640542220) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 13221601413) (lf 3195187) (lf 801722101290909716) (lf 13221601413)) (node (lf 88859811120682653817520134) (lf 954875282128011340) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1613893) (lf 7600815249972386922526) (lf 1613893) (lf 1613893)) (node (lf 1892547) (lf 87970326142988) (lf 1892547) (lf 1892547))) (node (node (lf 42333143965709) (lf 3391835) (lf 1062957274937262148) (lf 42333143965709)) (node (lf 15906218155) (lf 136350984929296) (lf 15906218155) (lf 15906218155)) (node (lf 13758980235) (lf 1008906383363850280) (lf 13758980235) (lf 13758980235)) (node (lf 15638012073) (lf 116011094589482) (lf 15638012073) (lf 15638012073))) (node (node (lf 46732801187861) (lf 878297595049787416) (lf 104466221613112) (lf 46732801187861)) (node (lf 133603213615283) (lf 6715371531134182948888) (lf 133603213615283) (lf 133603213615283)) (node (lf 15101206729) (lf 1008906383766503470) (lf 15101206729) (lf 15101206729)) (node (lf 7852433461) (lf 1071944681372106760) (lf 7852433461) (lf 7852433461))) (node (node (lf 3959644179) (lf 774711505823563816) (lf 3959644179) (lf 3959644179)) (node (lf 11511025036863824265240) (lf 927828389891653660) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 16711884953) (lf 1144030865799151670) (lf 16711884953) (lf 16711884953)) (node (lf 3490055) (lf 1062926485121597452) (lf 3490055) (lf 3490055)))) (node (node (node (lf 11208417415) (lf 3440955) (lf 90170691354660) (lf 11208417415)) (node (lf 22542605918217) (lf 139652205404244) (lf 22542605918217) (lf 22542605918217)) (node (lf 1630279) (lf 7822230222052832739358) (lf 1630279) (lf 1630279)) (node (lf 7852564517) (lf 950373879980359692) (lf 7852564517) (lf 7852564517))) (node (node (lf 25839664226311) (lf 3211631) (lf 103365099323428) (lf 25839664226311)) (node (lf 25841409253391) (lf 139650190983184) (lf 25841409253391) (lf 25841409253391)) (node (lf 130305886871693) (lf 1008922876038512680) (lf 130305886871693) (lf 130305886871693)) (node (lf 15772246187) (lf 14161510456) (lf 15772246187) (lf 15772246187))) (node (node (lf 1237015) (lf 139648916717592) (lf 1071961177536184382) (lf 1237015)) (node (lf 64325255864357) (lf 7822203197156533583896) (lf 64325255864357) (lf 64325255864357)) (node (lf 134704738771141) (lf 1144030865262280750) (lf 134704738771141) (lf 134704738771141)) (node (lf 7986798647) (lf 882808890184990728) (lf 7986798647) (lf 7986798647))) (node (node (lf 10551960982613777399822) (lf 918841537910636588) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 102816351084699) (lf 136350984929308) (lf 102816351084699) (lf 102816351084699)) (node (lf 1826971) (lf 136354475753530) (lf 1826971) (lf 1826971)) (node (lf 3457297) (lf 738678309348737038) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1597573) (lf 3440927) (lf 882808890587643918) (lf 1597573)) (node (lf 417827) (lf 136351521988660) (lf 417827) (lf 417827)) (node (lf 4228243487) (lf 123157516566556) (lf 4228243487) (lf 4228243487)) (node (lf 778271) (lf 136354475901004) (lf 778271) (lf 778271))) (node (node (lf 110512261243017) (lf 3408201) (lf 855777398426681386) (lf 110512261243017)) (node (lf 1400875) (lf 92361661317136) (lf 1400875) (lf 1400875)) (node (lf 99135164195684672269221896) (lf 1144026466141962270) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16577798375) (lf 1062972117538930708) (lf 16577798375) (lf 16577798375))) (node (node (lf 7600842271574514024582) (lf 4496523280) (lf 1044938478783889446) (lf 7600842271574514024582)) (node (lf 16040452239) (lf 136353669611536) (lf 16040452239) (lf 16040452239)) (node (lf 100949364644900102929432590) (lf 7527091331768779194412) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 17114718439) (lf 950373883738456132) (lf 17114718439) (lf 17114718439))) (node (node (lf 31337759301641) (lf 116561319460892) (lf 31337759301641) (lf 31337759301641)) (node (lf 1499191) (lf 1008908581313396760) (lf 1499191) (lf 1499191)) (node (lf 1777875) (lf 7822347327737772490804) (lf 1777875) (lf 1777875)) (node (lf 17114816747) (lf 846758103201513484) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 1409392645) (lf 3375401) (lf 103364831641620) (lf 1409392645)) (node (lf 125906229436549) (lf 954870335869190202) (lf 125906229436549) (lf 125906229436549)) (node (lf 1144019321196298414) (lf 139651667558428) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 876647) (lf 122606285029384) (lf 876647) (lf 876647))) (node (node (lf 10403045515) (lf 3211601) (lf 127554087092280) (lf 10403045515)) (node (lf 8633859947400709554314) (lf 774711497837576208) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8560262142083443769540) (lf 7600833269868454576168) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16712016103) (lf 950352990869733412) (lf 16712016103) (lf 16712016103))) (node (node (lf 12013707411) (lf 16644333584) (lf 1098981674580869162) (lf 12013707411)) (node (lf 63225610018867) (lf 6420178589958019465240) (lf 63225610018867) (lf 63225610018867)) (node (lf 44535523123217) (lf 136354475638828) (lf 44535523123217) (lf 44535523123217)) (node (lf 1941737) (lf 846758102933078024) (lf 1941737) (lf 1941737))) (node (node (lf 720660063086346376) (lf 900827138461597726) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1107986125593821334) (lf 1008922874964770840) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 5973385289) (lf 1117002670965063734) (lf 5973385289) (lf 5973385289)) (node (lf 3187075) (lf 7010501415318493364236) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1105927) (lf 3375413) (lf 103364025581588) (lf 1105927)) (node (lf 100616656707719) (lf 136353133649996) (lf 100616656707719) (lf 100616656707719)) (node (lf 97926681079912863791333380) (lf 1008900885134540830) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990851) (lf 1004396184787566604) (lf 1990851) (lf 1990851))) (node (node (lf 81000833945388945089052676) (lf 3162467) (lf 1062977066146562152) (lf 81000833945388945089052676)) (node (lf 130303739125901) (lf 954858784151683088) (lf 130303739125901) (lf 130303739125901)) (node (lf 1679437) (lf 1116994973444030504) (lf 1679437) (lf 1679437)) (node (lf 7449976939) (lf 950373881993625642) (lf 7449976939) (lf 7449976939))) (node (node (lf 99516071190675) (lf 900827138058944536) (lf 129754989428792) (lf 99516071190675)) (node (lf 8929061901273753084066) (lf 1008898685708599320) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 942163) (lf 1008908582789791790) (lf 942163) (lf 942163)) (node (lf 134706483601589) (lf 846767998537875464) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 12550627475) (lf 837761900606865448) (lf 12550627475) (lf 12550627475)) (node (lf 11584834533905444192282) (lf 139648580173852) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 761883) (lf 1008916280176607290) (lf 761883) (lf 761883)) (node (lf 3326217) (lf 882808890453426188) (lf 3326217) (lf 3326217)))) (node (node (node (lf 40133315338247) (lf 3350935) (lf 936838893184614436) (lf 40133315338247)) (node (lf 57727112241161) (lf 16644833475) (lf 57727112241161) (lf 57727112241161)) (node (lf 98531217785703672605851654) (lf 6863008537417445982238) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638241477) (lf 1071979316256817164) (lf 15638241477) (lf 15638241477))) (node (node (lf 43433863553039) (lf 3342703) (lf 882808892064038948) (lf 43433863553039)) (node (lf 61026049810447) (lf 136351924568080) (lf 61026049810447) (lf 61026049810447)) (node (lf 130306155323533) (lf 139653010489384) (lf 130306155323533) (lf 130306155323533)) (node (lf 7315693645) (lf 122608297689144) (lf 7315693645) (lf 7315693645))) (node (node (lf 3691192343) (lf 92369915805724) (lf 1062957276816310340) (lf 3691192343)) (node (lf 11363716797751741415444) (lf 6715425574329711493144) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 134704470204565) (lf 6863008549512073887796) (lf 134704470204565) (lf 134704470204565)) (node (lf 16712130743) (lf 1071960074534895624) (lf 16712130743) (lf 16712130743))) (node (node (lf 105014166282391) (lf 954870334929666092) (lf 105014166282391) (lf 105014166282391)) (node (lf 9224227824150619963546) (lf 918829986595848220) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 2056395) (lf 1117004871196311624) (lf 2056395) (lf 2056395)) (node (lf 3178773) (lf 855771899660582926) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1597575) (lf 3178789) (lf 1071960074937548814) (lf 1597575)) (node (lf 1466531) (lf 878304194132918326) (lf 1466531) (lf 1466531)) (node (lf 34638307647519) (lf 954865381221548060) (lf 34638307647519) (lf 34638307647519)) (node (lf 1826975) (lf 1144030867409764430) (lf 1826975) (lf 1826975))) (node (node (lf 7379454317793297612932) (lf 3342667) (lf 1062942981286101034) (lf 7379454317793297612932)) (node (lf 58827831894059) (lf 102258473926672) (lf 58827831894059) (lf 58827831894059)) (node (lf 110514274869385) (lf 1144027565653606430) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040911047) (lf 122606553661476) (lf 16040911047) (lf 16040911047))) (node (node (lf 44531361882121) (lf 107213658325008) (lf 9002866883166711824422) (lf 44531361882121)) (node (lf 105015105904783) (lf 17047683088) (lf 105015105904783) (lf 105015105904783)) (node (lf 131405666967695) (lf 1116994973712465964) (lf 131405666967695) (lf 131405666967695)) (node (lf 17114718383) (lf 1062977070374420584) (lf 17114718383) (lf 17114718383))) (node (node (lf 10330573011789929414664) (lf 17046986780) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 34638307680295) (lf 7822320290746845429784) (lf 34638307680295) (lf 34638307680295)) (node (lf 1777815) (lf 1008922876843819060) (lf 1777815) (lf 1777815)) (node (lf 1144052310303654074) (lf 765699906978791436) (lf 1144052310303654074) (lf 1144052310303654074)))) (node (node (node (lf 4630683653) (lf 3260715) (lf 1062937482922655764) (lf 4630683653)) (node (lf 8412526037914533249156) (lf 136352529596474) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 9371806279240076607646) (lf 136353669611548) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 106994141370981130044981282) (lf 116011094310920) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 13624500363) (lf 3473749) (lf 107764757299268) (lf 13624500363)) (node (lf 24741897609229) (lf 927833887449874448) (lf 24741897609229) (lf 24741897609229)) (node (lf 8560262142083443769480) (lf 1144008874626744360) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 136904835915945) (lf 950352991003951142) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1220629) (lf 17046986768) (lf 1062947375842525234) (lf 1220629)) (node (lf 92484965266054652776169490) (lf 7600770210677578252312) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 123709085573325) (lf 6862999539014284247086) (lf 123709085573325) (lf 123709085573325)) (node (lf 1990771) (lf 765699906710355976) (lf 1990771) (lf 1990771))) (node (node (lf 972865490711134344) (lf 927848736225869854) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 31339772813337) (lf 139653010358296) (lf 31339772813337) (lf 31339772813337)) (node (lf 14564368585) (lf 1117004869988352054) (lf 14564368585) (lf 14564368585)) (node (lf 3252619) (lf 846770197829599244) (lf 3252619) (lf 3252619)))) (node (node (node (lf 79187223900077411688054791) (lf 3359031) (lf 855787293226024980) (lf 79187223900077411688054791)) (node (lf 127005875298439) (lf 954876381639639118) (lf 127005875298439) (lf 127005875298439)) (node (lf 125908377215173) (lf 6715398556030482104350) (lf 125908377215173) (lf 125908377215173)) (node (lf 7315726437) (lf 122604942196748) (lf 7315726437) (lf 7315726437))) (node (node (lf 81000834017453136398098436) (lf 3211625) (lf 747687701855387684) (lf 81000834017453136398098436)) (node (lf 12684992653) (lf 819754091852234768) (lf 12684992653) (lf 12684992653)) (node (lf 44535388872717) (lf 1008916278968647720) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040960235) (lf 1071979318270083114) (lf 16040960235) (lf 16040960235))) (node (node (lf 117110136316053) (lf 927848735823216664) (lf 1062957271447273528) (lf 117110136316053)) (node (lf 1482805) (lf 7379472332187444281368) (lf 1482805) (lf 1482805)) (node (lf 1990867) (lf 7822338317239982850094) (lf 1990867) (lf 1990867)) (node (lf 134705544077493) (lf 7674611221371986198536) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10478164980977407000588) (lf 123156577935400) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 105016045559987) (lf 819747494782369820) (lf 105016045559987) (lf 105016045559987)) (node (lf 1007643) (lf 1117004870256787514) (lf 1007643) (lf 1007643)) (node (lf 3162383) (lf 1071960074803331084) (lf 3162383) (lf 3162383)))) (node (node (node (lf 40134926016521) (lf 3473729) (lf 1098968479770247204) (lf 40134926016521)) (node (lf 57728185999369) (lf 17047486659) (lf 57728185999369) (lf 57728185999369)) (node (lf 15503843527) (lf 7379535385880762466334) (lf 15503843527) (lf 15503843527)) (node (lf 15906676901) (lf 950352989393338382) (lf 15906676901) (lf 15906676901))) (node (node (lf 81605370651179753903570950) (lf 3309941) (lf 1071960076413943844) (lf 81605370651179753903570950)) (node (lf 61027123585039) (lf 123158724673552) (lf 61027123585039) (lf 61027123585039)) (node (lf 8117504253868195217548) (lf 6862972516317008347180) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906726061) (lf 122608298721342) (lf 15906726061) (lf 15906726061))) (node (node (lf 10268893331) (lf 98966985670684) (lf 1062963873886077008) (lf 10268893331)) (node (lf 99517816152213) (lf 7822230218754297856024) (lf 99517816152213) (lf 99517816152213)) (node (lf 9002984002601856041108) (lf 7822239241346715402292) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 17114783927) (lf 8560226073697495678984) (lf 17114783927) (lf 17114783927))) (node (node (lf 8191210140627843104910) (lf 139651064365100) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 103916332548268) (lf 139649654046748) (lf 103916332548268) (lf 103916332548268)) (node (lf 1810525) (lf 1008922878185996360) (lf 1810525) (lf 1810525)) (node (lf 3408153) (lf 846767998940528654) (lf 3408153) (lf 3408153)))))))
set_option maxRecDepth 524288 in
private def p37959 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x23aa909c905105547f610c80550d0a08fa8fcc7bf105d47d6225806d0a4a1a7c24146e3a3fa3d7a151c6d905451b8637086e30bf9343e0c783b88f6f086434187430482004c1ac42378432484c7b48d0f1e721edc1af836323f20dc411b8f631ebe3dc47c2826b05060a3c3a182150d063d647bf82410d1a004c026920b06b23cb41e883df072e3dec8fa824b246e47ee41688fb920e20ea3dbcd0f1e72484c10c91fb0506481c7be82372482488c7bd830d11f608f4007826504c21a6c1cb83a91efe3d8c331812f1ee20e1c7c285650e821edc1a15223a3f649041418237247a488a47dcd0f1e721a0c7c2921323f60a0c9038679097648ac32e864124323d7c92082371efa00fc222821904c6099402b806b1e6602ac91792271ef60ea47b1812f0e8200343a888fb0f6948be1cb8d0f1e721a0c7c2921323f60a0c9038679097648ac32e9241046e488c7bd83a9245d48661418219060a48fc11e86410c864862920c283046e484c10c8215042e3d7c7b18305247e08f4320864304c60d1c918523f801e0044132864b056d48f61418237242608641e892271ebe0c1491882b30c86004411e522787a6489a918c305056908de90992071efa086411d8237047123ee48288faa4473da49118399244f489c7b152239a1e484c8fd8283240e3df49119227246148ee39b8f7ea4633ce47c285650cda48be7b1874124721ede42687b711f61d42911d1fb0506484c10c868304760e1c7b851fb9a1e3ce49098f6904323d6410992231f0a1a0c9178f7b073a3dc41c3823b048209ac1478011002601347bf8f2d0d1a48c48fa824b105a1eec41d884f246e3d7c91c91fb1ec548e6097833ea46f02a415492358dba1b647c192338e5a3e028fac2ed23ea3d7a918c3d124163d8c1e98f5f06560aca8fac2eb05f60be48fa522fa4463e143418f590426343c79c92131ed208647b8838704760904200826b051e003c00883d107c20f7c7bf8f5f1ec61a34097839b067e213c3dd882d049647b47a482eb1e6607e40864865909a241443251f184320de48f8522d889201543428468a457158c2b28f7d2453112402a868508d5488e7ac921324463d8c7b8837908111fee2e0857e8f8b1f143fd522786f23dc2912c9051071488e1098d0f1e72484c7b4812f0e820e6c1a1884d0f6e23ec91192071efa19b42b28750a4473da41cd82130e82343c79c812f068621343db88dd04d60a3c7bf8661242b1a343564d0fa42608640288d0f1f0219fc90a8240a43b20b4483884e9a1f485468751f7842e09d41cd921c9a1f343c79680512426086412082390cba19e41418f7f1eb247dc7af826b01c21a340578f33244347b490fc82b0f6e486e46e86aca3ef01446878e691e59343e3798051242608640618d0f1ebe4854120823923f2191433c86850d060a0c7be85011ee2138c8fb8f691b263d647b1839b243635ea90ec4c100120d0a90dc777076e167c3c5521984ca485e00c82b69a1f0b0c6879215870a3dc2687c0c30de601449098f690432090411c86450cf21a1434182831efa3e142718f710a02343c69383651ec604dc8ca835b0eee0f7c3c585078b3e0ee2280c5070bce1402909c2d91ee148460fc8206a41f23a43eec8d30fb91f6e3ed920d9202222a905c74306b5482618382b2846f014479c804d1e5a00b40098011088a086432186450cba19e433f8683046e3dfc7c08f8509c6159422d88870f6e20ac41c88d724123d7c10a86d901520b0c15383d1080e3dc2904c2b705d60c2c18483051f063ccc7ac86d70d160174109863f04a21d041cb83591ec5481e10c80550d0a08f2902c8e72407240441152018cd600f411651ff8dde02fc15c51fb8e860f941ad51f9a3f23ce48fd8f68a3fb0f947b851fb86c60dc47b88f631f0a0f94341874306b6004c12051f980a2090432286831ed23e141b28f711ec647de1f2813706b547d67998f8301721bac15b51f38df620e448288e4a3e30f7c1aa83570026191412051ef8c1a16f431351ed842a0174177824ca3d71fa408ac9111025044e0898019022947a6572874f162d479e02d868d0499479630c86230f5617dc293489b91f2226a8f1c6190ab616f42d951e18c32171c31451df8c3646fa734c0b3059a0382733ce671cd216ca8eec6ed056d476e1fc91d98f3a1e6c32d51d7a34e080c0e9802aa3ab11ec23e826889831a3412744bb8982166c25d51d3889215dc340846ca3a319843584b3f85d603cc59f46e98dd21b9c2fe51cf89a217f4373852ea39b17340de4b3f966e03dc59f51cb8b9a06fa35ac90d11751ace35a862f0d654726302856903be471e45e89031015471626284e6a387086410d8294916718742d987a50bf91f2e3e588b2a383171430c8543237a179c31251bf88f214b28dec4790c32150c29451bb8f321eba8dcc6190a92183c31251b7899613f28dac7990e8e0d6a8d9c6eb057546c60d291af902624443fe51ad8b9e06fa8d5c7810cb522de0e583da83831bbc2fe41b78382167c0db43f39112241c45b43f187e617ec1f851a98d161b7438751a7830e074410151a5864609a28d1c617038a46628d0c1d503f9467e1de840d06660e928cec33306e9466620a9198a337466c5c783bd1705466e1e483c31b0546660bd81eca32f02c405a85fca32b04dc1ac5193842208a28c8c04b01c5) (ReplayFast.packedGroup 6 0x1002371c2371eaa08441128227005a010401e80390cd619bc7be8f391e5a3e047c284fb23a518ce2e58788854f0e74347928281d74a5c0758f690f7d03ae11b8f550c663cb401c80eb252e084494a83d107d21b8c7af82250152207c4828839246a0a9a411c0bd0bf91eee18386e5056918ce07592970c66087c11b8f55253a1efc9048f5f0f760b047b88f8107fe0df4948837b1f0a209c79c88d3007a223c07384d709f649047be47bb843e18cc94b929d24123d7c3df80eb046e3d543dd830d06263d6493e8f328f77087c3199297253a48247af87bf01d608dc7aa87bb1f06208c0578f3324fa3d641d492448f7718cc11b87bb065e1cc414a47bba52e087c94e87bf01d608dc7aa821107524a143508f7f04d2199400d8227251e0d744128f390c8a1cfc3a188f31f0a23f43a887a10f763e02411c21f0c664a5c94e92091ebe3dc43df80eb046e3d54108924b1e6647cc17b883d19f624044119290a49718cc925800f01c1492e9259296a41302cc9045245843e491294ed2971ed30f7c7b840eba52e3da411b8f5504da09ec7ac92851efd039e073801101d54a6e2e781bca52f3dec2208f68a42f1a84375921704d148c63729230a52b18cc2028f70a52308dc7aa821106fa0dec7c28f390cde00f411547bf9ed208dc9488f548c673da411b8f5504220af47b882cb05c20b7c7af8f811e5a19ac36c8039015218cc7bf827b0452207c4828839054a0a9c3df9296a5230db41b78f39251a3e123dfcf7105963d7c16f8f2d01520af411b8f5504220b847c086d9007219ac7b486331efe09ec114881f120a20e415383d1054a0bac3df92911efa4a5494987a11f0a1d0c340928d0ece15bc0de52959ee20b847c0837d0f423e12948c2371eaa00e433582111ed209ec11488231202239c27186fa8c673dc41658f5f05be3cb411b8f5500720b847c0866b057a3da41088633250a3d641368229103e241490887311f054a1610f83a90d360a2418682628c673dc41658f5f043e3dec94886331eb20bcc942529383020eac21a528d843e4a32942d2991e65495e3408762a4231b7492b51f38dba0bdc05582a48f7f3dc43df92851ebe0b7c90880a91e591efe3df8f59252601ac18791f3252a3dc294cc30f0d360a2491351f39ed2087c11b8f5504d609ec8f98264a52b4a147af82df1e5a02a411b8f5500720b847c086d90cd60af41088229103e241441c82a7252a4a5e2078f7aa52b4a147af82e11f021b6415e82371eaa084416f8f2d015220e415383d111da1efc7ac9293061e01ac10f83a904d2193434486a106ba3e0c010870b0a120442949c7bf1eb24a147af8f3325260bcc17b8f7b1f061a841969288a5274a147af80ab1ee248469428f5f057a3da411b8f5504220b8416f8f811e5a19ac36c8039054a20f44808823045a0f1c11447bfa50a3d7c15e8f69046e3d54136929124223ccc05582ef00ba49f41af836d06de3ce47c28f710e861efa93ec05d05de0844949824d0c5e18dc113927d25154a4e108882b105a2414483881f1076089c318928aa5233dec1768f710c670af411b8f5504220b8416f8f810c663cb2034c10d00d216ca908d2111e9147962cd859d23c94a3e09b821f06aa0dec7b8528d826e0e0c905528b81560bbc152525785e21a3c92b5289843e0c341d48262a50f18342be528585963dc2941c21104da0bec1255277817249da940c63704a149fe22284e308b5492e925810ca4fb489440f527b801e043293cc8d3111d1b8e11b8f55057e1b8a93bc309056d49d6909881e8c671b640548633244a0a92939c68d0d6149c634b865a8f7715943dd526f859a0ae223ec47d005549a6222856508b1499e10f864b0ca209a400d835ca48b006401082690c9a0d723dfc137043e08dc7aa8211232a0d6c1cb83d107ca09247af882d11f60a82236c67b046e3d540168041007a00e47be8f391e5a11242bb846c8f773df402792448c6702a411b8f55042218cc15286d91f020b847b84633907a1efc42886331eb220ec3dd882d103e08dc7aa80391ef608dc7aa821124ce464c317824b073a3da2933c2371eaa49961368f68a4b716fc2d94633903e08dc7aa80391ef6496c7bf86331ec6499493392691efa23ac39b8f80a4d30d7c11b8f5524d23e147b4836d1e7249b609b926b80a615dc0b55269846e3d541b78f68a4cf0d7c11b8f550cba19bc3388f851efa1d0c3b385771ed20db479c52658d36086c11b8f55042208b432e866b0cde19c47c08f851efa1d0c224925f8dfe196a319c81f046e3d5401c821107a6497c116863324c70d04930c3991ed1497e11b8f5524bb0d847b4525b903e08dc7aa80390cca464c13d8f68a4b301c4133478f80a6474a3c3c7870b3a1e3a0ecc1d903ae00aa92bc215105620e4126800705491f6648387d8a4ab20f48fc91eca4a71b747c147b58f6a0032928c31b00d60adc3258268a49f084c1cd8340a49b1ee4006524b83f23d22924c6ed0bf9491e48088e6a48b158c2b28f7d24871124236c4fb08d94906222866d0aca116a426c21900a20e141204805920a21323e6c7cd100948fe224846ca47b01c42d9522f91e623f2915c7410f8322343e088fd0ea10b9610c804d05ca08e2475c6d9042a02a427188eaa44f01ac132522384c2098c00c864b057547ce34d8f7e91d747cc15247c98f92)) (q (ReplayFast.packedGroup 6 0x225e44b8cbca55b0ccc45b52a38c3e10ac8d0457d82be15f2943c55f0bf946be3bb87889f07183c2a686249eff051c0f04f598cf208ea730c55b250d2076442881c997f42c4864836f20e1225e44b8cbe90c7240c43148019206200265dc7750ee2196a65cc7970f2a196a65bc04b02c600840744cb58abe1e543a447fb8ab61fea659c55b0c2215f2658c55b0af915e622e85789037220440d81ee995b156c2bc4897912e1dcc6568788995f072c0f04cad8b8e32ea624c1e117b320243ff4b49838a05cc79981ec956f46bc0d049d182e648d2051c61d08661c7c3d840a18142003c05149cf8d823dfa44bcf59197e187444b8b490b9e273c2f487910f3232c44e88c490c2e073465d86250a9a153c2a38bd9156e14c465a80e7196632dc30584c5019e398423880f50bc2144c467890d1159274644b8b492546081465d49cf997e1dcc30e87ab0e3e0cba45dc6a90f191c9639187250cb5225e65f89cf13a232ec44b8cb90ea61d642e38f82912f225c0a48bd8912f16e43018555197e32ec2e387730c3a1d2c2b588bb121a225c65687ab0bd21894298854d0a9e151c65a8cb3156e32dc228847100fa125a656c6030e9616e42aa856b1182235442e8cbf0ee6273c4e887170e224aa465683c923de0dd40b7817302ee0cc46248caf255710c41da52a98eaa1d6c32d52a78292474e2aa91d2a54b19d43b352a3997e32ec950c61d0b8e18b43b986290bd21ccc3d5529f8666450a94ec34707e94a5e38892958e2e196a948c5cf03750e961df83a4a51f06340fe52858b9e3da2941c8d5101e07828f7c5b90aaa47ba940c5cb24cb1b2c3c652638dca0ada0efc11903bd49863bb818d24bb0d1c1da5259884606348d0525384ba0eea7accf591972492e3ae8408905f1094417523b839a1e4c30b817b0666106c1ed886d121a20540f64f838ee63e0a91bc479097d242e486890aa46b185c20881cd03d948ce067807d1e4d48762a7862ca42322ec904c90d112d22f648188bc9eb33d6465f51ef8ad606847c2c8bb121a1ffa7accbd90c0a18743b98f850f3232ec2e387ad085610a42128c49195e3ce40a78cad0eaa1d6c7ac878c9f0b2f6465881cb0c0a15543a584070eaa1d6c7c28b490b7205248e9c56b117a240c40581e09f0b1dcc4e789d10b9e3e0e7bf878c9f031a543d54f7f8ee6187435b865b0f2e1c443d54f69830a06ea40dc8d51035202648688089ec7204c48888789ebf06143bf83b49eb3273c4e8843d0f561a54388865a9e7307148d18f3383c223f64098911100d23c60c091a091df18648f7488f8ee6214e3ae884f8b821e220e9c1d303f908a60208228907f184422e857a9057021c41589050fa120ee35286a30b6520be3cc87b98efe1eb2371c6610d5918f610d86a524b118ee32a864b00ca0992260c04b01d111b61558408864b16bc25c42d58d0215dc3b440eb864a3dec17580eb1ec608dc7aa821105aa3e141b4866f0e8211b41e98f5f06120c141858f331eb23e0c02e839f0d1e0944415882d120a241c40f884f06860014932822a88db03ac7b182d51f0a1d0411b8f5506d20c947bd82eb042211b47af84c11eb20c3c4178f3301560aa441e890110a2498a260c46d1ebe03ac7b182d51f0a1d0411b8f5506d20c947bd82eb04220e7c1a0885311e620c441f84c11e660c5c7c186dd0d1e1b8a260c0ab00ba4a04154446d81d63d8c16a8f850e8208dc7aa8369064a3dec175821106120c141858f331eb23e0c1cf805d0d1e0d0490e825085ab08dc7aa82d5098219ac332923b1f010b5631b82d51f06223c91942d581d63d8c1928f7b105e3d641cf86370c7a1b5417582371eaa084436e86d71ebe3e0410e8309059e11b4799805d04a220b448387b90c760f4415c8f71014a00340978f3907120b5231dc2eb046e3d54108882f1eb218dc0758f63064a3dec1cf86dd1ebe0c24799805d04a220b4483884f0dae3e04167863b06820d7c2048f70905f0c1418892531ebd13061928f7b01d63d8c2609261064a3dec17580eb1ec608dc7aa821110763e0c1858311062e3d7c7ac8f3307a6017405582a9107a24044179265049120ee31c83251ef60bac0758f63046e3d54108868f1eb20c141878f5f1e660f4c05582a9107a2404428925d068113062608f81111e20ec7c1488f864a3dec17580eb1ec608dc7aa821106160c4418b8f5f1eb23ccc151839f00ba20f48fc8250907713047c083251ef60bac0758f63046e3d54108888f120e20ec1518f5f06120c147998f5900ba0e7c3df8250854708441e982c10545223e17588ee89830c947bd82eb01d63d8c11b8f5504221cdc7bf84c11ebe0f4c4478f5906220c3c7c18f3301560aa441d890711df23bc386488f864a3dec0758f630e6e3dfc2368f7105c213047af83d305d608dc7aa8211073e09c4125882b105a2414483881f107608ac91b82a906ce3cb40528f391073012c07044c1864a3dec17580eb1ec608dc7aa821106120c141858f331eb23e0c02e839f04e213043dfc82f120223c438646e384a2001c1544325864a08dc7aa830d24ca3d62192c325061a3d62192cf71060e3d7c17582371eaa084419283d106260c547998f8301561b74347925505510c960758f63046e3d54200925d060e3d7c11b8f550dc649f440f8f33120a0c949088f8288030af420242d585aa) (q (ReplayFast.packedGroup 6 0x48c2476c21d2445238e10e92508f7708743dd48db843a49ba46cc2132515235e334927e91ab087490b48d3842e48e2468c27723cd233e108920083df185c0f7424984260922442c21b23490d0e10b83428683085c1a04345842e0d1219fc217067d0936109824c84a3084c128424b8426092a152c21505490a8610a82a0855308541544457888a115a22cc44508b11156222845488b7111422d42278422089a116c2110459144e30a85128ad715542b545678aaa159a2b6c5550ad907ce30b81f283d7185c0f541f18c2e07c228cc6150a31145e30a85168a23185428845158c2a1452115c21104550896108822490eb221443a47c791aa1f1a02fc8d500bd1fc646a87f0901f235440747bd92021ef244fc907113d229e483924c9113241c4444821920e2082451c8f9114d211647c88448fdf23e43f7485b9206216a3fac90d0fe9224e48688a290b3243442c48779222224a098c911026121ae488886a908f244442344c990ee1322466c87711ed232e43b88e2912321dc448447791a611da3f2c8d30fc91f5646987d490d323cc43447f991e61fe231fc9050c7d1ed648287b49193241447647df920a1f7a31fc8d70c7d231e46d863e913f236431f45e191a21782449c8cd0bc11fd646785e08b2b231c2ca47cf919616523e3c8c90b29132644f84c888ef224c23b41318fea04c202fc7cf00bd00363e3800c8f7b1ef4006535b8d1a093e109824ea6b305ec0f6c61703d94d5e1f482b50ca20acc010835a8af316fc3088578a6ab06040fe51998c2e46627c0c61d1f014d4e2e79308a37f15148df41d38c3e074a920c03f248147ce10a91f2a4ef087493b52278436489a905c21f24151ede1c087b6a3ab086c8ea51dd843a47728ddc61d237546d610f91b4a36708748d942418432090211fc219047d1196224846488d7112423547498abe1d2209ec561027908ee10c823a847b086411e4239843208e2133c21b04cd09a610d826885670874159462b8c3218aa314c6190c51189e30c86268c4b1864312426584360992131c21b04c5098610d82608b03156c2c0457b8ab615ea2bfc55b0afd135622684d488cf11242334469889211a2294c61b0a5118b630c862c8907112c24142bb843a0aea15ac21d05690ae610e82b8856f087415b452b8c3614aa293c61b0a4d14b630d852c8a5f186c29747b38c3a1eca3d5c61d0f551ebe30e87ae9eab08dc7aa435b843e0d6a1aec21f06b90d6610f835886ab087c1aa4357843e0d5a8cac21f232946b60c291ac8403187c10041fb8c3e07ea8d0c61f234107f630f81fc83ff187c0ff47ad8c3a1eb23d8c61d0f614b0e21192c2996b1de465a529984364a628ffc21d23fd48661649218a37317148dc51a78c3e469a9a8c7970f2a1c5c4e7934fa5521e1a9a6c18d085a080e30f820288f711ec2d9534b88a2125a9a4c6f30e794d1e0f585dd0a254d162658502a6871b2c3c25341808602622f1c4310bc53e063be8f80a67f1a5c369533d8c1a4ac299dc37106e643ba99cc27721c14cde4368814a66b1dcc051533388464cc60c683b4a43b18642e5921ca48f1dcc3c6488b8df6491c445532f8c1632ba996c74f25dd22a646a88a8a6571d2c3c34f838c323e0a994c471238a125c904d20911454c9e0c281bca64b1dcc3c4878d0eaa273a991c74b0f114bbe30592eea6430604951531f9892067298ec205037523c630c820511e14af60af92bca637185c0b981eca63318140a48cae9eb308647ac5317a46a16ec04091b0a62b20040d24899920622622b4c555029232bc8e38568a62702041e6930ca6234bec221481b8c2a206a408c88510214c3e040930d8c0a05240ce8bd9195d204e409891110f2110a8dfc721237d206e07d881aa5b310cc96c530b87824b6a428c90110a14c263bb878c9f53033c7d447b98c3e10c43dc5307915622528dfc61f021646fa982c5550ad14c0e06781e2a60318641038628a5ff181497ec14923dd4bee404887a9037206c22152f988e21262424c8f910920c0a97bc8ab0fd1474e30291d2a5eb173c3c452f384320e3a978c78d0d3216ca977c14f23a54bb63b98788a5d7053c0f052e9871e4ba41c8485590aa1f0e00688d30f854b4621292d09a2f05cc0d04acb9596033c68b482f8c3a20ba974c05104794b9e40487eaa5cb226c40152d78c124b5a460c8d511811fce44287f2a5c720043f6526380da0442455c91111552d7e03d807f16bd069e10e9262833b069c2c4819ca56b186410292b4a5c31e1465a89cea5b3187496c45d58bbe17540f052df900221f21d3c5890b0e0e9a2bcc55b0af14b760678535024920fe2ad883ea5b7104c22152d98e3e1eba96bc0cf03cd4b562cf85b10f114b4e3ba86b70f094b461a38f5ea59f1ddc1dc4cbd8b7232f2425c88510954b362a291dea59723e4424457d8ab615f2964c60b028e3dfc963cbd903414b160b0815900554b0e30f818d03aa080a960c1cb1efd4afe2d785ad07690ece26585fc87630ec42d883b2a57b06142e181baa57717a42f583f4a4b3187c92c528f8c324ad22f1c5eb0bc64a3a95cc5cd037521861ed886110db243443652b78aaa11442b3485f9222217a95ac5c90c511c8e39192b2918b24444628594a5671de43be865aa56318642a785c50c49220e4428882916323e445852af80fa069265ec1490341) (ReplayFast.packedGroup 6 0x2216025816a8baf005400b92b283cf1a8444241dd83ba175c0f354c58f5e1ec43be8cb8a9871b3ca31410982120416082802aa983013ca5fc0af01c552f647086ae801b003422c54bb80a201542bd54b98c92005432c81630ec632c2a5bc2690efa1a843d954b38b7a1834a598743232a52d2a58ccad296232c2a5ac7630d0215eaa59ccb1195a04dca58c05302c552be2f485eb07ed52b638f87b10f5e16743be85e90af632c43408cb8a957003c07144d389a600aaa54c52d0a5616bc2fc8202907f16fc41f54a78b7e12faa52c04b009e15eaa51d2b30f6151d60269474a94302bc08847238f5a1c8c3d7549f8d5e52764658828a85f50bc357549b83aa07fa0e8c59f0b5e12f20c3c1d1030e07f2a4cd40f08ad514e0659452a92f1abc04394958faa2382963d2c72581524e02180e2a923131428a51ef829647ba9fcc5c527f1523e2fb87aea8d705dca35548d82962cca3a3c74706b14dee0c5937aa9171d3c6c14ab7829216e40e28ab6a91311440679404a90f185458954678c1e519a97ec60502ee4bf2a42c1c52635511e0a59446a90703eca24d44903e513ae300845109d547be30191ee956f05ec55b9358918315ac4608374a90304cc0c8547f80a251f63418240a8f7107c20c8c8a8d3305cc55b931a895f014c91f44a1895e12842d946978d321a5c2d954798b7216dc5d0547786662baaa3ac67f05ce090221fc61f0c3a10faa39c177034151c62289304a8df180c3038e12a8db0fd48ee83f0a8d705cc63d54478c06511aa34c5470c550b5e16b81a69183230442e54678a9a18aaa32c1cb0c16078aa31c4790a8a12faa30d437096d4b261df92c8a8bf1c7c3d85443828e510aa2ec80903c505b6407887282cf05b40098166a8b7172c36584b6a88f05dc3a79446a6a31dcc3d693510f6151664e78786a8af0d4c1a38766a8ab171c8d741df82e607142dc81490c0a4d7c2b588b91186045440881df03d5514e06780c508ae0036448800ca8a30134070544f817200aa471c0b911c55136085852ea7034e04358544b8e721892a24d39b0a2d511e1df91eea88b179c3125443877e0682a20c0b3056d50fe390943d8a8214aa9a0c065268150ee39b8786a8734a5c3d55437809248faa1ac44d0bf950ce3418760a8631c7c8dd542f91960032a16c07f024d50ae3b99280a8531c7429354278d2a32e2a12c5b10405508e3d687b125da1e343cb87950d2a19d432d5421883e03cc0f8541f99721eaaa0ec1cd283710740f75419809a0902a0bc79907e94f2607a93c90a295056368878ca8270abc1fb541181ea07aaa07c8911051503633e8468a81711440a78904a81317247c154018f561eb4384840b2802145a0f6c1c503d9501e24185b2917f03d49c144eb8ace22fc27554058c02471445f8566a8071e4c43b5401916a20740f753ff900e045445593cda79a07aa9fec64d0ec54fee3408464a7f31b3c2a784bea7ef060c04e53f5815e03829f9c4790a4d023e047818325354fc62628876a7df013c23353ed8b9e4f949f5c5b103754fa6340846aa7cf11c428853e58b9e4f8e366878ca7c311ac33e8502a7bf080c9eec103020e00aa442c06b110946de2a091b6a7b71dcc3d5474986a61d229ecc59b0b5e06f2264c4c900194f5e364865aa7ab1a1491f53d3812e47329e8c5b1037d4f3e0c081bea79b164428953cb883607349ac53c98bba07aa90bc5bd242d4f1e2e2854f0c594f162d6852ea78710c40fe41a382ee0efc0d153c1809e11a2374c8010dd14efe05780e4a70f15149c353bd8d9a1e1a9afd35f0ad54eee301814b0e9e15aa98ad3150dd14aae0c6877f25554ee6227813f0af54ede2c881a4a76b17dc28253b38a9e083a9d8c2590f021a9a9d7c04901354eb62df875908be32b29d5c77f08621eca9d4c8a310194e9e3c386d10d9211a29d2c06101354e8e215939ea743026c00d8162a73f1e643d6539d8f5a1eac205870903e214549cdc8b1103123e647c92a8a73317742734f859f0a06729cbc42d26b94e563bd834b0e914e4e8cb80e4a723196c9c7c4d10e26149a9c6c6b50acd4e2e0ea8202a713011404d53718042058a908c64d0ec1126e24d919da422159a40bc18926e11ba640b88af2339148e02180e50032026a26ac6e90a4613529c3c4790a514e160bb83bf03494e0e2388512a703227c46f537f8092119a8e4c4cd0bf9063e0c791c8a6fb171c31248bf914622fa904c495241213929bdc18700554de685f849121854dde2fc852ea6eb07ec0ea8436a6e71aa43c55371869204f29b7c22726db20a446586aca6d71a0423447698996149a3b2c7690c8a1d929b4c5c70c594d9e2ee8512a6cb19948c95363a422125a91cc609029232f42289238918f1f0c46353618cee11a29afcf85033d4d7612983b89a1f095c68753478c1a16f431252a78f6a1fda945c0550d0a0902288c4c50a2149fe1a383b0a4df32b4658816108d149462d6878ca49b014c23452399f0a4c12918c6d1097548ae33b8464a44711e425b52178c1a18a2900c045009215ea8f3c18f23af019c2d951cf88c232b28e4c1890055469645588a0a33b18549a34f7f8b9e4c925a4c6171691244630292a6921b0d9491549078c3e475a482c5552391240e3058f7e92031a2c38648eb858623aa47cc61b239d23de1de919c845319c411448f38436)))) (q (q (ReplayFast.packedGroup 6 0x3af6a8a8ebc9def0c4c0894ef38d36098a1a2c74106893946a8a8e509dbf073498d4ed18cf20a44764c047047917be14585ee9d8f1ab4a4e822a9d83209c3ea80829d6b021c3ea88269d5f16a42cc87891c8539467288eab1d6a046c757822f0e763aee2d486190b321e3469b4eab9ca23aac75d8ead1d7b11047534ebb8b52166475d83e11d4a390c15f8e9f070e1e2275dc5a90c3a16ac30f843b08720c1c1868ea5057e3a7c1bc83b69d6b08bc30e8ad0845f0ca41174e4d89660272722c69b04cd390e30e86191c5923ae33488ea8bdf1a6c0328266845f08bc13585a90c3a16ac30f85ef07fa10ec7268ef705b2391475e83b904f609e47898e771c8539161358ef71d7a09b413d82791c893ac63508262902f055c40b4e9780d60982625d23f096d17be62585ef1dfd39b636b86fa8bdf312c74b861d0c3e105c73684130bde31f274bcc4b0c3a187c74b85ef1c913a5e30e8d5b0c3a187c2088c689d0b14348d44e459c8a3b1a2f7c5ef0bda4a72625cef318960b247424e87808a0272742c22f0c3e187421e843b068e54542d585a9076e09ac75d827b04f238dc73b8eb09d0701941324e4584c6098434d80651c8939ee03282609cef019473ac69b04c939c608c80590105313e07b80f3189d399e93a8cc29caf5454755422faa2a08bc7554e4998d210546a942a38c3a187c189843a845f0a8ca8c822f0b4f187430c8cf6854739242d382a30c32187c1058e7d02320cb4a864e498596169c1af82bd0546541c40f92252426186c30f82e11c92395c760811305d60c5c7198ede9caf0af430d861f0152044c1758317054a1b6436e8f209c93186c30f830f022538ce02d951c8b4f0d7c15183fd0b4e38cc16595151d4938ce15e9507103e489430e861f0db202a415282eb087639b41758e431c663a1493e82f71d8e3c5414380651c8f1a841324e338c36187c08945a785c2545475a434187a60e641a0441b873a092a151c35f2a16106c1fe82a305be38cc15e861b0c3e0b2c72382e11cae207c73a92250db2169c72d8e491cf6018415280a5021d396e17980ab0549169e15e85a70b5218742d5861f0b32396a151c41b07fa542c15e835f0b4e16a430e85ab0c3e16640198225103e489473882cb1cae0a8c72dce671cee10ec8f983131c910a8e738841b05c239d41658e572a160af415182f31cf63922151c35f0066089440f922500ea18642d5861f0b320a8c72d837b037a08247284e7b8c36187c17581129ce30b7c20d4e6d8c3a187c20b840f1915399602d824e9cbf124c3574e53a4ea089a20dc41b059a3992661c05d05fa547220dc32908363bfc625c61d0c3e330c21e441b8bde17b4205841b07ee0fd415583471896105c209861d0c3e31f2625c61d0c3e312c20a8c68989718746a9441baa160d7c62582cd1c8e207c909841b1c9a0bac18283091ca6392402e82489c9b18747268e5f082e356a72fce4d0c3a187c6454e4d8c3a104430f840f18d1106e30e861f28f63934634841b1ab5393616683051ca60e7472f4c4baa160af41af861b0c3e312c1948e47103e489476891f31d05391e10882bd045208941138033007a1994337866b1ce2391c1718e6d1c6639347438e7a9c8f391c74b8f251e363a1e2bb94f29897542c1af8f0b1da20af474380ed24fa0bcc62583111d920b8c7294ec9aa3e1b647644c4b865a312a743c61b0c3e54843968e87062e044a738cf1f05c639c2a90c2bd0de61b64a9082eb06220c5ca8f55218c36187c741c1131d05547e74180ab24fa0a94764883d0cd6480c1134c4b98962ae2a8ec68f0499330e661843aaa17542ca8cc6190c3e5462a8dc0af021d54661058e9eaa2f02e48d9550baa16545630c861f0415330e2f785ed1985544e3c687890d6e4aa2a76c75d29d9330e1a383f89897186c30f8c4b01ea330aa88c6af119620d2a87c061021d543630c8ac29cef169c2d4861d0b56187c2cc8e771cce0c5421d550b85b63942a84c6a1244d541e01c82248b27173c3c643a386da44021d0c3a30b260e8204fc5cb0b9e027aa82c0b906360ada3edc03b08ae1f6c06b55038066464aa80c07100d614a2a7fc6e5059e49daa7ed2050df553ee01c9192a9f31e4c20d860b038a4d6440a880910da242c0f183dd05861e8aa7bca51149e00aaa7ac74306b152fe02194be88ff1c6423f852688c3184426585410e02118427e54f3895a19dc024846aa9db173c0af8cb329da15fa275c5b709d504d609a80b7005553c603594b6a9df1b243c5524f8e82493aa76c777030a53ae3c581bd29d3012433b84ad08d1539e168804d01d1539600a802301c149ee059927b01c5538e0d78294a9c343e415f8fd8a9bf0e5409b835ca99b537ca668fbf05823ed2a66c2c32999537e7ee90fd057e44caa6ec01100420592a6dc00f00360592a6cc025002e03a2a6bd16d22560b0c7ea54d5835e0262a69c01d003e4aca5f6c67f04792b2e5658beca9a30c741314c1d819e04a229fc53f0c492bc6341823a953f2a7c06a80cd15e12a7e54f80d11839533e14c912aa99b0b14872545da8ba2052a65c31d2505532618592838dd60ad28a0c2c1207d43b69738124a1d30a3411c50559b4a37bc1998dd090bb0dd4941885ca09f00840b55043a09e41548768371208541561b7836d20a9413e8a0904f06e643a2a63c67f0475) (ReplayFast.packedGroup 6 0x581e0258164ac0b1eb43d5871f086907ae0b991b103d5580e99b83dcac03018401555ffa5f6078aafec0cf08a22412afdc2f7055157e6019822a827b075c09e53e1a7c213fa2e9c5d303c551a630480d503c5483ea3481ee81b3036490786fa8b4f169c1da55f787d242f2155c3fd0555352e20b8d4aabeb138c59655f3819a078aaf8c417082a2fd2af7c06b021957b68f2871d0a8e179c2f485270b5a1eaa9f3c53327cd4ea626293a909cd57ae40288d2abd316842fe55cb8e3e572aaf3c37510b6202a92bc57b24ae32c29ffc0f5098a4ffc0f147cb8f962202155c2ab295d579623895dcabaf1314aeb447b8f0211eaaeec0f5098a5772af1c67d08c92db607a8b6cabc3151c9a355df8e4214aaaeec1f12736575a8e2c5352389576e8ec85fcaacb03d426286070c2e0734208879303de559440a858d0fe957668b984e31fb1575e29a8512917f14e426288beabab168c3d55431885250c2730c5bd1cc1574e2e284790a8612e223ec44b08f9574629c8128ab9f1fa4092425384a649faa52c5bd294a567aa30c54308f21714a309236ab9b19f433984b6ab971dfc21787b2ab931dfc217945ea8d347ac09251e58e3a151ca3491e50c49559630b9564ab8f1dfc3d55565898a03d429a956503d6162c3fa8814ab8b13148ce55c3882a374aae0c8d100b620aaadfc4171ae556f626288ab10ee162c28855bb8c9219643b153fd8c824ff2adcd0ef22760d9c82b55b79076099a3cfc6570ca611343cf55b5815e56baad9c28d2b1d56c60c283b8ab5f01840864a8d96aa01fc54653d580aa4f52ad6d2e3024d56ae028823eab530144ac354dfa9be0e3aad3c0af0219569609b835aab4751fc9169526ab430984131806f1075567e2de8e6126d63c4aacec0bf05754d862539360ab371a1442655998cfe08faacbc6430ca21d8aacac0610131564e5dd845117495636ac690b8ab23190c3288760ab1f1a0c16d85aaab1b40fc0cc8f4cab170ec41dc818906b556161669584875b1a04027923e87570eb41d585b2ab131dfc3d854038c2e500aac3c67f0481561605980e4ab0714d49ce55818d0608faa5ec67b0ec1496e30d847924b5111e22394bcaaff107476f557d8eca4172283c59d0a0d55ee0798124aaf31be406884e8895f19f42575577850e55d6032809caae71a0c3b1557184320e32ab7c0f303dd55b614c83dcaad748040dc5569882a10446d854d5a9aa322aab3c00f0022043291bc5c50a8648daab2c4c501ea07acab1d39b0a2549fe210927eaac31aec3628cb8aabf45b489983d3228d5576225855d0b65556e188830d0f6555661838305077104f61a6817f0279555e2cb85a503754fae2ce93eaaaab087c10d83b6aaa7168c2af835b076d54a60c29529037d535620894d4aaa312fc25c8677247d553e0308043013946762aa86010fe9265e4ca8997005512564c18981005502368ce84948117022c000808ca8070734a01554d885e1dfc0c2935caa970e541c6874306b955264d689af0055551e213949aa343109c8d055458efe1de41ac5543881a306aaa0c18d085a0802a38c60128e153562068c7ca3df1d3c8f753038c124c0aa21c1772885508602294d4a49f0d9492743a386e20e8a23bc17b284104c62ac8130888f111c23b55338c3a54ca757c6811d5d4d061439340a9a31a84a68453f8c1e14faa73c0b329cd43a602390e8aa7f171c97653c3831a4f0a9ddc5b9277508a6108822891e70b3c47947bb859e1eea46bc03b11ad235618e88d4aa7b22e408a931a9e2716f4789547f871651fa1a7c34f196954ee8f193470a9e47d2269c52d0a56120426955398efa1de465c92970f5d496e2ad925aaa6f045430b8793246a07342c6887689ab17f405d84d4aa6b07540fd55338aba112c2e787730b6554c6207840d140154be8ab8fc709c64542a96d15723160dbc87e552ba2ae0d948c555298b3a0edaa93c5bd0c1a32b2a92c60f0c51548e3b98592aa43112432b86470b8615ec656815f0ec51e7e3cf85fca093410c82e83612091547e00b86472a3b0a3411e55198892112c2e684bc83a307448e554e1a9c244ba1f5c3eb0bf913ae29c84ea9f33033c7cc550d8c3a157422594158efe5052a85c44d089650a2a2dc4490896516aa4ec28f25d152061478e50a8f717042bd54238b9e15742258777282b06142d953d783024a4294ec18d0771490e2e59414a447053c3028f38a353173c9764f25851e1e1a790d1590736446a78fca5d149611445374f1b85820b148918fc711b702cc46d45d59012242c2ea87a29e2b15149114f138c1a15ea77fc25308420ee2757c57708d50f66214939e87af0f642ef83d69d4f5204099800f02c53a8635f93d6922316e448846e78d2a1b9c32d4e578b8e1dcca114e43801e00640724e37809e19f4921471b8e361c5432d45a78876094c1db45998d360a0c33c823d001e099216bc6eb24ed08be1178e56854702cc16b422f8c32187c105822f0b5216647578ea7070e0e247218e9f05461e3477f85a704f209b471b93411d413bfe3668e429d8f1bc432d4ebd8d163b1a468c21311a13aee032809897db01345f64ead81660aca755d2a90f15394633c85ab809a08f2151c6190b56187c2cc820b037508bea8a8eab1ca23af4a8a8e7d1d5a08bc2d4861d0b56187c18982a3087a0d1c1db92991d75)) (q (ReplayFast.packedGroup 6 0x171c3b9967907b220bc56b8ae902f63e0c38e8b07161e03ec262939d0a664a0457e492fa392196a43ac92f162d147610285c910ea59ea0e9c2050b92063430c877f08624f0c2f1967b03a617d431385b30a3a498a553c77724b924be4978b18926301c4132492f926224bc5538ae18862395a553c5c7126224bc553932515c12a9e57483bd0ee6171c55387ad2dc617a43998624954f2ba43b985c7126224bc205842b08862bcc43c879311565abc7c1871d0e2e1c443848b07161e4f9c5538afd15c21b2c75541f18826110c7b181f0954f21ac9568aa6ad5f24bc49892c7162a50962e39246a58f273c3ca93da90eb5abc0fe412da84a1eca07cc14707924b1a064c411098a18240e2861710ee17843fa8807103a21d445681e3195e59ac91a83dd27ce00dc064812d01f247cc3e18840a6b30ef44099358ade316942cb81bcaddf15048db938f08fe5bb6380865aadd74804b0e56e98c1a4804acf46738ce61e1ab73c18d2dcb083c0fe5255a4aa2362b71c7730f615b8618d869b244d3b1e2ae855f0be217cc7634ac1a06e43241b890b0951b2a34560808100f62bf2546ca8d173d5b7e33b846aadbb13742468456adb7172431647c18aca1f0493456d99fde41cc179906aa6eb42f41e99094a40b06142e6847a845b48141164e679cce08aa8a5d3750879440600c801101390dce1b9904722020dac875437386e641441b4906486e70dcc1b3914aadaf143458253938032004404c45a98b52168c37885e7099a4e4ab6ac12f02a15b4e3a08342ada319bc1b9803d04555b3e05591f302021f9442056cd8cca08aab65c39b2d615b26136822aad8f093400382a4ad8b0634b3f96c38bf6080aa39c3c328e507c607d817b03e15b0638e92b3283d4abe2dd92ae83cb05b40f256bf80c25282ae7c0f52792573a7c2cf8524895af60a58f8527754ea63048e612a4e04fc22793a903b94fde0dd93f7036d22360a8888d08b551de57a947715c55aee011801501c94f0634093c0ad73134429756b78036008408856b581720aeab59c42b03aa4e7c8dd85b105ae080ab58d213100a399431c8342a16742cc84983d321492866a998a18ad5f06fc0dd8061008a04d2b56c0472d5719e411f56a981720acab53c5610ab605aaab5c30f244d05762e1815d2ad55a963a18356ab570e2cad556a380b200bc08c80869cbf197c3468e5ead43198c4688457111220b2962d2c51cc15a7e461969d90220772b4dc01102215a6626a9424a96f16242c88498831752dca78818b040515f62e1857c8ddb1bb415c5697a29644041b0915aacdb180cb365695879247baa5ac5c30c2252d46595693848a0c0ab48c5270a561204086568f8ece51ec3b15045a08a0dac879568da0fe40b42b29074ad1720eca0356898dda0ad2b43c14716914f36455811527995a16262853501ee145497bd2f725b9564eac98bacad07156c2af8766ad0308140c093752cf559fe3bf87b2acfb20bc3bf82bb0dda1eaab3dc181040a0802b3cc7990f55031e222882d1066222445387d508ae031c0435677805e197c27196758922115a150c0ab0541561e1699586ace74ca40678beaace31dcc9f246ef8dde0adaa19d433072159be032828704c91b9e33a86e6acdb05245a4566b839a10440f75669830a1ddcaaa5667a9e61412ab4c727085e1ec2a6ac3bd088551c66fe8dc90d8f1b2c9a946bd8d8e1af465c53c9915604549e451cf8eb217048e75267aad253523a4c77b0e9149162db947086330ea418c83e9248a499c15d54b9804e52e22eac60b0ba94b260bb92c8893716dc24d52398b7248e2a05c5b728154d7e2dc935ea65314cc99453c5a78a1ec2b32c3812cc71d0c3b352518b364942b30c74f1bd5597e07a80f31acd597620a84171aa1596e1fa83f9063e10f2b2cc79927b5595e20b80f3060557a638e95e8acab1b043c556538e0a152c2814cdd8e3e4f6a560cac100fa3372b28cac500fa3382b27c5610abe0d62b26c4171a910f1603d83c4ac97170465956498d9612ea1e2c3c50349591e00f80250896043429456458d821e1a9b3c8ab022a03d40f881ef0b224d9aaf4c61b09961504af487688d731b0c35c56438b3e0eea35cc6b90cb5567638285030a021334ace82e9065a47f2a1ac55d286959063828502a86750cc1c645a7830a169ab1fd1e7013955c610f9570ac7b132c295488d8ff22232b1dc075037958e636784b6a87b132ca1e44618ab6186c265854108fe11821d9c61b0765118e231857aa87f03b4aef52878c36132c2a0847f236e1c0437e928689ef132ca1f44ef89ee13bc29355db9112237a9e4c0f52792164428b541b839a506a180c1ef06024b2c40c446188c2576a943c65b23b24a1a9e6c0f5279950a62658541285158de2a584bea83703cca0d5635885e556c1dc5633883e07149ac4cb5996a4a5a9e8c59d27a1494e2109252ac6305242b5562f802a009c0b1562d996216042df922caa7354e43d6562b8cfa48fab14c2c12129589e019866b04555896028816aac4719ac11344f189e211a2757c0531d5d352e20a8d4aac43233441a561f88223362b0ec57b26d632c209ec1570279586e20a8c1aac3305ec20a81f0ac2f20841155615843e086c1dd5613822a48d2b08cc0f02963102b07c13f265d58362388533092d582e3d5834f252d582633e867b1959) (q (ReplayFast.packedGroup 6 0x565aacdc5bf27aa0af484a959b2b2f21341c2865d0cfe565aacdd093212a16fc9ea9099005e01d415e9031036e0664acd97372e72428aacdd3d52132427cacd8669070e5bd4578826b05064dd2b9ec68d07361244b9e4f258cfe3c92b9ed5111cc92a2e0cc8a8b01a203545424a8b9516033459657398aca14640688ba6ab3701d40db909f2062428c84990990332138c2b28ba6ab2f0af4b7a802f00a208e4135828326ea0b0c86b90cf2e824234346805b0d62237c47088890faa115c0688086a6eb427c84e9099210259dc248868d24b916fe2df8a9f274d3c961c38f24953f1a0c15e875d0b82090411d96f5001e0044a5d85e90bd61024b9d870706561ce4923878d0b6216b43bb938f0f6e04441fc914b153e4dd48534f25ab2e1c1a2dfc2bd0b7e5cec79293a7ae7203340688c349e4b1704792857f240e01549d34f258cfe0144792823c8b7f16fcb9e959b2e715d0686b8491219d566e06a82bd0b82566c3068aa8ae7f46c4923573d857a2c2c2e0959b0c1a2c222dfc2bd019a03442df959b0c1a30caacdd62d2b3632b22dfc5bf0b8617045d5807d1bed5cee86282c321295ce658580d515555cde33f838715e21c1c13586512b2e1d9c3668563213a198c24884592e6b576c35957338ca21c1ab98c5650a3203340688c30ae5f0af407353cd870e51f22e9c0f5038a033409287e90fd64f3440485d2a4b74f74483445f88f23c5492d938f08be32ea77fc1851dfd5cb696f84428d3310440e68698ae570c3caf745438b8a150ca2293f2a81f19c422c940f04515ca69e185fb0f715c9e107820b03024e2a55bc41507862adab92c605029210445a45723a6f616cab90c4710a6e145a1d3c3a70ad555e62629578a5c31dcc97048f1884e23c2982c1492609229e45387e101f95c7e3b9939ea4df18342de875d2a4e598c937571d827e5c62b74c6052c61523e3ae8cb0a78b523c9e2419f819e18342de9303101620040cf813f2dd25294795571b8f6a221c22d57198eba592ab8bc42727155c56021809b2e27006407157118da258fab87c609019e4712b86c77327455c2e03e930cae1304540f65707812606f2b82c75d0af95c0e03a929aa1db43b4a3256c788e203b44568512a3d755bc8f5957aa7ff0714067853527fd59d6a0d88fd28c959ce3a987590e4955be20b956e9ec7110c7b189d08d330f240a586989dbf05cc1e68ede8fe31fc44405337a66e22dab31c6770f0958fe2e584be8a3b060428e55ab8d0656aaafcc6632ce9002e0ea879908560fda003c00b000e0e6c1a18639049d236634786dd05e25b1a31bd213244a47b431b88d8aa4b44c488b82ef2035487e90f824ca5ef131497b8512a96f184422e84fca82b10cc08587b30bee17ec29785af040521961b28864a6e71ddc2e793530f1219d4b315261879a05240408f84a3ff47fc3728823057148c63bb884e9a97102ca2f939f16b9343620a84111b5d342e00e80230221342610f821d07f5341e2af835a9a0b1d3c7094d0398ee31ca680c0bb022131de3a78ca298c319441ae4c5f8c0e55e25aecb5d18c231dc2078c5e98c310342098c6099ff22443eb808499fb12443ed4cfb8c3a50525f5c18323ad2d762088d4a9593128c0338482917719bcafc45db830a060421a41a18342176c5ae48a58e3a4f6a2edcd0d1a1659c419741a19a122fac68585c7032622945648207034205dc67e87771a0614c42ed8d0100fa33fc67d83c9028e0674401889b117652da67fc777118a1e2467f874b0eba072c4888d069a07171c31285e90f723432462c42324c106865648d0b0b8e23149a386251a0e17fc30785b90292340c06781dd1016200445e81a1033e491498283cd00ea34042279231112d23164528ac91a16171c29886210bb634042dd807d0a9a151c6818d050c12033c23888c526525494683844f10163c4c09f81dca6bf1ddc42948c588e218542dd8555029218149af819f0e961ff440188c511361dac9b992f8aa4b16ec44c8801092e067c227813f029251ec68345db914a188495845d182ee510c0a387fd0ffe231440485db0ba20782452d4671a0622945ae9217278e341c68085b90c02114468593691592151c03e96731a0922962e48ac92a4a342c681860726d248742a392171a0234145f58d0708a2033c2db91c52652229403f88bd112e491409f93eca35b46b40c29291008a1ddc2e4861923c24f9490e85e52c7d5c06417968925061eaa0f2c0cd03c946c639892c69dbf01ec2dc91b11dbd5bfe009835cadfb421c1398f44adf709e413990e0a677415c99d915aadf3456c1b59056adef5bdc1b2836f21d55bde877836922755bd61478f58ade714e4228849aad5f11c429b80f52891584e0e2932d25d653ee2c49613100d4bae30292eaa907173c3b981810c3e081494785e50bd217ac2d993db23ea07ea93ac2052db53bde0fc8ef690cb0f3c43296d2a4c700c433084910aca116492ed5db0d612c660198e6524ea464a58bc2d921d12c561f2835a961f19ac16294fa960f0604102953495fb06141da4af3848a4442574c47129052b5e0b581bc9563072cab648b78f2655b243ac793116d146658a88751562185c57481cd0f262c6458b85c72d5e3e0c384871f0e3a2c1c56b8b0f0c0e03ec262966b102a20643fa88b10b161462574cb1915e62c5c3cc88751562) (ReplayFast.packedGroup 6 0x1d44242857909561acc0b288dd032606ac04b9213100a21948fb83972b6e42023a8c0192202026c1438193210216a61cd8864899f0a4c25691008163189c1af822118660b041628f9f0a7a3cfc0218ea50cd61bcc46b84af057a02c4818838901ce03842678019004600943a8909d052644049c984ad096a12cc2528f25035616cc34b84fd24f217a441396c9210217bc1329395062216a435c47518de612bc31382c1016240c41c488ff06f642443a082c51f3e14f479f8043057a03841af8221186619ac13d822b103e20a49098805119647dc84082870d66121488040b18c4e0d7c1108c33058214f479f82c51f3e19ac37984af057a04fc3c7881f1052484c465909f0b7e09ec05884850ea21aba058c043215a02c404d8ff380320382058c28721021a3402180e1016202bc7f9805d26b609341cb839b073a0bac848909707be4a4c0fd8434a15b010c850d10101c1427e33582c1058a3e7c29e8f3f044230cc313835f0f1e209c93c804305263c9404e954f00ca3fcc840826d1cce1cc48504f25858214f479f866b04421bcc24284ad09663c9484d84dd08ad423602182bd01424e4c24284ad01ca3c9481fc4d708ad1e3e021822b2d9209ac13d9081213a17bc0329341030a027425a81ba8ea31a24346868b21024284032828706220992313c6f3095e0af4204453d85820b147cf866b0de6088415e80750066189c7928c3304f21d4429e903100961e3c84d96dd24f2209c07380e104560084267836f02d613f42ba90a28f1f012c07380e109ae13d4010816b02c6158c2e1845b037e32b493c8185104e53d4115836121211d461108c3304f21bcc3138f2500660b041628f9f0cd60d7cb13882724f25b7484d87512bf21cec84e4751857a15ba313c6f30582423431387510f1e06648494345825e0d123a8c2bd0de612bc16082c51f3e4234313804f006601d433590ad04562094917875121460e2484f4751832640fc1bd90910ea2158c0b2907b8042038281fc19302ce058c2b1813721221d463a087508c4f0b041628f9f009e00cc03a866b0de60af481f90310c4e42b411588270faa41ec04150ad86be427c47f836f2125427e02785771d5e05ac0b3817f239540fe16082c51f3e19ac81f835f0a7940fe0278033057a40fc115508d84f2424a81fc8270faa41ec0418627809e039c9fa84f31fe6047484d453d844230cc13c836d2c4e209c3ea9279027e01d40db8199007a0b041628f9f0de60af429e88ff0c4e1f14027903f011241ee02c93f51fe540fe16082c51f3e1bcc15e836d033209e4b13882724f223fc31387c5009e04fc242903f09e6426c249909d2dbe39845c0503f8df22dea313d2410adf135c073453d986606641b68279027e01d40db8b4d2c4e209c3ea9279007a0b041628f9f0cd61bcc29e909d0cea0a24840805b011215bc79296dd0e76426a2b7c4852782013c23584f909e615bc3138b808a7b04fc03a81b7169a00f415e86a9052a14f4242849109261f1484d84f3278114f603a808916f2015c02c8ff327ea0c3ca5080e7009e14f425d4f258f8a41d2619d06f0582424a33ec2bd15e251fc341947d283209ac0168055008e30cc33e96f505063c9484f903f219e5d0486b958d211a085405484450d1a016c04487d124261ed4732812f072e1edc8564f25858640c484c909d2126420424896770332016c759c8910fae0222619c26b057a3e4c7d68fa71e4e5bd414186691f563e747d184910d1a016c0cc9736984f1f5c46586ae953f5cec7d248ffa1460b0486d48d79d460b0475947c5a19e0b0484c478fa28240c22dfd09d0582435a257d629218904d6346921e806f00dc15e959b081200dc25782bf058a427c01c835f0e6e427433290930e5a09ec75e90a0806f04d415e80372e7619f4023828d21d215cc9e6920706be0e141bc865d0b7e0b0c85190990dc340c484890930aca243446b45bfa19e436c81f90ad217200ec2df467d9e9a0b0c79f4037826a0af433f85731e8a3d0c01b828f2e7a0af433f8573026a3d147928a9f2e8500de15e884d1e6a00dc903823b1e8e0d7c1c383791ea23d0433685bf8aca1d04097890d0ea2116c47f80d50f8a054a2b9c0472a3912be09a959b1e7641ac161907b095e1cdc83c44af858641ec257873920ed12be161907b095e1214245907500925032257c6a9057a0b0c83d8573095e137c83a80492c56485c58d924b0f0d15ce06680d1184e4f1c61944af95f64f1c5844135857a16fc3c782c3057e41ec39b90790e7241dc8378493023e3a7c74d802f04fe1acc46f88e111121f54043808b2d46015c02d81991fde41a4816821b2e6241d4224867d00a612bc38381350ae61b82b98c02f09be57e23c7c0750f1e40c4b9890928f1f16fc83582c5213e01d4ba2878f21321cdc39c909d0976426c248974789be047c57d57458b7e41ac162909f0e6e5cf63c393a6ab37425415f90708b7f0af42df93d52b365cec85f867f2e8a0144a3f95a9047a43241bf826b05060a3c33690a72162421cb9e90c2ae8b566c03a903721625cc60db8a8aab37566c9d385bf27aa0af4acb973128765d0e33f83870e0e5ce63288766ae630b0c9ea802f00ea0af48679731070e5bd4578958d21ae5d0413582830cc64234346805b2e6f1ac4a4a8088ae630b0c81f93d5219e5cc486d5597857a))))) (q (q (q (ReplayFast.packedGroup 6 0x563c11e835f070a0de432084470aae23fc7928e510d1a017426090af21760e6c13a85d904a1130633484450dc240cc81a874109813c96032934104ce02740c292b889831a3413a9380888f04c4267833d1d4a0b941c2835f2b1e111c7a184c11ea1111e09884cf067a3a94172838506be563c22a82eb088e1d447284447867a04c4752958f099e0b941af838506f23c9422a830d088e3cfc86690af073242ea79fc33d02623a94ac784cf05ca0d7c1c283791e4a19a4260866721664294443880506893c9682084c12069111e19e81311d4a563c26782e506be0e1415e86f30d52111c47f8059044602ac22a8311061a00d41bc8669088a085479290af21764374097827f0d1650ba792c131099e0cf475282e506f20e141af86690982199c85990a52bd6221a752c223099e0cf4098845505d619a416186d90de60af4752867d04722c5c7d880511e4e3e4c3338887242623244688f9d062224047d7475184ee1d42752c35f070a0e1c7c986e11f61130637084c11e69394681786e1211d23fe7fc86e11fd5115615e832e8263088c16180b1057a3e6c07380b1057a133c354833d04460b0c7cd813120d23a7c74d8669089e135c47f82eb061a0c4483e8e5108ae11540168035007e158c79d902d00ca4d0404e81ab0b9a0384adb802102d60dec95f854b096d394636c88d791ae221a47fc2bd067a0cba46bc8c91201111e057806b061e0444a84873d0a82039a098c22305861b6410a80b10d1a111c46b8f3b04ee17643a891ed05360bc409848d78162088c83782c31f36010c34682bd04ea17648f687c5a7ea3fba223c68d0162088c1618f9b0cd20af401693f51fde30cc13a870a867b19a411182c301620af41358447005a00d431f868d067a3e6c9fa870b1fdd1e3e1c4907e867b18fc346826b0cd20b0c146833d0e1754448f64447888e1a34058863f0e160a0c26090848e1702c4223868d0c7e130461944478f1e111c135866904460b0c15e870b05063e747f886b1009a02bc46f80e5111240fa385c0b10f1e111c135866904460b0c36c8f9b1fde41a4035830f29421c2c92e84568e1714247f7866909ba41dc357851f11ba41f4464870a8f1f09ac2ec866904460b0c05882bd23da1e3c46f888908ae135c3e2828301ce3e6a3e2c0e71f391e3e135878e8c7f18fc79e82831e7518fe143828d20d117663349510888f09ac223875104460b0c05882bd067a0a347cd8fef0aaf010c9fa444784d619a411182c30db2085405882bd05360bbc1788131067a1abc46f888908ae135c1468f9b1fde010c9df433d857a3cec7938f2f028301349fa41318cd2111402d878f11ba237c47092130c7e1ed444487d51cca155cb6e95f908b202240438177067a1db426d85b9028204943f487ef115604c428a85d9088e16523c7c6690d5d133e334822301621bcc15e9071153e0134267826b051a0a3c1418f452186421c01a84910d1a1d441778ff5015e039426b925d2bf11d4634684910cd2544446844cf8de602c483884cf153d1b8601f86690cce1f0493c863911c21aaa29ec27519e1133eac787a121911306334803504fe5cd437c84568447424c29e90990cd2088c24280b120d61bcc15e84c10dc2428c84a84cf047208ec02880470cf240c479f81d1213a0dc413f819916991b8615e867d0d06133c11e804d153d130684a826b0a7a42643348223090a02c483586f3057a133c33e96f5162e0a0c851909d1e7e420434693750d62498c7cf88df206201342604667807e49a2267c4cf070a00fc818453d816241ac15e86850a7a15cc79f453da12602c48358055057a1a14120835f240e09ac11184850a7a428ca3f8381206242440188199025e0a0c840805b0dc114f6058906b057a481c29e8283210114f633380b120d60af4903826b0446121402d853d206200c40cc80890fae232c1479273213916fe09796ca8a7b199c058906b057a481c13580550d0a0904111848506fe42441cd828f213a1a34a88935a844702c483586f3057a088c79f853d04d60a3c141909d2102424c2df90990d0a1d4442690948ea3015415e868504821d44851846b245a18442be90312c9606645d18493213613cc54f8379212216a609785a88ea30d7c02a868508d6158c7578381206242440188199025e5b54b6587f68b7f02c4835853d051e427414190810d1a088c32f826b0de616fc84a46e181125b2c3e845bf9e7e124401a844f057a133c33e90a30b7e0144acb86b11f3e237c260c8890981133e1c283872062428c26792688a7b02c483586f3057a481c84c86690a7a427433c96f51ca208f454f8f9f00a20e1c27190312146133c920453d816241ac15e853d00a208e41c290948a7b088c79f80b120d60af49039099092200d433486f3206214f454f8f9f2cee133c57885bf2145189e02d868d04ee093a2dfd0311e7e424c0db819906e22de2267c38721461594267453da40e4264334804d2b1e08e4851856524d24254267c3792122243484944c1806a124422c95f90ac6135c0b580210981088e058906b057a3b4484e865f008e1bcc8748573051a1a0c34290a32132428454f8f9f06f20e1437040b185820b147cf853d1e7e010c75286f311ae12bc11082bd1866189c1af80b1000a010401e82230f8a40c41c4837b01ce038447f9091003200843a084cf0b7e) (ReplayFast.packedGroup 6 0x19f6206929e8c7f081c90b45d980fa56b495745a990f6110a2c0c0f70adf11c497b453d80fa4abc07b95ac8a471d64267c753252d13063e58442896b03dc97b448fa3ca1c742f493da890f0714574444780b212440438407a92a1aca1f1c3652da50d06177805d23da03f43f2883285cb198c24584572bb61aaa05ad691022502c615e80b105ca41c405a8408844713cc9b040b58162088c16182e51f3602d483a804f186641c474f8e9b0db20af49fa80e701c213e40529197080a0d7c1e883e707c641b483996d907320aa441e88510682234c3a0878f20590d16346827524410cf61888e4685cb02d411182c3057a0b9419e8fa7009a4f343d090d0867b0b9411180b100aa0af4342824106f2481c13593cd109a0b0c2b98283067a101c0e88f271f463ec47c98fa1068a3e72203d0b5215243547aa903b068a422219ec2bd240e0a0c14786850ae60154120837904d64f34426833d207a43648558f4b216e422c1a2c1990b510cf615e920705061a142b9805504820de41af93cd109a0cf43d0908e867b197c135868d067a3d0c79a8f41090e486a19ec68d0926016c72f88dd11c2484c40287d511a2093c14c833d073640d41a290ba867b4294128903285cb02d437982bd153e42fc8588685240e15cca0c826b051e0a0c7a290c3210e1a3402d81d12182124c72f88dd11c2484c3ea824f0736429c1bf903704a30664018808883a313cc07341ab8d1a1c2a0c1c68b0d5e237490982f111a104c6347850d02021c3c46687e6816b060c09880b1035630cc83c80b5205a0664128906925323fbc0e88059006a19a424696dd023a33fa128d02d033200d4334805b04e61cec83b848d1d665b720e8c73b20ed02d609880b1035641e41118183057a0b0c7cd804b27ea3fbc83d80e701c202d439d8059006a19a422786f320ee13f4246811d2dba184444881650fae064c04241b3842a02ac02c87b48357060c01a80750262133c334822305860af40d98fab216e01349e690d9035621341c2864505ca09ac141908b04a242ac1b2839b03a2059c65b81630ac6135c095845b2d62221a0e8d08b216e42ac1cd90d906ca01d422781d12a5235e424690d301ce038427a8021067a05aa128c137232a56940b183df27a256c20d5c2bd009a4f3486c90b7006a01d4227903d036e06641b88565035642ac1bc84c08357159433481aa8367060c01a84cf0cd2088c16182bd0cf221340d98fa31f265bd40cc835f070e0de47d88fa10aca06aa0d9c2bd290106ae09786f91119060e09884cf04460b0c15e818303563c9ca408f4a83570af476880471f5642dc9e68b1721b20e141bc903d04a242aa0c1c2bd0162088c1618f9b1e76010c9fa80b1026241e415e82230db219a426782c31f36060c259907709ba12141498043088a08547f780ab0366018c04c81ab030a05fc81685ef007e41a422b805d05de221c91287b5055204bc1e8906d06aa0df41ae835f20fe1cfc3e041b3826202c483c82bd04461b6433484cf05863e6c0c184b51d36129474f85b30d2e3fbc25990770526010c379873120fa143417b81b3205a4fac792803f20d24234347888711921c3a0d9c6f301ce038401080b5296e05ac1c487a120fd060e14990ac8263133c334844f088a088c16186d901620af409884850922122c0c18215088e3e6c79d90770096039c07093f509ea006401080a522023fbc04d826b0c7e0bbc02e81b30d1a093441688fb113e0aa41e8848f0712101a247d07f195a1d040b5837b20d9111e1c2947f00a22c5c7938f4901ce038427a802102d6058c19ec5c31959060e0988491090a133c058833d205a3cd481a828d008e2c5c050809d27ee0de49f580650306173c819902f076e09d41cd8cd0867b04c42488485099e113c2228223058602c415e803f067a3e6c79d8c330086111c247906d06fa5a342c08523014202749fb80650b9e14f4834452385863e6c79d8043057a09ac31f87c50d1a19a4910448f857a04bc79d8043042a03849fa80a522023fbc135863f00ba1a343e1883323d9121e402921304d618fc346839b04960a6446944478162088c161833d1f3604c42488f3b008630cc01f84850d5219a422782bd088e121c1b1906d0e86123c3b280e70ac63cec26b94b508b6028404d888704d618fc03092130d1a47b47f74487857a0b0c7cd84911e76121435484870ac61d94247c04301c2006404d93eb0b25121e7cd84911e76010c2458487091e12142b785230142173c9fb456f889e36847898da48a473e6c22782bd0a4615bca3d45238c7e1a341358f9b1e763a6474e86a90cd20af428c81290fe617642c985230d5a135c46f888908b517663b593eb0eee1f3c5bf81771afd111e7cd86a920fe5a342ec433d82621244267844f04460b0c37982bd067a19f42238565088e1aa458b8f271e8617661b885810f0e36822c0c5810adf184407344c197061fec5bf4447962e3d4219ec13109221214267822305860af41c3833d1ea2111c7d8433d82621244242822305860af419e8f431f46111e146804721410cf62b284cf06f200fc0988491090a19a411182c3067a3e8448686f908b50cf62b2804d04a23d04146809d01424fdc03281832522170c29e908284a3159401f8669057a24342b7845a82630cf426782230db2085415e813108aa0bac752804d05ca)) (q (ReplayFast.packedGroup 6 0x198424886669f631a0cb324faf8e865a94905958b005246aa7d5c1f9063e56ba7d0c2c90ae53e762628877100e4c0a7cdc0af295652827a8c16b001e5a6a7a5c06122020442660c5b716d711c422884c52c1a4c1c2894905839616ec22880cf029224125a5cb6b169601f46604b6b80f601fc5b54f419e9a1e847a84f3f90d621d279dd2f325d13cd6a3682b70ca20d62792c8b127cd3b7e08584f69d3701f44374d2f819e07148f54d2d8eee2d8a693c44f2e1d0e960bb83330749348e0af857e9a3f1dfcb1a966e9a2b057cb8c4b638b8e4f8a4fec75d1cc127de0c091a093eb18142dd9363260906860c68777272d03a607481a093e31d744f7ce9b0f0d21be1e4886e93db0f240a58d1693cf171c958854f0d964a0430687870b5a27d228bc54726d1068e3bb93e2834334ec4f380e917de27b438480e9034657b469689ef2562348c238871f034203dc29b8517116a1fcc96e81271a4e01f47c185c916c527be0d180e913da1c7c0d095ed1a5a03dc384860f13e214d4a4888b50fe64b745f749ed81d2068c4f692b113ee18ac312859d0b921ec44f78d2293ef068c4f685310a9a279c4f889f70c4627f262dc4312b1127f607481a32bda34b44fe8b63040a2fbc3708c5893fb03a40d192b11a4601f44fe844f08a234cc2bd813f17de2fc606781dd159f20344ffc7ef183927f603e85bb01d2068caf68d2d0c0e4ca40678bee93ef03a40d1854d13e227b49589217251e18a42ce85b52cf227dc6998d2328de347c228856917dd27de0748b6293db068c2f4860f0f5e27dc31080e713ce068c30789f101d22fbc4f680cf18b23b7c7d249f78346183c4f880e92bda34b407389e70a6a068c30789f101d22fbc4f680cf18b23b7c7ec49f181d2349a4f7c0e9034657b4696820713ce10cc0fc842b0a6e068420280f7203127b60d1860f01d257b46968d270dc22fba4f3c0e9159d1ba607a853708e205cc37492ae811b181c04649e582f6512244bc1770a79218e30480cf038a51748cc40e981d2225c431497b877a07c244bc1a30b8e25ec4bc973e90c72fc4074c0e90346171c7c18d2913da27bcb9f40e98346171c26b860901d2225c69789e50e96218c3c685ad13ce34d44f88d250a9e27d625b963f0d0250da4f8c5330b6e1144a0280cf15a1279e07481a30b8e218c3c687771a36182444b8d2f13ca135c3ae84091a2a039c56883bd019e3f1a431c60901d2225c69789e50e96068c35486cd0d9634940468d3510c6316c9ff8ad093cb13140d187870d521b2c74d8d251a6a14cc23885b708a202343d09208912f068c2e380e91a6227f44ff8547112e1e1c3c486c113d1225e07481a30a8e4d1c69a84d713ca349422885c71a6227f44ff874b27f6279c4f4878d0d521b3444b87c515a127a62d687712721279e0d185c70d821d6c3c684091a2a1ddc8a883bd1a3527962a393470b8e1b2c3c38f150d025182074c1a3091e068c2e387730f1a54fc4f489f101d2223c3aa89f713ea273a074c1a30b8e1dcc3c686cd112e54fc33a84d70812279cb9f8023002a19544f280e926d63c924f3c4d70ca611244f394d91e4b1c1c1e3952e93e748f4b4549f1834627ae2e3877324c927a64f881a32a7e171c3b9878d0d521d2c304808d0d96068c2e387730f1a27ac4f491b0811b16dc228853308e202324f8c1a30b8e1dcc3c689f113e646c276fc42b08093ace1e192fc9d4b1dcc9ed872f0f193a7e0e289109d3b0054b17959e9d374d1c730952700a615349b04e9986125aa20e0c1c107f539de1458e76996f180c65b4e518bd21bc2698c7750d6e1e32695c38715e10dd642c83748347068c69c4d21855e0fea68ec85f233d3466a4e838e9a2301149d04cff815e464265ec3c318af05dc5bfd31917b232f25b0c0352bf12d7e067920e959b1c4437841a3834634da4fdc7092d0927e62bd88ff8eba058a0c8c01f00520644aae41a383462d7c3c341a396fe2d843b98acd034601ec03e8897248634820d1c1a30e122b345bf8b6111fe06844fd89f90ee64a0438b871d0e2234849548d2b0b76344423880f70a6e145c45688af0d6a22649dd92f91a621aa434cc5c10f19068e5668b7f16c227ec4fc87732dc64f6cb3c86bd1a4216ec03e8c5719fe32e468887591a62052c9dd88c30f9a068c68c84310d31315e47f8b7f16c22b34b7187732cf234744fc89fb27b61af4690840b0d6e1e342cd85c11a62394462b84311a3205dc1e18e5fae5a4aba728c40b03d23b7c21a93b1112d1af63b985cb0d7a1e32723c3c92d7933fe3ad875519724a5c9ed4cb78b6e15aa619d6fb1ead2dfe69b87730b262d7e4fd89f923612ba63b996e3284e1eb247fc8ff13f227ec38f8d37121b1dcc963859291ff243447f8c56921b1c7c21996e31a6d23fe69b81e928621c7c5b089fb13f21dcc9ed96e3258e1e343cb87870b3616d42e0869925520c34353489fa3ea080a34ccd111a3a315c34c8d30911b014c233486f82963e12431c5c717e23e0c6948897242e4d1c10285310a8e039c56880a11a5e033c5af93a924963caa430c6cb28c50f160bb83c488c3184423048518c165a1a3fdc86107411f9e437886307411f3e2a293f28f9719d43b0864d0da51f1603f878e8f83033ca2e478f8c025bca3a0c07b263d1cfe40981ee8e1715349a346e18c124ffa355c14720bd) (q (ReplayFast.packedGroup 6 0x254a489c8ff124a1464489891912560f0c0bb85e1247224a24a3c99d0b8e043c00b80250c52183c0718947148228cc2c585e1132e254a4a3c5c70c5241f449689f72e1a27e44a34a53930e033c51949478c1e18344a385e1092927de0c08025003e27da4d3c0f5134d27de4fb81112a69292609f963a948b1b349954a1b8b624f924eec77307b127260a49472929f051c4a78a1a933b2724496810f147e29dc49d896d133a005c012801f12c6277452b80e31492026c067853500fa3cb47938621040e42243cc8a82939329dc49d8a45139224b44ce89630dc2295a522c10f147e009400f8a77040a2c1c4fb8110943314c42628a52932f005c00f809b089200a4012921702ca28644c589971232114403e8f469433286428c923314892866224814920723e4c22880cf1251269e07b89a693bb112400b844b003e17144ee854f1c9d180e2e68cfa821f043c53b810f125a180c4b6899d0396005c01289631276295c8228793040a2862301c10f125a38c47d38a6d133a180c3c985550c2a072c98c880710ee13148dc8a569f4f4cf453b4e7d87864aba718c10f125a39f47d38e311339411652b893b2aca2722821c4510ad138c60e58615002e009400f896301c6295c49d84c50c12033c98193ff100e1e4c4e48a1910ee081404d896d00fa38c27d3c10f149139f60878a769c9f026425c4a679e2651fca934a4388625b124eec449089617142a7963892c7112400b844d004a183c7c191b90a9a16f49f084fd0e0a03824afc4310f720634b61495b86fa4ef24abc07d00f6276a4a7c449027e05244af8a6e86d34124821836506d241123cfd4cd01d11b46b7b9696864f099c193457f812e1b44a8c41f386da4292087c10f0b8e18644b1879f0afe24b44ee81f303221dcc4b841f3839a10444df816f12e229942f095c912b6255c4a784c508e214cc07d8513273607ca4eec10f0c32258c3cf892d284627745328a232aca24924eec10f12c61e7c4968a6702f6073453285e11256290c07a94110a6e206452e87ef2ce250b44ee4a678f26073430a84c514ce467440a919894cf181cab2851908923c4c09f8f391231294e303855508a216dca018a47914222e427287a10acd043e4b1879f0afe25a40e6841107a224b4012801f0416043c49a80f503de3fdc73e8115284621e451684392ce22784514c3c10885258e2bf892d12c6162c53f858b1342162c10289f89433185426b84c50c124c0c06780e3100e393c43b49f98892005c0128a650bc2485c4a18a5d01c63c7c0678fa692c725a453285e111fe251c489895b12ae258c0e5930308a2264e40688a32e1d1e7e49689c70afe252c0148017003e009430c94232a920f44224855d14ca17844dd89b7123a076c4ba8609019e072c0f1880b101a216c451970f08a2270c7899527242e183409f815f0e9606a43cf88f71431162e0c095328aff24b42c589f90c3e15fc0b781771336072c5168777132629ac488874b14fe028c3dc84310bf6562410183b9277a54222bfc92d0b1627e44cd8a290cae24b42c589f903260f4400b802914d6170453f907d06ba28b42bf875d02c6100c5098147066641422bfc7730b82182c3c981cb0c2a1124656857f0f0a17a4308813f0d964f6c529932f148e1c2429995bd100d28a6496858b13f2266c0e5891116fe1d2c1e687870d9a27824fcc19311fe171c83e8a650bc212544fc8a45197a28824fcca2902ee0f0c4fc4a29945224944828a2293f3072c00b8029004a007c5bf851929ee27469818bd9255d125600b8029004a007c24a89971232263c4c589a582ee0f0c2dc92af00fa1144401889b2c1917862a7945a8b17064c2c589cd138e18743b985c720fe06440b78d2d134a0f344ba88ff16fe270a2c5c92d0bc2162c298945b148e14cc4fc458b925a178453f89d1103222c440a81cd0f26064c2c589f994a627e45338a6a93f3064c22480170052170430889f91959162e3b9861d0c2a1314303919d0fea29ac2c585c10a26064407d95c9141924ae532892a8bc3171c0c988ff0bc229bc624c773260217a483d93da8bc3274440e81cd0f2618542aa97250c06178453284c5131d299eb92899a94cb171c7c14a6387862dfa530c74b2a7d28d6199840d227923fe224801700523c4c47f9526944b312468b49bf8eee41fa4c9c5c10eee55724afc5c10eba15fa496c993125a257c5318a6714ca186453087730b8e41fc0b7908f100e202408a887b212228d491a89bf20f2028c51295310786110a848c82f27460642847c60b265e078451a81c5274626fa846c54d0c1e1c1427e492d94ce24b40c0953314c924b6225855d14c6172467d8a25137e1054532953314c617247c1892c9a471d74691508b8b8615ea844c61f03aa50d2841c60d2a4142060668fa49a47170c6915049a08641241b1836721e541fe30c85c72ab90a4614896ac895f12bc838507d8eee41e283dc7310f1941e630f818d2ab929362db932c925b293483c892c94c3112409f81491e26298283cc99302de07b440a8809038a4c0a83bc5f30bda16ca6b4c0f51ad141d6704856f1c4941ce7d98fbd05823f3a835cd73081e37c2834ccab1c361b84712504181024c7a81fd4bb2d5540f616c8d2aa07703540668b0ca0631c0c92f502f919a210a098c6d702613fe6028838504713fc61b788ba9fdf) (ReplayFast.packedGroup 6 0x24ac0c98bed1d1518be718862e80030004718c66b0cca3b6c39b8ed88003000441688210b46169412183b91dee18beb64802d006600f471c8e8b1c623a8a000c5a30b4a090c1dc8ef71da60e74136855b1ce2201440f800126b6093c76c862f2d9201040198ed529e638e2000c26d0ab6000402d96c92d9a38e43388ed929e63b5278bc05d05f2092277bc35f06c2593c7654e719da60e741368ef704960bac7384ef78d1a3b6476982a71d831cc476e4e719d9e3b4c1ce85a30b4a090c1dc826d0abe1584125824f1cca002471c8e711d960d741ac837b06fa0ff47458ee1065e5b4414988291db2232c3714e719da60e74207833e9c9f010c2ae8561015e5802718c55b0ac235fe0d7816497db156c2b0960696bf3a3c0cc8e3e8a7709bc019836d03323b04b6443f388ae0fcc29d4131823604c2566c68f19862a0eb10870e8b7f16fc3e84a6d8a1a298666188330fca040252ed22d2b5632b252bc32d2b460a524a7c68b006609f4249949f23251aee14183b68c37138c78b453f8cf65a0a1c2c4e11e3108d611a82e8804b007c012810c86033bdc18081f90a8e082a1b4c5b7256d0c0618081f91dee57b4105430183f2081c0fc8313087a1aec77b861b26a6061410593470b9214fc31285e50bce0c040de89f9070a11e4a3083ab096e1a04342839306d236a21c2c3132b6a0184ab3809d050e0a341968313087a10ec70d80e9070a0edc2d685270e5a382470d8c4720761be458f85391fd10e161a383df0eca53841d18d8f0a722b9a180c1f90416172431285eb0bd2179c2f28ef70a7e4d1c189843d030a1aec9a9843b14a6559c09f816b035e0d1c91b830100da043405c83f907fa0e121d7c48d2e8d0e1670d80e9188e40ec0ee880d19562c7c7048d750fde14e4abd4301862610ec21e8a532ace05ac1a3861b081616cc29383af06020e141fe8295065d0c0638480ed07f20a5c6238cab1aea071418045218c36168429085fc8d773bdc18981f925321cdc39d8731040e082caf693470a86172421d843d0c4a179c29396910b5a06145299567076e0d1c35d816b129d0e8e99d83a3208e0dbc832494fa2024f62378c74f187d1aee4a786cd0d761b143b286f1086a10ecae385f72ac2008cb4846f1929e1bc40869691003a134452b46f1804602e405d91d90de2295eb60865b0e9210f2529c01b00420432525c4352b8e10ea520c485281928de1b6904c9467138c49443ed8dba0bc471991fb05490fae1f683ea946300bc517c11f010d04c602e8130867b0a1c19e413185fa029c0984a239fbe43fc16291888ef71dec9384a2183aa505a507c46527f6598a506ca0d021e57b4507445989221162503c2f72d9d281601a96a0925301044944a01805e39c21b3c60706cd27e605c8faa93ef1e5c56649e38082503a4edc5b9260927663bf970092a715844a9445b8ce2116a4ddc2791fe119b62dc96e88ccf19b4333494f889a253a4d3c2db29011bbe1738bec817f02fc377499d8c22473a4cbd50b021d262e3cc960a930f1114a29497d8c2a56f24a9c5a52aa5253eb23810e90cf1e0492948658c1a5292002c66110ca0f3c002961710cd116e020845a8d7f23f4981443f887e09a4037923c8c9b190432687750d7e251e34c8766883b0734a0d841d266d250e0e295f2925b2e140a48c0e8e931e6c3a4492b83320222494c671293208a219ec0650679249e0278e3709f6529ca06432386465422231c61108c524963219738924308ec11c864300220ae248fc66b2a050d9e29a957883e70d9c0f943218642545a48ccc15171635fc0b38913828e415a393c727030210cc0859415040616b49bb46e981f6105c0f745e18a6a2d7a24ac5c9040d121e39c862c884b16c49d1416f995a0e2c2bd4117ae4e526a087c495021e045c4d9899d084a24b44e68a65137617844db853308e21dcc1ec8975123a269c97b4117884a18644ce810f125a045c4df942302de121c4a98a4114ca1784ae48d2d146628c450289d908e214cc2dd80fb079a020498a457f8b72181440a86b514c258c2243c99d084a045c4968619284620bc4b885e11a5a292c4f183cd0dd2250a08bc99d084a1254087892d022e287c53285e1144628842998a2f0ee6352cb3c943120fe1c24500816f090e260a214c1c503dd045e212899d021e045c4c381c52346182c40a880903c629945298926822f045c4ce89dd084a267449689a10c16299452e93ff1285045e08b899d084a24b44be8a650c1624849ff8a06822f007c3278269004a125408b8415125a195c01480fb08520d7421a900d20020e6c8084429925a10540bd899d084a10a453285e11232263caf2898a885324b407d8025092a007c08b841502f610944ce8449038a468c40a8115101221e430581e1261604fc7898429087a253c4f1902312e215fc5328f1e8853267421285c70c3224b43b9967921221c249f285e1123e5abc4ed4425892a26740878a3b14fe244c2148425141a266c51687730c3a271c8d1811510f24c2c4f0967112d2064455b85c114d5244e0878a3b133a5c7c53f4495892a043c51d899d2e1a29fa24ac99d021e005c01485c720fa251c10288ff02ca244c49285c720fa043c4968017004a007c53285e101c61254494970d266a28dc5298111140a052407b8f869253112452e8f1f129e3e62492c9712e1a)))) (q (q (ReplayFast.packedGroup 6 0x19e476c878b097a09fc0cb40539d9a073c71c8e8b0062000475b855b0b4a165c0cc81bd00a609ac141828f1d7e3b6402d868d0cc2498c76a9229090a5cda029c1cf1c7206640008eb70432156c9038ed50aca2d54139827f1d7e3b6433c869b00a5073e0008eb7043217c42ad85a30bca165c14681cf1c9e39541c18e8b06f615cc76892070cfe1a0c3c58ed50a0a3b6c770856509c6384a1c1c0011d6e073c030828d28423a8a0e7c0011d6e0a340e7837b1ff23b3a1bdc00106de3ada0e7c0011d6e073c1b7c2d91d9d073e7458e7f1d9a000475b828d0bea17c42ad85a10b4616942cb85731da2481c32086831db23b54770878b0aca33c413a8ebf067a3a0c297830d1c3a080c28c80f51945066e024962a82a719941389272825f121405040538e6e1cc4763400789222812002c5e50b2e512a000cecd1d9e000475f85f50be6168c2d2815300a60b7c097837b00964fd4002955b061a3b4c1da83fb0406499a002c053025e012c16f855b0ac2059407080190326054c1c48ee10cde0dec765800700023afc197826b050e0a2471c8ed9137600144148397119609a434486ac825f3a8c02980011d7e17d42d285e50b2e04bc0cd830d0406081c10581bd00ca010c14392b10139066e0008ebf00a60b7c07385a50b2e0cbc14381bd033504be16f80e7043617c42af855d0b421794035830f29424fd402796ee80a7054c00380011d7e168c2d285971caa00e40e78e3904f204bc76c96cd104a209c43487d500a63a2c0de8199140239fc1878ea306023b4c1b7837d0f160f3c2098b7286df3b4c2f985a30b4a3b2c1da839929e22e42029ced91c72168c2cb838906f61e2c0298e7f061e3a8c76585f50be6168c2d283011da60ed41fd83991b5e103c6a840538ab61584b518a010922064c76a805302c904be0e78e3904f2395401c8153000e000475f855b0b46169434d8289253239fc02c80a7025e28040c981991d160deca6d8e4504ca0c341da412f84221f443e98821045622ec31a8ee10f6a0df41c48ecb025e3a2a0e7c15300023afc10d85f50be617c42ae855b0ac2168c2d28065050e073c13d8ed90d364a64a7985ef04ca030476a8d1f061a00ac1da804506fa3a2c77085650e6e3b5472a85f10ab6179476d850509c638520e7c0011d7e0a1c19e8e55043617c42ad85e51d46073c74583831db21a6ca7987371d8e3b542828edb0cea138c1b78ce48707000475f833d1dba00e400386651d790dbe2b28ee083373e0c1074197892233820a9c1971c72054c745803d000e000475f833d1dba066c76c866504f63af20cdc33d043617cc2ad85a50d3653cc2f787371a3e3b5476386751dc215946d1419782a63a2c00380011d7e16942cb807504f206640de8b4d032e0a242d185970f162e0a0cbc0070b2e054c2d28075037a3a2c0cc8279169a00f40008ebf0a7e3b6cb1388270faa065c72a819b1cfe01640448083023a3b5c16f828903a23b642488ed4833701d410d855d0ac216842cb806b015e00ac0278ed525323b6425e849116f1065e00382790a7e3b6c2cb81530b4a01d40de8e8b03322d341628155865a03a20a9c0070ab615840ca8e55007205ac0b3804500a6064c71c8ed504f219c411588270faa280473f81531daa19c40038e55007209e4115882724f2000475f8edb2cee4a6476c415385c21022003c35f06da0dbc1b08e8b1dc23b2c0038ed904f6065472a856124d6054c76a81551c71065602596a682ab14fc76d80071db212441628a32800f19d4b41400184860004003835f06c23bdc4a98ecf07be3b2a003c00104da156c31788270faa001c338866b0cde199476a8edb1dc23b6471b94f31caa38e401c805b1c62021c041848503323abc74540078002001c1cd8ecb0abe0e5c2b0835d07be3b3a003c0071caa18bc40f8805242600041368ecf02aa065471c8e650d1e3b020cac2df05260cbc175831504961a3c76e41558bea17cc2d185a50bca3b64346935b1cca092c02b800900ba38e41758e7f015e393c088821f2aaa3b2c19f83d105be10dcaf496ba800f18bc5178ed50082209c41287f9103e2014909800104da0844003819682a7156c2b08045070605aa003cecf1d4601d422292791c5e157c2a98561039e3a2c00383df09120d747708397248215941f180cf09be05540a9819503360024127935b0d261a442ca889b0932199a003c2430b4616941db8ecb0736001c09788d30f860d0c1e8805d0c7239fc12581f905d610d2244c55f0ac20f7c1be835a87c7156c2b28518839f156c2b080451afd065e3178a2f1daa010441387d5103e20149098001081609b471785530ab638e402d8e310a76020c0438e8b032616ec0cb84891d9e059c1c4837b1dc23b2c1cd83e3249e093c0e786910f8e21cc3c983dc945f209c3ea8bed1caa39c441488cb04da156c5178f1f1c7253cc2548ed927d21a343718ee09e3f00e4000826d0ab6158402d8e310a76020c745819302c938c608c8e309ce30004136804900a638e47458199140238c673f83011d4528be5f68e55007209b476b8a2f0092014c71c8e8b00b6047c29d4a2f9dae395441488cb104e1f542f8855b0bca28bc76c868d0d5e12149f08466945f156ca7996df1c72121402d8a2e97db20a446588270faa09b42ad804f242a3b64a7996df1c721214019805b0112) (ReplayFast.packedGroup 6 0xa0c678814f17cd254e3cc8795081604cc3bf88bb030a585420187970be618742e794232b163d7c0de883b0cb6254c3ac937292a7254c3c5492b8f321e54205877f117606143a5892b0b9e1e2c0de895385220e8a495c74f0f321e54205877f117617a41e98c771233081471348d38f321e5420581330efe079c45d85e903d2104448983d32cc2234a489c77f030a585430e94231cae082a469c4110f321e5420581330efe22ec20185e907a61d9483288d3029e308a469c7991bd522ee0c284dbab4a0ed20f3c13308161e6420181e70cfa136c20b8d592a9a335c1e390b089b7102c099867d03ce136a33ec7950f324a14ad28f5e89b717ec9e187991911079e2fd813327861e6420187950bd210440f395a5250a0f4c3b28c7721910f4e2e1925683cf04cc0c2877f08160ed2099c40b0f32100c3ca85fb06ae22ec099867d03ce0f4c1ea935518f50f568cd90b087a7079c3cc84030f2a0d5c20581330cfa0f4c6e842d59eca456c16a87632ae619d433d915121de45548ab849104fa3c6c4f143d383ce1e64201879506ae102c099867d11760f4c1028c7a87a7079c3cc84030f2a0d5c20581330cfa103c45d87970f2217a48cd913b1dda3bc41ea83d32246234c2de9257027e244c8ad82d50ec655cc33d915121de455c78d8c190c164cbc4038b8f10ee4c7c26d8aed00f601f449449138bd21d2ca588c7b1aa20c248d348d3a3361d9448c874f22b5079e3cc84030f2a0d5c20581330cfa103c45d877303ce234c489892b28be2fd2495c5e9039624ac3a78a4d12224ac45c3492b8ee6517c6a6491398f24cd46a748d383ce173c3b987950f1a4a943c441e78ee61e64201879506ae102c099867d0f2e17a42e081e7195a54fc2248a2b0f161b44467cea123f9079e3cc84030f2a0d5c20581330cfa22ec0f388cf043a25444c0962f028e41441e9904c919f17a43cc84030f2a0d5c45d8133081619f40f388d30bdf00a400b844902c651ea0f3c75903ce28ac2f7858b135d17be3ac81e70b821dcc2058cb918f2060483b869f2dc5079e20587950f3217a48f082052dc62d744d789ad0e4904ce45d840b0f2a1e642f4891303ce04cc8f096e32a7e1d642f7820516ba26cc4d887248bdf244c0f381332a7e233c20988bb0f3223fc2f789b1266a280a2f7c75908165b8c0ffc795252d04ce0f389131256233c1de88bb0f321e541ab84030be617a430e925703fe32b422485ef297252c450286d102661a1441d8cb88bdf17a46568449077a102c3cc8a050436147464441ff8bd21e54489892b24ae079c46788bb0f320d5c20185fb27fa322420581ff073f060410281fc83ff0ef42058a05073e006c0ff91a6873f058c1cf800f03ff0c3c13441e7922624ac46788bb0f321e541ab840b080617ec2f4895303ce080c8d38181296207fc1cf925683ff17a42fd82030302469ca58875903fd0e7e1de913b042e04fc2bb85ef088a45420ffd6e30f2a1e6451c8a3b252d079e467892b1226254c0f3840b03ea1e646f787990bd218743b996e32aba41dc34f91f5275a28e465c41e78f321e541ab840b080617ec0fe81ff0b621ec40f390a7073e421a502d13b073e442a4a9c8bb0f32321a489c92b11761e644898bcb190a321c3a787990bd22abcaf692b11f06320c63f8c810b6e14dca4446298bd218a2489c8cf08260ef43cc879506ae102c20185fb0bd2244c0fe818102ce254c8f087652df244ea4a9c7991bd2104c4a949138f32244c6ab93351bdd244e1de8799080608140b38953183e244c5ca495382ce1e64201874f288e2ca45b4814f20ca4cd43b2492b919e0ef43cc879506ae100c495839f227524ae2cf85fb081624ac1018799119e0ef4201859d08161ec40f3910a92571e642ce840b28be2d72467c40b119d234e3ac92972dc5233e3cc8a1d143e233c72b8dae919f1e646d648bb882a1e642088dad082a1e642088a1d143e102c72b8d0c914f17a4426c2090b8e4c023e3d1fd0d065a3a3e1c5e9251d1a4e3c685930b8e0822348c7a722b2103c8a790b108860c0443c900f10d6199e17b83dc8cc30bbc17b911a8c730eec31ac3232b110e96a21858707490f5e19983d7229118be98892c08c37104c57945ef877a453c807913b20ae104c19a8163005a012c0228fc71eca029c08c8059114d16fe1de90b08b2b0bf4178900b2d6a44821ebc40d0666450c0fc900b05ee53541eb886b10f115761e488132afd154e13e90e08a77158468344898b9e46ba1f1c421154d0e661de833322750e1621393de839f073c30d8f1c845b19ac11686fa870719aca7e88ce863f0c7cb54437b83f2082a1b7c31b2d51093e74a8f230aca3c620e7c4df0709065e1428e8280a717ccaea40318ab615842d2859715ad00060008eb706de000475b8053006234ac7674031839e38e40008eb700a651fc745803104d60a0c1478ebf1d9a3b6402d868d032e3b54248892b0fa2484c127839707361edc765419780b6000475b947f1d1600c42ad9229251612141af8381125616fc7654053839e000475b85a30b2e3b84029819704d60a0c1478ebf1d9a3b643c5866106f61a144268ece86f73b643468e3900b6000475b85a10b2e3b5425e803509221ac446e88e124261f541278089077e0e6c6c6837f1d95065e0008eb700a238e42d085a30b2e481c11e8ed51d9a)) (q (ReplayFast.packedGroup 6 0x1e641ea81b10f420b541eb84f10a1e30fc651857190a22ee2278c74b0f4a1e642018795086207dc1ab919b2dee44ec8ab867f06d6415c0b38051268e549c8f1849d09e10f5e1048def18862ef4218814720aa079a16ac7a703121e64201879505aa10c410284330c6a0d5c6f783d71ae10b563cc81890aba06c43d0874b07aa1e9409984030f2a17cc2f4861d05aa29dc6f78ca714e6389c91d85c307a6374409f95a503520edc0f396f7107654ac33f8cb885ab1e640c4855d03621e841ea87a50f4e04cc20187950f2e17cc30e85c905aa16fc8ab857122b116fe0c485c90f3215740d883d50f2a17a41e98ca30b2b1464af68f831c3a1b846824571ab4a06bc0d496f71eca557410c80512b0e51d433f95a92b32448c7e3865b057a09ac054883b07da442a16ac5c90e961e543cc85e9077a0f1c1b8836503ce28fc51e8deb1b5e335c65881852ac256940d7859483630f540c4879908061e543cb85e903621d943b186750ae2170c1e995a5035e06a416a83bd078e18d410585958f4a17cc2f4861d2bda4ac47c189f314ae0edc66845718f2a55cc3b287a50f32100c3cb85e90a1e10c40fb8357233656e489d82d50ae24154312907709463442287c63f041106c61ea81890f32100c0d8850f0b2a10c4104863f194516568cd915a8a1f07a4104850f0c7e059a287ce6120ca30fc0a38bb883631e6420187a7231a0f543d2818902661e542f4861d0aba182c2df81b107a6389c2e495ed0a323e0c70e93ff1c2506c60e28f111e1a1e442f9813f2b4a06c40d48f3903c21b448ad9077100e0f1c08a886b10ee07bc36d85950a1e0f7417b8acd223a01c441d8283061a09922dfc7950f3217a448c83d30b7e32241028dee8b7f1e943ca87992b4a06a4368915b07320f1c2df43d58f4a06243cc84030f2a158c3a7876507aa15740a790652b4a06a4368915b077a0f1c2ca96130b7f16fc31ac431040a37422dfcc7b0d76314a2cacdaf0d76335a2aecc23188608142e495ed17aa3e0c5558c3b2aca30d21eac56302ce41940a7948c83cf4cbc0b6887483131e6420181330312079c1ea87950bf64f0c1ab8c23073230621eac7990f2a17ec9e183570f2e1e442f483d526aa1e9c219928f1ae237bc6e89055077a4ab48a485950fcd079e3cc8403026606240f3855d194e1f0c5a2921702ce18e22aec60b0f2a1e442f481c510a242f43d390c70aba584c91d85bf177a389c6e883d3085e04fc6b881e1100e04544358667283916fe3e19217177115763cc8def0f862e620f3c1890f32308c0c485e918862f54af692b128ce485c3158c3b185630d450c8c3e831304cc3cc84030312079c2f491e10b7e42f43d38bd32476305c21788d317f6157459845bf8f3230820f3c5e923c21e6420185bf0f3204cc201863483131e6420181e703d2062434f41e78f32100c09985e923c21e5485e87a711760624b0988512476079c469896512d22edc4e785c1248d234e30e9669284624320f3d0bd0f4e17a48f081e6917717a48f087730f2a1e6451c8c87147621444e78593172d1a7e2f491e10b7f17ec9e187990b7e36b22a9c553222d062609987990806062431ac69f0f321e542fd93c306ae17a48f090bd214e1e9c19981e794562e34516890c8313182c0998799080606241e4862e831317a48f090bd0f4e2d0c4e289c7121904ce3cc84030bf617a409981e703124f0c31a91e11176321c20795c918c922ee2f491e10f32104434f8b968c6b18d40c487991176104490b8dee91771e642fd813303124f0c0f38403168a1a7e1e490b08c6b17ec09981892786079c3cc84030bd2059c34f86350eca478481b814f02962cc234fc8bb0c722d042088b948c73051c81b46358e9e41940a7814b165210445904189826606240c6840b0bf6080c3bf83b5236a18d438f871d2d6d18d620595888a3716f492b4189826606240f382091a5a1dfc3cc84030f2a18d42de81670eca146c4d6463583ce08242f493008a3731dc20896608313079c099877f08161e643ca85e90312158c3a786350a3618e4426451b83ce081c8da81330816469c495851a8c6b059c20187651359146e8da813903ce04cc20587990806146c107418983ce234c8da840b0266062410f87990f2a569401481390d3e469c3bf86348d3f1dfc20587950f2e1e6410488bb1cc23c4c8f186810cb61a7cac448d38312079c099840b0f3217a431c8209117616f498048bb983e10445e846398bf6063431c82028313079c0c481e9040d06263ca879911a6252445d95a5031122ee0f38799080622ec1e490568313079c10481330efe102c3cc87950f2e17a40b3962f0b7a062447f8e568313059c20183b50312058ca5880450e960b541e383c916b12526099840b0f32100c2fd818d0406252428d892b862e562228dc77f0f2a1e642f48639236a5694b5b892b0b8e41dcac4851b0c4925260f3820e8c731dfc31c48d383ce04fc0a388d3117524ae3bf87950f32562c1da9227236a19049fe8013047e0e8a469c40b0bf604cc0c682030efe1e643ca86358c6a562a45dc40b0f2a1e5c3cc85e912922cf41048b411296103c2de8e61166e495c3ac96732945079e099877f08161e6420187950bd2079c45d88d31256254c1e9876520ca26c448cc919194526c60a78bd5040a310a4d6d0650816562c1d1915b078e) (q (ReplayFast.packedGroup 6 0x10fe9fa800f294110a645e93ba8833201c2c4970887a70ccc16a43cb828e0f2c3a042d5883209143fd41ff83963ccca0d41f78b9e34c20d8c5531ead06a60089370831320ec1dd41398b8204e2012c44b021e009438e852e827304e43ac8784827319dc33a8cac82671cc4a9140c980260272014c0290bd204cc09c80c9256a351499a8da4819304e40998029019226a44d58c5d036231ca064c7990052032409c81330312300c60585c92bda3e0c54d8c092aca301a0c4c189234620540d48d45142628440d88da4835307142e488092bda3e0c08781a915a6248c57281b18e3e24320d4c60b2be64c0c07483291a8506266c085c92bda3e0c56f8d7d0dc235ea09cc7990052032417581330bd204e42e4928f0c4a081429884350352062460641a98e665b8a0c4cc7315ca3e0c6978d9282731e6401480c902720bac09984030f2217cc30e8d87181636046d296710396173cad08ccb048a44443d3843522360914888930b210e21e40fc886b0cce3ffa099c79900521e5409981891b0e302c5c08a13142236944e783c302ee1dcc5bf81a8831300a406481331b0104e620784131aed04ce06487990052100c3c881890266360c8cd8c0d1b12104c8a781cb0d2104ce0c480c90f3200a420185e90b8e06c498085e90b8e1894298813902662a242478a6525622df45bd858116f104e62f485c70c4a14c456f848f14ca4ac46be8d7b0b0235e2099c5e923c2171c20983c3026604e40fc900e827317a42e391e10ee617cc30e96e3202a07d409c85b282671dcc8a782eb0f321e541ab85f30c3a1e9c0fb813322160bf47909148836317a4064802918022c941e18177164a171c3128531091e4ac46048c050a7a2a6a0c4c0290bd206246068bf30b8e07fa0c4c1890b8e00a42f481b116ce07fe99a93008363171c2f480c90f3200a4980933514ca4ac469f8ad31a7a350c6a081cb078605dc4e8418981921e6401484031b06466c6c48b831a8e10340bb84f116fe10cc31f8da081931e6401484030bf61dfc0c480c90862063410181b128be351a0d8c7991b121dfc3ca879705d6103cb5a912b0532344c3d8832d0646562a064c189005230340ff81b103121dfc0148c73019220542148ae5283603d46a395691b35032630587950bd22024657813f01922e0cb368da124ae16f46d240c98c162024657813f0f22072c4368a15142e1e542f483d31b421554ae48da51a8e17247c195ed256255b46c98d9b019236320ffc1890f3200a46c441b18efe1e64014840b05aa517c0ff418983121e6401481b105aa57240ff41b18312102c0d8877f0bf60634b0a843f137e395a21fc40b2dcd0b5620b840f18d907fe62e84111a7d06c62fd85f30c3a173cb349423030a19f467d891304065b8c35e91f483131dfc3ca861d031206c4b7181ff2cd2508c9a986e725e907fe453820f0efe06342fd82032dc617a42e3813920ed06c60c485e90f4e10c4469884c831300a43bf87950bf617a49e191e103121e9c4698b81142628446388c0b2cda273c0d4c6991b3d06263cc8403217904e695891f4826720ec21f40298f32100c0998189036206a43b987950f2e17cc30e81ff043e0d5c8da802902720b5421882090d26146c2e386970cb50b5672b820e83ff1e642018133031206c40d4877303fe0b5428d843126610b5616a81ff0f32100c0998189036206a43b987950f2e17cc30e850f02ce58bc2e0865b0f1a1a5c0c682068a1f1dcc3ca87970bd2143c1b995b90ece0f1c1e485c10f1a15c4366894c8ae31e544e7450f8432196c287864d0f8d143e3c392d50d360eda16ac799080604cc0c481b103521e542f486470052005c22481630a1d07fe3cc8403026606240d881a90f2a17a416a81ff0c8e005c224850fad1e0dcc9de823e83ff1e642018133031206c40d482d50ee61e542b881ff04320dcc28789468ae315742b887870d0656e41de83c9171915c633c850e8abb1dcc2e3953f0cea1e3228dc77304121a4c33a953e83ff1e642018133031206c40d482d50ee61e543cb85e903fe146c10486930b8e54fc750850f207e1d9a28dc7950f2e196c3b985f30c3a5b8c0fb92f10b821d9ca2c42d58ee61e543cb85f30bd218740b3962f0b8217bc42787590cb61e3434b8ae903ee3a9a0d4c7730f2a1e642fd85f70be617a430e85cf05aa1e9c46983570a3606a497a85932a6622cc34b8675197200743658483091e28ac1cc8a388a371e643ca87a711a60d5c3b987970bd246a42c986752d1e11242878219119d143eadc83bd078e273c36689d487ab333c1998cd485ab0b5482f83d522e20dc48a743d58f2a1e5c3cc85f30c3a0f5226dc68319710f562e7914f06da0d8c87a914304321a0c1ab8faf2846061441d865a85ab1e543cc95a52286453c1b2836122e243d4b3895aa836304cc3cc84030f2a06c416a95a52286453c1b2836122e255cc87a42d58f32062416a855d036204cc20187950bd20f4c82f8765029e45c471389190b92165216ac1b102661e6420187950bd20b5482f84db07aa45c428d876489b7310c0a38bbc85ab1e640d88403026613c40c482d5031a1dfc3ca84da89e3466c8a743d58f2a1e5c2f4874b0e9e1e848b683d51cc2549c2de96092c5e11241ebd29529450f560b386f10d562ee216ac50f0eca45c43a786f10ae231da0d8c1890266) (ReplayFast.packedGroup 6 0x16cc25092509a0b32e49ed40778302187403b83b891ef00a43dc447387820ef4665417d8396103464940ef8866244a03bc0772756290c2f9883b244d01de21881810d420c8c132820300e217d467d405f82fa091c077807708e6017a42bc8792615161e19988f71182215c2c485871a3934062f581fa99e332bc97d930a99cb071430281e129f6474a66bc3c1048a3bd4ad0910c860703dc2069721115a22d44368883109621d4221839b060532fe43e92da995b171c64dc773031a10c483e96151cad324e97592fb29a9135630984d49907124c5094749a5521d24a77865a8b23131407d94010b224e721ecc3d9085e321c65e8c7897731ba44df8814974f10cc95a85eb073d27467138ba7177227446b68ca3082e38ac641882f1b9a0f0c0e295ed103638725d3c9d1190635b47138e2b085657b49d191bb174e3872648c54d2c81320e4e88bb91bd6320c7134c85819e1f1a641cd6d1c5657b470e840f0396146407b8c83149e4c0c97392dc990757b470e80f70396183c2a691b91c0201f42388537024e1fa43f5886b1156202445b851328ca34cc26180c32c8132062078dec974f1c242ce85191f065a145274b7980fa14dc5d349d19c4e38aca1895c9177237ac6e683c3081a27444098b7893a357246e683c302ee50c46f581cb25b2028c2f4859d25623e0c700851913a2293a63fc1812e2d31de0e581e2913f10ac08b4549ae5210c40c6877f0a92188c3dc8c5b0bf6227c83b4c6da3b2348432d4c5d98c61b846b24c578a6a14e46fd4c31801e5c4a60fc0e901ce26cc14c8f9e980b3ea4b8a8f4893cb11c429980fb13c92fb629a897c97a332946e796331add079630581cb03ca22da5e5c7870ee21d9a5d3d721116a1fcc09343d787ae54e2094c1dd25ce04a25cad68927b5213e04b884e96fb100c33e4b7b91fa506a5bccdcd2796328a5bbc1cb2be52da621883d70f712d9e201903696ab4a9cb6a4b538e961d6c3aa87a3139e4a5c9a44b5187160a525a6c02927b52cf6218877f1a1e060410189070bea024c0ad93d919f52cde37e96ec96530ff41974b259382270c7bf4af3a6e60ed2570c6790d061e2a56fc52f021d07b60b9841703d92b4e06681dc94a34d444894a4f949e3842212c42525451bc63cc86f0949f2b4c6498a4f040a4f1c70a94831c25293e5d38ad3192629445278e151c262b8470a8ad31926384cb868ddd266a357c20785c7186229445278dbb0786110c5798ade964314dc2ec46f183aa187c21593a30de246ea579c333081a3cfc43c4ad7830a5562569ca511c26293c70a877315ae2e9c2e381e918622b4c3058d4b2d0e2b7e9928d9095af38547098c31038a14645288a4f2bda59c47bf8e0b19ca364448980f5078e102c39f4ad38efe2b4c20884171bba0f646af4ad390a236445288a4f1c262b062e393248bc708142f192b494bb0f0c1e48dcf118a368a467c8cf16a105be0b78a5c955f461487d82c51fb505be916816e94bb52ec52e95812c592a9e32495bb0d7506e62e48205030206e21d9c60f0765148603685a10bfa14846804a89802a00742e785cb0135295e99c8f52947f0f24adc4a35843e08641b94a338f0e38b2517d12305de403a516c2c31ed528861e483bd169d285e1e083c7142d28661e08a17879a2dda392c725225241cc15f90f0942b00cc509c05b0d1a525a223c035088d28162f385eb01812786225844d0a4e043a4efcdd31ae632a47148bbf188a071420f953d0cd91806300836893ab19c4733471b8e42043c38d49bf8c2a57124dec01b001e05aa4d9c2b32d5202f40fd46d3829e051c5dd46978d2e1b4a4d8c021002603824d6d281014126ae008904e93530734b0193ca92a71904908494ba1623d1413f90c2894f129c75749498faa28023a3c83b1d0519f63a3867d197e4a344a3467d8cfa1d1e85890a706c20d941b190c920e256ac81b43f787e21d1c1fb42a185da0a848fd8f16928f42c4838836d206d19f64958ac12416004c33e492b80a25694322823e924717ac95a49138ee600a43d648d38c82192ca5148cf96a611445aa48bb8bee1e9c29748b398a233d40f48ccf11662f9430589df13c2335479c813f19ee1dccb028f7f0bd22d5cb928cef0b82523a459cccb199e48ec66a48a98f3254e23a2c3572d4a1d1497a48a7ad6e3d42427d29b036e21360c0820a8ff70f341e38b388fcf033c40788a90bb74e64981455d81e603dc64d80f301ee2f3c64e80f701e617240e5855d26063e0c648455d8ee603dc07985c9081e0f4430e89bd021e0bac403886b10ea0cc42ae8e572a7e4c9494084350bb65a0c4f983b68f8f57fc22147c3a62257ca3d2cd0d18f610346444763877a28d21eac3d519951d063a0876321ce0b0c7db4763858a0b047e047419fca440c15f91388e4b41cc16182c521c51bc62d196988dcf172c3b993428db7063421693de8d77549c9268e608d5708149eb469f829e4bac34cd1c724891a4e2dd889910024edc24b46918856288233ec3812b0119de334803b08ad199e05c81108c9b0d7c0b546398cca09f48c946358dba0bc415245ef84ee0bc42dfc02f2b8116566b68d5d15b62ff45b9970b1ab113e627c94c08aa733146ab8d4f1ad62dc45fd83c118ad14f62e085b28a371e543cb87252945143e1d195a50da113c67bc87a11ee90f5e3ca879707ad)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x49121a7c4c72bda005ca1893a3070e16743848f83069e35446e38aed2d0a36fa1a7c017098e57b4a18842b021e1e640ea8d09274616747c1877d0ef2077c0a485b90ac60f0c97e94730e961ffc40481dd274e03a41ec83fd2062199ca6d834e898f005c5de84c7002e15fc41787fa8aff005c2bf458b98f6298c64444c7802e15c45de84c7002e162a3fdcdef2e4a329a2bfc57f1ba1162e6f78cbd1ba115fe55b8ca68ae3083cb944553881e10346a844c7841e1092247c77f08624a72229c7af0f2e5ad21ffc8bb0f550f661fe800a870f10ac8dd433b8f621ebc2d896c283bf4e8c21585b1271505fe21581d507f5005e0ef817f002d0b86021910101c505fe3b985930e624f6c2f481338e764df200bc01703bd007e07b9692802f005c014813327b5007600d817f280d005e00e80170ee6173cb388593250207a400f8f7f145600543028f39027e082c9fb401f8e76265a00ec61d2cd2508c7bf40178b9e59c43b992811a624bd43ad875505c200744598017138a3dfa00bc01f002e24744d789b70416027403f83c11e8500762e78d310ee64a042c996710b163dfc00e80150676120c38e93db0f6202742fb93cf03f21cec295433b83021dcc2c985cf20ee1cc49ed42e18ee659649d189dd0e22273c4e2865a83bf077c170802927b6171c172c731248d0b862e3877305c207a498085e90f5a102c172857f29090b8617082e5891e043c53285c713ce54fc92393250e961aa44ae8959011a2552170c2e5195a0b82172c2e506750d3e83287a120c50cee247810f0b8e1dcc5b1953f264a0b843a593350cda244446181cb1106275c501930b14390b963b993a305c3123c0878a650b8e1dcc4f38b63264a26d44d192611371077e2b18453041e077c0b3802912264f6c205871d0e3e0b840f4966d02262e040a78feb167e2db2170c20f05c220bcb9487fa85c3083c59c970d13a6158c0b38149206a40dc1e48a1707860ffc1968cc883bf114c107856305ca07a417095c9105e273c528874b0eb61d540ef8d3d0ee64a0405081e9139e2dc44b28b9717422d5c0799675264a01fc79780cf0b36044ca148ba885c30b940f48773069e58143ca845306760f643ad855305c20e1c69784c685c3083c17045538eb61dcc94086cd1a3e0cac263c9cf086a0f5a1ecc56312d2154a1a7cd3f069d0cee0f487730ac65c9455b81df0e960d3c68987872c0a287c2b842e588a6083c4ab84c71a1e0b944b48cb50e961d6c3aa82e106760e1e4a883c112990b861af90b1080a0e1c1c482bd20de40d416582df05c2424c7d190b90db2033c1c142e588a6083c4ab8773250251e42638d0f07b2158c9de86cd0e961e344b3859f15d22cec0a68a3521860cb44d980e9019a02c47d290c501ce38dc396873909ae42fc86390c10d160b9259dca35206d2ba63a58563027e536c1c48eaf2712474c86190bf1e8a072c2488b92946b0cb42024a198d124dba4abcd0f07b2158cb948bb0898f1dcc9408d0f08a6083c263874b0f0e4ef465a80a1132e255c39a8f40898f16e4699445388a6131c50c882f0ac6059c489840b03d20824b368b81029e2d9a50cc56302ce244c20581e9041259b45c0814f244640d450b8b4f0ee64a04a3c8913081659b40e293bd0e964bbc5c044c788a6244c263882f08621fee1048b430ac6059c0a49035206e0f243fd83ff065a3132263c45316725c3426389d38806274c5c083bd1719274e2b1816720ae053c5c044c782925c343b9928128f21814263874b0ad634848e944c78ee64a043c393bd2e1a00a49ed871d021e1c7c2b1816708062ba42638a351432274a59cc56302ce08246358b3b1672053c1de903498d7052481a83c9078631aa229c4530ac634740f495c9139e29443a58e9f151d34f63b992810d9a1e3468f859b252e4ec46824d1d9a3a1d2c69f8d3c9a5f1d2c74f81e91a7e08246a18d2f1719350e8588d418652101269fc74b03d259644ee87110e2e273c9548e9f12c934760f487730ac60d3cb0289350f2a154a1a7c1e90ac627741a789cf0aa7344ca2c44538ac60f6468784530aa62ec64e78a510e96259a528cd130d6d273e22680248d6f1e1c35b86c1139e32e49ca4967968624440e58c868aa7343c1ec8435138a24d49a8445388a614be3b9818d0862585462d8a510e3a043a263c6e7151e51e42b18553098e333c6d6930f1b69131e0a481771a222dfc66a44539a1e24d465a874b1a790cee6878773250251e469983d926a24a5c99289cf08164f6c2cd8d1d0f2217dc65c86890d4e098474b80570a5e085ca3c86050ac615542a98b57171a2e5c5d08967176233c4985833b0672072c30a814d10f221ec43588770d6a0f7405684c70ace114c4634d3d8ee64a04a3c8a8f1a670524488866d1a43072c46187cd28e636b268fc01d002a026c8e14cb58ee64a0468783d90ac61e1c9de8d1315d31b04a3c92c715d232d420583311a3b158c2a98d211a3a347c697c3c116ad34865c68dad0292079a68fcd1d172e2d5c0e5879305a934760a481e71a223352689c21f002a009c10c816507253446a3992df2615343eb2c871d021e1dcc9d187170e22343c3c389c52551343e398965887b31dcc99a945f07b22d0a683c6050ac607840f1813f0186599c94d4419838a4bac20c92ee8943173c3b9861d0302520c93a92b50bca) (ReplayFast.packedGroup 6 0x597cb2e85e11b25131e0e58c9287b7062c01480170c0a131c1ed95cb0a1636940a78ca71ae220bc0ff8dee8a17062c01487b907b7062c00b83db098e005c0c5802925b235c46d2814f0ac61d943028dd1077a104c3a784430b0e21ec6f7880910b21ad444f842b03ba0ddc65b856d29e2447c06680cf048a24a21edcca71b4a488c6e8418b82e2062c1ed85e30b921dfc9688185002e18142aa861b2b923e0caf685532cbe185c0e28741082259ac40a8819101221b43f792cb195e4c0c09f8e0d1ac206f43c9887500ea1fd41988127076e142c12196568e83379c3708dde8c3705c40c583db0bc64b4400b8af703965024ae48ab316162b6c3c98bb92bda2c422c7c1c51c2e35c45bd930287b7163c26381710316005c9688def2b9235c420781cb1c2e033c3c9967507b610c4653458f898e05c40c580170c0a4b446f795c91ae2103c0e5879307b610c41058ca72ade03cc0ff8819027e1fbc7b481b70b36173403a94291c0a049c2c5c5371c410f6e3bf81851ebe0ee4ac4833104861c2438e83db1c4221c407b88488aff03b408a966a898f005c58d4383838a468c47e95f2831705c40c585c9002e18142aa83830afe36bc0e587932bda3e0c6e38aed098e36fa2bfc18b070615fc2c5858f0c36005c43195ed0aa5186e00b8ab315ee07148d187932bda20544df8b108b1f062c2c580170c0a32545858ddf2346205408a880910f22ddc07483290b29162ea0481708aff05c400b857f02e2060410292b50bd607ec07692750a62005c2c580cf21da57b49e38de70ade37622c5c181040a4ad42f581fb01da183c93a8531174e35849e38df70b1e0cb42c5930b0fe250b22c7cd611bbe03a49d38c1e870705c40c583d90b92005c2c7838318f5163e0b883d90b92005ca18858f002e05c430285c9286207148d18815022a202443c81e31f064e9c0748595019e2b6c985832d158916566b0930b065a339a2c7cc67156657b47c18113193a325407b84c50a6a4bdc96e84710fd63234449854f18be40641fe80e88b17519c673457f87b208140c08af703961e4caf6946724ea4ad49e38b11161614c42f58b01098a26fcb6381fa8aa718142aa8c89193a32542a4c1cb09ab1e4c263c6151f390f661029320870757b47c1829f9b8e2bb43708dbe8317005c6e8818b194e468c08a8879053e0ca46b8834fa6160cb467a429f81d2005c0c586051ba2329c0e291a3102a2024af98b1a8317005c302856303160d3c1bc8d711ba237bc0e5879307b234dc58d84c719ea0f04985824519e20b543e3887910f60cc4067886b12160f7414f813f07060b641c8910b12a6098a1c1c13f06be0e4c3a589530f46098c1c190de898f181400b818b069e35c46f7837907b2130e1968d3687b3072c45b8873101e2ddc58d43798aa636bc2098d58869f062c00b86051ba22c6c1a183291bde072c07487c307820cac67a43439ba210346f7430395da103457b418b802e1e6421581d52862062c18183fd065a35c46e8861b19e90c0ea18842b0f320754684817103024e2c00b861d0ac629dc6b880e9273e0e1cb598dd10b461de43be871d001605fc20984d5087e0de459b8740842f056cb834171802e05c41ec801702e21fec5cc8303098e063421895c916e6103c4b5896d2bda2da43dc9589176619043228a910bd217dc2fd87092d0a4ac41018bab1746152459b85370a0645a416f843e82e30c0c00b856302e21fec47b834f100e202c08a88bd0cda085c2c58d02842f05c418180292b9505d64f68bd925d505c618184c7002e57b441795c902e218142aa834f100e202c08a886b117a162c4ed8c8918ce15fc64e844f03961e4c558861518b221dc26184c5211a32520b8c017098e57b4181882f2b92316c38487b90bd24ac4218818d0bf6080c07688830f220d7c0a4877f072e05c422083b50662079a0b8c1490b7218142b185550b2a220c0e593190ad22dfc986840f1222201c222858f02e205d401a81e70e9a21ac43b821706860f74056885491072bdc6ec8b791bcd1fee41783028b175c940f68d588aff319c2078c88869f0524302931903c207146444303802e158c181816723360d3c5c1814f0ac61d3cabe434f802e0c0c8cd834f0ac60c0c0b380172336052401492d9002e158c3b2905720ba100c3a78d830856351c2099058869f51ac97f946b029218142b196951a063ce46c14303802e0d3c5c7830307b3131c5a295ed1766081c54894670dc22eaa181c017098e15fc5b9858b1732072caf68bb30c2a18142aa879315220f64af68bb301ee162c5cc860f0a9a46e4a338f831746167429b83030e121eac3d885f703f2406420282df1921162eaf68bb327460e1c2ce870915223e0cb428baa8aff005c26395ed176618543028555286210cca2f92d9173216743c881cb1f062a441eccf9d17550d3e00b834f0afe50c42c583d918f5162ea1881490b72005c55b83c328e6319c4008cbe8aff005ca3587a52cda162a1ecd65d2cd90d3e2dc84c7002e18142aa95ed069e0f642bf8daf1aa2371c0e593190ad2154c403844f10d618543c988b710ee03a426184c5211a36fa2bfc1490b7205dc1e1947316fe200465f8d5887b305242dc80170866517c96c859d0bd23e0c95883d91b5e2bb46df8db7039657f21ecc1490b7205dc1e1947316fe1ffc6ef8dd90d6a)) (q (ReplayFast.packedGroup 6 0x4242b6d2e712b115ae30f8edf13e62cdc2f285f10a0904265bb8108874f0f04122910c848f0ca407441e5898e04142e7861f002e374c6f8840d048e10dc6b981e519ae33da0f2cd73086e29fc53d8b1d1be2374c20681810b9e085c0f28907065a101469c96a9299d0796047813f03ca25a2123c017163a072c2068605065633dc1e087c302130ca469c4105898e158c08488c50846062a049c0930209042626380170212369c58e8a791ba6091c6b98c7f0b9e0e9a2a9c32908110e9e6d38dd3077a29e41238d730e9e158c1d385b71c0e1b2c94087870b5a1dc43b386830d0219ec25e83290612155c3928d38874f053c302856b118620441948552848f1d3c1de814f0c0a104ca6a8c9310f60e9c0e388090d6a175412381dd0ada32dc33489868213131c00b856312de1acc28586130302173c70c8b1d1ba6033c0848cf7078235cc2098245261621e443d887f10be20243f783a103ba2564198813f1c0e4a6c3658f15012a4f5491f875b0725042653d8a7f027a06042e782170212173c53f86cd14f607549f28d31277a49442d188f890e30604438895092df1acc265854108fe3b7c09e8a7f14f6374c6b9896f19ee098c1e082451652442a4b7c1810b9e1b3410b81090996150423f943d0a521c4c2d68eaa8d671814359896f10e303b40c08b1d1ba635cc711841310e23a5c67b83c1048a44340fc908492df1acc0c0860512a125b6066815492a32c746e98d731c4603dc4a88cf707822ca480749519ae603dc438c95110e225a61968d3892a31b3429885371c0e025c9e997110b5a47545a8863290e3033409287e90fd622ac40495f303ba177409f938327a6381a359c13d0302187c63f810702060ca4076810f0b9e2c7453d8dd31c4634e401580cd042e056c67b929b078201d404a80472a9e39740908e071f6656dc3f685b70a6e3ee444c827125f1022e3599495011513566e98cf7048a35ca263c4c7002e13544a8887092cf0f040e587c690e329945cd8bad152621c440687ef12ae2e446968b5b12de256629c807f1839255e5498a6510e2202c45e89e714ca2eb43028ba512ce29141b44951802e255c6968a650b8e279c3bb895112d24c8c06781492d3e19b24abc01714ca25540a489570e964ef44ac895192a237824abceb31222072c6d844d5898e29942e3801712ae25b446292c301da18145d68a9309aa2e1406781dd0e9e202c40688bd0fde49142b692dd174a113c5da86cb1e291a6634c81dc92db255c2638a65002e2eb454980cf12da13540ee880b117a49144b7c9e7174925b65c88a6512da1d2c3ad89e714ca2eb454980cf12e225bc2e38563174a564c4b385b70a721b34a02878d1a622ed42a389e892db29942e3856325a64ef44b3854f25621b2c2f387850b6216b4b1f84b70092066c91f95950e7a190c9c59387062a1ca24b3cb5b175a2a4c06786050ac62e94ac980a10b6e14e403f93290fce2ed44408547261603ac5ba4957898e005c4ab8d2d118a2994a2a874b0cda230c40889e70292259c96b896996064984563496799d20f346748df9161a365403f96bc92af05242638a65002e255c3a58eb30cda230c4088dc125ae2bba4abc4c714ca005c4aa895692bb03545654957a77a16e40a488b312ae256614f80cf03ba202c40088bd07b649146dc429f95de0a7c58149579b8233a468883291ac5255653289e6916705243028955207607744058801117a0f6c45989da92ab346c692829f1a51254e9888cae92a333a49898df89183230c061969c898f005c4608931177e374c6f88777039624443a58633277a131a498cbbf197a37c2460c0171262254426a8605177e16e46e987771b4e1d3c1e488c106624cca4a8c931002e2efc0bb83c323de369a498c8c5002e374c00b8931177e05242dc8eb30e964ef44a6cd731a2233da498c17125aa1d2c4628bbf1d66374a496c3c307822d6a48ed2c30a4216ca0becdf11b4e05f46e948fd882e104c63e41759b4e05d465448b78bc20eda459cdc108a236e2441c8631b2921c60e5931926062eb242cc1810eee59a4a11825a90ab071430281e1101620042dc8b490882345a424c7fb156e488c5c247fb968e325c14f8c8e8f232b9c55a841108311d965738aef24462ad23a6cda71952488c6e943498302096e21683b507720d2412d925a8c3732a4b928df08bc71ddc77f43e3830a0f8a2f0c5b3107624c22a9cad301d1142e0858c7e89ab053c49644c79be22efc703931319ed03f63f280fc874f21e443d885f0d6a0e9a0bac1c50b7205d21edc5b913910a7e0bb83c32471062e3bb818515e505c60ea84272dc9005e1ed81710b923e0caf684d5002e062c14f80290ac6131c2a981c50a164bac3bf95cb100e1eb42f081150816178a263c18b00521ee426345538aa62aca2f1d56f23d210622f0c29f002e584c6ac450ba446005c0c5829f1a1a522c20c44c7853e158c00b84d503161d9420183db02e2081486496610a160de4263948a8a17158c3b282050866432485e9661081a522a26ac01703160a7c0b883db0b9218142aa8d8903962b94af68f831b3613546c9429f8a1605c41ed83d90b92005caf694311f0620bc2f09223053d17865598c7b193a319c64a83bd082603dc2c3c4430fe24b72285c17107b60f642e4818b002e31cc57281c52bda50c47c1882f1b36) (q (ReplayFast.packedGroup 6 0x23c465581c51f06386c58f80cf03c636a4a0586e11c123894390854283c7023400b810501d62c7c2e48f831c3623c465581c50dc2218c9818e251baa2034390854304a61fbc704895919f103ae082808d002e2f040a484cd19562c7c0758e1b019e07740f1880b085236a2075cb1f1782153476f91b91c4a382403e853701d60cac05041e3963e109c067869903ba382440691bf2562228c71282ab06ce34ea0ecc5b70a662daa0bcc60f1921053e70491bf1c4a1e4c30a93f0829b32f46ea4133838a072c6444105802e023471640ad8eee173c36685a70f161d0cad281d8811b02340828017026602b40a6814f14ca279c696848926a61d2c354829f03961e440bc84110832363c66687c51b2905e663a8c970d3e323a0a7c133195237c4b098da6829b04cc3a68a6513ce1d143b2814d0ad60714309414d8872322c63a876318f902b60468017020a053c53289e70266173c10b82571a5a0614244874b26a61aa414f8ce5027e06f488080750286053411794232cd21ddca898397038a185c30285550f2602b40bc8b032aca4c0ca3888070a8e134438996910afe577a0bcc6050aaa11441b4849b1172230c43b881109b2078a056c79308221b540e2861714b629645868ce904865194403886b10ee05e405683dc84872c3452c8a5b0f261b543a581c506be40ec0628d2902f220dc48487a3045a0a0412183b9065210ea0bcc617022a21dc91a966b02f203d4264429f99b2376c6f087c515f1095e532843924ce095c0e2861714ca279c30285550f260a7c2b691a3102a045440487f510f2078c1588863137e13645638b130782151c8ae42b1945233a214fca6513ce18149de874b053e0ac4a3288071016045445e91a306d236e2158d03b019e0cb4568429f9b8253e41968d2884af36c46f0886315f1085e53289e70266322c64b8ab5191e072c0679303053e203462a87ef12b1053e00b8105011a053c09984c71be212243a58ce5027e07661059284829f005c0828ca8827b3614666964d074e3522099c5cf0ac613ac3bb8185026604f430c8d2d26a612240c593730d8210841db96830bc104f609984eb073e04f46d3874f1b4e56fc20c413d830a1ddc0e285e308420ed41988da719ee053c3a792eb078e579a099c4eb030a1ddc2e7822f07c60d1c1db813d1a5a4d4c2f085e5026504f627581850eee0d1c1db822f28460f8c2e7813d0bc20f8c1058b291d5104f60c28777068e0edc09e96690b9e1b3410b825704b211943c581d900561d241c4875b0562476a275c39f038a13ac3a68a6513ce1d942b586139b8236e434f8d848ad7488c44144eb873e15ac53289e70c0a13ac2b684150c6610f430983fd229e0f046748863158d15b60e28cd31b822bbc6dc856d260518ce53281c50c0a468c40a880903c640ec123461b9976544a275ca6513ce18149de874b065a184c6e08aef1b72346c4ae86f909d5184e0e291a3102a03a4404903b03c5176e47e84150656354a2b5c39f098f131cae18dd319ee468c1e08812898f374c3028f39027e286c232c20b25210e7e1cf846518e90e7e0a78ca914ca279c64b8ab5073e323a232c605195229944f38c97156a323c067853908a20a7c62a89590fd6202444985da853f299464b89e7191e11442db8ab50a72173c69889cd13961b349de92510e964aa4a028c9f0a8e4e3a0bad3fb2c8a1192046c29f02ea041400b84cd098e1ddc5df85c714ca279c5d6878d0f122e94354874b0119131e2668b9b1722255c498429f802e04140ba829f0eee322c5a381cb12221d2c3198c8f0c364c4c6968c54853f05d4082801719162d1c65e8c7c82eb005c0828175053e131a266c14910a90a7e14f87770b8e29944f3878d0f121aa43a584cd1d3e2eb45d2808d811a2ed41038516899b2d1c62a8c9724c2323a263c60519ee32a45df83cd038a05242dc8a24853f131c2668a6513ce0a7c20a892d1026468a263cca918fa29944f387fa853f2e446698dc124c236e20bac017020a0a7c10384c702ea29944f38d2d0a2e21246e08dc90dc231f2263c4c71a5a094c2b544c7840e158c9de8613098e29944f393fb065610f419690cb1166564a309c8fd0656392214fc017020a0a7a0bac175177d0a7e195829f1a5a15ae65495bf098d0a7e2b193bd0e96277c532829e899b570c263429f93ce2a4c14f8b0c898f32a4b368bbe8757153458e439f819e1a620f2c1e51b62103c6a9425d88e6333c1e38d8083cb104c2068d5a837333dc6e98df1081a259a0bec71b089a51340874109858a3e92082c4c70302005c2b18105040a4ad42f5839f03f604241898181040a4ad42f581fb24ea151c9e388a703724fb47a541098302081495a85eb03f603b493a85470a624f1c53285cf0d564f3c03a8061297e3a1c9de8389021225b47d24109961a2c0c6608b12820b131c00b81050212369c6f881cb149a05f43638e0682db072c5bb816d2ad9042608281e5098e060430f80170212508cb3487770b9e18142b18df1163a41ac0e593e519ee34c424493532a264a043a587550d52381c2db807f23a61e3c09f8e1925362cdc2668e8329e60ee41db833110ea21cc4078c771a0e030c2f285010756150456441098c3e508cb3487770302173c3028859085a06840ad83b507724a6c1a5825d00860254024856b1be22c7467b8e071c32) (ReplayFast.packedGroup 6 0x2efc0758dd326be369c1e581a319ed03ae6f88397081a04140758da6820b182c0a6875d1c324ef406781b881df5c7470c401f8ee6052400f81050302049401480ef0a5e59c49ed8dad1a9e0974384871d0396182c20787c70886254c6e280cf10f204fc07b8dbd115620fcb908db481df1dcc0c0812501dd04160f38571266a07bc207810483df15c46a741e78ae236b200fc1490ee64cd40f381812ce20494239802912264f6c20587090e3a110c43c884710d607bc1cb879310ea4ab41ea8d45003e36620f7cd5719aa007c6f241e7872e079c2068105911e041401488a5021d079e1cb8a3b172e355c1e181770826110c082887d0eba200437392af1bad04962e0875d02be04946914171a9d21e2a0a4c1490a5e2baa0a4caf50f26072c4998935072e4cd456c81492ce23dfc561847328ee0b520a4caf5081a0e5c49a877310a60412092cd1529d5045e0068017022e38a2091c40d07861f1a08bc0171bd2045c2978dca822f005c28c860b039610340918bb7022e0f0c6424123802e1e4c0e58a6914d63dfcb3893351b3e33bc23983d31ad5045e00b8a4f081a14645db83c302ee045c2e58e5f1bfd045e0bb83c3081a005c305879314d229ac28c844310f221ec43e885f10d6242c40083a510ea4abc6cf83311bfe4b842a58b5281271ddc48e403f9a2a057c691929b29d21e1a006c017007e079cb8685c10ab6075430f8a7f14f6374c3bb818d24b2108c96185b3041e01b499983b906a20d4c41d81171c3200342f092310eb247642908575109e06f404989f2822f156c4ce861123b224ba01fc01702925c340f385c1163a033c0b8811701da00346b9803f024621fc3f7812503de0482091c4132616535467b8da70eba4ef201fd70d1ae6104c58e8609072e388c438822e801b03b40c08b1d019e29f453c860903ce17042858e230a6a131409192dd25ee1fac23a880911264c0c0ee84e909ce07240e386f7007e003208bd70d02e2060458e8a7b14fe170408b8c7f081635cc10b8e070d96090c2a2845e84872c746b98609072e388c4a880f7045f4b746d387ef10fe535210bca7b14fe170410b8e23045e33dc4ac87f1261508be2e093e5277a34c42d687710eb2196c38996b8842f03dc0914171ae1a2c7406785c1041e2efc1e18177042e03b40b88d730826110c43e887f10021fbc95792dd0242381c711807510c105c6107970d02e2042c2d89281163a388c29a8bbf09ae381c2a8807d1809085eb868b1d0b82045ca9a840b0b62110c43d887d101220040ee92af028e381c6d386cb0eba1e120f7c53900ea21847034123898a14d40679383115a22d440487f303ba29240914149ae1a079c2e0855b03aa187c53f8a7b1c322674308822f029206049f285b303de01b4b86861f03aa156c53f8a7b133a184411785c1030216cc23092811a62120a0f7d70d163a33dc1cb85c10ab6187c0ea8a7f14f62674308822f030216cc31e8d151b4e118471181172a6a31fc20582171ae61354a6a80f7200621fc2a587ef285a381a0a4c1e72e1a38640ea8a7f14f611847118b1d072e083c5df83c302ee07bc0768243029235cc6d38413028e535443c887b10fa22ac404880112060774a21819d0bba161408f8512848703b4b868bbf03aa29fc53d8e1908c2388c30885c102e2040c2d7937b2402090c5908e0684871b2cb1b41efae1a075453f8a7b08c2388c2e0855b0c3e551c0a48d7301ee07ba117c775197647648e442178a6214dc70386cb107e11740d784ba83df403c204832d2b4213547fe41e7ae1a38a20f1c40d074904162e092ed0eb204120a6d7190eba34549de935f027e15e45df8dd3078637c467b8e070396182c8204149918a5c643ae8d15277a374c09f8579177e381c2dd894c820b00a49ed85c125da1d4c94b8a1112ca28e451580eb8666051c0f3408d831a1ddc12d4017820a05342e48f83002e02340a480eb0c0a32ac58f8d751c3607143e0956e829b05240468017195613345e041498292041404680170c0a15540a685c924ea3e0c2a3814e829b023400b80eb1aea05246f9840f020a18142aa8bc10b7215a498c844f101221ec22183cd19f2078c0a685c50d9e3c540a741e3963e183c2a68f832372166c70481e31c4a1da439691b6829307bc082808d002e2c7c70d81491782081493a8b07278e14c42a380ed20e905260a4808d002e2c7c0f78e1b019e075408281dd0d32202c4068e09100222f442292b107b619b49dd85e91baa1e846d48423068e4aec1fd83fd052e0b1c07441ef83aa041430792b5020a258c046801717822c7c0a491b91c122a047c1859b0b2e1534307860503c638943b492870766132c38c844f0f362cdc4ed88c10a05078e03e814908e214dc4fa8129089e030c06685010e0a03a20a6c08d002e18146f98bc11c36410c70440eb811a03ac0f18133020a05342e48f83002e37cc6558b1f1c36104437093031c4a201c2a381150c4a07bc2f3943e83c704140a692750a8e023407585c91f06005c3028555029f37cc58f8e1b0a9238920a6c14d01d6078a0a6c0eb011a005c30285551be62f040a68b1f03964c64216818d100e085c70d8905029d085e00b80eb011a37cc0828f8323721674704931326ba33e20f1c08d002e37cc5e097251955053604680171be605345e040eb820a023400b80eb0b92)))) (q (q (ReplayFast.packedGroup 6 0x5724489871d0806044c09c81711fea2b8c6c3855d1a8906460a485c101f2082c6388ca902e320bc0d18b7c829303e41058519194238a45a6882f2b921c742018d6b022603cc7fa4123868e49fc210821b18d903e63bb80f9038a4d7c940851914d629a47148dff1efe4c9435b95c9176e16d43aa875b1ad601f469e80f303d60f3467740f9a6be3282069c00d002e034c07c81c50292048cae18dd3038a0722091d671169a244c12e871f0e3a102c091817126b21cfc0798d4e82e34d6457540f9829232844e38ca92ce22d34489840b01f105260b881e70292374c51581908293071420a91a3102a20240f781490323170430e8773169a4bb40c881e483df25944818a1083cf05c42e08ca9138a271c3b98b4d25da07960dc84ce82e3079465040d3801a082c00b80d302e238a45358a691efd03be5928ca481a7034c0f2888f177e374cae18b1d0c16218c0778b4883cb372c5db81b7882a468c1e1881281a732843ae85c1195227144e3877303724b4c06941718b9e1d740af8d151a4606dc9f5817083c710549ac41c9a6b2369a0e3c60b1e7102b63bb8eff015906e62e087592ca9053629993828293369c4288bbe807f1d7401f4139880608240d1840b0272071433e8b81199635146cc83cd103504e65a18c71190e051c1e4860b12a5048e12e8d811a8a07c46cc40f98e3e170463c8c51138a319412e930b048a21e442f83a10662148c97040d39972262cb02403fa5aa00fa046d2a9277901e618e8728803f1cec3c3400d801a005c00f8079011a128410291ad0a2e10dcb40810f1a161472046c181040a47842f581fb062607f200fc00d003e005c03c808d01f2048c06983970eee0634696935f23c6100c237860d256202849be85470a62299409c8b75175a12d45da41398c1a4df42a392b114ca03c40a6813f028e21946ca80cf1e55034e091807901f218349be854701a503e6305812301f234b49af8af915ba2a4c5638ae7081e0f3431741238c1a4ac453288ff0b8e1dcc447813900524bb474e875328710236006801f11fe18342ad801700f2171c30f81230292299495881b9011a18349be80d38a622994069860b17222e6c5d68bb503961e4c06793a926061854262875d2d4a201c43b8403170a0ccc77140d38c1a4ac4532860b01a50526006812311fe18342ad85c70c3e299495881b901f202363bb818d085a023409c89f30d760eec3a9928d06b6004cb0e40f995261834958860b15f22bbc58181cb078605dc2dd80f915ce1d7473093bd027e4104563408d8eee063421696150eba02340b08e6082471dcc21988531225007e00b8519001a01e43058a65149e033c00f8123195a34b46b78bbb1bda33cc64081cb079a1f1a091ca65149e048c20181c72bda2d343848148838f059c21b8da303ca1b4c82f414982922ebcb428b6e8293033c30581c703961e4ca3288071016217c5f688011b2e078c6e141238b8e0524af6810f024625849924123abda043c5328a4f0c16171c0e38123144e4c92091c1cb14ca293c0678122838f378c6d58d5501ee0f0c2098586803f146430580790b8e187c99a81b9038e0634696842d03922eec6f68da3003e33ca0e4cd2d0eee29942e389e70f120ed41dc8a8d01420df471f89f2838f4cd428c8079029106e62a3810b288a577a0a4ca65149e033c6e78bbb1bda0f0c0bb9465101620049578148822f5adc8d34079ae1a01e41028b0701da485c102851914ca145c90e8a4f1c3e315c2b78e0280f35c3408b860d00f24d1c29881c70c1629949588547175a2e945da80cf27521d2c0e481dd260604fc2ef8f13089e1f9cb87890f11421e8c45586f903722d920e4c807101a22ac45181b906ce2d920e3c11700f24d1c306970d0c162994958854701a727c406980f18c164d1c29880f11bf2363c6fe80cf07924ea40ee874b1016203442d880111460ddc0ce970f06ce01ec4f140f180fa2fc42dd807d1b2a296c52c8e0f079211c40ce931f0ffa1ffc40185dd0392071c455880911364e0c0ee8497093203c406586632e3506e6262938301ee0ca45ba40d3827e051c7898d8f1b2a367422780d2829b01ec03e8ce31a5a36e2069c0cf00fa16ec99440798c1a156cb8685c70c3e250449e8a93029a2b9c0a383c9268e14c42a783ab0a8e2c0c5868b13290e11c4262807915de1ddc0c68423258604e44f980ed0d760eec9c1874b06620dd445640798b764d1c29881470c1a4b24a3985d10392071c3ff88030ed61dbc3b68809113604e40ee86bb01a61d2c2ea86f70dea138c4638079092d0536b868a93127e23fc0ea88c50eba2bbc730813f02c205649a3854f07564ef49378b03158e16c42dd8d11070a2b7208bd70d0b8e14645dd860b14ba045c6d186d314ca293c06781dd1016203440088a3033a01d403d807d19e6380c366854f298612ec70f844f2389045eb868bbb14ba14644628dcf02ee299452781170293279c701411780fa4abc29c89ff1005041680782fd22b1024e0ea861f012503ae03d83cd034900fe3ae803e803f072c1e5400d801a045c00f85c10ab6187c58e80eb020a374c3bb94ed0806369c0d19353250233dc33e8e07078e01fc39d8f6522a6479ca10809d0a72118c70c41059be21e4c58e8397081a04146d383bd255a049643685a881d7003408b801f0c1637c40e58b1d0b82) (ReplayFast.packedGroup 6 0x32c6ba811701f2319a08bc00d019635d46b0801d105e57b46ac8d672aca2b6a065c0cb003a003407c81171c3503e60c680f8822f063400e860d0b7a003431292b10a62151c08b80f9001a38942c08e08822f063458f80f98efe10c43dc8c5b0bf654ec10140cb8c16007430685bd0ab600340658e1b192a20bc99e863f1bbe33ec58581ff027e5bac9ec40cb803a18342de855b001a189431f92b10a62151c06280cf018620bc67d813300ee11bc8f5855d25ee3272062c00d15662c0458881c508e203ec37484c52ac5030e006906880ef1d04644405f862613da00ec00d1c5a0034305812100ee374400e805f194e0e0c1948d3680bf00740068159002e389c53b8a73086652b200ec00d022e01dc00e81591bde03e400b8e270b86048453b8a731ae2017c65384350b1e0f5c3af8cb280bf003409080f90302030c702811700ee0d0c6f7860b0f2605b469b8dd1003a0d7c00b8a7514e2064c0928caf18ee032c062813910f22204435805f10ea0ce45aa4139869e3742092c00d022e37bc30581210f2601dc1a1816d1a6e3744404887b069d030e006811700ee0d0c6e881590c1637bc0e58121002e389c07c883f27a6385c67a80cf07821f1a03bc01d0c3a056400680f9002e389c2e1855b14ee29cc0c2877f257a06f4105848f00ee1c9c1a4809513e501de00b800d1c4e03e495e820b00ee316a00ec117001a37bc3c98da5003a37441a1813d077a049200ec029022e100c30e8159001a182c6f781cb01f2005c71385c30ab604843bf8cfb0272572c63b8b772606030c69b8e170c2232cc41f94b50af656749fe87430a8213b400e848315fa17f400c843103b505660068e2d022e00346f78793002e389c07c815f1b4a182c09f8caf100e21ac09e8029027104f608b800d1bde37441a192ac8273201c08a8117001a37bc0e581212b9635c4ab787b9194d04860068b1a822f003408b882f1c59045e0068117027a36940b98dd0822f04e444f80ed001a03e40c081590b8604f46d28dd1163650c46b8841329aa21ec43f88090fde045c70b80cf024229240ee411788561e640ea81810c3e170c2ad86112bd2148408b85b32a8a1a440bf82cb081105ce65381c503c50536262814c827b03e4006813d1c5a329c9688dd12346205408a880910f250c46b8930b19ea130c30589431635056600680171c4d04f607c800d002e389c53b8a731c5a170c0af842b163650c41c388a91ae21c2438e875f1c4232ccb428e1681f303e409cc00d1c5904a6323865702f9048e64e8471191903e60068bbd01f2329c09195c91ae2105c0f6811510f22c6c221882f079a37bc67a841d0985048e0068bbd01f2329c0db8dd081f315c40068bbd002e27446e883c302ee03e46b88413041e2c6c2128def0396110c43d887d1012200498192af1c2e3814b07883e81f300345398a77002e2744219871f25b252b419d802901df05840ac93dc812f112c2268ade80ef1dfc0c284312c2a156c2e18cfb2a1a057c0de8077012e47d459e40d38a361c8a056d15922460bdc80740258ee606e43ae87530245003600b800d015a0094069934701de1cec9a940ef8c32171c094855b01de03e4ad093470c1a4ac401f8a65038a04e421e856d03c604f207cca650c1a4ac40e2803f01f215b420a91a3102a04544048879056251a4123412981de07149a38547007e2994b3885db0656044c21e812902e6218c3708dc882e737049ac8d9482532bbc5738add16260ef407d901081df4d1c2a3810f0a621834958803f14ca171c07789ef0ea61d640948139192e323c64f858118d104e60148ea482532ad448d81238ee600a4a1c40efa68e151c298860d256200fc532832b01f2325c55a8c8f193e3154067807f12b204a43f5813f1126349c78940d394ca009406989e70b8e068c28c8a4f01de07149818807101a04543f7956f024657b4ae48c5c824733cc4ac8e0281df4d4c30c94232cd246c465240d3804a14645328a4f01a6329407781232bda00a49ed8c6313f63262091cca501de03e60148cdc81a7218c3708dcf2bda370a012c1230b8e18fc0b980250346034c5dd8d6f19e6105c0f683cd1025034e2e38c48804b05cc0e2812314ca18fc527802517a2070440a880928d20cb469a4025839205cc09185c7260217a42f3863f01f2299452795ed01a600949ed87090e221c5c0f289e7038a04e45c58b9f16de27945d741e5a552289c4b08a5f141207861e181f08393171c8d781230b8e18fc9de92ed03832f446b78dcf19e6045442b41738b8e4c042f4863f138627045a08ca50ee64f6c3d687110e2e102c97692a918de051c0b98a65149e20240ee80cf0a3105ce63783c90b51048e2e381c103464c042f48cdd0bd618fc07c8ca5177633cc0e283cd235e1d2c0918da310a21b4c205841110ba37b419892bb08da0fea091c5c7034633cc1e6817314de29943ad875513ce34c40918e03262e37b20e0c5c7260217a466e863f14ca293c6528dcf0323218c28c417190ce05268ec81c10cb504e60e2931b2d0e20646c58f251b2d03e62ff930081a7102c20884152e3e36aa056c00d002e034c07c820b029217040c88139163a07143058171250a04fc0f08807022a55bc0568da719ee35cc1e38553216102b60568d7282e317040d1860b038a369c5df83cb19ed04e61058b4d105e)) (q (ReplayFast.packedGroup 6 0x23621bbc54f1c590dd68b689f92189054e338804108ae576c0a943698d161a3c88b43578cd653f448f4353892224a21a8c36f2a0a0c6c0ea9248869f1214234431b863657ba1a4c68f150638ca1a1c22922ed0d0618586eb06610ce692e8b608667016408e810086630b34a20431d85261a6c1828e8285170a2cb70430380ca0a2c16342d585c6039a163c0431c990ac661396a2855719fc16e85728503029c08d8280853f18dc40f8228852f047c26f87da8503122c26f86630fb5097632f84e319f9096e54b8b2300fa2f8212bc39d26b5094e219871f067509162b28a8c81cb0af407241fd80f607f2121c71d07fd08beaa18c2484472ffc2078c2482e306040b8421795aa020455c41ff986e30b42998c3c83fb01f466f41ef951e01fc5d041ed83da2a9407d8a9883db03cc07a8bf883d730dc2288c2c83cf104461241e58b92060498e41dd816243120edcfc721de0afc8914109a18a042483841d39f8e43bc16291568343171c0c681a10125072e3229732839343f41b09146838f04dc44241c5a1fe3f7c15f9134838303cc6b441b981ee05320dbd0c705e242520d9c20f210d067e898916b05da445a0c8c6dd00b61a3c17881898f7e09320c3c949104d060e196832282ff2e1c2288b8882fb153c25b417385be03a20b8cd01256901de37480fb00ee20620b6c26f163105764f084d282b31ddc56b414f8cbe39b20a4c66308b104a62258128827b0dfc4954139806618e2099c4e30ced0496027822282431c5c388871d021e196a063c02f018d045e13b8182820f1dd44f440f981560d02078c2f71d0903be884900b05fa4522065c54f0975031628682fd1599030e0a48781031101de458814c803b00541eb4017a516299a006c077002e003400e80cb0186293c6e689d1018a03bc6f581cb0a32218c9818ca3100e22ac71595ed24ea4f1c5d38e1d0a6238046b684c501ee4e0a077c0c500ee005c006801d0196030c5278dcd13a214644318ca3264238aa062c077002e003400e80cb0186293c6e689d103222462061d40913a101de062801d242e4d1c065800d01de0814099854d0a8e03c409c807702be3c4c22780c310c64c0c4c98c9c8187032c062801d242e03bc102800d268e153430692b10a8e03c406180770afa1d7c84185bd02be587400a83d7086a14c408b824680ef031400e921701de08149a3854d0a8e03c406180cb00ee00a43bc960480ef0314201800d019600749a38547242e03bc102854d01e204e403b860d0b7a0d5c92b813f038e0e6463940f1801a007490b80ef040a03149a3854d0a8e01dc30692b101961e9409981930a6216f400b8aed12722acc5858b011622182c0e3923b0f26185c8d18471098a54dc09f89a9102a20643fa88951e26587445885830ab2113c016814d092e05440d987f681df0034062801d268e14c430681210a9a4ac42a380ef1c36041c00680ef003a4d1c2a3860d25621534078812081df00749a385470c1a4ac42a68121001a031429880cb024a04f407780f907862eac5b98bb30b022e8a07cc00d019603141bc801d268e14c430685bd01f238346fb8bab112e3582077c01d268e151c087854d242e081c06285310c1a16f400680ef147a25ac52a840d078603e209ec00d019600749a38531018a04842a6860d2562151c0929217040e16f401484032966466c96c913b06f2453c0fc900f027a0ccc07c8d92827b379c07b8d58824b36fc6d78b8f1b6e072c981807d159d048e21980d282430034062801d268e14c430685bd01962c7c7c191e5267a18fc576893712762bdc1818a9116162c44580860b0f26072c1e185bb25922b940778adb088621e443588ab12fa0f7417b814c81df10cc38f94ad01de0cea08bc00d192a174c70640f9819e18240908442818b048c062801d242e4d1c065800d0a9a386c6ea8117040a218c07c4117801a032c0628dd5024600749a3854d1c36033c30485470c1a4ac42de8bc11c4a38241e18177255e16ec03e87ff2652202408b4123818a0492081d65f18ce03dc64e40c5a862031400e93470a6218342de80cb001a048c1ec8f8323ca04e408188632346383408a85d310f2165407441399b7e371c3708c7a818b0074006943102720f6456d801d268e14c4306800d28122c2c8f2933d018904e600e81238c1a1c2c378863e820700740068c9501f2319caf6933d268e32740918531096903e60068caa8197005c00680f90196572471540f981f2007430680cb0272053c958800d02b210b409e810f2b922c7c540810301e1053e00e800d019604e40ac842d027a572400e860d2562003458f8e1b029e03c66d4801d001a005c5e0814701e1053e0068b1f003a16f430686250a624ac4083c0cf0c1218342de8df317823894704814f03964ea42dd807d0b1a4ca40cf844f071215ea081d2c3020e040c0ea842d031a18342ad8619068e4b143ab875f02e10566216813d021e063430682052cf623bc0c392bd02ba153c55393dc827b042c3908547295104e606595c9027200742de860d0c4a151c061413981965724092c00d163d048643d888110121f9c08bd3b903b901de03b8af6819700740068017019627442e481171f06384a08bc117001a032c00b801d13a2328c0e98e2a822f005c00680cb1ada071428c86bf2add032e06580f98e160072065c01d001a) (q (ReplayFast.packedGroup 6 0x185c305401d803a0b6c026958f27ea269c07141b7a22a454c13a917c81c703a41978a3304a6082c0ee403f81ce135c2ab93f50362152402785da803b0074398803f036e1dcc07185931359038e071801d007e1cc439987110e3a1c5c0db877306f6164c107437b836233143b98997065e0af428c8d0b0aaa1e142e7837b20e115569548569122514662aa852e86f7083c2aa41b788e633d201fc01d0e6200fa071c01d0e621c7c01fc47319ed008e0068bfa803b195c00e80230e7600fcb718473198a109c1bd81b6807f35cc28c8cf68047195c00e89e10e7a1b2c08b8b4d23624f6c01180150bd217dc07184fd2dbe00fc10781b71415195e00e805f88c235c200ec32929ca0bac074805f0e7600744f092c7022f0034622405f81ce1cf42a584f3083a42b408b401d865203a4073873b13c2148c716805f0b161b0c32b93f50626007232bc253041612ba02fc05f0ed216b4a2f463f8d42534431f82648c8f0c4418696e28c7f006441791b28c7b3d747ba82c31e5518e68a38fc5058a43aa229d11b08a6444417f8ffe8c672d7c777462f808655d230fc26d22ad0b0682690470582418a1e9d12322ae0b04877406987a601a230bc6171866442a30bc61704de5bec87746179ea609b47b2461580d6199a309c68500aa08fc19682408c2335cc2688d708c1733dcb718cf48c133b0c75c8f011e0a054e24881528c0b4944b8845ff9eba0bb47b645338b0a14ca2c5cb1b0b163812263c4cd098e14bc1778a368bdb15bc20e85e389225cd45b041fd843207f22eec4c70ade1334213805d0aea04d22edc56f099a10742ba868d0a07124419c447388e6140c8aa826d21f5175687f82c12269174e8bc911305fa405a2e8c4e3119e2af403e8cda8b533dc4795811b1e61169e8c4911905f645b22cac4152229085e5a58217150d163e47288e7244a480c250858f21ca44c413e82288b1f163c09c90ff23e63fea2c7d18723e6406a250c4a11eed163603594a0822f15bc266858d022e12447ba458d8ea215162a28f52883b10748bb4587a30a44c41618fda8b0316148ba853389263dba179c2f30a650f8e23284bb07c637d42c2858122f91616245848d1ee5160e517910a8b0308dc13b91148aff0cf4398851c81374a0404d457d9c5a2c6c38e80f71c4115e60178c828aeb197c33290fc8adf13248c2456d899a131ca92852f05de19947ae811d09262852106c20d1fea3d1486190bf189e111a2b5d17d21f209f47b8456986021554838455d80023a041778ec28ab319941af8a19255115568618f45210e1a3425a45539e620bbc7ae42f385e63ffc176900685e70be417991068a933d4c7ba854585823d7229ec53d21d60d8c823453d86c20db48284533a02a4444177912a8a5f439487082ef1ff5140e28184728a4710648bf4521a2620bd48b5451d8a3a43ec7a9827f21dd147628e827904f63dca28ed15504fa3d9228dd18722620bdc80d447b8bda17cc9a08e7b1d06019404e8185096211ea28cc1b108ea109a281c27504e243ba04fc047032e019404f8d3087c7119428183e322311186213824384860c040db443b887645fc2308fdc8a1745dc7eb82c32259140e23283a504ee46142718fda89ef441c88c8fbb11d6444a26dd1231f8e455c475915083fb1dcc9ed878724a21a9c26d41ef83de07f456342ad91da098413182ad2cf21904a694499817211b20d8c499036113b68c382fd2035114e8dd845289d740747c682c51ff513a687a916d058a3f52273c45908be0b148c482fd203913663d596792d1113568dd96890f5d134e180810889a359645ca44cf88ba44621d9c3b3061a234c13344cd87fe4462264d0fb058244c224cc49904e209dc7a94117a312461487e91331eea44643328116898f4074261cffb0582401a25ac66504fa4db409c44a19eba47cc79841ef83de2a4c0408afe83df01ec0f7449b9eba3ddc17b8f30893343ec7b9826f222d125e2ad853c88cb45d47b78277222506de0db90868487090c232911b05da44d2121d12b22de0bc4888418f8906086c029861d0486571c3bf818f1176166c2f042438c7a098c3be82428907014c30e95890f621674ad04475aa9e1514b5f4473a22e438413d910a88db3a5c62d972a88cb0bec17a910688c750c437687ae88c3137c8bb445fa1fe0bf47fd445d9f760b1487044599fbe0bf47c642e985d21e7a22bd17f089b43e41628fd888973eec08d8ffe8877576427084dd1fad10de94c869b1d0640747ba80590a1a0474503442fa22a3d5c08e8ffe884f109c88d910705ee3ffa214d181225e0bdc178901925324452213c4270cc20bc480f4427a26a0bf4803441da1ee0b048964419a25e0b0487c4415a3020bf480c43ffa1c20b04883416f8b7a05ba12ec0a7023209721fdcb3500fa30b20dac1b5035a16ca1f1c4e31f750f7634a869d0f190ad615e82b487b708340ee43d58b9634c21e9c61f2e450f2e9bd820280f31bac35080788313011c75d40df8d1e062206dc0db0006037a12ac7990f2e32e4a51825904aa10d21dac02f010d0ece21795888757166c2ce86a7283d0c6e05c831a82e308140b843a781ea07621d2cf2b1eea138c7b743a18f1a166c353439f813a02842e78bea8733171c3c643858dae03121c1d007203e06447ff41fd83fa2d5a1becf0f1e0215947474379a44a) (ReplayFast.packedGroup 6 0x124c045410585da0c048b640cd85b6514201fc415003a0cac196803f032203348c2810505ae113430841059fba0cac10e826b203a04141468f7502321a4422382fd22ee462422486130dd615f4046820307b90416196826b0582455a077c73322fd033600e832b065a064401f80e9082a09ac07782d724ee3a643298105051a0bcc02d84070d1a197c21f802f08be1ab446e88e124261f54732839d0736131c04180cd188a07f462144c78326083cafb90a688bf016c2ff8459860242c221fc65f0d1a3f7c7e3855d0d5a10fc46e839b24264d6a203c05b230e15748b582f98602430a179c2d71eee184417d81418cee3db2082c2d701d209ac5578a230bb615d434680e905ae288c93b86d5017209ac03081110a121ab446e88c90e1e0bcc26940ef832200fc00e832d065610541358407051a03bc39994c9020a016c33e869102821a3432f82f90d5a237447092130faa39941ce839b087e00bc1da84930106064c10790c0887f3f141f48fd485f33f1c2bc91528283406c8aa82f922d6430c1f4820b228a4b0c1cd8aea820b3dcc7988f650b521a3432f805d0d221ab417c88dd1eda484c1f4935b07363d82077c01d082a00fc0c88407051a0cb4074832b04d60504308845909da1a3432f81050d5a23749098e65072e0e6c07787b7277a2c6c0668c4282833dcc79881411eed101e19680e904d62abc29182c181d213ac02e85750d1a04d435682f309ce237427494c924260fa49ad839b0c71064601f801d065a03a420a826b05d2161c14682c122663dd47ee805b03224624399917f0926101c51842c1858200fc00e832d01d210542c3868d05d20a34135865f0d5a237490982ef1cca054c1ce94d706022a7a0a9c1531f8d0bbe79582c31eb90b0600e832d01d200fc28c81e9082a161c34682e9051a09ac1609133203a3dd47ee811901f10b0600e803f05d20a3419680e9082a161c135865f099e016c09a84270e6619f4336849303ba1a5404541538586448a01fc01d065a03a4195841504d6039c26b803f1d5a02fc1a080b31cd21cf4a28804f008613d42a0843f0c22054c1608f7482a7174c22f860905de054c80d42ef85f20bf48b78f0b07d50b0632b8f731e62050617e865f00ba04d201fc01d065a03a420a82c1028200fa160c01d0656105413584c7230a44cc80e868d05de47b4348883511962334371918b099a1ccc8bf811d1eea56cc2ba82c0899b461434691890dba1c32263c01d065a039c26b80e90656105413584cd0e66131c14684cf00b60774107819309ee54942c1868d0cbe1ab446e88df11c2484c44487d526b62d841cd866d0926022c128811d202e402c7f6837f0c2513de6b996711ae1133e7b98f5d1e6215a47b244c7865a03a4195826b0ade130c20c865f058215142b6811d0d210b0602e868d065a03a413583d3026a1ab429788df104212bc10781af0582131c01e96cc899b007419680e9065610541358097084e17746b981fd1ae1105620a801d09ee0a4c147832b065a1cec07484cf099a02cc198843f210e20e49c793d9041d13de00e841505261cec366842f1635113634c85a681ff0464053820f0416064c0f480ff1401105600e8415089a3f741498f750e761b3427b917e882b007420a81548d3b45b434cc3012189105615e801d06561cec3988414889b113400e40ff81fe1f7c3e846958326083a348c00d153119f633e8fd90232406233ec11f023a3e3233bc3011e8919b680c82ef225d148e87782c51f8d147e15e85230a3e175232bc54906823dda28fc3170a3e10fa2ffd1590aba453a226c293051e09ac195832d0e761cc40748415089a288c36b80c509d6176e2ed805b0aba134e26984e88bb73d4c1628f2a882b278436786cd29ca039c6b88e2d2ac21eac2d687690b1610fc20a406380c6475a2b4c65f0689157636b82fb01bd1556098900e8aa7083c7a244f7823e2c6a1dac05b0769136e2b98ed108971a0c3c343e384e6455a1cfcf451f4a047c86042f385f60be451182d709d5080e2e085cb245103662f493b4803b007406c811704060b24074832f060e0c24185833b2dc6082c58d90811885080e085820301b2045c0918997043a46c423942038e7611ca0dbc1810405036606c810b801a2f9206cc01d05d20364085804700c2027408b942b02470034621410b81b2042c194801d05d2086408b81b70e621ccc3888717132e008c1798613269e048c58d41b7822e0364085801d05d2090c1948219141a35c48d881fc8247048c0db42f38a020f8a0dbcfbb1eae047c88a419f848635ca094c301210d048e09183010bfe09dc0cf4123a18609dc7a240d982160ca400e82e901b2045c09484270aba0bcc39887330f5254940db8123163506de30e804728560e7a094c61d008e08645068d7123621dcca15878d0b2e0e7a091c583036e09d422540d986520af401184270e621ccca92812322323eec883842f1eae445432f802f01521b6427080d8824709dc2a9410b803a03a41978519021633dc38f84330c15042e197801d05d203a428c920705d613dc2aa83170216136c174821901d214640949207022e4b6405181230bd217dc2ce85ad0cf2141425e85510e79136e768858704ea136a2aac32f01d2146412981168a33082c54f437b865e0c1c305401d803a0b3405980e1008651441a0832f060e))))) (q (q (q (ReplayFast.packedGroup 6 0x455a06dc0650312011c071809c813f022c00e802305d244cc06c91850506481c06d833d0e663dd48bf8493013d036e00e802305d20a0c197808b2266462436e80e9003a008c17480d9230a3f7405482eb061e1464085901d03d23dd44808059023203f447a40d99fba0a0c94c87310e7640748c4917f0236036415e8329086d036639d8283240e10ec280800d1545022e06c801d00460ba4141808b06223ac4191833d0e621ccc33e86911636045c3b993530f1a080c38e895f041e252c10640d981b2007401182e901160cf47ae86d9067a0a0c1918f2b057a1cc43998f730b523dc432f84e10df623a43ee800d01b5036600e802305d20a0c0458311067a03a490385990b0e0bbc2858491013f1ccc21d8501097637d2045c09f00ea0b04045801d00460ba4141821b06521cf406792271d2e193c0a080d9031e0f549a9820f03de15c45a6811326124d7c7d285411296080c2e890be831f0ca400e802305d20a0c67a8e2d04fe11642414141842e35c206cd18705f21482067c73d05d2007410d80970282065c10b80cf27b61dcc5a685f70bf608cc060818f0f1a50ac10180d90aa1033e0a080cf19ed085e6b993db0d7a085a0cbccf5019e35c20a0cfdb2036146c08c8690819f09fc056409f8582022c00e802305d20a0c194873d019e01940c48047013a027c0cb8e7b0b9a061425186a320ee0d4a067c2c106520af4045801d00460ba41418f731e56033c74b814126a6154a0a0c1411ae1033e7bb84a10936210c34887c917f6033c0a742d1897619f421d850115f50b0604580e90046007417482830b0e042c177832f0a320c3c1298cf704fe054a085c28304360194a8f85730c821a0c7418787076638b2045c02305d2007434d808b06520b040cb810a8583007494c80970046086c39d82638cfa0b42085c01d2532022c011849b06521cec2d486908117008c174801d25320a0c07492071da20bbc39d843b0a0219f4584402381160cb401140d3841e4312011c023011644cc16d90fd057a007419480d30e621a8419e8733064646141328f7522fe407402b8139006609f4249811d1d69034e19482db21fa0af47838f09003a462406991850e7a1a2c25a8f75268218bc071ce831cf60614258883a81a71cec21b917e819b09ec8ab408b8366007406686a106220994141808a819b008c069801d02160a0c06680af01c5022e01190fd01a6461407384d701d200740858709067a1ccc32b917f04fa124c2f190c5083a083c027819327ea022c08e901c8217461407384d701d21cf48c481d10a961074085832f04d60a1c2f68f74821744cc36e82eb065618bc1608f7481a7007410d92990e761cc404b901d01a645fc7ba811d05a103861ab8f70804700740118311067a1a84384810b0e66098c91380af0b1a0a0c19680e10a4a1c74074804f0a3e132429983dd9c5a58fc703426380461ccc00e833d0216098c1358283065a03a4264854509861064249811d01161a54257426380461ccc00e83110d42042c1318265065e30c415e82db09ae0f7408b895f0416430c7fa90712182047413e8407801a2a5a1eec33d0d423d747a98f310db219ac37d88e511ce48949018e5b1eda4a2428e8f651ec20d84b1141419eba05047bb43579e623d747b984a11eee40bc07840238216007439e802304d60a0c143832d01d2039c0e8854909ae17b2011c10b0e7a0074011830f015e11d423680cd05e7147467b414185ea0502011c10b0e7a007417982db0652008c9a08e7b008611ec9a98353ab8e38b2011c2bd012e1cf400e821b07ba008c1d48c3109ae13cc2a5821706ae461c87f917904fa0d4a10bc217121a35c21d4c01d0906086c13082652b8e316c1d4864b0052082c28e838f218641c42ac8cf480470af41ee84071862135c279802306ae461c89a91790cbe1b642c786fa86af1b5c20a82f720360d5c7fd4415a1ca44c41abc27d06ad101e15e83dd04ca1a241ff8407230e12d487f4407857a101c80d84b51ff5101e15e82f721ca12d489843ff8a3a331a1eecf5d1ee612847bb849b0db2210c34588cd0e190bce085873d003a03a407381d1065e135c2a582eb0c5e038c26485d5083a152436b82c191ae2d82071d58f01c506ce0078ff282170074144869b036603a408583291d05042e0d980e905820bcc00e828902150bce4d3801d25321cc41798ffb04f2403a179c01d2532025c10d873b06520b4408e84291ae646c46b842d196364b1c58e42c18e62269c7a9866b1eba1b640d980e9003a0a2494c84a110861f2437d84d718620ca473a41b3934e007439880d303661522069d2990e62025c144869b043618bc74186cb0d860c340698e2c8367269c00e929909861cec20c811d0baa143415e873b25320034073963d1549037e17e86d701bd064605982d128a104a636c888a807f4a6c2d88592803b00fc88c8415222e0074135832d01d2064422e8fbb051a3d5c88581b305823ffc220812922210b0601780a70232111c88980550d0a280404587d3090a1f6423484d7001a035a0d9c1930365064600e832d0656105401f91171d8a3b0c0738191017e0d047348ead0e7a013c021854b09ea18448898f5707d612442298e068323007419680e90656105401f9117223209ac1ff9107051a01347ab93f51ffe0774107819309ee19843999115085e) (ReplayFast.packedGroup 6 0xcf41558e831cf639d4352832f0e720b3c04b8cf500f235c204bd3530142065c04c4079842e146c13d80ac805b023c00e810b0e7200b458d810b011e007439c8097005b01e4016409780ae00740a0808f02160384b2c88f327b61e5439b809704360cbc56c82bd05ba40c424d82170a361a2425a40e18e6e1ce4070802d045a0a8c37782e30a3a331c24d820d1c8609940a7c6410441038639b8739158e2b7419782bd059e0b74070851b04fa085a085c08f00ae007413582890282042c19687391ae22c6c016822d054606cc24d410b8282025c02b82890436007406d814f27b659c492385fb04aa167c085414f803a1ce402b828924a205040478d7307ba053c15189270936146c2488202829f007439c814e8467124ca70422da0363dcc08e917c83670834073408f80ae0c4410d81b3050e025c03283b3003a1ce4716808f045a028404c85cb0092494425b41b380ae0c4404b830d043600740d982e3065608cc71683b3298a1c047214233803a06cc19586ef0e72023c02b830d0622182c2b58647046613ec25d85811c0d08ce00e82d50367015c1888305011e007439c832b065200b40748b1b0c8e2b1c11992070976381c2c0917d036608da119c02d01b253840c781c504fa124c7fd8b030a1a4b34589422d80ca4d4c2e78d3104cd08863258706842f43fc7fd82f721c9083626b84fb0bc6080e8bc901705ee44b20c7c18f1e55052601a814883fb00344cc41efa2fa3dc40d9c49122e5067e0509595032f172c02484b6831f3d7415f8f5283133eec7ed8f2b000e3f5a02bc05702831cb400e40ff89161aba04dc067096d017e2e087530f09015e04d801d00be03fc33f805681ff53fc04b86e5043a4acca6296790f75015e02b805f003a53fc04b82cf01361b9410e8739065602fc30884d109b214ac2ca859d0b5a4accae6858a80af007402f82cf00ae0dea04dc01d0e72278402f94ff01360aac169867f011e1b9410e80ff06560cc40d3802d00222c7c1208cbb0742023207fc01d0e72017ca7f809b05561bbc0a7409b803a1ce44f0805f29fe03fc38287010dca08740a0832b1c5a0cc40d38cbb003200449f2809b029f00b458e414180ae33da07fc01d00be1b94167870701b638b2047c7370039017e02f808f003a03fc39b873913c207f207fc0ff065611846b940ff811e007415582dd04421cdc90387390976381c67b84650b0a3d54248917c81fb3e5c7eb85651fc1017e02f808f01fa007439c82dd0cfe278410c832f0626531471640fd803a023c07e8739055600b458d40fd8dde017e195805e811f007439c89e10e6e023c0a080ff01fa023c195819e828303f4047832b048635c207ec01d0e72278439b808f0656109c6b880ff01f9042e10781fa81ff1dcc14a80db0f1a2a241d540fd884e35ca06dc67b0ce5036687d8fdb057e44c2069d0f522560afc7ea409fab363e92047c00d00ae2f9203cc2e3065d015e00e873708e500b633e85a8804726f4047401d805a00740119219065a03a402b834111aa0b5ca658071a58601ba02bc02d003a0a1c144826b0046486402b90fd230a455c7ba9189006615d434586ad11be2084b668361228e0c64220916c80af007401682890e7a0cb4074802324320c14038805706de0c6c30a84230a82039c291844109d1015e00e8023005a0cb403882890e7a03a490c807902464d4c02b4079803a008c182802d065a276414382891d5a074407392c30a96082c70393791e8901c6016832d01d200740119219060a045c26c86a304d200640d982b3070e01be105810880af083c084402d805a00740119219060a027c1a0857f0d420cf431f807906461ccc7ee82651eea142480e950100ae01bc03885f901fe07ea04fc02d23120074011921921fa3c1c7848305065e0af416680d3230a1cf434584b51eea03640328e830c761a94351807118b606340a085e1002212c415d80a1036a4962038c20b218900b600e802324320c14016857f0c7e33da016c09f00460b3400e9219060a034c016807500e21264179407180ea01c401182cd01a60af400e9219060a025c06d967d00320ea206dc07500460b34069801d24320bca038c023059a034c00e9219060a0ab4179402d8046027c16680d3003a0c1406c802d0636489c24c864b2d6a4964085820e805b027c01182cd01a6036415e801d24320c140168e8304ca3cac7a98e411eee3dcc007801900e201bcb3e80db10521f240a784f109ae0e947168681247e1ddc24b402d813e008c16680d301b20af400e9219060a192c352825f01fa00b404e80990282014c301402d802200b4024804505764b0c1059071218e3e9485f86d709c6251c11641418132042e9a98e2c81fb025c04f8023059a034c15e801d24320c141d482f281b7008c04f82cd01a6007490c851d161d036600e802324320c1474b8e7b04c20ab47208f771c7e3cc403795a107fe0bfc7b6914b041e173c28e8cf881a70074011830504364a6418e873b1cea3bcc04b80192cfa098c2d480cf801a2ab204fc023003a0c14197408b808e01940c492050139008e0459133003a008c174828301b2461404f8329019e0cf41918eb10e663dd48bf867d09262c6c168877704061e32067c09f0652022c00e802305d244cc06c91851e0e3c24141873d01b63dd40678e97031e4d4c06940e384fe)) (q (ReplayFast.packedGroup 6 0x25401495ed286203cc0c1818b03da05ec0ad841f08ee045443c94d482b72ff45fc877302b5062e03d95ed006e100ca1880e703de02540148bd5179e2f141de93db0a6a104c07b8709098252420c1c029181a2f1c604877302f607b40adc4c52b0503ce6038bcd185e25ec5fb40e783de01ec01b8403012a20bc0148c111792306448989dd07be2fd407993db0e121dcc2e386071302260caf692e118261d2c01284c50a6a4f249ce95cf0b22305445c89090b12177c0c58566812b20bc1ec970d0de2466c5998c0d183218340bb91ef046500de04a80e700f657b40c181a1006e0792073d2a100f500de03d95ed012a060c0f481ef105e0ff4a1880e72be207b40898ff71f1203a41f08036821730641e08be6812b01ecaf6810f0306068404a815b03da042c2e39425111e4c943668915131226544c8897700fe0762085c18300f657b408581e50341056e6a0810b812a01ecaf6810f030607a40f7879907fa50c410380e702261724085942527b64c94395872f043a24544c48991045a25e204ac07b13d64ac42f4807b267a153c2e295ed030607a40d081ef021635040898207080a0254b02843516ba1ebc0ad81ed204e409426e84e10f42408c7c783ad205107966118aab034b559461d415b8e2216b4381872b0bae312a04ad2b10bd617942e2807b0efe061467d88172aaa025423e82cb05be281204ac18502b602540de410b80f657b40c181a103de20bc1fe94312be2042c5558c3b114214d49b34183830601ec950818317aa01ec2128405278e069403d95ed174e05c406c806102220cb488041a5966601ecb9493c72bda485c0d08aab183230fc61d89a51855060e03d81830b8e07940f38205034a01eca1285c72bda1b2c0879325128a24544c48981040626120d2c5c7193601ea0c1c1e5080a2f540d0807b040a2aac6118b33030630641e18177081a57b41208c3b0bd2183496c8c3f17fa16e407b8203088630ac43c887d11562004aeb81a5078a11bc03a93f917cd090695882031855060e0c1807a83cb01ec0f285c72e1a079e4ba8973264907965ea81ef07fa039c03d882f034208141c38aab17de2ccc60c86f901a20f0c3968fce834301ec0f7898d131e2b0461a418b89c61e8a09fc367234a5242049c26104b601fc595407b801a2ab403d8255038a171c0f78b3501262f5c0d08c3d0a8e25549a38c2d188214e40f5818b0806079c09f843903c9062e0e2809317ae068461e895503de151c9a38c4103d6171c31285e70bca30b41208c0f03161d3c60d860111720454b0c847701da577c5ff42418a724d1c0e285c703de04fcb0d8240834314d407a89550341024e30392750a62151c61e84c5012507960ba918e827f12240c2813f07125c0a0c5d37303ca062a120c3fd01ce03a40688fe31fce0f7c44693fb27aa0e4a0f2c5c70c321ddc0c28d2d04bd068661688bf116a20743f99619285a306c6968be8812707140f7927502e24ad42a780ed0c1a30b40f293831882303c45681eb0b6e1d3c9c6407b955a07140f7807b080627c404941419ef64dfc8c7413f8eee1e343c480c38d521d2c3c74093832630944aa8c2d07f6024c1018c1a812731040f581930b8e1ddc6968a0f17d202841e68f6680f7064c12a81c504c605042048c0f0126183462094471c8e306c03d81a117d1024e1e4899f1342064c0e285c70c4a4ac42988547185a0fec61e8e9b0b7613142388c41027e1d4c3ac809318364e143fe88ab0a2603dc1948bfe8127108c2ad85c703aa18640c680c307ce0ca40494141838a09540c9826307fa03a4068819304aa07144628955183630b41fd8177078616ec0a0824084c7081c5eb921718824f1c28b83fb185a0e9c61e41a18eee171c999878d0f120f9c36494572d0618340d04261832601ec12d425f884222da0f2c17103ca03640308389277a3a1a12ac1ef186d090e0d796ea848301f4ae842178b7601f429c934a827f549c730844f027e085cb0641efa81207ba119c9d1187d08b629b80f520563e441619008844309541d541ef94ca07ba10bd2e5033908361e181770bb1080e1e18177081a397a0f7c1c52bda00340e291b928ce15347c182070b3a16d49d180a3080a1c146158aab166630ec5fe807d0a6e03dc09387e90fda22ac44c972125f21c24354873c8307316c4af8183091d07160068c4683671834b824197801a2a820c7c0371f59050697181a482172aac5f78c3506ce30ea06cc20501b1038641d956a815b02b479440d98b924f3a056ca2d1eb5025e70485391c3501e603c807b00fe2e8a03ccb0101022a4202bd65116b100b655d92cd157d007600e8057005a01ac94c830f00f20a1c19e8e831cf61a9439c8097011e316c716408f861e044cb9580bb0a4d01e602b802d253201e404780ad0a3a33d2056c057005a023cab5801d061e3a5c39c872d00f24a6417993db18b617dc23f8112811f0074396873900f200b4a7f8057061e01ac19680e9015a38b46b88b1b011e569c62d82690c821a9406c408f831e538408f808e815b0cb40748057003a1ce43968079005a53fc94c80db24a2181406c80ad1c0e027c18096e281b31ce4396830f0b1a13bc9c78706815b063c11980d8811f07141cf8fbf06020bd4069407980ae00b4187801d05ba0a0c19740658b0207ba016c057003a023c0168065050e) (q (ReplayFast.packedGroup 6 0x87491b81410bca179c2f485eb0c1a11fc23384770a2e171c103806926a60b243b881072cb61a1c1ab83588283151c0a0422388ea067c05c8547011a0434036938f056e0b3a0d3c625092a18aa0bcc223033e02e423a85470c1e132c0bc81a726890a8e0068c36844711d42a382230c1e132c151804f1cd1088e0cf8475011a49ea067c00d019e2ffa0cfc19f0b3616b4af681eb0e621e340e241eb8a8e11b20cfc5470a52179c0a0d37d08ed033e20b8114811b11d42a395ed08ee145c5328205268e02340fc819f019e0504006822308822ffc59a8c3718820fec6168f85082658444628c1a82834d1c532800d186e31041fd8c2d03d60502046c54708ee4df42f3847f268e145c1028a650b8e0034af6821d0a5646f429486eb0b5a2ab4507800d166a30dc62083fb185a07ac4378539181e3df404680a0828314e40a0419f8a8e4df42f387cf0d9611e491b82d702aa067a23bd5ed038911d62a38721061211b6296852b0b365112232c6dd015657ea231ceeb06c63a52230c59d2c85117e33a869687e7122c01d866309be0fca22ec31b2cf110063d58e2c87cb1cd4177417382e602c40c8817304c602c406483e508011166893916105863f32090c00d02410d9e0068b3484c703cc01b8262804b00941b3445380660892226c00d1805112632f868d04ee1aba1c8c2b903aa0e42223c6eb056d110e331849103410af61f0800a827f0af409f41cb857a072a17cc2bd05f103a6b2980e8829f0af40a7443f857a4efa15dc2bd0575039e15e80e688770af426d4437857a135221ac2bd1c8510be15e84d888530af47644427857a16aa212c2bd08c50d4615e835088470af441c4017857a005a0d3c2bd034d05e60bc80e888430af4533441f857a155a20ec2bd1361106615e91fe882b0af474c431f857a0c7a11ac23501d1104615e8920881b0af47fc4409857a3d62202c2bd2799100e15e8d2a87ff0af42b941d1857a07421fec2bd2515076615e81d887ef0af4b7a43ef857a2bc21f3c2bd28310f8615e96b287bb0af4b4443d7857a5aa205fc2bd017d0f5615e946c879b0af476843cb857a4a0a16bc2bd05ad0f1615e93f487870af487443b3857a531a1d6c2bd28fd0eae15e935687530af447143a7857a49da1d2c2bd240d0e8615e91f0873f0af43db4395857a4772173c2e701d10b7616e80e885b30b6407442db85b603a2171c2e301d10b2616480e8859f0b3c07442cd859a03a211dc2bd047508f615e823c84730af411c42b3857a0aca1bcc6ff01d10d5615e870685730af415c42b7857a0ada0f7c70301d101e615e81ee80af01e402b42678762141c1bf8f688277484c1bc410f82760fbc133835480d3043c0344393821e53121c8c10f07950e3e0878d04871b043c30d408d821e0232012c10f00490e26087925a870f043c5b4437b821e32ea1b9c10f0db50dc608783d686df043c3bd4107821e041a1b3c10f25c10d8608786b886bb043c7bf4357821e4aa218dc10f2565086e0878cb883fb043c32d402b821e00aa0dfc5970b4a06fa0f9c3c7144103260fe81f3019107f6819903506c240b20f1c3c7077a2f7a0e1c2db240d058e16d82830b55045e08b8163227e0dac8b24163822e0dc41b1914c822f419c829836520b5005600a81fc804f1dfc10d821f086206341dd4015802a009c08b8163006e086410f831b001a28fc4a24117801a0d7418d8029006e0d5c1028973022e26040f1821d043e070c0e683f913090d5e90b80370432009c00a821f02d60d5c1b9435d801a267a1abc6590c921d9a1a9c73905d10cbe087821d289d098e0068c0a827f0ab413196ff0479043e09f810f2bda00344d0422d86ba08b2100c20f04010cb624f84ab0b650ca613a9214822f1dfc08b4323801a308a18dc00d12fd0c660068bc285ff00345ed42f9817202fc8ee85fc85e716bc25b42ef97961e3216fcaef156a107c56e42d5844204dc10142d38b8a5542168c64506b10b2e1ac86d0854713f415184fe819341b41b1906e8037006c06442c1843e0864101418b86ba062a15fc21f0c92086432c876104050aee79a83f681cf5acc07342438b86090a14bc48d052d0ab607994de84cf03ccaa5426381e63cea0b7c60d02dd09860068222846b03cc11a425f801a586a12ac2870c5d0906187858c80bf1dc402f423381e62c52116c0f3072108860798394840703cc1c741f181e60e320f7c0f3081107b6079840283cf03cc29f419581e606520f2c0f3162d0786079957083b303cc68c41a184ee284a0c5c0f32865060e13b85be82170034085415b8f3a504a08bc1852aa903ce01b80f3022d04fe006899a824300dc6224115801a2f5a079c09501e6003401b8999133630847bf970d286259644178b3117a62fec38e8c1703c230e2079c09507a2003401b899913363dfc598811517a603cc2088be5079a3d8a08ac00d006e02544cc899b1efe2cc43b98115182e4a046148203155103ce7bf877301e64ef436696050eb6491c1eb87a704410456955895b022903ce36680f2822b123c62d832312bd03ce3bf93bd2502347c92395c90eaa1d6c4e7812104424f6a04ac00d0129039e94189b30b62136204ac037188501ee29a813e806f003401b807b03de100c417809501ce2aac54d89dd0d222a5454e83bd2bda07c455240e781ce07bc03d80370806) (ReplayFast.packedGroup 6 0x39ba002c7370b2e168c3c6872d0be60012000c5f30b46165c00082dd016600dc07981e707ee1e2c3968400800b001420040b3816617942cb8625003902ce39c80018ab6158405980d50ab60244914800106fa3ec4059400181d202cc2ad80912452157c2b085a30b4a03cc16c817304660a441ac800107720b0c1418e6b1c960fbc2b28e7881d302cc2ad8091245203a47d8824e81d3156c2b080d580a20dfc0b540b381663bf477580d504c60b642318365075a3c8a06acf070167058c05982832432000406a80e9050656ac12a40e9a432000414180d50be217942ad80912452141409480e91cc504a690c82830122104a074c55b012248a4b78800d1e0218ccafa40d584c60b64206903d058608fa059c55b0ac202cc02880d501e605aa06ac0d502c603a4164855b012248a400081291c7e3c04248848d1e0a1cec78140e981aa02cc2d185a5076e17c42f2855b012248a40b185051d863b9477783ad0736398c7808f0f1c7e138c1b28db31af612440ec8f0481ab02cc2f885e50ab6024491481630a0a079414695ab01aa0f341bb40d583ca0a34074855b012248a41648001025211442d185a5076e0352074c55b012248a478040b38be217942ad80912452058c28280b303ca0a3478085a30b4a0edc73184e301ab3bbc0068be307823042059c5f10bca156c048922902c6141405982d91cc6058c2f885e50ab60244914850501660b6431985e52de217c42ad80912452141478084e3001a2cb2059d6f10b4616941db855b012248a405980f304c60fdc06a8ef91cba38f47468efb09c612440a58b9c81ab03541df817f01d239620bfc36307363a22074c55b012248a47738e3b1dd2138c2488b9c81ab156c048922901aa03a40a5836302fe3b9a074c55b012248a47488e931c6a138c2488db281ab156c04892291cd6392c0a5817e81675bc42d185a5076e3b0c7728eef073618cc2ad809124522c9c5c4817f01aa39aa039c2db009a08642fa85f30ac216842d2819507f203a490c80b30c8600ac1ff83c500e5058e16d8163032a0eb478382558f423c3a0e1c27f04ea38fc12a8ec282c70b6c026855b012248a40e1824f080a058a0e1c17302c5057616d804d0432486405988db082a190c1ff815c82e700dc0f281732de2083a0b1c9a70ab6024491485a30b4a3bbc1be8f011dca3c1434195b302c65bc471f8633076e3b0c248839b170d03a62fa85f307f20fd4183833081230f0c04883a50ab64f542f885e5038603a21e1c0910ab64f542d08597051e0a34b1b40c181e60ff416c409181220304079848505b60b2416e80011e0e04a67808e630cd204a21bbc5a30b2e1e2c7808eef1e0a398c76184e305cf09d467340c1812203041bf838b0b42165c0ec84bd0556165c2d0809101820e2c1bf81d9097a0a342d1878b01e60b9c1bb83c305863c047778f050002138c90c8ce704ea3b0a1e1c09101e63c1a0ecc67903b10dde04880f31cc60b9cb9740c186ee165c2d080c086ef0aac1bb868307fe121404880f306ee1a0c7808f0705b63e843348e63000204a6271812902650dde1bb82e72e5e0b6a1bbc5970b420304155809105ce03cc2ad8377149e3c1c73184e31e010dde04880f306f90a461ef853a847f392c73c836b1cb102462ad85612c4a16842cb8091018312f439d84b8812316842cb829103ca12dc04893b31d510246023828d047e17cc24785f507860b242d08597052212dc10c85f10ac2168c048802b01821cccaab830115c21ecc1bb448f8b42165c4d382db078612f2173c54b0be216842f2859709fa13fc25c84b7079a0b9a244c00d165d120e36f835488fb036c1aa42d587460b5409b86d10531057e0af908a874708841d1829888f7455c1618fc6889b02c4ac643e787ce2a7a221d15704ea4462212d6fd216105762d285a10ac20572071d18501c63dd2209c2552aea011c174440f8cfe014411e43fb8f621ebc2ce862887d718642ad860d05a107060e08c9f01ee31a21c3c0bf07d60b421a8d72f05d10c7e0e594bc85a302fc1ee882305650b3e11c823b00260b4215ec0a32e5d0a660068a9b057a003460582cf057a0034af680a31812301c262800d05322f1c07a82bd005255946068c030ee620bc9ce817b18010b3eaf680a3181214d460342bd801a303a14cc00d059e30041318a9b1816028c6038c0f00524b64af68bf31812104c07b8351057a5cbc068844d1f1a3f5414c831f1f7d0d460068a9b1816303c01492d917e657b460480f70146301c29a82cf1802104c6068b4d0e12524445a884b2d2605545ee42cf801a23dc60740258b820092160c35f0a1d0afe01a844284af09d412b4027804e0e1a0f0c1e10029087e10f874303f9096605c83508117096404542238e3e10920ecc2c103b1069633f86790e79040e0818b11156603ec56d419f801a2aac5ea81a50645024e006809282f33f1c8a9811f1ec905060068c2a814705047c194670b92081c0bc800d1f061674a33860f256257b4532854d006e028c9d18c3b18562ff4191853701ee103c80c81f922d105e60068a6515550576039802a828329940e2410d857e0052083c037095d02368ef801b02b901a62a3808d034e01a40cf84750a8e023405c85e70e625a42034c223033e11d42a3808d017205e4086806d271e5ad415b956714a656bcaf680370c32)))) (q (q (ReplayFast.packedGroup 6 0x4a68a98fc722b2455c2aa910a8183462c8bd8fe111d644da031c247013e19fc00f80a3025202b40d2830b2e5e069ca57814e803f1cec39c80a3013e19243218641015a091c195801f0d0605e4182806306ae0a64b9787390182074a031c47319f1007e2a3854f0e761ccc39c80a30252027c3228641015a091c195801f0f06042c30c864105d60514182818f03a60e940008007008e027405085c900c5063e0df94e70d0d051600984352a360c9a094c09f015a091c195840b060e0c540a2819502521cec0bc801f02160af4009417981461a0c1a84129813e02b4123873d0cf204a20a4d119226640741a29184828b027c05682470cfe1c0401f972f0289027e0bc8247065608ec10c818f027e02b404f8371060e05220c4c01d0146151c9d3819f0311027e04f81c482f305e40c7813f013e02b41238035038905e60ec8307043a0dc409f818f013e02b4123832b021605e20ecc18f027e02b4123832b05d208ec0a4c14903b1078e2ce85ad09724cfa0a7c439029d072e10d89f706361eaa0dfc4f3009e561209fc739013e02b4123832b007e0654051934703960c7c0df83b3027e50c40e24007a2164554a978f65000e45420bcc1d3085205e458f41d987a6109c0e7c47b2245054e1958152837f028c1aa86e52e5e076a099c0a3026506de21384291e5503462a79648813f065404f80ad048e003406a80a32e5e2ab461b80d11f8d03f607e8a8c82eb0ebc26f8f791e6e1594527415b846e45cc83082452305054e0068be8826b02b4175830b06120c148ac900f2216017406281350dae455439b9156821f0af400e409f813e0cac060829881b73eec7ef83851fb9030600681e2813f00fc0568247065605cc060810f01aa171c4aa89f102ea036c102972f029208741838305071a1944157813f24ce027c1c0911122da450c8b38fd5073600342718c10829300fc056814905d1036e087832b01b5043e060820f007e02b408783070292063c174410f818200fc056824702b60ffc0d7818f03c207c417484e906ba043c18481b702a6499a0adc24701820cac0ad823d00a2213494d415b807e02b4195818f05d20874182835d0c2e33da0a9c1e1015a056c0a9414fa4ce535a0a4c32b0216091c195823d00a210a410c80c1007e05242e781bd0b62060410581530b261c5439d80c726f9052619580c1041e036e06a800d125a306a063c5e71ca103060b9803f048e0cac063842701820cac1238429015a08641838309060a0dc485e80ad0656036c212825f0631036eaa3800d045d031e01f80ad048e063c084409fa4ce13a201fc32b007e087418286e502161cb439b943b01b649441bd80c70d4e0d5c14c403f8e6e06fc92880db2876063c0a4872d015a091c195803f01461bf4063837b0532164c3c68357041e167c353809f061e0c34323838107e2080493390bc807f1cdc92880db0e721cb40a78355071e4e3c0e7843b081e58fc01f81c31fb241845458236839f0074a708955038700340ff41bf8656042a0cac0ad0039063e123972f02e702b40a340c783e6031c1bd859282a7173c1c64149815a091c324865506aa051e051801c828b076c183914e82675cbc123411784060a62063c3c7077a3342060c0b1031d02b603c8246806b1cec195871f05d20c1c184830504464f14b7184eb04a600742a791010069021652b827d04e23d5a01ac1b118a633ac07a8ac480271c9422c80c7002602b40f281528027031c0608725006a124408b8013058604cc882889122460a0c3eb80f304c6103411d904b0c8255ac802811900b209740a3808480273ee47de82831f8e03cc1318403081a08ec11c8fd31f2a1904322800f00260dac7f782652ad63f0c44383111f160d6c9128fd107a2119208bc0c7018200d4222865f0e4a084c346805b0ea2045c3138397028a3ef436c82ed05363f1c7e48263074206547e14145818e030413b849102e61122060c725028a0b0c89280c1224505163928fcb1f7a030423d4117906a232c2488448818f1c948948fcf042a02a48ab826303ca0304056915f092200bc2228663022e459481e83ad04d60a0c82d910f00b606fc41680c7111205140a441bf80b61a3410a862711a20e5c14e839f227e065619a8337118d045e8ab80c122be198c13180f30e960654206823b0472416c08b86410c8a003c0098fef06b60b3c44383d1072e484c9128627221e0994ab58311202611948b14195892209ac141910f02ff1a3435881738922237c47088890faa2d8406883b482d7081c0ee4169a30a001c8bb4163820613aa0aec3930f5e08c4014414b855a0b0414c4129857a0ba2074c53d2b7103961728b4c81ab171c06a937d0bd20b949ed40d58e76491a059c00d150900ae030802a8123003455540738c0e291a018c18d0401001600689168003156c04892290be617c42d185e50b2e0014059804d134e0b6c000828d2b6644043c580e5014613f43998400800302cc026800100e600dc0798031041d01ce05982db134e156c04892292e5e135c7778f011c7e3c140e185e2800302cc16d804d000a156c2b081bf000206540b4837f00e63c1c0ae80b0800302cc16d804d000a00040df855b091239a422640b3800a00042ad80912452156c2f885e50a0a293c05985f30b46165c399873b0f561e342ad8e2a8167073c7358e7309ba) (q (ReplayFast.packedGroup 6 0x4b4009406f804a0ba40158e2d07c201ba02fc02505d2001c02f82b3005601bc2158e2c80bf009400382e9005602e402f8071079601bc5218e2c80e3009402f82e9017201c202fc0250042001c174805f07d2318415a4079804a0e8a033c025000e0ba4034811302c5017e01286d1022d00ae0158786807f009400e4037804a13c2015c6cd00310096033809501e6048403c8093002a098c01b81ed07be10ac10480c9004a059a011c043015e00aa00bc0a32e5e001c00b80a30b8e035401b8619004600640d1803f0ab6183404d93470af6398495882e90a8e4dac1f5809f070e004427482bb03aa02b201fc5c70032068c0118007002e00dc9de8925007e02cc01082b705d1008e01185c70032068c3668007002e035401b86190ab6183404d934700be0ba42a3919505a20e1c27480ad256a07540d483d4815b00dc08982df038213aa011c1670b8e00640d186cd000e005c01181f7015a09a4a714017802e10241f78786802f005c2e386cd05de1a0c9de40ad815a171c24340ad818202b408340c1806e02b406083f708960f9a060c0170cfe171c1f293688167028c23e40ad800e00642e3803723c24da49de873b0346183449282ef056e1a0c01089ab007d027e01080bf05a20e540eb85fc81371ce49a340938242173c07980e480f307b4b8f812080cf01e416c401f8cc6007a031c05b1056189a02bd1cd03761294a8a81b480a319a414b4035801a30fa018c00d1869007e248817e8033001c22a4013881659fc5ae40078656091c01a80070e721cdc155867f027e103c37780ad00261d2c0b9801d003e1e1c00c401f8b924c9a00cc74b074a12ec00e842102b600640ba80571edd00661d280fd036d004e05681470656091c01a83a5000e1cdc33f813f0dde02b400e842100360c7c9d38fe0800f001c0188305060e0cac1238035074a007c2088013030a0ec4283955904ce04f42d681bd07fe0f3432182b9017a0064880817d0415004e00380ad0026007200fc0512862007a028c031000e056441781c4800f00c41828309060e0c2c1958247006a0e9405681950146019ca73800700c60abc961820701261cec0284093a586081c06d8f450a9e0202003c0350062065405194e70656091c0338305074a02b4175809f003e1a0c33c953f000d018e1958247015a00d4018830706120c140ca80672b92018c103818d259e0712031d541084a42f4b0f831880a30e9410c873d034a0f34204836f068e01442308325077501460c88081046e3d3c79e8f4d1e5e04c47934031815a091c028871f062e0c5400f8063012600c41ed409380c6014439887330656091c01a83a5015a019c25d809280c7014438f801f0e62026a028c0630656091c01a80ad003a004cae48051079a026a028c01d0b92014404dd3530389014633c823d00a24c9a031c32b048e00d41d28219015a05ac04980b3003a019c958854f0b8a03442f580c70e7a069425c809b00c610241b081e30b5e10b4187834b0775019e1d283cd00cd02ce213972f0a960692049c0a10102043c31e4081812602cc0cb800d0102096a042d01d09ba405a00cc03504320064008802107120dcc042409b8216073a04cc0e903e20a6201ac03503290216219801e806b04cc01a406384a64d3400f4035832a00d4031830b060e021400f809902b2071204cc247015a06540318475006a0c2c18380850132026c10381090e72430204dc247015a06540318475006a0c2c18380850132007c1828619065606349a6938b0bd617d42fd92b1083202840a984570e7606c204cc00d01460262031c00d006a065405180ad048e0ba4031872d0e7253842368099987a2ab429a8c36810b572412983fb0026081a031c0ad048e0cacae480d50216076a01ac309048e02b418980d30882076a00dc7770731004e00f871f013e1914056824701462e9ca18972f0026069c0d285e90f5e0c1c174867b0295004e00f824701465cbc38f80ad06561ce401a83a5002617a431087af060e0772009c01f251e004c014809f0a9e50c406a86450656057c03181af0036062a01ac739015a00d412340638e761ce400f82472862028cb978ba701aa02b417581890f4a0262009c73b0e72007c12380a32e5e1c7c04f865d015a0cac17587af060e0c3418982e9074a1a0c06080130f42052200fc01f032a018c10289230269018e0ca80a3048e5cbc04f80ad0656018c1d2867f0d0619e4033808481330c1418694d6810b0bac3c3810b000e0c140e740078216001a033c047014202642a785c50135018e0ca809f0c8a02b419580850e7219ec0a280a10b8a57349e38067284208840314145810a1cdc056851d02a502160ca80a3048e5cbc04f80ad05d211d4042873b0d86070c22b4085832a028c123801f2e5e02b41748309060e027c32486430656021405093930a9e171415c8391271601241794085832a028c123972f015a0ba45578305010a054a09ac18103f60c4c9aa40dba1863e947fa90bf21820034140406385aa0b2c14c401f803e065201fc29929ea03a200fc24701465cbc03180ad048e007c174803f03b5007e031801f0146027c32e80ad048e0cac1858309060a11d406d8737007e0c14056915308e604d206dc1d308ae13ac0a2814f1f763ed413680da829f046c16284e12dae43fa0a2d189223243f4286826d19d9) (ReplayFast.packedGroup 6 0xb4174805d0082020c88c805b074e1b54180916d05f6093441a88cd0e7624048c24083804a02fc20a80b91e0e3c24b9583a904b24964310801c80bb0094347868b00790106012802d1fba008c00290fd0082461494c911922ae017441688212a0e08a4a96836d22ee129c831405d804a455c002808921f90106012804b1eea12d487e402d804a012c7ba8023000a43f4020802d059a207c899813b22324a648c2868b0969011601280448083009400c873b003a0a542a382408067009487e804b1eea00cc011800505d60c3c184911905d238cc057882d104200b402084f3009e10fa025c007004a012c174800500c2008c02294a080970094002806100460c2433380458a8e0072011c025000a43f48ab802304f609b401ed18525324462011c025000a012c7ba9157002a018487e804520c600f4011805d010608ac3389177095a0124149809c810700940258f75000a0a2c88c90fd103e484c153837480bb009401190fd008a418c01e800500963dd48ab801500c245fc8c286650d165b3414c8825105208843fc88cb0d5e1214245917700921a0423593af065e158c0c9812b02a1008e01290fd008a418c01e81e1000a012c7ba9157002a45fc1748043004604ac02e91850cca1a2cb668299104a20a411087f911961abc242848b274a45dc0c9868108d6158c0a8405d810e0a4c40f801900b90116012800500963dd403090fd008a020c8c28093103e0a4c04e8019095a0d0a049c025010646140258f75008a00148ab801500c2021c1978299008a00140ab82932b29021e01292252426001489992990526446400c88d881070094002804b1eea455c00a90fd0cca1a2c9b6802521fa089c1158039083e3f7200ac02500c243f41af81c906da00548318045026e0cbc01182e880bb00948ab90fd04524d941129177230a54b41b684ad00b9012e012800521fa01d4019804b01064a6488c91570c2e1a3c04386710cde45dc8c58093044a0d7c0e4836d24da418a049c02521fa001440f921301130a9c34e4087804a05b41ce869c810700948bf91850cca253a025c02522fe001404980830612012c7ee811f004a4a6488c90c5060245b417d8690809700948bf809301063c2400283091e0e105438480b9017e02d40ea82f92532446402d90fd04de00cc27c91770ce212348ab804b01121f443e9921310420a9c115916d06be0eac0e44083804a43f40029299223209bc019913305d202bc04382f11c6620cc3ea86dd00b6022404185370691024e384873c808345dc8ab867104560db40204087a2ae012e01281990083108c831402d804a04e41149185024a45da002c025000a407487e802d1eea010c02582cd226647cc41e920323f2021c8bf809322320c0cabb91850952455c332917704f601048c94093804a187c6614087804a012c80e8005059a44cc8f98843119a0bdc36e802d1eea14340789185000e1c3c73b868f2231012e012802d1eea0014021901d0032012c135828722fe446406286dd1cd244ca025c025005a3dd4002901d21fa5cbc0e8801909ae45dc135828722ae010433891191986399c416835f06da07244449063038e158c22d402d804a001480e90fd0066021c00c841d2e5e09ac26b8093005a07448c291770cca1a2c281402d804a09ac1449119198620b44108889024a00b48bb90630ce2116c025822b0ac61932049c025203a1c248bf963d023a14340068aa4810f0094166913301560bdc8f9883d1082480c3f28139230a021c1149177024a45fc2868332810f0094064402d804a09ac144812522ae44648bb836d13a90016012901d21fa0ba4016873b004a43f48c280cd004a00148bb91850d1643f43328fdd010e3dd424882b0810f00948c2868b21fa3f7401c8087050e199400c936d26c9021e0129119198620d4465802522ae43f48c286650651001601290fd230a19947ee8039014e455c13d80931eea046402c800501a2418c06b8087090a0254757918a81af009487e915704f63f7401c82110fa21f4c3da882102565b341af926b2a59034613d803906da06640c396cc812b00948c2915704f61a2c332936d1375024e012915721fa012425495772232399c1b6952d00bb3abc831402d804a087480e8fdd014e1c248bf811b0a1a00b47ba805d230a0fcc8bb804922ae09ec05e9119050e02360468abe80bb00940168f75203a3f748bf811b000a143410e8039014e08443848293063a446402e82fd02021f8c3f0920d0f7a1f6404991770a02137c582845b01ae02340a1804520c5024e04994f2805b009480e917f0a1a3f7408d80a70e1203448c280db005a1214015809481b7009480e8fdd22fe046c8bb8501075e137c8ef8b04805b00948bf80c9004a40742868709017a4464144802c81a31994345827d09260ac2064c27922ad030602e82fd14c102f602e82fd14d902b61f19118813f0e748ab409b87d2451a04ad22b012700949a3801c80e30094862406f804a1214248846922ed019e38f83ca80bf0af401f402b804a051a010c6790395004e012810f0023009400882e90056004c1f081c48027004c015806680230094009800705d20f2c15983d707ba0fac008802100be292c0b881650745017e012800705d20ad4321821d09d20dc41304013804a0ba4003802b00be13a403783cb05660f5c1ee80bd1c5a))) (q (ReplayFast.packedGroup 6 0x1724af680d50146153c95893c70bca06b40d780070206044c012861d0e8e403c80c800b1ffe1dfc1968057010a003e173901a80170094085900e8013081c9e380a08003009406a80a3000e00040b881df12be042c80780091eca4e4c0508e7b2926153c7e3812922a646cc08d85830d21002601280810a9e454c08e80908003001caf680d50146000c7cd8019003e008c000800f00da01ac00580090e6600a401388f7002a08d2014c02502163f1c8858f6522aa454c13b811f09c22af2004c025000e007caf680230002003c036800b01aa316c39e810b0a9e0022005c02501aa028c398873b18b64d1c0858f6505a60202000c0252bda001c00f80230032028c7cd96b71a16044433380bb016e0ba4000800b0bd200b47c087310041002e01282e900160354051861d256217f40b780290f2a537411a80270ec208b2016c02501aa028c2f4860d0f724f540858f6501960202011c0612726044200fd5ed040a4f1c7a580d8803b00345f34015905e0c8462d400981023d92001c03f000600160068aad01aa2aaa001c025000646240168f750e624614012800323121ccc012802f203a018400291190d1a008c0019189062e00cc00e8fdd22fe4314180916d007643f4174803926ca0c8440f882907a2484c40288cb22ae0e7400a8257003e00248bb833f0092451c197834d053100ee01282c9051a44cc17682fe804700940019189000a1cc4011402f804a00747ee8003005e4622019c025003a3f740019189003200b47ba828d05d20b5c80e802f823603ba016c025003a3f740019189023e03ba00ec02500e200747ba805f004a001488c915704e6016c0019189068244cc16d90fd005a4614017901d060245b4176839d049220b4410845304520d7ca96836d039245dc8318577038d00be012829f023a45dc092917e805b009413b8139103e484c31b88d1020a407200ec02500e2001400191890e620074051802d051a00ca016c025230a110c8ab91190d1a010c0019189068244cc87e866502920c0421f916d004a455c87e82ed005a0e7480e824b002a394a016c02521fa455c136839d24fa0a84a96836d03920f449469062803f199407f4005804a000c8c48733004a00140019189067a3dd4350917f023a40740aa956a800b00940019189067a3dd4399917f003a047c051972f1fb9000e001803b000a0a0c00c4003804a446401d8019004a010401e8f75003e45fc0168005051e4614249802f203a031405e863100060682017c025003e45fc01e8f75000a0a3c8c2849322ae010401d802d008a3f7401781830bde018c17582fb22660e6c1eb809b22d90116012803b000a010401e8f75051e461415f917700aa0f12020c025007a3dd401d801f22fe001408f811d1fba407402683c4807b00ec02080048077009400f917f005a00147838f09007a3f74022803b023e3dd486282c900ba0a340238061060244ccaca809d22ae45b436e80a90b9a06b417a82a501c220f488c91f9083500ee012800500763dd4016828d080d00ee012804b2232009400282c9007644ca025c025008a007c01680050e120b24141830f2ad644cc55c8e970d4a0bd4047916d08622b1a022c025007a3f7400f917f005a0014384901d014e143408d80c1223201147ba8059140e012a022c219008e0a14046403d85b6001200fc025000a00f4164801f1eea01061468018803f009403a8005007a0b2400c801f22ee00ac916849d27f2007200fc025000a00f41648019051e461490c91190d1e00b43318491003e135c19c401f804a001401e82c900320a3c8c29219223200b4a73801f1fb900f6012802d000a44cc01e828d051e0a0c8ab8f75230a44641b4805b05e200ec7198833106a1f544658041008a45dc33184910d610116012802d000a015434283fd00de0944831838b23a2462a020c025000a44cc01e828d1eea0a0c88c82f1005a38cc41987d5105a23ec01d828f06d201c436e84d702d20ff42798fdd01520aa40208301203a046407c8a0103d2064c0b54041804a0d7c89982f1005a38cc418886922ae00148b6955f073a0dfc8318199079d00f60128071005a007431180411eea00f456380d515890106012800500e2006416d8fdd01521b74016804122321a3c17892550c6a407441e830123f245b404f824a808300940028047003a153cabb403d804a0014038801905b63f747838f090076046488c901d061e038402281f5022500ee012802d000a0b6c1f680a91fb900b6012800504d600ec00c82c900663f74016901d007a046c8bf802504d61cec00e91850a9e104c221403d804a09ac00c802d203a0014164803d226500ee012800500760104025c2c922650106012800504d600b480e80331eea3f7408c803d85ee001c348403b84d60062016c025005a3dd401d9299015900ee01280e3005b09ac002802d0067006416d402d804a09ac0028f071e1200cc0128fdd000a00b41358019059244cc054917f008e018404e91190c6a21043ee8443230a12b48bb803b09be003406e402d804a09ac0028f071e1200b4019c30f2ad6022c74b402d804a00141358061008e0274259802388864612002c02521fa0014011802d00663dd4030803d05d202e41848045022100f6012826b058e03348c24033804a09f4137803c805b0094862802500963dd400280230066) (q (ReplayFast.packedGroup 6 0x49d49a981130382033c21e9024801f00ac01f80d50546001400180090a6a13142e380110016006c00393470046003407b85b9002622d445587f300e6049c2278075001d004e01580050a6a1314aeb851508de1c2400f801d03361cf2008c02b000a00fc06a82a30006002429a85c700fa0044006860d002a0a6400383c90046004c07b8026802b00ac01f875d13fa549c9de8161004a0082008c02b000a01f401f800301aa002423882a3042e227400a87cd00220062013c7ed024d00960158a4080430d3c01086810c1a16f490b8037196206bc097400d801a3102011c00d17fd003e005800e80431214233401f897e009a00ec4b7004d006e36580268033003460d40158036030ca2a401390021a4c9dc819c8017153c0134005800a00fa004c00d1879000e005802700061cc42a14003802a000c05180092bc2002c01385c508f2151c25b94610d02008a005c48500d2002400180150146002c15e802c801301a42a39347000600540058547014600249f7804f08f20b4a004c003002a002c051972f0012574c0138003002a002c2a380a302aa004c9be85e708fe0094398867503d6031c10f8cff0041004e01387cb00490026ae98027002a00dc004815500520012004c003002a004a001c5470146007430693d5003e00bc013803100320554002800900fe57b4001401980320a3c0124031803a179c2a380330a521204018403380c200c6023802f051a0272017c0a3003a18349ea85e70a8e11e42e287cf0e6212da00fc2bd05b5007605192b1245a009c00e8547003e00641468024803f028c958922d003a151c0aa80270c4a17240508024803b4ac42a3937d051e4d1c31285c901421f2c00a8081006d005639b85470146005491b8027268e578c0124015805e151c051801506f207bc9a39461055600740aa80a0803b151c2e496db0c4a06bc2f38079004211fc10f40158556005405184830a8e00c423694ff06020074220801e802b0014af685470146190c33f872d08da150ca7f80150166025a018c5470c5a18ac2cd85e70e5a149a017c2bd05c5008e2a393470146008c343946100d2002cb97802d82aa0b82011c547268e028c9bf91c1297e01a4005401580460052007c4bb004d0006091800108ee00b2000c00d1886001c0068bfd0002105c00781c50a9e028c0138031155611c403b95dd039a05ec191882f1831003e0518031000e00345fe800101f607a42848aab022614d40074001800e00345fe8bd5005e1c24623800102464f1c958854f007217a455587af01ee07e4007402f824600345ea80330072028c0188007001a2ff462393c7005e4cf41028c19006a2ccc55581770b7203dca48807b115e2004075803b82aa002201cc0a30062003429a8aaa80670004623402f80024ac42f487b8805b003461d402980fe0022000c029001a310c00680012bda30ea000c027005a0c8c006879308e22aac29b80a3000230d437984c5005e22b428881b9029a1c245fe80ed08660cea017c6071126242c27287a3089e11443a59527187d00b60068aab0a6e0f64599882f03be3064076820c804f00b40138140805b0034616402781aa009a004c03f001a0022008c1771cf900265f480d517cd000e00180110012137c151402981aa00fa013c00d185100960128064804700941a94021804a026200fc02503b5007601280d2802b0094a704011804a3dba007c0252031002e01282e8801300947954003804a3dc2000c02501aa57b400080070012000c00582e9003a0552005c00101465cbc0aa400380020554001800101aa028c012972f051a4e9c7954009804a000c00380012bda028c004821902ba0554b97828f051a1cf4005863c8013001c0008155004a0354051972f00220ba4004821d085e4d1c39e877d0ef2564436281fc80070094003800101aa028c007934700061cf43628155051e5cbc008810d05d2564422e82b480070094007934700ea03540518003003e0ba4b978014803f00949ea873100ca12ec0a04003801e4d1c00380012bda03540518003003e539c9ea8155004a0b5c2238067014a0f840068103202e3e340289018803f009400395ed01aa028c00a972f003b0b5c03384eb07c2040a00ac1550001003e399873b0a9e001c000826b2bda028c00181552e5e002410c828302ba48b4005801d002a003c08981f9016100760128fbb0586441a00ac02500b2037c8bc9187226a19a424881aa801f00941c1400b804a014c06a861d070e1884073811302063fd2004c02500a657b406a861d05d2004421b83870c1a1884ac880e7074e058a000c007004a0354af68001003a044c08180091e62002c2f385e9001e3ffc13b826f20363fec00c87311f0208641648020801f009400585e9000257b408980d502060024798801d001e406c77987312b8d003e012800e8017009400095ed0226035408180091e620074005901b001f09fc807400b80021cec0d34009802a0004af6800b2202543c051800901aa18740018007004a0b847c6900f1fea009474085c90c4206b40d782430e8e3fb49bf8fff202e138c52785652042117c0074015804a0004af6800b2202543c05182e10012172406a861d00064d1c0d396db000e4dfc2f281ad035e1d1c0819017201e40647f68fff1f1a138c52785652042117c80d827509163382005c0010012) (ReplayFast.packedGroup 2 0x1007e000c00280d50012003c1b3800701da03d40b88114800f00ac003803f01aa003c1b382a3000a000c0048535098a053445a87f3001600340d98017285a00ea005c8ab08a216dc0394007805600fc06a800f06ce0a8c0028003001214d4005801b000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37959 : (runProg 6 (evenMask 217) (s37959,get4 s37959 0) p37959).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1752 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z1999 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2102 := (m.sepC 40 (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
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
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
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
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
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
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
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
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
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
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4645 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4647 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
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
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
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
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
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
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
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
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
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
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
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
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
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
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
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
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [40] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 29] [40] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6233 := (m.poolC false [15, 17] [40] 0 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6235 := (m.poolC false [15, 17] [46] 0 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6497 := (m.poolC false [24, 29] [40] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6533 := (m.poolC false [27, 29] [40] 0 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6535 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6593 := (m.poolC false [29, 57] [40] 0 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6595 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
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
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 30, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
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
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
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
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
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
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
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
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  intro h16 h30 h32 h62 h64 h72 h78 h88 h92 h96 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u128 := (R u64 Z3264 64)
  have u63 := (R u64 (R u62 (R u32 Z3268 32) 62) 64)
  have u60 := (R u64 (R u62 (R u32 Z3277 32) 62) 64)
  have u48 := (R u64 (R u62 (R u32 Z3280 32) 62) 64)
  have good : Claims4 f s37959 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3434,Z7087,(R u1 Z3 1)⟩,⟨Z775,Z4376,Z775,Z775⟩,⟨(R (R Z1567 u96 96) u126 126),(R Z5115 u78 78),(R (R Z1567 u96 96) u126 126),(R (R Z1567 u96 96) u126 126)⟩,⟨(R u45 Z2334 45),(R Z5804 u60 60),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z161,Z3618,(R Z7307 u16 16),Z161⟩,⟨(R Z1012 u24 24),(R (R Z4726 u60 60) u63 63),(R Z1012 u24 24),(R Z1012 u24 24)⟩,⟨(R u107 Z1828 107),Z5260,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2556 113),(R Z6134 u30 30),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z323,Z3854,(R Z7459 u30 30),Z323⟩,⟨(R Z1172 u24 24),(R (R Z4873 u60 60) u72 72),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1992,Z5422,Z1992,Z1992⟩,⟨(R u120 Z2772 120),(R Z6574 u30 30),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R u107 Z545 107),(R Z4142 u78 78),(R Z7784 u30 30),(R u107 Z545 107)⟩,⟨Z1342,(R Z4986 u48 48),Z1342,Z1342⟩,⟨Z2206,(R Z5593 u48 48),Z2206,Z2206⟩,⟨(R u107 Z3045 107),Z6870,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3489,(R Z7143 u30 30),(R u65 Z28 65)⟩,⟨Z883,Z4480,Z883,Z883⟩,⟨Z1609,(R (R Z5143 u48 48) u78 78),Z1609,Z1609⟩,⟨Z2476,(R (R Z5844 u48 48) u60 60),Z2476,Z2476⟩⟩,⟨⟨(R Z192 u72 72),Z3671,(R Z7329 u16 16),(R Z192 u72 72)⟩,⟨Z1063,(R (R Z4759 u72 72) u78 78),Z1063,Z1063⟩,⟨Z1869,(R Z5298 u48 48),Z1869,Z1869⟩,⟨(R u113 Z2614 113),(R Z6240 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R Z3996 u72 72),(R Z7579 u30 30),(R (R Z374 u16 16) u24 24)⟩,⟨Z1190,(R Z4904 u78 78),Z1190,Z1190⟩,⟨Z2035,(R Z5476 u48 48),Z2035,Z2035⟩,⟨(R u120 Z2823 120),Z6692,(R u120 Z2823 120),(R u120 Z2823 120)⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4188 u63 63) u78 78),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1381,(R Z5024 u48 48),Z1381,Z1381⟩,⟨(R u107 Z2232 107),(R Z5640 u60 60),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u64 (R u62 Z3169 62) 64),(R Z6921 u16 16),(R u64 (R u62 Z3169 62) 64),(R u64 (R u62 Z3169 62) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3524,(R Z7186 u16 16),(R u1 Z45 1)⟩,⟨Z934,(R Z4552 u63 63),Z934,Z934⟩,⟨(R u64 (R u32 Z1632 32) 64),(R (R Z5182 u63 63) u78 78),(R u64 (R u32 Z1632 32) 64),(R u64 (R u32 Z1632 32) 64)⟩,⟨(R u113 Z2506 113),(R Z5996 u30 30),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z244,Z3713,(R (R Z7364 u16 16) u30 30),Z244⟩,⟨Z1102,(R Z4793 u72 72),Z1102,Z1102⟩,⟨Z1889,Z5331,Z1889,Z1889⟩,⟨(R u120 Z2665 120),Z6352,(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨Z463,(R (R Z4047 u63 63) u72 72),(R Z7695 u92 92),Z463⟩,⟨Z1276,Z4931,Z1276,Z1276⟩,⟨(R u120 Z2078 120),Z5512,(R u120 Z2078 120),(R u120 Z2078 120)⟩,⟨(R u49 Z2902 49),(R Z6768 u16 16),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z617 u92 92),Z4230,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R u32 Z1418 32),(R (R Z5055 u60 60) u63 63),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u107 Z2271 107),(R Z5686 u63 63),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3324,Z6963,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3574,(R Z7259 u30 30),(R u65 Z115 65)⟩,⟨Z983,Z4652,Z983,Z983⟩,⟨Z1774,Z5224,Z1774,Z1774⟩,⟨(R u49 Z2524 49),(R Z6065 u30 30),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z3799,(R Z7402 u30 30),(R (R Z294 u72 72) u78 78)⟩,⟨(R u88 Z1136 88),(R Z4832 u72 72),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1959,(R Z5387 u60 60),Z1959,Z1959⟩,⟨(R u113 Z2712 113),Z6442,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z505,Z4098,(R Z7759 u92 92),Z505⟩,⟨Z1309,(R Z4961 u48 48),Z1309,Z1309⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5563 u60 60),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z2993 u126 126),(R Z6830 u30 30),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R Z4296 u48 48),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1494,(R Z5079 u78 78),Z1494,Z1494⟩,⟨(R u45 Z2312 45),(R Z5731 u63 63),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3384,(R Z7007 u30 30),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3452,Z7101,(R u1 Z9 1)⟩,⟨(R (R Z826 u78 78) u96 96),Z4398,(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,⟨(R (R (R Z1571 u78 78) u96 96) u126 126),(R Z5120 u78 78),(R (R (R Z1571 u78 78) u96 96) u126 126),(R (R (R Z1571 u78 78) u96 96) u126 126)⟩,⟨(R u45 Z2338 45),(R (R Z5815 u60 60) u63 63),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z165,Z3633,(R Z7314 u16 16),Z165⟩,⟨(R u88 Z1022 88),(R Z4738 u72 72),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1841,(R Z5265 u60 60),Z1841,Z1841⟩,⟨Z2575,Z6178,Z2575,Z2575⟩⟩,⟨⟨Z344,Z3873,(R Z7513 u30 30),Z344⟩,⟨(R u88 Z1177 88),(R (R Z4878 u48 48) u72 72),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1996,(R Z5426 u48 48),Z1996,Z1996⟩,⟨Z2787,(R Z6588 u30 30),Z2787,Z2787⟩⟩,⟨⟨(R u107 Z554 107),(R Z4154 u78 78),(R Z7791 u30 30),(R u107 Z554 107)⟩,⟨Z1352,Z4994,Z1352,Z1352⟩,⟨(R u43 Z2214 43),(R Z5605 u60 60),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R (R Z3101 u92 92) u128 128),(R Z6885 u16 16),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3496,Z7150,(R u65 Z32 65)⟩,⟨Z906,Z4492,Z906,Z906⟩,⟨Z1613,(R (R Z5160 u48 48) u78 78),Z1613,Z1613⟩,⟨(R Z2484 u128 128),(R (R Z5856 u48 48) u63 63),(R Z2484 u128 128),(R Z2484 u128 128)⟩⟩,⟨⟨(R u1 Z200 1),Z3677,(R Z7347 u16 16),(R u1 Z200 1)⟩,⟨Z1068,(R (R (R Z4763 u48 48) u72 72) u78 78),Z1068,Z1068⟩,⟨Z1876,(R (R Z5306 u48 48) u63 63),Z1876,Z1876⟩,⟨Z2628,(R (R Z6258 u16 16) u30 30),Z2628,Z2628⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R Z4016 u72 72),(R Z7593 u92 92),(R (R Z379 u16 16) u24 24)⟩,⟨(R u120 (R u88 Z1231 88) 120),(R Z4910 u78 78),(R u120 (R u88 Z1231 88) 120),(R u120 (R u88 Z1231 88) 120)⟩,⟨Z2044,(R Z5487 u63 63),Z2044,Z2044⟩,⟨Z2839,(R Z6721 u92 92),Z2839,Z2839⟩⟩,⟨⟨Z592,Z4202,Z592,Z592⟩,⟨Z1397,(R Z5031 u48 48),Z1397,Z1397⟩,⟨(R u107 Z2236 107),(R (R Z5651 u60 60) u63 63),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3255,(R Z6926 u16 16),Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3540,Z7200,(R u65 Z65 65)⟩,⟨Z957,(R Z4612 u60 60),Z957,Z957⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5193,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2510 113),Z6032,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z256,Z3722,(R (R Z7368 u16 16) u30 30),Z256⟩,⟨(R u88 Z1122 88),(R Z4799 u72 72),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1913,Z5340,Z1913,Z1913⟩,⟨Z2669,Z6388,Z2669,Z2669⟩⟩,⟨⟨Z472,Z4054,(R Z7702 u30 30),Z472⟩,⟨Z1283,Z4937,Z1283,Z1283⟩,⟨Z2086,(R Z5520 u63 63),Z2086,Z2086⟩,⟨Z2942,(R Z6773 u16 16),Z2942,Z2942⟩⟩,⟨⟨(R u45 Z627 45),(R Z4244 u60 60),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R u32 Z1425 32),(R Z5061 u78 78),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u107 Z2275 107),(R Z5692 u63 63),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3328,(R Z6993 u92 92),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3585,(R Z7293 u16 16),(R u65 Z125 65)⟩,⟨Z988,(R Z4674 u48 48),Z988,Z988⟩,⟨Z1780,(R Z5234 u63 63),Z1780,Z1780⟩,⟨(R u49 Z2528 49),Z6072,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z298 u78 78),Z3816,(R Z7434 u92 92),(R Z298 u78 78)⟩,⟨Z1146,(R Z4843 u72 72),Z1146,Z1146⟩,⟨Z1967,(R Z5396 u63 63),Z1967,Z1967⟩,⟨(R u113 Z2719 113),Z6514,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z509,(R Z4104 u48 48),(R Z7770 u30 30),Z509⟩,⟨Z1316,Z4968,Z1316,Z1316⟩,⟨Z2177,(R Z5571 u63 63),Z2177,Z2177⟩,⟨(R Z2998 u126 126),(R Z6842 u92 92),(R Z2998 u126 126),(R Z2998 u126 126)⟩⟩,⟨⟨Z724,Z4334,Z724,Z724⟩,⟨Z1503,(R (R Z5087 u63 63) u78 78),Z1503,Z1503⟩,⟨(R u109 Z2316 109),(R Z5738 u48 48),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3392,Z7023,Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3458,(R Z7129 u92 92),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4450 u48 48),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u32 Z1575 32),(R Z5130 u78 78),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u109 Z2360 109),(R Z5823 u48 48),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z176,Z3641,(R Z7321 u16 16),Z176⟩,⟨Z1031,(R (R Z4748 u60 60) u72 72),Z1031,Z1031⟩,⟨Z1853,Z5285,Z1853,Z1853⟩,⟨(R u49 Z2590 49),Z6206,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z349 u72 72),Z3881,(R Z7531 u30 30),(R Z349 u72 72)⟩,⟨(R u88 Z1181 88),(R (R Z4886 u60 60) u72 72),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z2017,(R Z5438 u48 48),Z2017,Z2017⟩,⟨(R u120 Z2815 120),(R Z6595 u30 30),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z559,(R Z4162 u78 78),Z559,Z559⟩,⟨(R Z1356 u92 92),(R Z5001 u63 63),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u43 Z2223 43),Z5626,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3105,Z6895,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3503,(R Z7175 u16 16),(R u1 Z37 1)⟩,⟨Z924,Z4520,Z924,Z924⟩,⟨Z1617,(R Z5166 u78 78),Z1617,Z1617⟩,⟨(R u49 Z2491 49),Z5953,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3684,(R (R (R Z7353 u16 16) u30 30) u92 92),(R u65 Z225 65)⟩,⟨Z1088,(R Z4778 u72 72),Z1088,Z1088⟩,⟨Z1881,Z5316,Z1881,Z1881⟩,⟨(R Z2652 u60 60),(R Z6276 u16 16),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z429,(R Z4028 u72 72),(R Z7600 u30 30),Z429⟩,⟨Z1254,(R (R Z4916 u48 48) u78 78),Z1254,Z1254⟩,⟨Z2049,(R Z5494 u48 48),Z2049,Z2049⟩,⟨(R u120 (R u88 Z2873 88) 120),(R Z6739 u30 30),(R u120 (R u88 Z2873 88) 120),(R u120 (R u88 Z2873 88) 120)⟩⟩,⟨⟨Z604,Z4210,Z604,Z604⟩,⟨(R Z1407 u92 92),(R Z5037 u48 48),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u107 Z2240 107),(R Z5662 u63 63),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R Z3262 u128 128),(R Z6930 u16 16),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3557,(R Z7239 u30 30),(R u65 Z69 65)⟩,⟨Z962,Z4628,Z962,Z962⟩,⟨Z1742,(R Z5203 u48 48),Z1742,Z1742⟩,⟨(R u113 Z2515 113),(R Z6040 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z263,Z3741,(R Z7381 u16 16),Z263⟩,⟨Z1127,(R (R Z4812 u63 63) u72 72),Z1127,Z1127⟩,⟨(R u109 Z1930 109),(R Z5360 u60 60),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2674,(R Z6416 u30 30),Z2674,Z2674⟩⟩,⟨⟨Z483,Z4074,(R (R Z7734 u30 30) u92 92),Z483⟩,⟨Z1292,Z4943,Z1292,Z1292⟩,⟨(R Z2097 u72 72),(R Z5529 u60 60),(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨(R Z2970 u60 60),(R Z6777 u16 16),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u109 Z657 109),Z4256,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1466,(R Z5067 u78 78),Z1466,Z1466⟩,⟨(R u45 Z2298 45),(R (R Z5699 u48 48) u60 60),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3351,(R Z6998 u92 92),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3594,(R (R Z7298 u16 16) u30 30),(R u65 Z130 65)⟩,⟨Z993,(R (R Z4697 u48 48) u60 60),Z993,Z993⟩,⟨(R u43 Z1789 43),(R Z5242 u48 48),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2532 49),Z6084,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z307,Z3821,(R Z7449 u92 92),Z307⟩,⟨Z1161,(R Z4851 u72 72),Z1161,Z1161⟩,⟨Z1981,(R Z5405 u60 60),Z1981,Z1981⟩,⟨Z2731,(R (R Z6535 u30 30) u92 92),Z2731,Z2731⟩⟩,⟨⟨(R u43 Z516 43),(R Z4120 u63 63),(R Z7774 u30 30),(R u43 Z516 43)⟩,⟨Z1323,(R Z4974 u48 48),Z1323,Z1323⟩,⟨Z2197,(R (R Z5578 u48 48) u60 60),Z2197,Z2197⟩,⟨(R u107 Z3028 107),(R Z6850 u30 30),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R Z749 u16 16),Z4342,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1513,(R (R Z5101 u63 63) u78 78),Z1513,Z1513⟩,⟨(R u109 Z2322 109),(R (R Z5746 u48 48) u63 63),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3397,(R Z7054 u16 16),Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3464,(R Z7139 u30 30),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4460 u60 60),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1583,(R (R Z5135 u60 60) u78 78),Z1583,Z1583⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z5831 u48 48) u63 63),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨(R Z188 u72 72),Z3654,(R Z7325 u16 16),(R Z188 u72 72)⟩,⟨Z1044,(R (R Z4754 u72 72) u78 78),Z1044,Z1044⟩,⟨Z1862,Z5292,Z1862,Z1862⟩,⟨(R u113 Z2604 113),(R Z6233 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z354,(R (R Z3980 u72 72) u78 78),(R Z7535 u30 30),Z354⟩,⟨Z1185,(R (R Z4893 u63 63) u72 72),Z1185,Z1185⟩,⟨Z2022,(R Z5449 u48 48),Z2022,Z2022⟩,⟨(R u120 Z2819 120),Z6638,(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨Z579,(R (R Z4170 u48 48) u78 78),Z579,Z579⟩,⟨Z1361,(R Z5009 u60 60),Z1361,Z1361⟩,⟨(R u107 Z2227 107),(R Z5633 u48 48),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u109 Z3147 109),Z6910,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3517,(R Z7181 u16 16),(R u1 Z41 1)⟩,⟨Z930,(R Z4534 u48 48),Z930,Z930⟩,⟨(R Z1621 u96 96),(R (R Z5173 u48 48) u78 78),(R Z1621 u96 96),(R Z1621 u96 96)⟩,⟨(R u49 Z2496 49),Z5978,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3707,(R (R Z7358 u16 16) u92 92),(R u65 Z232 65)⟩,⟨Z1093,(R Z4785 u72 72),Z1093,Z1093⟩,⟨Z1885,Z5321,Z1885,Z1885⟩,⟨(R u120 Z2660 120),(R Z6314 u30 30),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4039 u60 60) u72 72),Z7608,(R u65 Z446 65)⟩,⟨Z1266,Z4924,Z1266,Z1266⟩,⟨Z2062,(R (R Z5502 u48 48) u63 63),Z2062,Z2062⟩,⟨(R u120 (R u88 Z2882 88) 120),Z6758,(R u120 (R u88 Z2882 88) 120),(R u120 (R u88 Z2882 88) 120)⟩⟩,⟨⟨Z613,Z4222,Z613,Z613⟩,⟨(R Z1411 u92 92),(R Z5044 u60 60),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u43 Z2246 43),(R Z5679 u63 63),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3319,(R Z6949 u92 92),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3564,(R Z7249 u92 92),(R u1 Z89 1)⟩,⟨Z971,(R Z4645 u63 63),Z971,Z971⟩,⟨Z1755,(R Z5219 u60 60),Z1755,Z1755⟩,⟨(R u113 Z2519 113),Z6058,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z270,Z3767,(R Z7390 u16 16),Z270⟩,⟨(R u88 Z1132 88),(R (R Z4821 u48 48) u72 72),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1947,(R Z5372 u63 63),Z1947,Z1947⟩,⟨(R u49 Z2688 49),Z6430,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z495,Z4090,(R (R Z7738 u30 30) u92 92),Z495⟩,⟨Z1304,(R Z4949 u60 60),Z1304,Z1304⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z5539 u60 60),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2986,Z6800,Z2986,Z2986⟩⟩,⟨⟨(R u109 Z664 109),Z4272,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R Z1488 u30 30),(R Z5073 u78 78),(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨(R u45 Z2305 45),(R Z5722 u60 60),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3373,(R Z7003 u30 30),Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z150,Z3614,(R Z7302 u16 16),Z150⟩,⟨Z1003,(R (R Z4705 u48 48) u63 63),Z1003,Z1003⟩,⟨(R u107 Z1815 107),(R Z5253 u48 48),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2552 113),Z6094,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z318,Z3830,(R Z7455 u30 30),Z318⟩,⟨Z1165,(R (R Z4858 u63 63) u72 72),Z1165,Z1165⟩,⟨Z1987,(R (R Z5416 u60 60) u63 63),Z1987,Z1987⟩,⟨(R u62 Z2754 62),(R Z6542 u92 92),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R u43 Z530 43),(R Z4130 u78 78),(R Z7779 u30 30),(R u43 Z530 43)⟩,⟨Z1338,Z4982,Z1338,Z1338⟩,⟨Z2202,Z5589,Z2202,Z2202⟩,⟨(R u107 Z3037 107),(R Z6854 u30 30),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z758,(R Z4350 u48 48),Z758,Z758⟩,⟨Z1517,(R Z5108 u78 78),Z1517,Z1517⟩,⟨(R u109 Z2326 109),(R Z5795 u63 63),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3417,(R Z7066 u16 16),Z3417,Z3417⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3436,Z7089,(R u1 Z4 1)⟩,⟨Z776,Z4378,Z776,Z776⟩,⟨(R (R (R Z1568 u78 78) u96 96) u126 126),(R Z5116 u78 78),(R (R (R Z1568 u78 78) u96 96) u126 126),(R (R (R Z1568 u78 78) u96 96) u126 126)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R Z5806 u63 63),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩⟩,⟨⟨Z162,Z3619,(R Z7309 u16 16),Z162⟩,⟨(R u88 Z1016 88),(R (R Z4728 u60 60) u63 63),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1833,Z5261,Z1833,Z1833⟩,⟨(R u113 Z2557 113),(R Z6136 u30 30),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z340,Z3861,Z7464,Z340⟩,⟨(R Z1173 u24 24),(R (R Z4875 u63 63) u72 72),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1993,Z5423,Z1993,Z1993⟩,⟨(R u120 Z2773 120),(R Z6578 u30 30),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u107 Z547 107),(R Z4144 u78 78),(R Z7785 u30 30),(R u107 Z547 107)⟩,⟨Z1343,(R Z4988 u60 60),Z1343,Z1343⟩,⟨(R u43 Z2210 43),(R Z5595 u60 60),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z3047,Z6871,Z3047,Z3047⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3491,Z7145,(R u65 Z29 65)⟩,⟨Z895,Z4484,Z895,Z895⟩,⟨Z1610,(R (R Z5145 u60 60) u78 78),Z1610,Z1610⟩,⟨Z2479,(R (R Z5846 u48 48) u63 63),Z2479,Z2479⟩⟩,⟨⟨(R Z193 u72 72),Z3672,(R Z7330 u16 16),(R Z193 u72 72)⟩,⟨Z1064,(R (R Z4760 u72 72) u78 78),Z1064,Z1064⟩,⟨Z1870,(R Z5300 u60 60),Z1870,Z1870⟩,⟨(R u113 Z2616 113),(R Z6242 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z375 u16 16),(R Z3998 u72 72),(R (R Z7588 u30 30) u92 92),(R Z375 u16 16)⟩,⟨Z1193,(R Z4905 u78 78),Z1193,Z1193⟩,⟨Z2038,(R Z5478 u60 60),Z2038,Z2038⟩,⟨Z2828,Z6694,Z2828,Z2828⟩⟩,⟨⟨Z589,Z4190,Z589,Z589⟩,⟨Z1382,(R Z5026 u60 60),Z1382,Z1382⟩,⟨(R u107 Z2233 107),(R Z5642 u63 63),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u62 (R Z3183 u30 30) 62),(R (R Z6922 u16 16) u92 92),(R u62 (R Z3183 u30 30) 62),(R u62 (R Z3183 u30 30) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3525,Z7191,(R u65 Z62 65)⟩,⟨Z936,Z4592,Z936,Z936⟩,⟨(R u32 (R (R (R Z1646 u16 16) u24 24) u30 30) 32),(R (R (R Z5184 u48 48) u60 60) u78 78),(R u32 (R (R (R Z1646 u16 16) u24 24) u30 30) 32),(R u32 (R (R (R Z1646 u16 16) u24 24) u30 30) 32)⟩,⟨(R u113 Z2507 113),Z6000,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z247,Z3715,(R (R Z7365 u16 16) u30 30),Z247⟩,⟨Z1105,(R (R Z4794 u48 48) u72 72),Z1105,Z1105⟩,⟨Z1890,Z5333,Z1890,Z1890⟩,⟨(R u120 Z2666 120),(R Z6366 u30 30),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z466,(R (R Z4048 u63 63) u72 72),(R Z7697 u30 30),Z466⟩,⟨Z1278,(R Z4932 u48 48),Z1278,Z1278⟩,⟨Z2080,Z5513,Z2080,Z2080⟩,⟨(R u113 Z2928 113),(R (R Z6769 u16 16) u92 92),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z618,Z4232,Z618,Z618⟩,⟨(R u32 Z1419 32),(R Z5057 u78 78),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u107 Z2272 107),Z5687,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3325,(R Z6982 u92 92),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3575,(R Z7261 u30 30),(R u65 Z116 65)⟩,⟨Z984,(R Z4656 u48 48),Z984,Z984⟩,⟨Z1775,Z5229,Z1775,Z1775⟩,⟨(R u49 Z2525 49),(R Z6066 u30 30),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z3800,(R Z7413 u92 92),(R (R Z295 u72 72) u78 78)⟩,⟨(R u88 Z1137 88),(R (R Z4833 u48 48) u72 72),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1962,(R Z5389 u63 63),Z1962,Z1962⟩,⟨(R u113 Z2713 113),(R Z6497 u30 30),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z506 u78 78),Z4100,(R Z7763 u92 92),(R Z506 u78 78)⟩,⟨Z1310,(R Z4963 u60 60),Z1310,Z1310⟩,⟨Z2155,(R Z5565 u63 63),Z2155,Z2155⟩,⟨(R Z2994 u126 126),Z6833,(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R Z4312 u63 63),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1496,(R Z5080 u78 78),Z1496,Z1496⟩,⟨(R u109 Z2313 109),Z5732,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3385,Z7010,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3454,(R Z7119 u30 30),(R u1 Z12 1)⟩,⟨(R (R (R Z827 u72 72) u78 78) u96 96),(R Z4402 u48 48),(R (R (R Z827 u72 72) u78 78) u96 96),(R (R (R Z827 u72 72) u78 78) u96 96)⟩,⟨Z1572,(R (R Z5122 u48 48) u78 78),Z1572,Z1572⟩,⟨(R u62 (R u45 Z2339 45) 62),Z5817,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩⟩,⟨⟨Z166,Z3635,(R Z7315 u16 16),Z166⟩,⟨Z1025,(R Z4743 u72 72),Z1025,Z1025⟩,⟨Z1849,(R Z5267 u63 63),Z1849,Z1849⟩,⟨(R u49 Z2576 49),Z6182,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z346,Z3874,(R (R Z7522 u30 30) u92 92),Z346⟩,⟨(R u88 Z1178 88),(R (R Z4880 u60 60) u72 72),(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1999,(R Z5428 u60 60),Z1999,Z1999⟩,⟨(R (R Z2808 u56 56) u63 63),(R Z6592 u30 30),(R (R Z2808 u56 56) u63 63),(R (R Z2808 u56 56) u63 63)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4156 u78 78),(R Z7792 u30 30),(R u107 Z556 107)⟩,⟨Z1353,Z4996,Z1353,Z1353⟩,⟨(R u43 Z2216 43),Z5619,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R Z3102 u92 92),(R Z6891 u92 92),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3498,Z7159,(R u65 Z34 65)⟩,⟨Z907,(R Z4494 u48 48),Z907,Z907⟩,⟨Z1614,(R (R Z5162 u60 60) u78 78),Z1614,Z1614⟩,⟨(R Z2485 u128 128),(R (R Z5861 u60 60) u63 63),(R Z2485 u128 128),(R Z2485 u128 128)⟩⟩,⟨⟨(R u1 Z206 1),Z3680,(R Z7348 u16 16),(R u1 Z206 1)⟩,⟨Z1070,(R (R (R Z4765 u60 60) u72 72) u78 78),Z1070,Z1070⟩,⟨Z1878,(R (R Z5311 u60 60) u63 63),Z1878,Z1878⟩,⟨(R (R Z2649 u56 56) u60 60),(R (R Z6260 u16 16) u30 30),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z406,(R Z4020 u72 72),(R Z7597 u30 30),Z406⟩,⟨(R u120 (R u88 Z1234 88) 120),(R Z4912 u78 78),(R u120 (R u88 Z1234 88) 120),(R u120 (R u88 Z1234 88) 120)⟩,⟨Z2046,(R Z5489 u48 48),Z2046,Z2046⟩,⟨(R u120 Z2867 120),(R Z6722 u30 30),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z593,Z4204,Z593,Z593⟩,⟨Z1398,(R Z5033 u60 60),Z1398,Z1398⟩,⟨(R u107 Z2237 107),Z5657,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R Z3258 u128 128),(R Z6927 u16 16),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3543,(R Z7217 u92 92),(R u65 Z66 65)⟩,⟨Z958,(R Z4620 u63 63),Z958,Z958⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5194,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2511 113),Z6034,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z258,Z3724,(R Z7370 u16 16),Z258⟩,⟨(R u88 Z1123 88),(R Z4801 u72 72),(R u88 Z1123 88),(R u88 Z1123 88)⟩,⟨(R u109 Z1918 109),(R Z5347 u48 48),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u120 Z2671 120),Z6406,(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨Z475,Z4056,(R Z7703 u30 30),Z475⟩,⟨Z1284,Z4938,Z1284,Z1284⟩,⟨(R u120 Z2087 120),Z5521,(R u120 Z2087 120),(R u120 Z2087 120)⟩,⟨Z2946,(R Z6774 u16 16),Z2946,Z2946⟩⟩,⟨⟨(R u45 Z628 45),(R Z4250 u63 63),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1427,(R Z5062 u78 78),Z1427,Z1427⟩,⟨(R u107 Z2276 107),(R Z5693 u48 48),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3337,(R Z6994 u92 92),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3589,(R Z7294 u16 16),(R u65 Z126 65)⟩,⟨Z989,(R Z4676 u48 48),Z989,Z989⟩,⟨Z1781,Z5235,Z1781,Z1781⟩,⟨(R u49 Z2529 49),Z6074,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z3817,(R Z7435 u30 30),(R (R Z299 u72 72) u78 78)⟩,⟨Z1148,(R (R Z4844 u48 48) u72 72),Z1148,Z1148⟩,⟨Z1969,(R Z5400 u60 60),Z1969,Z1969⟩,⟨(R u113 Z2720 113),Z6518,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z510 u78 78),(R Z4110 u60 60),(R Z7771 u30 30),(R Z510 u78 78)⟩,⟨Z1317,Z4970,Z1317,Z1317⟩,⟨Z2178,(R Z5572 u48 48),Z2178,Z2178⟩,⟨Z2999,(R Z6844 u92 92),Z2999,Z2999⟩⟩,⟨⟨(R Z746 u16 16),Z4336,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1506,(R Z5088 u78 78),Z1506,Z1506⟩,⟨(R u109 Z2317 109),(R Z5740 u60 60),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3393,(R Z7037 u16 16),Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3460,(R Z7133 u92 92),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4452 u48 48),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u32 Z1577 32),(R Z5131 u78 78),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R (R Z2381 u78 78) u126 126),(R Z5825 u60 60),(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩⟩,⟨⟨Z181,Z3649,(R (R Z7322 u16 16) u92 92),Z181⟩,⟨(R u88 Z1034 88),(R (R Z4750 u63 63) u72 72),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1856,Z5286,Z1856,Z1856⟩,⟨(R u49 Z2591 49),Z6214,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z350 u72 72),(R Z3976 u72 72),(R Z7532 u30 30),(R Z350 u72 72)⟩,⟨(R u88 Z1182 88),(R (R Z4888 u63 63) u72 72),(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z2018,(R Z5440 u60 60),Z2018,Z2018⟩,⟨(R u120 Z2816 120),Z6612,(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨Z565,(R Z4164 u78 78),Z565,Z565⟩,⟨(R Z1357 u92 92),Z5003,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u43 Z2224 43),(R Z5629 u60 60),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u62 (R u45 Z3115 45) 62),(R Z6901 u16 16),(R u62 (R u45 Z3115 45) 62),(R u62 (R u45 Z3115 45) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3505,(R Z7177 u16 16),(R u1 Z38 1)⟩,⟨Z926,Z4524,Z926,Z926⟩,⟨Z1618,(R (R Z5167 u48 48) u78 78),Z1618,Z1618⟩,⟨(R u49 Z2492 49),Z5956,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3686,(R (R Z7354 u16 16) u92 92),(R u65 Z226 65)⟩,⟨Z1089,(R (R Z4781 u60 60) u72 72),Z1089,Z1089⟩,⟨Z1882,Z5318,Z1882,Z1882⟩,⟨(R (R Z2653 u56 56) u60 60),(R Z6278 u16 16),(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4030 u48 48) u72 72),(R Z7601 u30 30),(R u65 Z434 65)⟩,⟨Z1255,(R (R Z4918 u60 60) u78 78),Z1255,Z1255⟩,⟨Z2050,(R Z5496 u60 60),Z2050,Z2050⟩,⟨(R u120 (R u88 Z2876 88) 120),Z6742,(R u120 (R u88 Z2876 88) 120),(R u120 (R u88 Z2876 88) 120)⟩⟩,⟨⟨Z606,Z4212,Z606,Z606⟩,⟨(R Z1408 u92 92),(R Z5039 u60 60),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u107 Z2241 107),Z5672,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3263,(R Z6936 u92 92),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3559,Z7244,(R u65 Z70 65)⟩,⟨Z967,(R Z4632 u48 48),Z967,Z967⟩,⟨Z1745,(R Z5205 u60 60),Z1745,Z1745⟩,⟨(R u113 Z2516 113),Z6048,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z265,Z3756,(R Z7383 u16 16),Z265⟩,⟨Z1128,(R Z4813 u72 72),Z1128,Z1128⟩,⟨(R u109 Z1931 109),(R Z5362 u63 63),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2678,Z6418,Z2678,Z2678⟩⟩,⟨⟨Z484,Z4080,(R (R Z7735 u30 30) u92 92),Z484⟩,⟨Z1293,Z4944,Z1293,Z1293⟩,⟨Z2102,(R Z5531 u63 63),Z2102,Z2102⟩,⟨Z2975,(R Z6784 u30 30),Z2975,Z2975⟩⟩,⟨⟨(R u109 Z659 109),Z4262,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1477,(R (R Z5068 u48 48) u78 78),Z1477,Z1477⟩,⟨(R u45 Z2299 45),(R (R Z5701 u48 48) u63 63),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3352,(R Z6999 u92 92),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z139,Z3595,(R Z7299 u16 16),Z139⟩,⟨Z997,(R (R Z4698 u48 48) u60 60),Z997,Z997⟩,⟨(R u43 Z1793 43),(R Z5244 u60 60),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2549 113),Z6086,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z308,Z3823,(R Z7451 u92 92),Z308⟩,⟨Z1162,(R Z4853 u72 72),Z1162,Z1162⟩,⟨Z1982,(R Z5407 u63 63),Z1982,Z1982⟩,⟨Z2734,(R (R Z6536 u30 30) u92 92),Z2734,Z2734⟩⟩,⟨⟨(R u43 Z519 43),(R Z4122 u78 78),(R Z7776 u30 30),(R u43 Z519 43)⟩,⟨Z1327,(R Z4976 u60 60),Z1327,Z1327⟩,⟨Z2199,(R (R Z5580 u48 48) u63 63),Z2199,Z2199⟩,⟨(R u107 Z3031 107),(R Z6851 u30 30),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z750,Z4344,Z750,Z750⟩,⟨Z1514,(R Z5102 u78 78),Z1514,Z1514⟩,⟨(R u109 Z2323 109),(R (R Z5751 u60 60) u63 63),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3399,(R Z7055 u16 16),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3465,(R Z7140 u30 30),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4468 u63 63),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1584,(R (R Z5137 u63 63) u78 78),Z1584,Z1584⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z5836 u60 60) u63 63),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨(R Z189 u72 72),Z3656,(R Z7326 u16 16),(R Z189 u72 72)⟩,⟨Z1045,(R (R Z4755 u72 72) u78 78),Z1045,Z1045⟩,⟨Z1863,(R Z5293 u48 48),Z1863,Z1863⟩,⟨(R u113 Z2605 113),(R Z6234 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z357,(R Z3982 u72 72),(R Z7536 u30 30),Z357⟩,⟨Z1186,(R (R (R Z4895 u48 48) u60 60) u72 72),Z1186,Z1186⟩,⟨Z2028,(R Z5453 u63 63),Z2028,Z2028⟩,⟨(R u120 Z2820 120),Z6640,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z581,(R (R Z4172 u48 48) u78 78),Z581,Z581⟩,⟨Z1362,(R Z5011 u63 63),Z1362,Z1362⟩,⟨(R u107 Z2228 107),(R Z5635 u60 60),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u109 Z3150 109),(R Z6917 u16 16),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3519,(R Z7182 u16 16),(R u1 Z42 1)⟩,⟨Z931,(R Z4536 u48 48),Z931,Z931⟩,⟨(R Z1622 u96 96),(R (R Z5175 u60 60) u78 78),(R Z1622 u96 96),(R Z1622 u96 96)⟩,⟨(R u49 Z2499 49),Z5986,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3708,(R (R Z7360 u16 16) u92 92),(R u65 Z233 65)⟩,⟨Z1094,(R Z4790 u72 72),Z1094,Z1094⟩,⟨Z1886,(R Z5322 u48 48),Z1886,Z1886⟩,⟨(R u120 Z2661 120),(R Z6316 u30 30),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4040 u60 60) u72 72),(R (R Z7688 u30 30) u92 92),(R u65 Z449 65)⟩,⟨Z1267,Z4925,Z1267,Z1267⟩,⟨(R Z2072 u56 56),(R (R Z5507 u60 60) u63 63),(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨(R u120 (R u88 Z2885 88) 120),(R Z6764 u16 16),(R u120 (R u88 Z2885 88) 120),(R u120 (R u88 Z2885 88) 120)⟩⟩,⟨⟨(R Z614 u92 92),Z4224,(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1412,(R Z5046 u63 63),Z1412,Z1412⟩,⟨(R u43 Z2251 43),Z5681,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3320,(R Z6950 u30 30),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3566,(R Z7253 u92 92),(R u1 Z91 1)⟩,⟨Z979,(R Z4647 u63 63),Z979,Z979⟩,⟨Z1756,(R Z5221 u63 63),Z1756,Z1756⟩,⟨(R u113 Z2521 113),Z6060,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z271,Z3773,(R Z7393 u16 16),Z271⟩,⟨(R u88 Z1133 88),(R (R Z4823 u60 60) u72 72),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1949,Z5382,Z1949,Z1949⟩,⟨(R u49 Z2693 49),Z6434,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z499,Z4092,(R (R Z7739 u30 30) u92 92),Z499⟩,⟨Z1305,(R Z4951 u63 63),Z1305,Z1305⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5541 u63 63),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2987,(R Z6808 u92 92),Z2987,Z2987⟩⟩,⟨⟨(R Z665 u78 78),Z4280,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R Z1489 u30 30),(R Z5074 u78 78),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u45 Z2308 45),(R Z5724 u63 63),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3375,(R Z7004 u30 30),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z158,Z3615,(R Z7303 u16 16),Z158⟩,⟨Z1004,(R (R Z4706 u48 48) u63 63),Z1004,Z1004⟩,⟨(R u107 Z1818 107),(R Z5255 u60 60),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2553 113),Z6096,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z320,Z3842,(R Z7456 u30 30),Z320⟩,⟨Z1166,(R Z4868 u72 72),Z1166,Z1166⟩,⟨Z1988,Z5418,Z1988,Z1988⟩,⟨(R Z2757 u56 56),(R Z6550 u92 92),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u43 Z531 43),(R Z4132 u78 78),(R Z7780 u30 30),(R u43 Z531 43)⟩,⟨Z1339,Z4983,Z1339,Z1339⟩,⟨Z2203,Z5590,Z2203,Z2203⟩,⟨(R u107 Z3041 107),Z6857,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z772,(R Z4352 u48 48),Z772,Z772⟩,⟨Z1518,(R (R Z5110 u48 48) u78 78),Z1518,Z1518⟩,⟨(R u109 Z2327 109),Z5796,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3418,(R Z7073 u30 30),Z3418,Z3418⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3439,(R Z7097 u92 92),(R u1 Z5 1)⟩,⟨Z810,Z4380,Z810,Z810⟩,⟨(R (R (R Z1569 u78 78) u96 96) u126 126),(R Z5118 u78 78),(R (R (R Z1569 u78 78) u96 96) u126 126),(R (R (R Z1569 u78 78) u96 96) u126 126)⟩,⟨(R u45 Z2336 45),(R (R Z5808 u48 48) u60 60),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z163,Z3620,(R (R Z7310 u16 16) u92 92),Z163⟩,⟨Z1018,(R (R Z4733 u72 72) u78 78),Z1018,Z1018⟩,⟨Z1837,Z5262,Z1837,Z1837⟩,⟨(R u113 Z2558 113),Z6140,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z341,Z3866,(R Z7491 u92 92),Z341⟩,⟨(R u88 Z1175 88),(R Z4876 u72 72),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1994,Z5424,Z1994,Z1994⟩,⟨(R u120 Z2776 120),(R Z6582 u30 30),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R u107 Z548 107),(R Z4146 u78 78),(R Z7787 u30 30),(R u107 Z548 107)⟩,⟨Z1350,(R Z4990 u63 63),Z1350,Z1350⟩,⟨(R u43 Z2212 43),(R Z5597 u63 63),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z3099 u128 128),Z6872,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3493,Z7146,(R u65 Z30 65)⟩,⟨Z904,Z4488,Z904,Z904⟩,⟨Z1611,(R (R Z5147 u63 63) u78 78),Z1611,Z1611⟩,⟨(R Z2482 u128 128),(R (R Z5851 u60 60) u63 63),(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨Z194,Z3674,(R (R Z7343 u16 16) u92 92),Z194⟩,⟨Z1065,(R (R Z4761 u72 72) u78 78),Z1065,Z1065⟩,⟨Z1873,(R Z5302 u63 63),Z1873,Z1873⟩,⟨(R u113 Z2617 113),(R Z6244 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z4004 u72 72),(R Z7590 u92 92),(R (R Z377 u16 16) u24 24)⟩,⟨Z1194,(R Z4908 u78 78),Z1194,Z1194⟩,⟨Z2041,(R Z5480 u63 63),Z2041,Z2041⟩,⟨Z2831,Z6696,Z2831,Z2831⟩⟩,⟨⟨(R Z590 u16 16),Z4192,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1383,(R Z5028 u63 63),Z1383,Z1383⟩,⟨(R u107 Z2234 107),(R (R Z5644 u48 48) u60 60),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3250,(R (R Z6923 u16 16) u30 30),Z3250,Z3250⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3531,(R Z7192 u92 92),(R u65 Z63 65)⟩,⟨Z941,Z4600,Z941,Z941⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R (R Z5186 u48 48) u63 63) u78 78),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2508 113),Z6012,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z249,Z3716,(R (R Z7366 u16 16) u30 30),Z249⟩,⟨Z1114,(R (R Z4796 u60 60) u72 72),Z1114,Z1114⟩,⟨(R u45 Z1892 45),(R Z5335 u48 48),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u120 Z2667 120),(R Z6368 u30 30),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z469,(R Z4050 u78 78),(R Z7700 u30 30),Z469⟩,⟨Z1279,(R Z4934 u60 60),Z1279,Z1279⟩,⟨(R u120 Z2081 120),(R Z5516 u48 48),(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨(R u113 Z2934 113),(R (R Z6770 u16 16) u30 30),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u45 Z622 45),(R Z4234 u48 48),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1421,(R Z5059 u78 78),Z1421,Z1421⟩,⟨(R u107 Z2273 107),(R Z5688 u48 48),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3326,(R Z6983 u30 30),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3581,(R Z7263 u30 30),(R u65 Z117 65)⟩,⟨Z985,(R Z4664 u60 60),Z985,Z985⟩,⟨Z1778,(R Z5230 u48 48),Z1778,Z1778⟩,⟨(R u49 Z2526 49),(R Z6068 u30 30),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z296 u72 72),Z3810,(R Z7414 u30 30),(R Z296 u72 72)⟩,⟨Z1138,(R (R Z4835 u60 60) u72 72),Z1138,Z1138⟩,⟨Z1964,Z5391,Z1964,Z1964⟩,⟨(R u113 Z2714 113),(R Z6498 u30 30),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z507 u78 78),(R Z4102 u48 48),(R Z7764 u92 92),(R Z507 u78 78)⟩,⟨Z1311,(R Z4965 u63 63),Z1311,Z1311⟩,⟨Z2175,Z5566,Z2175,Z2175⟩,⟨(R Z2995 u126 126),(R (R Z6839 u30 30) u92 92),(R Z2995 u126 126),(R Z2995 u126 126)⟩⟩,⟨⟨(R Z696 u30 30),Z4318,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1497,(R (R Z5083 u48 48) u78 78),Z1497,Z1497⟩,⟨(R u109 Z2314 109),(R Z5733 u48 48),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3388,Z7012,Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3455,Z7120,(R u1 Z18 1)⟩,⟨(R (R Z828 u72 72) u96 96),(R Z4404 u48 48),(R (R Z828 u72 72) u96 96),(R (R Z828 u72 72) u96 96)⟩,⟨(R u32 Z1573 32),(R (R Z5124 u60 60) u78 78),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u109 Z2356 109),(R Z5820 u60 60),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z167,Z3637,(R Z7316 u16 16),Z167⟩,⟨(R u88 Z1027 88),(R Z4745 u72 72),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1850,(R Z5282 u60 60),Z1850,Z1850⟩,⟨(R u49 Z2579 49),(R Z6194 u92 92),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z347 u72 72),Z3875,(R Z7523 u92 92),(R Z347 u72 72)⟩,⟨(R u88 Z1179 88),(R (R Z4882 u63 63) u72 72),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z2006,(R Z5430 u63 63),Z2006,Z2006⟩,⟨(R (R Z2809 u56 56) u63 63),(R Z6593 u30 30),(R (R Z2809 u56 56) u63 63),(R (R Z2809 u56 56) u63 63)⟩⟩,⟨⟨(R u107 Z557 107),(R Z4158 u78 78),(R Z7794 u30 30),(R u107 Z557 107)⟩,⟨(R Z1354 u92 92),(R Z4997 u48 48),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u43 Z2218 43),(R Z5622 u60 60),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R (R Z3103 u92 92) u128 128),(R Z6892 u30 30),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨Z35,Z3500,(R Z7173 u16 16),Z35⟩,⟨Z908,(R Z4496 u48 48),Z908,Z908⟩,⟨Z1615,(R (R Z5164 u63 63) u78 78),Z1615,Z1615⟩,⟨(R Z2486 u128 128),(R (R (R Z5867 u48 48) u60 60) u63 63),(R Z2486 u128 128),(R Z2486 u128 128)⟩⟩,⟨⟨(R u1 Z213 1),Z3682,(R Z7349 u16 16),(R u1 Z213 1)⟩,⟨Z1077,(R (R (R Z4767 u63 63) u72 72) u78 78),Z1077,Z1077⟩,⟨Z1879,Z5314,Z1879,Z1879⟩,⟨(R (R Z2650 u56 56) u60 60),(R Z6264 u16 16),(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4024 u72 72),(R Z7598 u30 30),(R u1 Z408 1)⟩,⟨(R u120 (R u88 Z1240 88) 120),(R Z4913 u78 78),(R u120 (R u88 Z1240 88) 120),(R u120 (R u88 Z1240 88) 120)⟩,⟨Z2047,(R Z5491 u60 60),Z2047,Z2047⟩,⟨(R u120 (R u88 Z2870 88) 120),Z6725,(R u120 (R u88 Z2870 88) 120),(R u120 (R u88 Z2870 88) 120)⟩⟩,⟨⟨Z596,Z4206,Z596,Z596⟩,⟨Z1399,(R Z5035 u63 63),Z1399,Z1399⟩,⟨(R u107 Z2238 107),(R Z5658 u48 48),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R Z3260 u128 128),(R Z6928 u16 16),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3553,(R Z7218 u30 30),(R u65 Z67 65)⟩,⟨Z959,Z4624,Z959,Z959⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5195,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2512 113),Z6036,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z261,Z3733,(R Z7375 u16 16),Z261⟩,⟨(R u88 Z1124 88),(R (R Z4808 u48 48) u72 72),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R u109 Z1924 109),(R Z5351 u63 63),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u120 Z2672 120),(R Z6410 u92 92),(R u120 Z2672 120),(R u120 Z2672 120)⟩⟩,⟨⟨Z477,Z4058,Z7728,Z477⟩,⟨Z1286,Z4939,Z1286,Z1286⟩,⟨(R u120 Z2089 120),Z5526,(R u120 Z2089 120),(R u120 Z2089 120)⟩,⟨(R u62 Z2952 62),(R Z6775 u16 16),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨(R u45 Z634 45),(R Z4252 u63 63),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u32 Z1430 32),(R Z5065 u78 78),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u107 Z2277 107),(R Z5695 u60 60),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3339,(R Z6996 u92 92),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3591,(R Z7296 u16 16),(R u65 Z127 65)⟩,⟨Z991,(R Z4684 u60 60),Z991,Z991⟩,⟨Z1782,Z5236,Z1782,Z1782⟩,⟨(R u49 Z2530 49),Z6076,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z300,Z3818,Z7442,Z300⟩,⟨Z1159,(R (R Z4846 u60 60) u72 72),Z1159,Z1159⟩,⟨Z1970,(R Z5402 u63 63),Z1970,Z1970⟩,⟨(R u113 Z2725 113),(R (R Z6533 u30 30) u92 92),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z511 u78 78),(R Z4112 u60 60),(R Z7772 u30 30),(R Z511 u78 78)⟩,⟨Z1321,Z4972,Z1321,Z1321⟩,⟨Z2180,(R Z5574 u60 60),Z2180,Z2180⟩,⟨(R u43 Z3015 43),(R Z6848 u30 30),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨(R Z747 u16 16),Z4338,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1507,(R Z5090 u78 78),Z1507,Z1507⟩,⟨(R u109 Z2320 109),(R Z5742 u63 63),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3394,(R Z7044 u30 30),Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3462,(R Z7137 u30 30),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4457 u60 60),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u32 Z1578 32),(R Z5132 u78 78),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z5827 u63 63),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z182,Z3652,(R (R Z7323 u16 16) u30 30),Z182⟩,⟨(R Z1039 u92 92),(R (R Z4751 u72 72) u78 78),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1858,(R Z5289 u60 60),Z1858,Z1858⟩,⟨(R u113 Z2602 113),Z6218,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z351 u72 72),(R (R Z3978 u72 72) u78 78),(R Z7533 u30 30),(R Z351 u72 72)⟩,⟨(R u88 Z1183 88),(R (R Z4889 u48 48) u72 72),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z2020,(R Z5442 u63 63),Z2020,Z2020⟩,⟨(R u120 Z2817 120),Z6620,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z568,(R Z4166 u78 78),Z568,Z568⟩,⟨(R Z1359 u92 92),Z5006,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u43 Z2225 43),(R Z5631 u63 63),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u109 Z3143 109),(R Z6907 u92 92),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3506,(R (R Z7178 u16 16) u92 92),(R u1 Z39 1)⟩,⟨Z927,Z4528,Z927,Z927⟩,⟨(R Z1619 u96 96),(R (R Z5169 u60 60) u78 78),(R Z1619 u96 96),(R Z1619 u96 96)⟩,⟨(R u49 Z2493 49),Z5962,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3688,(R (R Z7356 u16 16) u92 92),(R u65 Z227 65)⟩,⟨Z1090,(R (R Z4783 u63 63) u72 72),Z1090,Z1090⟩,⟨Z1883,Z5319,Z1883,Z1883⟩,⟨(R (R Z2654 u56 56) u60 60),(R Z6280 u16 16),(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4032 u48 48) u72 72),(R Z7602 u30 30),(R u65 Z437 65)⟩,⟨Z1257,(R (R Z4920 u63 63) u78 78),Z1257,Z1257⟩,⟨Z2053,(R Z5498 u63 63),Z2053,Z2053⟩,⟨(R u120 Z2878 120),(R Z6748 u16 16),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z609,Z4218,Z609,Z609⟩,⟨(R Z1409 u92 92),(R Z5041 u63 63),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨Z2242,(R Z5675 u48 48),Z2242,Z2242⟩,⟨Z3317,(R Z6937 u30 30),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3560,Z7246,(R u65 Z71 65)⟩,⟨Z969,(R Z4638 u60 60),Z969,Z969⟩,⟨Z1752,(R Z5207 u63 63),Z1752,Z1752⟩,⟨(R u113 Z2517 113),Z6050,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z267,Z3763,(R Z7386 u16 16),Z267⟩,⟨Z1130,(R Z4817 u72 72),Z1130,Z1130⟩,⟨Z1939,(R Z5368 u48 48),Z1939,Z1939⟩,⟨Z2681,Z6422,Z2681,Z2681⟩⟩,⟨⟨Z485,Z4086,(R (R Z7736 u30 30) u92 92),Z485⟩,⟨Z1301,Z4946,Z1301,Z1301⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5536,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2976,Z6787,Z2976,Z2976⟩⟩,⟨⟨(R u109 Z660 109),Z4266,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1478,(R (R Z5070 u60 60) u78 78),Z1478,Z1478⟩,⟨(R u45 Z2300 45),(R (R Z5706 u60 60) u63 63),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3357,(R Z7001 u30 30),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z141,Z3596,(R Z7300 u16 16),Z141⟩,⟨Z998,(R (R Z4699 u48 48) u60 60),Z998,Z998⟩,⟨(R u43 Z1802 43),(R Z5246 u63 63),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2550 113),Z6088,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z309,Z3824,(R Z7453 u30 30),Z309⟩,⟨Z1163,(R (R Z4854 u48 48) u72 72),Z1163,Z1163⟩,⟨Z1984,(R (R Z5409 u48 48) u60 60),Z1984,Z1984⟩,⟨(R u62 Z2742 62),(R Z6538 u92 92),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨(R u43 Z521 43),(R Z4124 u78 78),(R Z7777 u30 30),(R u43 Z521 43)⟩,⟨(R Z1330 u30 30),(R Z4978 u63 63),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨Z2200,(R (R Z5585 u60 60) u63 63),Z2200,Z2200⟩,⟨(R u107 Z3033 107),(R Z6852 u30 30),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z755,Z4346,Z755,Z755⟩,⟨Z1515,(R Z5103 u78 78),Z1515,Z1515⟩,⟨(R u109 Z2324 109),(R Z5791 u48 48),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3401,(R (R Z7059 u16 16) u30 30),Z3401,Z3401⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3467,(R Z7141 u30 30),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4470,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1586,(R Z5140 u78 78),Z1586,Z1586⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z5840 u60 60),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨(R Z190 u72 72),Z3660,(R Z7327 u16 16),(R Z190 u72 72)⟩,⟨Z1046,(R (R Z4756 u72 72) u78 78),Z1046,Z1046⟩,⟨Z1864,(R Z5295 u60 60),Z1864,Z1864⟩,⟨(R u113 Z2612 113),(R Z6235 u16 16),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z360,(R Z3984 u72 72),(R Z7537 u30 30),Z360⟩,⟨Z1187,(R (R (R Z4897 u48 48) u63 63) u72 72),Z1187,Z1187⟩,⟨Z2029,(R Z5459 u48 48),Z2029,Z2029⟩,⟨(R u120 Z2821 120),Z6658,(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4180 u60 60) u78 78),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1365,Z5021,Z1365,Z1365⟩,⟨(R u107 Z2229 107),(R Z5637 u63 63),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u109 Z3151 109),(R Z6918 u16 16),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3521,(R Z7183 u16 16),(R u1 Z43 1)⟩,⟨Z932,(R Z4542 u60 60),Z932,Z932⟩,⟨(R Z1623 u96 96),(R (R Z5177 u63 63) u78 78),(R Z1623 u96 96),(R Z1623 u96 96)⟩,⟨(R u49 Z2500 49),(R Z5990 u92 92),(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3710,(R (R Z7362 u16 16) u30 30),(R u65 Z237 65)⟩,⟨Z1095,(R Z4791 u72 72),Z1095,Z1095⟩,⟨Z1887,(R Z5324 u60 60),Z1887,Z1887⟩,⟨Z2662,Z6320,Z2662,Z2662⟩⟩,⟨⟨Z455,(R (R Z4045 u63 63) u72 72),(R Z7689 u92 92),Z455⟩,⟨Z1270,Z4926,Z1270,Z1270⟩,⟨Z2076,Z5509,Z2076,Z2076⟩,⟨(R (R u120 Z2887 120) u128 128),(R Z6765 u16 16),(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩,⟨⟨(R Z615 u92 92),Z4226,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u32 Z1414 32),(R (R Z5048 u48 48) u60 60),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u107 Z2269 107),(R Z5682 u48 48),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3321,(R Z6961 u92 92),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3569,(R Z7255 u92 92),(R u1 Z100 1)⟩,⟨Z980,(R Z4648 u63 63),Z980,Z980⟩,⟨Z1768,Z5222,Z1768,Z1768⟩,⟨Z2522,(R Z6062 u92 92),Z2522,Z2522⟩⟩,⟨⟨Z272,Z3793,(R Z7395 u16 16),Z272⟩,⟨(R u88 Z1134 88),(R (R Z4825 u63 63) u72 72),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1955,Z5384,Z1955,Z1955⟩,⟨(R u49 Z2694 49),Z6438,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z500,Z4094,(R Z7742 u92 92),Z500⟩,⟨Z1306,Z4952,Z1306,Z1306⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5556 u60 60),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2988,(R Z6809 u30 30),Z2988,Z2988⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z4284,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R Z1490 u30 30),(R Z5075 u78 78),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u45 Z2310 45),Z5726,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3378,(R Z7005 u30 30),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z159,Z3616,(R Z7304 u16 16),Z159⟩,⟨Z1005,(R (R Z4707 u48 48) u63 63),Z1005,Z1005⟩,⟨(R u107 Z1819 107),(R Z5257 u63 63),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2554 113),(R Z6108 u16 16),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z321,Z3847,(R Z7457 u30 30),Z321⟩,⟨Z1167,(R Z4870 u72 72),Z1167,Z1167⟩,⟨Z1990,Z5419,Z1990,Z1990⟩,⟨(R u120 Z2763 120),(R Z6554 u92 92),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R u43 Z532 43),(R Z4136 u78 78),(R Z7782 u30 30),(R u43 Z532 43)⟩,⟨Z1340,Z4984,Z1340,Z1340⟩,⟨Z2204,Z5591,Z2204,Z2204⟩,⟨(R u107 Z3042 107),Z6863,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z773,(R Z4366 u63 63),Z773,Z773⟩,⟨Z1550,(R (R Z5112 u60 60) u78 78),Z1550,Z1550⟩,⟨(R u109 Z2328 109),(R Z5801 u63 63),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3432,(R Z7085 u92 92),Z3432,Z3432⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3451,(R Z7098 u30 30),(R u1 Z8 1)⟩,⟨(R (R (R Z824 u72 72) u78 78) u96 96),Z4392,(R (R (R Z824 u72 72) u78 78) u96 96),(R (R (R Z824 u72 72) u78 78) u96 96)⟩,⟨(R (R Z1570 u78 78) u126 126),(R Z5119 u78 78),(R (R Z1570 u78 78) u126 126),(R (R Z1570 u78 78) u126 126)⟩,⟨(R u62 (R u45 Z2337 45) 62),(R (R Z5810 u48 48) u63 63),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩⟩,⟨⟨Z164,Z3632,(R (R Z7311 u16 16) u30 30),Z164⟩,⟨(R u88 Z1021 88),(R Z4737 u72 72),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1840,(R Z5263 u48 48),Z1840,Z1840⟩,⟨Z2574,Z6156,Z2574,Z2574⟩⟩,⟨⟨Z343,Z3868,(R Z7492 u30 30),Z343⟩,⟨(R u88 Z1176 88),(R Z4877 u72 72),(R u88 Z1176 88),(R u88 Z1176 88)⟩,⟨Z1995,Z5425,Z1995,Z1995⟩,⟨(R Z2785 u126 126),(R Z6586 u30 30),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u107 Z551 107),(R Z4148 u78 78),(R Z7788 u30 30),(R u107 Z551 107)⟩,⟨Z1351,Z4993,Z1351,Z1351⟩,⟨(R u43 Z2213 43),(R Z5603 u48 48),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R (R Z3100 u92 92) u128 128),Z6884,(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3495,Z7148,(R u65 Z31 65)⟩,⟨Z905,Z4490,Z905,Z905⟩,⟨Z1612,(R Z5157 u78 78),Z1612,Z1612⟩,⟨Z2483,(R (R Z5854 u48 48) u60 60),Z2483,Z2483⟩⟩,⟨⟨(R u1 Z195 1),Z3675,(R (R Z7344 u16 16) u30 30),(R u1 Z195 1)⟩,⟨Z1067,(R (R Z4762 u72 72) u78 78),Z1067,Z1067⟩,⟨Z1875,(R (R Z5304 u48 48) u60 60),Z1875,Z1875⟩,⟨Z2626,(R (R Z6256 u16 16) u92 92),Z2626,Z2626⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z4008 u72 72),(R Z7592 u92 92),(R (R Z378 u16 16) u24 24)⟩,⟨Z1200,(R Z4909 u78 78),Z1200,Z1200⟩,⟨Z2043,(R Z5485 u60 60),Z2043,Z2043⟩,⟨Z2833,(R Z6715 u16 16),Z2833,Z2833⟩⟩,⟨⟨(R Z591 u16 16),Z4200,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1385,Z5030,Z1385,Z1385⟩,⟨(R u107 Z2235 107),(R (R Z5646 u48 48) u63 63),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3252,(R Z6925 u16 16),Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3536,(R Z7193 u30 30),(R u65 Z64 65)⟩,⟨Z953,(R Z4604 u48 48),Z953,Z953⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R (R Z5191 u60 60) u63 63) u78 78),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2509 113),Z6016,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z251,Z3721,(R (R Z7367 u16 16) u30 30),Z251⟩,⟨(R (R Z1119 u24 24) u30 30),(R (R Z4798 u63 63) u72 72),(R (R Z1119 u24 24) u30 30),(R (R Z1119 u24 24) u30 30)⟩,⟨(R u45 Z1904 45),(R Z5339 u63 63),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2668,Z6372,Z2668,Z2668⟩⟩,⟨⟨Z471,(R Z4052 u78 78),(R Z7701 u30 30),Z471⟩,⟨Z1281,(R Z4936 u63 63),Z1281,Z1281⟩,⟨(R u120 Z2083 120),(R Z5518 u60 60),(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨(R u113 Z2937 113),(R Z6772 u16 16),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u45 Z625 45),(R Z4236 u48 48),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R u32 Z1424 32),(R Z5060 u78 78),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u107 Z2274 107),(R Z5690 u60 60),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3327,(R (R Z6992 u30 30) u92 92),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3582,Z7288,(R u65 Z118 65)⟩,⟨Z986,(R Z4672 u63 63),Z986,Z986⟩,⟨Z1779,(R Z5232 u60 60),Z1779,Z1779⟩,⟨(R u49 Z2527 49),Z6070,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z3813,Z7415,(R (R Z297 u72 72) u78 78)⟩,⟨Z1140,(R (R Z4837 u63 63) u72 72),Z1140,Z1140⟩,⟨Z1965,(R Z5394 u60 60),Z1965,Z1965⟩,⟨(R u113 Z2718 113),Z6506,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z508 u78 78),(R Z4103 u48 48),(R Z7769 u30 30),(R Z508 u78 78)⟩,⟨Z1315,Z4966,Z1315,Z1315⟩,⟨Z2176,(R Z5569 u60 60),Z2176,Z2176⟩,⟨(R Z2997 u126 126),(R Z6841 u92 92),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z4320,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1499,(R (R Z5085 u60 60) u78 78),Z1499,Z1499⟩,⟨(R u109 Z2315 109),(R Z5735 u60 60),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3390,Z7016,Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3456,(R (R Z7128 u30 30) u92 92),(R u65 Z19 65)⟩,⟨(R (R (R Z829 u72 72) u78 78) u96 96),(R Z4420 u63 63),(R (R (R Z829 u72 72) u78 78) u96 96),(R (R (R Z829 u72 72) u78 78) u96 96)⟩,⟨(R u32 Z1574 32),(R (R Z5126 u63 63) u78 78),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u109 Z2357 109),(R Z5822 u63 63),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z175,Z3639,(R Z7318 u16 16),Z175⟩,⟨(R u88 Z1028 88),(R (R Z4746 u48 48) u72 72),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1851,(R Z5284 u63 63),Z1851,Z1851⟩,⟨(R u49 Z2588 49),(R Z6198 u30 30),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z348 u72 72),Z3878,(R Z7527 u92 92),(R Z348 u72 72)⟩,⟨(R u88 Z1180 88),(R Z4883 u72 72),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z2012,Z5435,Z2012,Z2012⟩,⟨(R Z2810 u56 56),(R Z6594 u30 30),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4160 u78 78),Z7797,(R u107 Z558 107)⟩,⟨(R Z1355 u92 92),(R Z4999 u60 60),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u43 Z2221 43),(R Z5624 u63 63),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R (R Z3104 u92 92) u128 128),Z6893,(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3501,(R Z7174 u16 16),(R u1 Z36 1)⟩,⟨Z920,(R Z4512 u63 63),Z920,Z920⟩,⟨Z1616,(R Z5165 u78 78),Z1616,Z1616⟩,⟨(R u49 Z2490 49),Z5903,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3683,(R Z7351 u16 16),(R u65 Z221 65)⟩,⟨Z1083,(R Z4773 u72 72),Z1083,Z1083⟩,⟨Z1880,Z5315,Z1880,Z1880⟩,⟨(R Z2651 u56 56),(R Z6272 u16 16),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4026 u72 72),(R Z7599 u30 30),(R u1 Z414 1)⟩,⟨(R (R u88 (R Z1248 u72 72) 88) u96 96),(R Z4915 u78 78),(R (R u88 (R Z1248 u72 72) 88) u96 96),(R (R u88 (R Z1248 u72 72) 88) u96 96)⟩,⟨Z2048,(R Z5493 u63 63),Z2048,Z2048⟩,⟨(R u120 Z2872 120),(R Z6732 u16 16),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z602,Z4208,Z602,Z602⟩,⟨Z1404,Z5036,Z1404,Z1404⟩,⟨(R u107 Z2239 107),(R Z5660 u60 60),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R Z3261 u128 128),(R Z6929 u16 16),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3555,(R Z7238 u92 92),(R u65 Z68 65)⟩,⟨Z960,Z4626,Z960,Z960⟩,⟨Z1731,Z5201,Z1731,Z1731⟩,⟨(R u113 Z2513 113),(R Z6037 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z262,Z3735,(R Z7379 u16 16),Z262⟩,⟨(R u88 Z1125 88),(R (R Z4810 u60 60) u72 72),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R u109 Z1925 109),(R Z5358 u48 48),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u120 Z2673 120),(R Z6414 u30 30),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z478,Z4068,(R (R Z7733 u30 30) u92 92),Z478⟩,⟨Z1287,Z4940,Z1287,Z1287⟩,⟨(R u120 Z2092 120),(R Z5527 u48 48),(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨(R u62 Z2965 62),(R Z6776 u16 16),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R u45 Z637 45),Z4254,(R u45 Z637 45),(R u45 Z637 45)⟩,⟨(R Z1437 u60 60),(R Z5066 u78 78),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u107 Z2278 107),(R Z5697 u63 63),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3347,(R Z6997 u92 92),Z3347,Z3347⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3593,(R (R Z7297 u16 16) u92 92),(R u65 Z128 65)⟩,⟨Z992,(R Z4692 u63 63),Z992,Z992⟩,⟨Z1784,Z5241,Z1784,Z1784⟩,⟨(R u49 Z2531 49),Z6078,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z306,Z3820,(R (R Z7444 u30 30) u92 92),Z306⟩,⟨Z1160,(R (R Z4848 u63 63) u72 72),Z1160,Z1160⟩,⟨Z1979,(R Z5403 u48 48),Z1979,Z1979⟩,⟨(R u113 Z2726 113),(R (R Z6534 u30 30) u92 92),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z512,(R Z4118 u63 63),(R Z7773 u30 30),Z512⟩,⟨Z1322,Z4973,Z1322,Z1322⟩,⟨Z2195,(R Z5576 u63 63),Z2195,Z2195⟩,⟨(R u43 Z3019 43),(R Z6849 u30 30),(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨(R Z748 u16 16),Z4340,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1509,(R (R Z5099 u60 60) u78 78),Z1509,Z1509⟩,⟨(R u109 Z2321 109),(R (R Z5744 u48 48) u60 60),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3395,(R Z7053 u16 16),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3463,(R Z7138 u30 30),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4459 u60 60),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u32 Z1580 32),(R (R Z5133 u48 48) u78 78),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z5829 u48 48) u60 60),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z187,Z3653,(R Z7324 u16 16),Z187⟩,⟨Z1042,(R (R Z4752 u72 72) u78 78),Z1042,Z1042⟩,⟨Z1859,(R Z5291 u63 63),Z1859,Z1859⟩,⟨(R u113 Z2603 113),Z6220,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z352,(R (R Z3979 u72 72) u78 78),(R Z7534 u30 30),Z352⟩,⟨(R u88 Z1184 88),(R (R Z4891 u60 60) u72 72),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z2021,Z5446,Z2021,Z2021⟩,⟨(R u120 Z2818 120),Z6630,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z573,(R Z4168 u78 78),Z573,Z573⟩,⟨Z1360,(R Z5007 u48 48),Z1360,Z1360⟩,⟨(R u107 Z2226 107),Z5632,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u109 Z3145 109),(R Z6908 u30 30),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3508,(R (R Z7179 u16 16) u30 30),(R u1 Z40 1)⟩,⟨Z929,Z4532,Z929,Z929⟩,⟨(R Z1620 u96 96),(R (R Z5171 u63 63) u78 78),(R Z1620 u96 96),(R Z1620 u96 96)⟩,⟨(R u49 Z2495 49),(R Z5968 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3690,(R (R Z7357 u16 16) u92 92),(R u65 Z231 65)⟩,⟨Z1091,(R Z4784 u72 72),Z1091,Z1091⟩,⟨Z1884,Z5320,Z1884,Z1884⟩,⟨(R u120 Z2659 120),Z6298,(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4038 u60 60) u72 72),(R Z7603 u30 30),(R u65 Z440 65)⟩,⟨Z1258,Z4923,Z1258,Z1258⟩,⟨Z2056,(R (R Z5500 u48 48) u60 60),Z2056,Z2056⟩,⟨(R u120 (R u88 Z2879 88) 120),(R Z6755 u30 30),(R u120 (R u88 Z2879 88) 120),(R u120 (R u88 Z2879 88) 120)⟩⟩,⟨⟨(R Z612 u92 92),Z4220,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R Z1410 u92 92),(R Z5042 u48 48),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u43 Z2244 43),(R Z5677 u60 60),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3318,Z6938,Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z88,Z3563,(R (R Z7248 u30 30) u92 92),Z88⟩,⟨Z970,(R Z4640 u60 60),Z970,Z970⟩,⟨Z1754,(R Z5217 u48 48),Z1754,Z1754⟩,⟨(R u113 Z2518 113),Z6052,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z269,Z3765,(R Z7388 u16 16),Z269⟩,⟨Z1131,(R Z4820 u72 72),Z1131,Z1131⟩,⟨Z1943,(R Z5370 u60 60),Z1943,Z1943⟩,⟨(R u49 Z2682 49),Z6426,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z488,Z4088,(R (R Z7737 u30 30) u92 92),Z488⟩,⟨Z1302,(R Z4947 u48 48),Z1302,Z1302⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z5537 u48 48),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2982,(R Z6797 u30 30),Z2982,Z2982⟩⟩,⟨⟨(R u109 Z663 109),Z4270,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R Z1487 u30 30),(R (R Z5072 u63 63) u78 78),(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨(R u45 Z2301 45),(R Z5720 u48 48),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3359,(R Z7002 u30 30),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z148,Z3613,(R Z7301 u16 16),Z148⟩,⟨Z999,(R (R Z4700 u48 48) u60 60),Z999,Z999⟩,⟨Z1807,Z5247,Z1807,Z1807⟩,⟨(R u113 Z2551 113),Z6092,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z310,Z3825,(R Z7454 u30 30),Z310⟩,⟨Z1164,(R (R Z4856 u60 60) u72 72),Z1164,Z1164⟩,⟨Z1985,(R (R Z5411 u48 48) u63 63),Z1985,Z1985⟩,⟨(R u62 Z2751 62),(R Z6540 u92 92),(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨(R u43 Z522 43),(R Z4126 u78 78),(R Z7778 u30 30),(R u43 Z522 43)⟩,⟨(R Z1333 u30 30),Z4979,(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨Z2201,Z5587,Z2201,Z2201⟩,⟨(R u107 Z3035 107),(R Z6853 u30 30),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z756,Z4348,Z756,Z756⟩,⟨Z1516,(R Z5107 u78 78),Z1516,Z1516⟩,⟨(R u109 Z2325 109),(R Z5793 u60 60),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3412,(R Z7060 u16 16),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3488,(R Z7142 u30 30),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4472,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1589,(R Z5142 u78 78),Z1589,Z1589⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z5842 u63 63),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z191,Z3670,(R Z7328 u16 16),Z191⟩,⟨Z1057,(R (R Z4757 u72 72) u78 78),Z1057,Z1057⟩,⟨Z1867,(R Z5297 u63 63),Z1867,Z1867⟩,⟨(R u113 Z2613 113),(R Z6236 u16 16),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z366,(R Z3988 u72 72),Z7544,Z366⟩,⟨Z1188,(R (R (R Z4902 u60 60) u63 63) u72 72),Z1188,Z1188⟩,⟨Z2032,(R Z5461 u60 60),Z2032,Z2032⟩,⟨(R u120 Z2822 120),Z6676,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4186 u63 63) u78 78),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1371,Z5023,Z1371,Z1371⟩,⟨(R u107 Z2230 107),(R Z5638 u48 48),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R Z3153 u126 126),(R Z6919 u16 16),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3522,(R Z7184 u16 16),(R u1 Z44 1)⟩,⟨Z933,(R Z4544 u60 60),Z933,Z933⟩,⟨Z1624,(R (R Z5180 u60 60) u78 78),Z1624,Z1624⟩,⟨(R u49 Z2505 49),(R Z5994 u30 30),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3712,(R (R Z7363 u16 16) u30 30),(R u65 Z239 65)⟩,⟨Z1101,(R Z4792 u72 72),Z1101,Z1101⟩,⟨Z1888,(R Z5326 u63 63),Z1888,Z1888⟩,⟨Z2663,Z6350,Z2663,Z2663⟩⟩,⟨⟨Z459,(R (R Z4046 u63 63) u72 72),(R Z7693 u92 92),Z459⟩,⟨Z1275,Z4930,Z1275,Z1275⟩,⟨Z2077,Z5510,Z2077,Z2077⟩,⟨Z2893,(R Z6766 u16 16),Z2893,Z2893⟩⟩,⟨⟨(R Z616 u92 92),Z4228,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1416,(R (R Z5050 u48 48) u63 63),Z1416,Z1416⟩,⟨(R u107 Z2270 107),(R Z5684 u60 60),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3322,(R Z6962 u30 30),Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z113,Z3572,(R Z7257 u30 30),Z113⟩,⟨Z982,Z4650,Z982,Z982⟩,⟨Z1771,Z5223,Z1771,Z1771⟩,⟨(R u49 Z2523 49),(R Z6064 u92 92),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z273,Z3794,(R Z7401 u92 92),Z273⟩,⟨(R u88 Z1135 88),(R Z4826 u72 72),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1956,(R Z5385 u48 48),Z1956,Z1956⟩,⟨(R u113 Z2708 113),Z6440,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z501,Z4096,(R Z7750 u92 92),Z501⟩,⟨Z1307,Z4957,Z1307,Z1307⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5560,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2992,Z6812,Z2992,Z2992⟩⟩,⟨⟨(R Z693 u16 16),(R Z4294 u48 48),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1493,(R Z5076 u78 78),Z1493,Z1493⟩,⟨(R u45 Z2311 45),(R Z5729 u60 60),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3382,(R Z7006 u30 30),Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z160,Z3617,(R Z7305 u16 16),Z160⟩,⟨Z1009,(R (R Z4708 u48 48) u63 63),Z1009,Z1009⟩,⟨(R u107 Z1827 107),Z5259,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2555 113),Z6118,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z322,Z3848,(R Z7458 u30 30),Z322⟩,⟨Z1168,(R (R Z4871 u48 48) u72 72),Z1168,Z1168⟩,⟨Z1991,Z5420,Z1991,Z1991⟩,⟨(R u120 Z2764 120),(R Z6572 u30 30),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4138 u78 78),(R Z7783 u30 30),(R u107 Z542 107)⟩,⟨Z1341,Z4985,Z1341,Z1341⟩,⟨Z2205,Z5592,Z2205,Z2205⟩,⟨(R u107 Z3044 107),Z6869,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z774,(R Z4368 u63 63),Z774,Z774⟩,⟨(R (R Z1566 u78 78) u96 96),(R (R Z5114 u63 63) u78 78),(R (R Z1566 u78 78) u96 96),(R (R Z1566 u78 78) u96 96)⟩,⟨Z2329,(R Z5802 u48 48),Z2329,Z2329⟩,⟨Z3433,(R Z7086 u30 30),Z3433,Z3433⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37959 ok37959)
