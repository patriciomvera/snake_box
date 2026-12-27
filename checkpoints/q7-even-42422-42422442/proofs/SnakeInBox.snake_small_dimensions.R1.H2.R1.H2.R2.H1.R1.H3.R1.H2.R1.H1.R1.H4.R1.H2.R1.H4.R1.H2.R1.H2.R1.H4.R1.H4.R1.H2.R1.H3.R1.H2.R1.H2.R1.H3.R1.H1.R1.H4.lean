import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s17350 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 123156980039726) (lf 90117) (lf 90117)) (node (lf 59926403915789) (lf 8707664933691781955620) (lf 59926403915789) (lf 59926403915789)) (lf 1827015) (lf 3326269)) (node (node (lf 1138699) (lf 6272523563778688778248) (lf 1138699) (lf 1138699)) (node (lf 16443138197) (lf 8707718983484380266544) (lf 16443138197) (lf 16443138197)) (lf 942183) (lf 13087408144)) (node (node (lf 97316510998665) (lf 1098966279404814348) (lf 97316510998665) (lf 97316510998665)) (lf 117111478853765) (lf 16846250155) (lf 112159850332176)) (node (node (lf 352291) (lf 8560081965106489327636) (lf 352291) (lf 352291)) (lf 100949364644900102929465358) (lf 1148555360443547838) (lf 10603560990))) (node (node (node (lf 1204363) (lf 9371900854828492554298) (lf 1204363) (lf 1204363)) (node (lf 61027123585067) (lf 6494019617145101828134) (lf 61027123585067) (lf 61027123585067)) (lf 14564368585) (lf 3457357)) (node (node (lf 42334217707533) (lf 738665109706276872) (lf 42334217707533) (lf 42334217707533)) (node (lf 34638576115755) (lf 1071971067906097212) (lf 34638576115755) (lf 34638576115755)) (lf 1876069) (lf 10939187240)) (node (node (lf 10182981046450943836164) (lf 6494019602851450667020) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 57729796874249) (lf 140203773255855) (lf 116553870049304)) (node (node (lf 88858040197222780681601030) (lf 1071947981517602854) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 44535388905489) (lf 3457297) (lf 442408))) (node (node (node (lf 11074084997) (lf 123159127523406) (lf 11074084997) (lf 11074084997)) (node (lf 105015105904807) (lf 1071947978161750054) (lf 105015105904807) (lf 105015105904807)) (lf 1810525) (lf 3391835)) (node (node (lf 81605370723245044522893318) (lf 7674647250169005228040) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (lf 69823216705591) (lf 16443547813) (lf 548918)) (node (node (lf 2080612379) (lf 8707664920497642422284) (lf 2080612379) (lf 2080612379)) (lf 8560226109437932765320) (lf 16443547861) (lf 17046683672)) (node (node (lf 57727649128485) (lf 114359947362364) (lf 57727649128485) (lf 57727649128485)) (lf 1008921229322190992) (lf 3440927) (lf 837765192095219756))) (node (node (node (lf 11208417415) (lf 116007872462860) (lf 11208417415) (lf 11208417415)) (node (lf 26941189365777) (lf 936842186350624810) (lf 26941189365777) (lf 26941189365777)) (lf 778271) (lf 3482023)) (node (node (lf 44531361898505) (lf 639588116927201292) (lf 44531361898505) (lf 44531361898505)) (lf 1564849) (lf 128108541542600) (lf 17047249022)) (node (node (lf 10551960982613777399830) (lf 792711603769704462) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 130306155323595) (lf 17114816755) (lf 139646432886812)) (node (node (lf 26941055131661) (lf 7674611236765148987428) (lf 26941055131661) (lf 26941055131661)) (lf 9003002018649834406036) (lf 3244331) (lf 927853678659469356)))) (node (node (node (node (lf 155655) (lf 12482723894) (lf 155655) (lf 155655)) (node (lf 26941189349391) (lf 936838887815741476) (lf 26941189349391) (lf 26941189349391)) (lf 9076798002143725928598) (lf 3195205)) (node (node (lf 9597722763) (lf 639585917903945736) (lf 9597722763) (lf 9597722763)) (node (lf 134152365310100) (lf 9003056039848619868208) (lf 134152365310100) (lf 134152365310100)) (lf 1925349) (lf 13086670872)) (node (node (lf 114910844559501) (lf 6567779557548658819084) (lf 114910844559501) (lf 114910844559501)) (lf 8412670172895966150788) (lf 1639370194458083372) (lf 9664659472)) (node (node (lf 1400995) (lf 765702107344224292) (lf 1400995) (lf 1400995)) (lf 8191291231262545068174) (lf 211114689232992) (lf 10603642910))) (node (node (node (lf 1597587) (lf 112163608428616) (lf 1597587) (lf 1597587)) (node (lf 61026049777679) (lf 792724797909237798) (lf 61026049777679) (lf 61026049777679)) (lf 614427) (lf 3539279)) (node (node (lf 79174300680324) (lf 6494001586253917896712) (lf 79174300680324) (lf 79174300680324)) (node (lf 102816351084699) (lf 1071986461069115452) (lf 102816351084699) (lf 102816351084699)) (lf 7315693605) (lf 1335336)) (node (node (lf 3691192343) (lf 7231889365801174908940) (lf 3691192343) (lf 3691192343)) (lf 99135754527527676485861384) (lf 1144045712696787118) (lf 139646432804888)) (node (node (lf 95668720124038) (lf 855777398426681386) (lf 95668720124038) (lf 95668720124038)) (lf 114912858317001) (lf 3408153) (lf 102262634922024))) (node (node (node (lf 13221601413) (lf 1008922872817385556) (lf 13221601413) (lf 13221601413)) (node (lf 131404458746027) (lf 792726996932493354) (lf 131404458746027) (lf 131404458746027)) (lf 6241820749) (lf 3408225)) (node (node (lf 113810124955787) (lf 1044909887320457224) (lf 113810124955787) (lf 113810124955787)) (lf 34638307647519) (lf 7047274535) (lf 1144021520219095098)) (node (node (lf 3959676955) (lf 1044912086343712780) (lf 3959676955) (lf 3959676955)) (lf 1663051) (lf 8121147447) (lf 139646432772124)) (node (node (lf 90067113590792198824411146) (lf 134151156957244) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 1745107) (lf 3178789) (lf 112155286749228))) (node (node (node (lf 13745036271621) (lf 130852622024787) (lf 13745036271621) (lf 13745036271621)) (node (lf 1369121227842879528) (lf 1098971775351881770) (lf 1369121227842879528) (lf 1369121227842879528)) (lf 1826975) (lf 3408249)) (node (node (lf 44533509398541) (lf 6493920523659648335884) (lf 44533509398541) (lf 44533509398541)) (lf 12752126112) (lf 15638249672) (lf 86871082516496)) (node (node (lf 8191075032088930599054) (lf 1071934784022216718) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 130306960662733) (lf 137455329968348) (lf 13690830876)) (node (node (lf 59926403964965) (lf 6567833613938326896676) (lf 59926403964965) (lf 59926403964965)) (lf 729111) (lf 3326257) (lf 1008922871206674476)))) (node (node (node (node (lf 1138821) (lf 14227767350) (lf 1138821) (lf 1138821)) (node (lf 61026184060967) (lf 1098968476816998436) (lf 61026184060967) (lf 61026184060967)) (lf 8120901717) (lf 3342661)) (node (node (lf 10403045515) (lf 765699906710355976) (lf 10403045515) (lf 10403045515)) (node (lf 11437512780695877238806) (lf 8707718984583891894322) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 1925351) (lf 139651063988248)) (node (node (lf 6493974569610265067656) (lf 7674584201973245181964) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 13893181639) (lf 1957999) (lf 139646432673816)) (node (node (lf 10773348923201055662114) (lf 936838893184614436) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 1712209) (lf 3326211) (lf 112160789856286))) (node (node (node (lf 4630585349) (lf 13422755912) (lf 4630585349) (lf 4630585349)) (node (lf 97318524510351) (lf 7674647266661679644710) (lf 97318524510351) (lf 97318524510351)) (lf 2056413) (lf 3424597)) (node (node (lf 112159649513604) (lf 8560036922513145774088) (lf 112159649513604) (lf 112159649513604)) (lf 1126004372998013082) (lf 15906709733) (lf 1335340)) (node (node (lf 10671546503) (lf 9002776796880513089548) (lf 10671546503) (lf 10671546503)) (lf 114912455598217) (lf 16577880243) (lf 1008916274136809496)) (node (node (lf 1035923583015338118) (lf 1071950180540858410) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 114912858284177) (lf 3522841) (lf 13690830888))) (node (node (node (lf 2617319431) (lf 17046683768) (lf 2617319431) (lf 2617319431)) (node (lf 131404458745999) (lf 8707655929791062081578) (lf 131404458745999) (lf 131404458745999)) (lf 15101305037) (lf 3228003)) (node (node (lf 7600842271574581174410) (lf 8560145008904202862600) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 12819325103) (lf 15638257863) (lf 1144026468625399884)) (node (node (lf 837756402512576650) (lf 8707718963693170966540) (lf 837756402512576650) (lf 837756402512576650)) (lf 13758980235) (lf 8121131113) (lf 112155286667292)) (node (node (lf 90068884532267569981440010) (lf 1071984265401319528) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 64327672045589) (lf 3309861) (lf 139646432886828))) (node (node (node (lf 40134926082057) (lf 122606687060006) (lf 40134926082057) (lf 40134926082057)) (node (lf 1466419) (lf 855780690384879664) (lf 1466419) (lf 1466419)) (lf 8302034753247350751392) (lf 3219847)) (node (node (lf 10035389090457605734408) (lf 765699906978791436) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 1663171) (lf 7315742763) (lf 9664036880)) (node (node (lf 8191210140077751713934) (lf 882793497827508244) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 130306960629901) (lf 137455329968348) (lf 983068)) (node (node (lf 33538393350181) (lf 7674638258362913259556) (lf 33538393350181) (lf 33538393350181)) (lf 103367511432038938879508502) (lf 3277107) (lf 983084)))) (node (node (node (node (lf 1138823) (lf 109963645616186) (lf 1138823) (lf 1138823)) (node (lf 34637770743847) (lf 9002866882067200196644) (lf 34637770743847) (lf 34637770743847)) (lf 8120901705) (lf 3457353)) (node (node (lf 13624500363) (lf 1071944681372106760) (lf 13624500363) (lf 13624500363)) (node (lf 34638710399019) (lf 1062953972912341052) (lf 34638710399019) (lf 34638710399019)) (lf 1990891) (lf 1597468)) (node (node (lf 7674638256168252833928) (lf 6272640659568023879692) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 44535120453701) (lf 140203773485231) (lf 327704)) (node (node (lf 125355399856260) (lf 765703206855852070) (lf 125355399856260) (lf 125355399856260)) (lf 53331750412361) (lf 3244301) (lf 139648580960286))) (node (node (node (lf 4630683653) (lf 123158993305676) (lf 4630683653) (lf 4630683653)) (node (lf 131403519221927) (lf 882796790993616934) (lf 131403519221927) (lf 131403519221927)) (lf 2056395) (lf 3408215)) (node (node (lf 43432789811215) (lf 792708305234821128) (lf 43432789811215) (lf 43432789811215)) (lf 173726931189788) (lf 16443613413) (lf 107214866432054)) (node (node (lf 10330573011789929414664) (lf 8560081960708442816524) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 128107132035209) (lf 13724918087124272316500) (lf 14227767320)) (node (node (lf 26940786663433) (lf 97867272781874) (lf 26940786663433) (lf 26940786663433)) (lf 123709085556881) (lf 3473693) (lf 116556286296104))) (node (node (node (lf 9597689991) (lf 936823495659749384) (lf 9597689991) (lf 9597689991)) (node (lf 8781505959783715651726) (lf 8560090984400371990570) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 1810637) (lf 3211631)) (node (node (lf 9346855575561) (lf 8707800026287440527368) (lf 9346855575561) (lf 9346855575561)) (lf 17114325167) (lf 16577781927) (lf 1144030866671910996)) (node (node (lf 10478164998020038606868) (lf 87970460172302) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 59928820162573) (lf 2089211) (lf 8053424156)) (node (node (lf 1053944578863022218) (lf 6494019616045590200356) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 102762974726248130400632852) (lf 3260711) (lf 1144016568389681196))) (node (node (node (lf 900799099506311300) (lf 122607358148656) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1089973376418857106) (lf 1062946276330930224) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 843877) (lf 3473791)) (node (node (lf 88520417992841) (lf 882793497290637324) (lf 88520417992841) (lf 88520417992841)) (lf 97926681079912863791333380) (lf 15906726091) (lf 9664118800)) (node (node (lf 15100813457) (lf 747678906030800916) (lf 15100813457) (lf 15100813457)) (lf 44535523106831) (lf 8523735103) (lf 918821190502776862)) (node (node (lf 59927477755949) (lf 801730897652367396) (lf 59927477755949) (lf 59927477755949)) (lf 2023641) (lf 3506487) (lf 109962840309806))))) (node (node (node (node (node (lf 155653) (lf 11677925422) (lf 155653) (lf 155653)) (node (lf 59927477723149) (lf 9002812838871671652388) (lf 59927477723149) (lf 59927477723149)) (lf 2023623) (lf 3244351)) (node (node (lf 1006739467) (lf 630578718649188360) (lf 1006739467) (lf 1006739467)) (node (lf 1351829) (lf 9002866888664269963312) (lf 1351829) (lf 1351829)) (lf 942187) (lf 1144021517400522768)) (node (node (lf 114908697043081) (lf 6125057699778824273932) (lf 114908697043081) (lf 114908697043081)) (lf 8412670172896167502018) (lf 15772246187) (lf 113259361976336)) (node (node (lf 417827) (lf 936830091722719252) (lf 417827) (lf 417827)) (lf 100949364644900102929432590) (lf 1148555359906676926) (lf 86869472018462))) (node (node (node (lf 1335435) (lf 123157785346106) (lf 1335435) (lf 1335435)) (node (lf 61026049810447) (lf 765703200144965670) (lf 61026049810447) (lf 61026049810447)) (lf 15101272265) (lf 3359055)) (node (node (lf 42334217805837) (lf 7010501413119470108680) (lf 42334217805837) (lf 42334217805837)) (node (lf 94905178124558541550600218) (lf 1062977062656868412) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 7315726437) (lf 13086670888)) (node (node (lf 116558232961156) (lf 6567806579146423091212) (lf 116558232961156) (lf 116558232961156)) (lf 99135754527527676485877828) (lf 1144045712696983758) (lf 123151745122328)) (node (node (lf 88859811120685952419553314) (lf 792727003643379754) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (lf 53331750395921) (lf 3522833) (lf 8053506088))) (node (node (node (lf 13221568645) (lf 13825409102) (lf 13221568645) (lf 13221568645)) (node (lf 96218744414351) (lf 1098969576328626214) (lf 96218744414351) (lf 96218744414351)) (lf 6510321749) (lf 3473755)) (node (node (lf 96217938927759) (lf 8560090965708674318344) (lf 96217938927759) (lf 96217938927759)) (lf 34638576082975) (lf 15369543845) (lf 1597494)) (node (node (lf 1946378259) (lf 855760899175579660) (lf 1946378259) (lf 1946378259)) (lf 8560262138234951729288) (lf 2007269) (lf 10603446300)) (node (node (lf 57727112224777) (lf 127554087092284) (lf 57727112224777) (lf 57727112224777)) (lf 1008921229322158224) (lf 3473695) (lf 11677319212))) (node (node (node (lf 13356032135) (lf 116008006680590) (lf 13356032135) (lf 13356032135)) (node (lf 26941189333009) (lf 1044928579018129450) (lf 26941189333009) (lf 26941189333009)) (lf 1843423) (lf 3277173)) (node (node (lf 44533509398543) (lf 720657313635139596) (lf 44533509398543) (lf 44533509398543)) (lf 1564833) (lf 15638249700) (lf 9663873040)) (node (node (lf 10551960982613777399822) (lf 882783596854083598) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 130305886871749) (lf 17114816747) (lf 918836583665713180)) (node (node (lf 59926672416811) (lf 8560054952304818077732) (lf 59926672416811) (lf 59926672416811)) (lf 9002984002601856041108) (lf 3260715) (lf 13690830892)))) (node (node (node (node (lf 548883) (lf 13422362678) (lf 548883) (lf 548883)) (node (lf 61026184060971) (lf 1044925280483246116) (lf 61026184060971) (lf 61026184060971)) (lf 1777753) (lf 3227973)) (node (node (lf 10403029131) (lf 7674485120582419595272) (lf 10403029131) (lf 10403029131)) (node (lf 34638307680295) (lf 855781789896507442) (lf 34638307680295) (lf 34638307680295)) (lf 1990885) (lf 123158389325848)) (node (node (lf 114909770817673) (lf 738667308729532428) (lf 114909770817673) (lf 114909770817673)) (lf 1630279) (lf 15906726093) (lf 139647641436176)) (node (node (lf 1466531) (lf 792723705108496420) (lf 1466531) (lf 1466531)) (lf 8781650092566125297806) (lf 3227907) (lf 7822257243650597011486))) (node (node (node (lf 7158066364012550996100) (lf 113263120072776) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 61027123585039) (lf 7010555472807673069606) (lf 61027123585039) (lf 61027123585039)) (lf 104576584825608356753915930) (lf 3244369)) (node (node (lf 918813498284261508) (lf 6567788562548890320904) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 855786745484361882) (lf 8560172060188781084734) (lf 855786745484361882) (lf 855786745484361882)) (lf 7852564549) (lf 1597480)) (node (node (lf 3691241495) (lf 7674611223571009454092) (lf 3691241495) (lf 3691241495)) (lf 128106595147973) (lf 1144045712428351662) (lf 11677319192)) (node (node (lf 126455515504802) (lf 882798996190953514) (lf 126455515504802) (lf 126455515504802)) (lf 123709085573325) (lf 3424537) (lf 954873077803057192))) (node (node (node (lf 11074183301) (lf 14228062292) (lf 11074183301) (lf 11074183301)) (node (lf 131403384971407) (lf 7231916403891613597738) (lf 131403384971407) (lf 131403384971407)) (lf 6241820701) (lf 3440993)) (node (node (lf 113811198828687) (lf 1062924286098374664) (lf 113811198828687) (lf 113811198828687)) (lf 69823216672815) (lf 7449927719) (lf 13423370312)) (node (node (lf 10671579275) (lf 1062926485121630220) (lf 10671579275) (lf 10671579275)) (lf 5302231115) (lf 8523800631) (lf 3624239132)) (node (node (lf 90068884532267570048622626) (lf 1044942876427747396) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (lf 1728707) (lf 3195173) (lf 113254932594732))) (node (node (node (lf 22541666230281) (lf 950352990869733412) (lf 22541666230281) (lf 22541666230281)) (node (lf 1369121227842879504) (lf 8560145027595900534826) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 1843297) (lf 3449251)) (node (node (lf 44533509398537) (lf 666609714691473420) (lf 44533509398537) (lf 44533509398537)) (lf 565315) (lf 15638233288) (lf 9664004112)) (node (node (lf 8191210140627843104918) (lf 1098956382189092878) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 130306155323533) (lf 16779215084) (lf 13825064988)) (node (node (lf 33538124898317) (lf 792723698397610020) (lf 33538124898317) (lf 33538124898317)) (lf 680007) (lf 3162419) (lf 14227767340)))) (node (node (node (node (lf 1204357) (lf 15033172022) (lf 1204357) (lf 1204357)) (node (lf 34637904994319) (lf 7674701308757696561188) (lf 34637904994319) (lf 34637904994319)) (lf 5973385241) (lf 3375433)) (node (node (lf 11476787339) (lf 87970057519112) (lf 11476787339) (lf 11476787339)) (node (lf 11437512784544503480342) (lf 8560226096787239862322) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 1990887) (lf 13086670876)) (node (node (lf 7674638247921714299016) (lf 8560027917512914272268) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 15503843527) (lf 69826438094895) (lf 86864371630104)) (node (node (lf 88255274378863047984037892) (lf 1044925284241702948) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 44535523156041) (lf 3350935) (lf 116558836432926))) (node (node (node (lf 2483134469) (lf 139651399532616) (lf 2483134469) (lf 2483134469)) (node (lf 131403519221931) (lf 8560090982201348735014) (lf 131403519221931) (lf 131403519221931)) (lf 1810587) (lf 3473749)) (node (node (lf 112159850864772) (lf 765686707470549000) (lf 112159850864772) (lf 112159850864772)) (lf 1126002723126591642) (lf 16443580645) (lf 1008913530592428078)) (node (node (lf 1261021641035644936) (lf 792710504258076684) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 128107668906181) (lf 2007157) (lf 13422362648)) (node (node (lf 26940786663461) (lf 1098971778305130538) (lf 26940786663461) (lf 26940786663461)) (lf 123709085573265) (lf 3375389) (lf 112158239719464))) (node (node (node (lf 2617368583) (lf 87970057707528) (lf 2617368583) (lf 2617368583)) (node (lf 7010555477762724118670) (lf 9002803834970951778346) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 1843421) (lf 3178861)) (node (node (lf 7600842271574581174406) (lf 7674728314962298044424) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 12819325087) (lf 15638257831) (lf 13826023502)) (node (node (lf 33537050976269) (lf 9002947933666353479692) (lf 33537050976269) (lf 33537050976269)) (lf 1679437) (lf 13872496543863466164312) (lf 113254932512796)) (node (node (lf 837765199679471754) (lf 6494001601647080685604) (lf 837765199679471754) (lf 837765199679471754)) (lf 64327135043605) (lf 3162407) (lf 918836583665713196))) (node (node (node (lf 79791760605864921497911300) (lf 950356289807319082) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11289668611578869858322) (lf 882802288551755824) (lf 11289668611578869858322) (lf 11289668611578869858322)) (lf 1013431976714764448) (lf 3416479)) (node (node (lf 79724190736521) (lf 792721504743063564) (lf 79724190736521) (lf 79724190736521)) (lf 1613893) (lf 7449960491) (lf 1143993478645383184)) (node (node (lf 10805829777) (lf 1044923084413141012) (lf 10805829777) (lf 10805829777)) (lf 8707854109071898132676) (lf 16376496348) (lf 17046683676)) (node (node (lf 26941055082509) (lf 8560081973902582349860) (lf 26941055082509) (lf 26941055082509)) (lf 1777875) (lf 3359031) (lf 17046683692)))) (node (node (node (node (lf 1204359) (lf 112162668904506) (lf 1204359) (lf 1204359)) (node (lf 25841409253391) (lf 8560172045895129923620) (lf 25841409253391) (lf 25841409253391)) (lf 5973286937) (lf 3375437)) (node (node (lf 1155085) (lf 6125057697579801018376) (lf 1155085) (lf 1155085)) (node (lf 33539064487979) (lf 1071961172301299772) (lf 33539064487979) (lf 33539064487979)) (lf 1925315) (lf 139651063988252)) (node (node (lf 3422724115) (lf 6494001588452941152268) (lf 3422724115) (lf 3422724115)) (lf 57729796874309) (lf 140203773452495) (lf 8053391384)) (node (node (lf 1368103) (lf 91270203015206) (lf 1368103) (lf 1368103)) (lf 44535523123217) (lf 3211535) (lf 360488))) (node (node (node (lf 4630814725) (lf 13691191372) (lf 4630814725) (lf 4630814725)) (node (lf 105015240155279) (lf 936839987327369254) (lf 105015240155279) (lf 105015240155279)) (lf 1663131) (lf 3424599)) (node (node (lf 43433863553039) (lf 7010555456314998652936) (lf 43433863553039) (lf 43433863553039)) (lf 1564735) (lf 15906676933) (lf 116561319460918)) (node (node (lf 1261056275853262856) (lf 8707655913298387664908) (lf 1261056275853262856) (lf 1261056275853262856)) (lf 128107668906121) (lf 1675403390463279188) (lf 116556286296088)) (node (node (lf 57727649128487) (lf 855781796473192498) (lf 57727649128487) (lf 57727649128487)) (lf 123709085524113) (lf 3522845) (lf 15033172008))) (node (node (node (lf 10134560903) (lf 1004417075240370184) (lf 10134560903) (lf 10134560903)) (node (lf 8781505959783715618958) (lf 8707664936990316838954) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 794719) (lf 3244399)) (node (node (lf 26939175854093) (lf 8781587002582412951560) (lf 26939175854093) (lf 26939175854093)) (lf 17114325151) (lf 15503777959) (lf 15033983072)) (node (node (lf 10478164998020038606860) (lf 738668408241160206) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 59928551661581) (lf 2056435) (lf 11677319196)) (node (node (lf 8633913991695749628042) (lf 6567806592340562624548) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 134704470204565) (lf 3326247) (lf 954873077803057196))) (node (node (node (lf 109960357789828) (lf 127558314950716) (lf 109960357789828) (lf 109960357789828)) (node (lf 1466533) (lf 1071953475719888944) (lf 1466533) (lf 1466533)) (lf 876645) (lf 3506559)) (node (node (lf 97316511015049) (lf 1044923083876270092) (lf 97316511015049) (lf 97316511015049)) (lf 97926681115941660810297348) (lf 15906726059) (lf 7527109330774125920272)) (node (node (lf 123156108132496) (lf 6494019607249497178132) (lf 123156108132496) (lf 123156108132496)) (lf 61028331806735) (lf 115457101795695841518534718) (lf 927828389891735582)) (node (node (lf 59926672416781) (lf 7010564478907416199204) (lf 59926672416781) (lf 59926672416781)) (lf 1777815) (lf 3359035) (lf 112161863598126))))) (node (node (node (node (node (lf 548869) (lf 139649654702126) (lf 548869) (lf 548869)) (node (lf 1433647) (lf 855774093315112996) (lf 1433647) (lf 1433647)) (lf 1630359) (lf 3350935)) (node (node (lf 2885787659) (lf 7231754255613330292744) (lf 2885787659) (lf 2885787659)) (node (lf 2007205) (lf 8560172052492199690288) (lf 2007205) (lf 2007205)) (lf 106994141370981130044981282) (lf 10939072536)) (node (node (lf 97317584773261) (lf 6272631652368769122316) (lf 97317584773261) (lf 97317584773261)) (lf 8412634141899923931268) (lf 1941613) (lf 116557896908816)) (node (node (lf 1351843) (lf 1044916484390223892) (lf 1351843) (lf 1351843)) (lf 131405666967695) (lf 1148553160883421374) (lf 1144001175226777630))) (node (node (node (lf 1597579) (lf 12483231802) (lf 1597579) (lf 1597579)) (node (lf 34637770711055) (lf 7010528451209908797478) (lf 34637770711055) (lf 34637770711055)) (lf 761883) (lf 3440975)) (node (node (lf 80999653353768227677749252) (lf 7674584199774221926408) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 105015911276715) (lf 1071984262045827132) (lf 105015911276715) (lf 105015911276715)) (lf 7047258149) (lf 116559171977256)) (node (node (lf 1237015) (lf 765688906493804556) (lf 1237015) (lf 1237015)) (lf 99135164195684672269221896) (lf 1144045712696983726) (lf 360472)) (node (node (lf 88859811084653856798556166) (lf 801734202898137130) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 53331750363153) (lf 3293461) (lf 927843783054671912))) (node (node (node (lf 10000375941) (lf 139651802185806) (lf 10000375941) (lf 10000375941)) (node (lf 131403384971431) (lf 8560226090190170095654) (lf 131403384971431) (lf 131403384971431)) (lf 6510321741) (lf 3318163)) (node (node (lf 113810124972175) (lf 855758700152324104) (lf 113810124972175) (lf 113810124972175)) (lf 69823216705583) (lf 1892455) (lf 12483584058)) (node (node (lf 1946378251) (lf 882782497342455820) (lf 1946378251) (lf 1946378251)) (lf 8560262142083443769480) (lf 2007253) (lf 327708)) (node (node (lf 57727649128457) (lf 129753110380604) (lf 57727649128457) (lf 57727649128457)) (lf 1008921229187940496) (lf 3490079) (lf 102258474139692))) (node (node (node (lf 1122313) (lf 116009886548010) (lf 1122313) (lf 1122313)) (node (lf 26941055115281) (lf 1062942977796046890) (lf 26941055115281) (lf 26941055115281)) (lf 1827023) (lf 3309941)) (node (node (lf 26939175837705) (lf 6051198665889813790732) (lf 26939175837705) (lf 26939175837705)) (lf 12819243169) (lf 128108541542600) (lf 837748699420655632)) (node (node (lf 10551960982613777367054) (lf 936826793187835918) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 130305886871693) (lf 17114816699) (lf 12482723868)) (node (node (lf 33538124898341) (lf 8707628904894762926116) (lf 33538124898341) (lf 33538124898341)) (lf 9003002017000365523092) (lf 3326251) (lf 112158239719468)))) (node (node (node (node (lf 77978150488493595035746308) (lf 13690830902) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 34637904994343) (lf 1062939679261163556) (lf 34637904994343) (lf 34637904994343)) (lf 6510288981) (lf 3260741)) (node (node (lf 11476770955) (lf 7674512142180183867400) (lf 11476770955) (lf 11476770955)) (node (lf 30239992635415) (lf 1044932977064640562) (lf 30239992635415) (lf 30239992635415)) (lf 1876163) (lf 1335320)) (node (node (lf 114910844559497) (lf 7010501415318493364236) (lf 114910844559497) (lf 114910844559497)) (lf 5302198343) (lf 15906676941) (lf 2953019416)) (node (node (lf 1351717) (lf 90170691387428) (lf 1351717) (lf 1351717)) (lf 8781650092566125265038) (lf 3252619) (lf 102265185058846))) (node (node (node (lf 1089541) (lf 116561655005256) (lf 1089541) (lf 1089541)) (node (lf 97318524510375) (lf 8560081975002093977638) (lf 97318524510375) (lf 97318524510375)) (lf 1810643) (lf 3375445)) (node (node (lf 918813498284261508) (lf 747672308961034248) (lf 918813498284261508) (lf 918813498284261508)) (lf 1126004372998078634) (lf 7852564517) (lf 102265520603180)) (node (node (lf 3691175943) (lf 8560054939110678544396) (lf 3691175943) (lf 3691175943)) (lf 128106595147913) (lf 1990771) (lf 442392)) (node (node (lf 1035923583015338118) (lf 1044928582776586282) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 114912858316945) (lf 3473689) (lf 13422362664))) (node (node (node (lf 13221798021) (lf 139652204838996) (lf 13221798021) (lf 13221798021)) (node (lf 105015105872015) (lf 7674638261661448142890) (lf 105015105872015) (lf 105015105872015)) (lf 6241755165) (lf 3514795)) (node (node (lf 6420178585566483398790) (lf 1071931485487333384) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 69823216672799) (lf 16040927463) (lf 1008918479804039244)) (node (node (lf 12550660251) (lf 1071933684510588940) (lf 12550660251) (lf 12550660251)) (lf 13893214411) (lf 17114783987) (lf 102258474057756)) (node (node (lf 90068884478223274941366282) (lf 1071964474192019524) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 1728659) (lf 3227941) (lf 442412))) (node (node (node (lf 40133852274697) (lf 116009483075620) (lf 40133852274697) (lf 40133852274697)) (node (lf 11879702673) (lf 8707718980185845383210) (lf 11879702673) (lf 11879702673)) (lf 12986944728738600517712) (lf 3506553)) (node (node (lf 10035389073414974177288) (lf 738678309214519308) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 1614019) (lf 1925227) (lf 79168461438992)) (node (node (lf 8191210140627843104910) (lf 765699907515662356) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 130306960629957) (lf 16779215068) (lf 14227767324)) (node (node (lf 59927477723179) (lf 7010555471708161441828) (lf 59927477723179) (lf 59927477723179)) (lf 581655) (lf 3195187) (lf 116556286296108)))) (node (node (node (node (lf 1335429) (lf 983094) (lf 1335429) (lf 1335429)) (node (lf 61027123601455) (lf 8560145024297365651492) (lf 61027123601455) (lf 61027123601455)) (lf 8120967257) (lf 3408201)) (node (node (lf 13624270987) (lf 936836692550746120) (lf 13624270987) (lf 13624270987)) (node (lf 1531963) (lf 8707908135768241799218) (lf 1531963) (lf 1531963)) (lf 1892547) (lf 112163272884252)) (node (node (lf 7674638256168252850316) (lf 8707601870102859120652) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 13893165191) (lf 13503584176538450182190) (lf 10603446296)) (node (node (lf 10773348921001831055364) (lf 1062939682751217700) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 53331750412365) (lf 3547567) (lf 123155906297886))) (node (node (node (lf 4630618117) (lf 113263388508236) (lf 4630618117) (lf 4630618117)) (node (lf 105015240155303) (lf 8707664934791293583398) (lf 105015240155303) (lf 105015240155303)) (lf 2056403) (lf 3539285)) (node (node (lf 1171471) (lf 7674611221371986198536) (lf 1171471) (lf 1171471)) (lf 33539064438813) (lf 15638241477) (lf 13087653934)) (node (node (lf 10330573011789929414664) (lf 7010555458514021908492) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 128106595131529) (lf 66528306045013) (lf 13690830872)) (node (node (lf 22542605918217) (lf 96767761154096) (lf 22542605918217) (lf 22542605918217)) (lf 123709085556937) (lf 3391773) (lf 13825065000))) (node (node (node (lf 4764852231) (lf 936823494854443016) (lf 4764852231) (lf 4764852231)) (node (lf 8781505959783715651750) (lf 801734196187250730) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 14832804045) (lf 3244397)) (node (node (lf 7600842271574514024582) (lf 8560172030501967134728) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 17114325179) (lf 16577847527) (lf 1008922877850550356)) (node (node (lf 10478020865789331144716) (lf 666610814203101198) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 59928820162629) (lf 2056315) (lf 116553870049308)) (node (node (lf 1053944579064422562) (lf 747687702123823140) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 102762974726248130400632900) (lf 3211559) (lf 12482723884))) (node (node (node (lf 79174032212100) (lf 116009885728810) (lf 79174032212100) (lf 79174032212100)) (node (lf 11289920815357227327522) (lf 936845484885508144) (lf 11289920815357227327522) (lf 11289920815357227327522)) (lf 1013431976714698912) (lf 3359103)) (node (node (lf 88520417992845) (lf 87970325954572) (lf 88520417992845) (lf 88520417992845)) (lf 46734412161093) (lf 7181262891) (lf 7600842263873569800208)) (node (node (lf 123705863954577) (lf 8560027921910960783380) (lf 123705863954577) (lf 123705863954577)) (lf 8117504253868195217548) (lf 2089087) (lf 139646433427484)) (node (node (lf 59926672416805) (lf 8707655926492527198244) (lf 59926672416805) (lf 59926672416805)) (lf 1827033) (lf 3408183) (lf 11677384750)))) (node (node (node (node (lf 1335431) (lf 113262180548666) (lf 1335431) (lf 1335431)) (node (lf 61026049810471) (lf 8560226089090658467876) (lf 61026049810471) (lf 61026049810471)) (lf 8120901657) (lf 3391821)) (node (node (lf 24740957921293) (lf 6272631650169745866760) (lf 24740957921293) (lf 24740957921293)) (node (lf 33539064422427) (lf 1098982770468175932) (lf 33539064422427) (lf 33539064422427)) (lf 1925283) (lf 107212987351070)) (node (node (lf 1220629) (lf 747674507984289804) (lf 1220629) (lf 1220629)) (lf 44535120437257) (lf 140203773452463) (lf 3624239128)) (node (node (lf 30239724216359) (lf 936839992696242214) (lf 30239724216359) (lf 30239724216359)) (lf 53331750412305) (lf 3244303) (lf 11677319208))) (node (node (node (lf 9463472261) (lf 139651667968076) (lf 9463472261) (lf 9463472261)) (node (lf 131404458762415) (lf 1044926379994873894) (lf 131404458762415) (lf 131404458762415)) (lf 2056347) (lf 3473751)) (node (node (lf 43433863667727) (lf 7674638242969750470664) (lf 43433863667727) (lf 43433863667727)) (lf 34638576148527) (lf 15906676901) (lf 123158389325878)) (node (node (lf 1261056275853246472) (lf 9002803818478277361676) (lf 1261056275853246472) (lf 1261056275853246472)) (lf 8560262142083443769540) (lf 1675405039932047444) (lf 15033171992)) (node (node (lf 57727112241161) (lf 104464342564924) (lf 57727112241161) (lf 57727112241161)) (lf 1008921229322191048) (lf 3359007) (lf 983080))) (node (node (node (lf 11208302727) (lf 950340894631034892) (lf 11208302727) (lf 11208302727)) (node (lf 8781505959233624260750) (lf 855777391849996330) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 778319) (lf 3285391)) (node (node (lf 44531361898509) (lf 9002947931467330224136) (lf 44531361898509) (lf 44531361898509)) (lf 105015911243935) (lf 1908841) (lf 1144037463741677664)) (node (node (lf 10478164998020038557708) (lf 747675607495917582) (lf 10478164998020038557708) (lf 10478164998020038557708)) (lf 100344237589254090412032012) (lf 2056427) (lf 1144009971319816220)) (node (node (lf 26941055131685) (lf 765702100633337892) (lf 26941055131685) (lf 26941055131685)) (lf 9003002018649834406084) (lf 3162411) (lf 13422362668))) (node (node (node (lf 109960827576454) (lf 130856044576828) (lf 109960827576454) (lf 109960827576454)) (node (lf 1466517) (lf 1098975073886765104) (lf 1466517) (lf 1466517)) (lf 942181) (lf 3277185)) (node (node (lf 114909770817679) (lf 1062937482385784844) (lf 114909770817679) (lf 114909770817679)) (lf 97926681115943859833552900) (lf 16846282987) (lf 102264245534736)) (node (node (lf 303139) (lf 765693304540315668) (lf 303139) (lf 303139)) (lf 100949364644900102929465414) (lf 140204578824383) (lf 10603528222)) (node (node (lf 33538124849165) (lf 7674647265562168016932) (lf 33538124849165) (lf 33538124849165)) (lf 1728711) (lf 3178813) (lf 113261375242286))))) (node (node (node (node (node (lf 90119) (lf 1144009971320422446) (lf 90119) (lf 90119)) (node (lf 26941189349415) (lf 882795691481989156) (lf 26941189349415) (lf 26941189349415)) (lf 2023575) (lf 3547567)) (node (node (lf 2885804043) (lf 7674476113383164837896) (lf 2885804043) (lf 2885804043)) (node (lf 2007189) (lf 8560226095687728234544) (lf 2007189) (lf 2007189)) (lf 1892581) (lf 13086556184)) (node (node (lf 114909770817677) (lf 6493992581253686394892) (lf 114909770817677) (lf 114909770817677)) (lf 8412670170696942895236) (lf 1639370194860933164) (lf 123154966773776)) (node (node (lf 1368227) (lf 747687708834709540) (lf 1368227) (lf 1368227)) (lf 8781650092566125297862) (lf 8523817057) (lf 95668115193886))) (node (node (node (lf 1335443) (lf 139650460008506) (lf 1335443) (lf 1335443)) (node (lf 61027123585063) (lf 8560054953404329705510) (lf 61027123585063) (lf 61027123585063)) (lf 680011) (lf 3457359)) (node (node (lf 81000834017453136196747268) (lf 8560027915313891016712) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 105015911276699) (lf 1099005860212703292) (lf 105015911276699) (lf 105015911276699)) (lf 7315693637) (lf 116561319460904)) (node (node (lf 2080579607) (lf 7010528436916257636364) (lf 2080579607) (lf 2080579607)) (lf 99135754527527676485877768) (lf 1076488969238724782) (lf 8053424152)) (node (node (lf 88859811120685952352403462) (lf 93469226270762) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 12396576851988690042896) (lf 3375385) (lf 12482723880))) (node (node (node (lf 11074117765) (lf 123159530176596) (lf 11074117765) (lf 11074117765)) (node (lf 105015105904783) (lf 6567833617236861780010) (lf 105015105904783) (lf 105015105904783)) (lf 6510321693) (lf 3375457)) (node (node (lf 113811198713999) (lf 936823494652952584) (lf 113811198713999) (lf 113811198713999)) (lf 69823216705567) (lf 7449944167) (lf 13087752250)) (node (node (lf 3959660571) (lf 936825693676208140) (lf 3959660571) (lf 3959660571)) (lf 8560262142083443753096) (lf 8523817079) (lf 8053391388)) (node (node (lf 32438747504683) (lf 130852622024764) (lf 32438747504683) (lf 32438747504683)) (lf 696403) (lf 3522847) (lf 109955995058220))) (node (node (node (lf 13745036271623) (lf 127554087092307) (lf 13745036271623) (lf 13745036271623)) (node (lf 11215841098488869093392) (lf 1071950177185005610) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 2089183) (lf 3252619)) (node (node (lf 44531361882121) (lf 6272559594774731063308) (lf 44531361882121) (lf 44531361882121)) (lf 1450145) (lf 128108541542600) (lf 9663905808)) (node (node (lf 86441664369572064459407374) (lf 1044913185855340558) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 130306155323589) (lf 16443613405) (lf 13422362652)) (node (node (lf 24741897609229) (lf 9002776810074652622884) (lf 24741897609229) (lf 24741897609229)) (lf 729159) (lf 3211569) (lf 113257751363628)))) (node (node (node (node (lf 1106053) (lf 13825065014) (lf 1106053) (lf 1106053)) (node (lf 26941189316623) (lf 1071946878650122276) (lf 26941189316623) (lf 26941189316623)) (lf 5973385289) (lf 3293509)) (node (node (lf 13624254603) (lf 738678308946083848) (lf 13624254603) (lf 13624254603)) (node (lf 11437512784544503578646) (lf 8560145031993947045938) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 1876131) (lf 1597464)) (node (node (lf 114910844690577) (lf 7231862344203410636812) (lf 114910844690577) (lf 114910844690577)) (lf 4899528711) (lf 130307833233612) (lf 229400)) (node (node (lf 10773096719422698307588) (lf 855774099891798052) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 8781650092016033906830) (lf 3318163) (lf 109961766567966))) (node (node (node (lf 2483101701) (lf 123158724870216) (lf 2483101701) (lf 2483101701)) (node (lf 105015240155307) (lf 801731997163995174) (lf 105015240155307) (lf 105015240155307)) (lf 1810635) (lf 3391829)) (node (node (lf 112159850864778) (lf 7674593206973476683784) (lf 112159850864778) (lf 112159850864778)) (lf 1126004372998078618) (lf 6778560549) (lf 107214866432044)) (node (node (lf 10671546515) (lf 8707628891700623392780) (lf 10671546515) (lf 10671546515)) (lf 128107132035269) (lf 7852679219) (lf 12482723864)) (node (node (lf 126455045701766) (lf 1062942981286101034) (lf 126455045701766) (lf 126455045701766)) (lf 123709085573321) (lf 3490073) (lf 109959216431144))) (node (node (node (lf 7231862348606289805445) (lf 139653010145376) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 131404458746023) (lf 8560081977201117233194) (lf 131404458746023) (lf 131404458746023)) (lf 15101305045) (lf 3539297)) (node (node (lf 7600770206283894702214) (lf 7674701293364533772296) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 11732696719070832541742) (lf 16577798375) (lf 13691805772)) (node (node (lf 12550627467) (lf 1098955282677465100) (lf 12550627467) (lf 12550627467)) (lf 15772262603) (lf 17114783975) (lf 109955994976284)) (node (node (lf 90068884532266470469812234) (lf 1044949473497514064) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (lf 1744981) (lf 3260709) (lf 8053506092))) (node (node (node (lf 40134926016521) (lf 122606552842276) (lf 40134926016521) (lf 40134926016521)) (node (lf 11879694480) (lf 8707664940288851722288) (lf 11879694480) (lf 11879694480)) (lf 1013431976714764496) (lf 3187075)) (node (node (lf 10035389090457605750796) (lf 747685508469276684) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 1630403) (lf 7449976939) (lf 837748699420786704)) (node (node (lf 8191210140627843072142) (lf 87970862825492) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 130305886822541) (lf 16779149532) (lf 15033171996)) (node (node (lf 59926403964941) (lf 7231916400593078714404) (lf 59926403964941) (lf 59926403964941)) (lf 974871) (lf 3227955) (lf 15033172012)))) (node (node (node (node (lf 1597573) (lf 17046683702) (lf 1597573) (lf 1597573)) (node (lf 61026184060943) (lf 8707718976887310499876) (lf 61026184060943) (lf 61026184060943)) (lf 6510288921) (lf 3424585)) (node (node (lf 11476885643) (lf 1044923083607834632) (lf 11476885643) (lf 11476885643)) (node (lf 34638710399027) (lf 1044939574134423612) (lf 34638710399027) (lf 34638710399027)) (lf 1892515) (lf 123158389325852)) (node (node (lf 7674638256168252850312) (lf 9002749775282748817420) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1646665) (lf 140203773485263) (lf 86869471903768)) (node (node (lf 10773348923200854310916) (lf 1098968479770247204) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 44535523155985) (lf 3293449) (lf 10604183582))) (node (node (node (lf 2483200005) (lf 116561923440716) (lf 2483200005) (lf 2483200005)) (node (lf 97318524477583) (lf 855775192826740774) (lf 97318524477583) (lf 97318524477583)) (lf 1728667) (lf 3359063)) (node (node (lf 25840603766799) (lf 8560054936911655288840) (lf 25840603766799) (lf 25840603766799)) (lf 173726931304492) (lf 15638241445) (lf 102265520603190)) (node (node (lf 1261056275853262868) (lf 7231916387398939181068) (lf 1261056275853262868) (lf 1261056275853262868)) (lf 128107668971721) (lf 1675405039932162148) (lf 13825064984)) (node (node (lf 57727112241189) (lf 1044931881311469616) (lf 57727112241189) (lf 57727112241189)) (lf 114912724066449) (lf 3440925) (lf 14227767336))) (node (node (node (lf 2617434119) (lf 950373879711924232) (lf 2617434119) (lf 2617434119)) (node (lf 8781442908838841073806) (lf 7010564482205951082538) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 1810645) (lf 3342701)) (node (node (lf 1187857) (lf 8560226073697495678984) (lf 1187857) (lf 1187857)) (lf 12819226783) (lf 16040911015) (lf 14228676692)) (node (node (lf 10478164980977407000588) (lf 738678309348737038) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 44535388872717) (lf 8523833403) (lf 360476)) (node (node (lf 1053937981793255562) (lf 8560036937906308562980) (lf 1053937981793255562) (lf 1053937981793255562)) (lf 102762089264516544363790356) (lf 3227943) (lf 102262634922028))) (node (node (node (lf 900799099506311300) (lf 116010288382000) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11289920815357025861650) (lf 1044931877553012784) (lf 11289920815357025861650) (lf 11289920815357025861650)) (lf 1013431976446263456) (lf 3383707)) (node (node (lf 97316511015053) (lf 855771899526365196) (lf 97316511015053) (lf 97316511015053)) (lf 46734143692805) (lf 16040960235) (lf 95667175669776)) (node (node (lf 15100813471) (lf 6567788569145960087572) (lf 15100813471) (lf 15100813471)) (lf 8707854109071898132620) (lf 8523833455) (lf 900806791724859422)) (node (node (lf 33538393350157) (lf 9002803831672416895012) (lf 33538393350157) (lf 33538393350157)) (lf 1777863) (lf 3424567) (lf 102266258800686)))) (node (node (node (node (lf 1597575) (lf 116560715481146) (lf 1597575) (lf 1597575)) (node (lf 34637770743823) (lf 9003056033251550101540) (lf 34637770743823) (lf 34637770743823)) (lf 15101272277) (lf 3440973)) (node (node (lf 42333143965709) (lf 6493992579054663139336) (lf 42333143965709) (lf 42333143965709)) (node (lf 67624059232299) (lf 1044942872669356092) (lf 67624059232299) (lf 67624059232299)) (lf 8929278100447367282850) (lf 13087522846)) (node (node (lf 46731190542357) (lf 8707610877302113878028) (lf 46731190542357) (lf 46731190542357)) (lf 57729259970569) (lf 131407143362735) (lf 109955994976280)) (node (node (lf 30239724199943) (lf 1044926383753330726) (lf 30239724199943) (lf 30239724199943)) (lf 53331750395977) (lf 3375377) (lf 95665565057064))) (node (node (node (lf 10000343173) (lf 116562057658446) (lf 10000343173) (lf 10000343173)) (node (lf 131403519221903) (lf 1062940778772791334) (lf 131403519221903) (lf 131403519221903)) (lf 9224371956932425629850) (lf 3539287)) (node (node (lf 81605370723237347941498886) (lf 8560081958509419560968) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 34638576148511) (lf 16443547845) (lf 442403)) (node (node (lf 1269787) (lf 801717703512834060) (lf 1269787) (lf 1269787)) (lf 7969930299079227113608) (lf 2007283) (lf 983064)) (node (node (lf 26940786647049) (lf 107762877497404) (lf 26940786647049) (lf 26940786647049)) (lf 941365585509941392) (lf 3408159) (lf 17046683688))) (node (node (node (lf 11208351879) (lf 950352989259120652) (lf 11208351879) (lf 11208351879)) (node (lf 26941189365801) (lf 882798990016872490) (lf 26941189365801) (lf 26941189365801)) (lf 1040479) (lf 3342703)) (node (node (lf 26939175854089) (lf 720654015100207116) (lf 26939175854089) (lf 26939175854089)) (lf 1144019321196232862) (lf 66527500509225) (lf 1597560)) (node (node (lf 10551960965571011592206) (lf 765690006005432334) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 100344827939109294114947084) (lf 2056379) (lf 442396)) (node (node (lf 33538393350187) (lf 7010528450110397169700) (lf 33538393350187) (lf 33538393350187)) (lf 8117540287063797563540) (lf 3195179) (lf 109959216431148))) (node (node (node (lf 109960827576452) (lf 6051162634893771505672) (lf 109960827576452) (lf 109960827576452)) (node (lf 2007219) (lf 8560145030894435418160) (lf 2007219) (lf 2007219)) (lf 876647) (lf 1008913528579162128)) (node (node (lf 88520417976457) (lf 1071944681640542220) (lf 88520417976457) (lf 88520417976457)) (lf 117111747322053) (lf 16040943787) (lf 109960827043856)) (node (node (lf 319523) (lf 792714902304587796) (lf 319523) (lf 319523)) (lf 100948774286038799349235726) (lf 1148555360443678942) (lf 86865042833438)) (node (node (lf 59927477723173) (lf 8560090981101837107236) (lf 59927477723173) (lf 59927477723173)) (lf 2023635) (lf 3244349) (lf 116559910174766))))))
set_option maxRecDepth 524288 in
private def p17350 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x29609088a504fe237425681b1052a05f40cb85cd0cce17fc582408195ca172202bc121114a09fc46e84ad03620a5402b818b02fa0294040814f0552053415388c7116a233c0f280a702a6065c2e4866f0bba0a740e488db010a021c443888b01ee08fc054800f0199054e09088a5005a00ec01988d31606221a053c21f0432099c445805f115d02962af81b08103015c0c58121114a215c42d82fb06a60db415288d3110e12bc01d8081014e02940a988c6814f048445281fd118d029609088a502fa029c0528598810302040428083116a222c27d83d18462075a0a9c153065709f444642fb8316048445282fb09f6231c1e881d7011a221c0fe8033118e06c414a8b1106550f4627d8057024222940be8205045a08cc11888af11b6222c26580530a1e128425d84b111a6235c01d81b7032a069457985c886e30794463432b8656235c1b2c4b10a1e1244271432b82422294252830982fa065a17dc05703620b8415842b981620a961b28371087d099e1028219035222ba0d8c18b0242229446381b103fa07940ff8887116a2364109c08d0b4906c602b818b0362084c1338278853f014c0d342678042004c44a81050151084e443827d111a231c0a98121114a05f413f88dd095a00dc0cb85cd0cce17fc15c41b184fa223413f88dd042606c42a888d6842714b409088a502fa12b401b81970b9e197433185368363124c24584e280af062c09088a502fa215c42d88bd00ae06cc0e088af11ae134c0d78019003601840d8827904fa09fc24584990a62223446e8b15006e12b40cb85d109ce191418b832b0c1e234c0edc2eb07a60bea0d8c8bd024222940be827d04fe223446388dd006e12b40f881970b9a199c2ff8b16814b199c2e6819680af22f402b81b1014a08140ed40a5831606a414a8121114a003c00c805f1116231c05285c90b9619bc33885dd0bce084c45a8209010e2c3a109c121114a07c415288cf0426099c06b80db0152221a14ec4f3155906c645e80570362076e09088a5118e07c458980a48363062c10281db003200840d8849304f1076e102818b03b606c400d805f04f2222c24c82091619076e102849109ae076c46d820b1169015e45e818b115e015c102820f15a20844106888b11b6233c04984ff054a076a02bc8bd00ae19bc2e488c7014b048445281f1014a09fc46e41a389720484452802d007600dc01988d3111a221c17683db061102960be84ad0321015e45788bd04e2062c09088a502fa174c2ee827d04fe223446388dd006e07c40c785cd0cce195458c80a5116a2c6c14f8299053a2c2c09088a502fa00dc0c785cf0cba198c256885910aa19940e6847f090613d40d181a50a6e14ec02b854907a20a3c21585f50ce61902332c121114a12b40be8007010a06944438481099214ec46b83d30962234c02486649617048445284ad117a07c458540a5824222940be88bd118e07c401b818f0b9a199c32a84ad014a13fc27d8506814b0484452817d117a231c0f88037031e17343338599163a221c0a980a51116024c0ec4b1d811a0762283c8d911b613bc28340a58106036c0524b19824222940be88bd03e2223401b818f0b9a199c2ff8b18963717742e981cb039211fc00381a496330a5415b4b17852a2c1258ac121114a07740ec88b49627172c33885e704d12c462e686670bfe0ada587c17d03ba0722586c1db11692c2e55a88d880c7018c0d7459d8946141a060c59d01812c260c085d30bba069400381cc960f13cc46d4aed8486017c5764b05856e231a123c17f040a068c0d2828b00a6233c123888a96070dbc0584b018cce1952332c3cf07a6234c176830986de0c222d8c42107c10db61b68363087d0486463828511ba163c0168047110e0134469804b111a0f4c25581530cca048408d85b08ccb14bc2d8c27b118116562ca85b08b1f0a142b9856a824314ec090858f0cc915ce0c284bd033115ae2b584310ae52bfe176830895fb133427142fd85d60bf429d8afb8c1a2be632e866295ef017c0d64af5835206ac00c849103b5164e2c9865695e719bc2e9458d8b1a175a578c4f103952bbe2ea86710bbd2bb60d6849103ad2bae08d827295d315e41674ae785da013426183048b4b13ec0ec458f8b1e1692572c66f0bb92b8e27d850e95c3175433885ec95bf199c3054add830a0134261819895b7199c2e64ad9895200dc0cb4ad78a0602640ec4ad589fe075a381c6770b7915a625d856881a70fc42e0866b0c750346068801901a51bfe37f8ad50e020e4c38146ff8dfe20a41cb882a95ab0e841cd8834812b0c84418409187ea0fcc0488095087d13ae275878e95a7198430c4ad1915e22f410388b489d71df426f879689d313ac24384e8959f06ec0d988a6959b118c1d5834d07110cce04680a886570ccc1958408868f14040eb4341868e0fdc1a04acb85da0f6c25f8308959319cc3174ac788960f5c0ab86318c622b1633585b69587111c0ab846d0b6a19cc3244ac186960d7255fc46506220d341d48388957b0c4455dc463075e0e2255cc5650b052ade23183b508a211ba295c4ff03b514a629584910a5119ee09d85c58b7a19dc2d342ad8b8a193433d42ab855a10f41554ab589e2141a559c26d033200440eb4ab18a1a127a557c14d02d5023e09581608117022c047843e955b060411082990395) (q (ReplayFast.packedGroup 6 0x12163308626890301b409d41538a8a054a23fc11f026d029e23180a688fb11a41698aae83930f240e444798c0e171a1f0c66b0bed0f7632583db8cd616aa1b8c55f0ad90dbe23382db02d610f42c0423b88b6052423686470cee049c161823a847b08f42de436d8ac6158424f4329804202c217dc22314f50aa61e483e0854f0bfc1ee429f875a0d341ba427587920f72139c159023616a2052c141024e02940b0407f8b8a04da03ec07d001e01fa134c5190a3a127a128c06d0649091e23385590b0108f633b8646847716f40b0419788260f1c0cb422f89f6075a10fc6770ce9074606c8156834f0ca40d1c62f034319cc30a419787b204dc0c9c62f0ce616a20c7c46705aa1602090c4cd0afd046e33985b4814f114c23940a582b2021e2de86770b650206186832480c7105c23640338076064a016c08d048a2b52005c4db09b21022003c18709b6018a002c121114a001c45e8033000e22f409088a5000a235c0e0802d0b9619c42f3820504d1001609088a502fa002c00284a1096a065c01d88d2800b001417d88ae8017231c0058b1080af19b4004c64d0b5d001600388bd024222940d9805711820014467828b001608140be802d0b9219bc2e985eb0342002413940538962138a01bc4b10a1d002e00288cf00ae068c4604007800a233c02b88c10346015c460803711ba14bc09088a5095a08140be8081116a001c4578239046e046c46d888b010e07442f086670b9a17bc32882770006002c0cb848503d2131c46c832b11ad001e04088b500ae230401b88dd0a5e04844528005119e08140be828b04ea17c432e85d90bc6014c445823f11b613cc265800680a7021c02980a503a1020602b88c1006e23742978121114a0014467820502fa08c41168233111622bc46d828b00a6132c13a8ae1034d00de00288cf040a015c4608121114a05f40c78037094211e425784a911a623640408231045a13ec44588af0a1e0a2c029836f034e221c46385d303fa0a5c33785fd056d02060c78037000a233c02b88c10242229445a82a1043e222c11b88af014e0a2c2f086670101029e00288cf00ae23041508205014d020623e817d0101087e002821f024222940c78037094a235c25488d9016a0cac12e421f831e00dc23c8005119e081402b88c1024222940be8233047208fc45a88af11160a841458053010e069c57781d0831f0014467820500ae230409088a502fa11fc08d88af0516063c46d8233047e22d444582a100a6069c2ea86710bbe029e05388c6831f015c4608005119e063c0d1c297118d063e1028121114a05f408d88af08fe015c4608005119e0a2c27988b50462222c02981a70baa19c42f6848304e9046e1168239160e22d201bc005119e015c4608037098a046c14588af0472236c263818e8237131408d88db047222bc264818f91ae12cc271411b89020014467820500ae230409088a502fa132c457822d046e22d444582a1010e07442f08667010317bc13a4037806e236408d808111b5046e00288cf040a015c4608121114a05f41198239047e22d4457888b031e0a2c02985e10b1a069a040c03711b20014467820500ae230409088a502fa046c33885df031e22d4118822d111622bc029828b0102069a0c7c17d054207a4578411b800a233c10286590af21452040c5d70af2199c32d8514806f068c00288cf040a015c4608121114a05f44638297006e079445a8231045a08cc44588af11b6014c14581a70bae199c3018ae8806f015c4608121114a00144678297040a05f40cb85c90cde174c2ee81cb06da22d4457823105160a7c4454007834e001c0e840058242229401b88b506e2001201bc037024222941178241117a06cc4574005806e0484452817d000a199c2f0823b117a06cc457824f049a0aa2002c05711820484452817d0b9a1944040818f046a08f445788db09e6132c00288dd043e046c46c400582fa14bc0028196843f0484452817d043d063e04085ef0b9a00dc09088a502fa22f40d988af049e093446d888b054e17943028657031e141a10fc28715b222320c7c05711820484452817d043e237429781970006063a10fc121114a05f408dc1a3032d02062f7805711820484452817d08fa0204446811b031f09dc14d88c68103048445284ad050e237201bc121114a05f401b88af046a0904127824d117a22d446d888b03ba0a9c2f086670b9a00b201bc8c7006e22d409088a503ca00dc45a8121114a00b404085c9111619bc128821f11b500160028484806f015c4608121114a08bc12488bd11b6132c12385d30cde1724016803383e2231a016c121114a05f40c78191005a00ec01b8033095212b4469888d110e236446e836f1595025e04b843e87a308bc27d81d4847708f45838121114a05f4102823b039a021c44540b3897215b2057c0af002202ca1b6c205045a029c45a432b89620bee26984e2843f13cc10f42a991b6222c153c4f30446021c0e64267846e134c57b408180a6086c0be82a7034a11e423f81910102099a153c17d0ba6175433786710b92177c0c8847b04cd0a762ac856c84cf021c10d81cc843f08742658b088393113c1f041b181260f420a9c4570ad9029e09088a503ca05f414e81c911b6021c11f888a814b11fc0d340578242229402b88d9014a07fc46340a58242229405280370655) (ReplayFast.packedGroup 6 0x1e1611e8ad48de71bcc57487ee8eff19342e046f38eae1c8408f844b0fde1fcc2ac87cd025219440cb85a907b614cc08d8ac90c960f5c236856d08b21f8c1d183570de2055c0b981410f0118d62e288d28b9b156416a85cd06e116ee2ac82e30926091c2b6856f0a1612e424c41d1824e0504209811f0896221c1ec862d0c6a1c0c2dd81d102bd19d629986668c23047c229844b02ee18443bf8785025219d2308c413023e114c2258179024e1bcc3e587d10c2215643e3806d0a5a221a3e5c127023e112c32881970b4e14cc381837111a60a743ec46f3823e112c3798675832e15642964611824e050421183e50c220ebc0ab87cb017219d2308c5b108a2181c1f287c707220eac03687cb061a2252006c2f90c22003231dc0930c752bb6258856a8e531ca42c3872695d702340eb4ae98b0e1fc2570c4ad0b4d2b6602e85f095af0bc421f40bd817a057a56ac44308d92b4629983708927156417184930b052b3e16480b702c92b2e16181628b9b15bc25c82470b9a160a563c2ad1149233e05c88cf07012b1605c80ec958702e40af48a582922292390cac30e42105c3f44ac38826103439143dd80d60f7255cc51b0a2e127a047c141011d2ade0a081608ce71124560867307a92abe2d98703045e235e46b815e955b022405449cf86220e1a1bec14102b10dde186837c860f0c1c25d8376933b03d41c44991847a11b2261c4c315fd236e4e7899d036e264246cc3d71592192423648d787da0dfa469c2bf0292185a467c42902bd2306229885a917b046c0ab413380da04ca45ac55f0add0c961e4806d05e60c941f68062915f100c1c743f1813e0fc20d3c2f50892069c1eb48a5858e178a182c0490609225609380b9026a17de1ed85f6911b0224056488b880e05aa443c66107b1216e211846e90ab106c29983c905e621541924859890a170a1b9c37300920c1a1f8c44d023618740ab842906b90c9e1f88ad3064d215e01f80768bef170431285f690ab0fb409d46ed807a02b400c80768cfb04a409d46798c8a01da33bc049016119d6043815e87df0fbc09a46738c4218ca0d1c44905ea068c1eb4671883e029a097c12f005519be25f83048cdb0d341c3466b88a611c2334c42906fd199e282856a8ccb15642c14659889a047c32c466388460f92330c1930269197e227841f07c9197627f81d88cb715642bf437d86960df2307c4470c1d196617a83d70c6a165423f465788a20f92328c12908fd19361ed847e8c8b00fc02183de8bef11742fb464389ee143a052c46101490bf625582fc8c830f1c563463f88b62b0a2d5c54b0b5508ee20b823a806712bc019463d83122bd231dc18915d90f460c483d08c7306e4567463783062baa13bc17d15b1058e2308162839b060c13b41a582fe06920c0c1810399073e0c081ce839706040e542f985d60be20c8c17d03210dfe22e837e87b30f1c1ec43d5878e0f520b3c46102cd057e230815e82cb11840b2457b88be15ea1c1c45d07050df622e837c870311741c0419582fa06522c5c6670b15182633886088c43198431045a18cc2168230cc66b0c31189e33986268c3b19cc30e45fb8cee17ea302c6050cbd184630286108b2f19142cb462f8cba19f2215c6430855189e320842a87e318f41f846238c7e0fc230cc63b07e1164631c83f0801b1644006458b8b16003230bc12b02c311840b0460f882e11b622d846c854f108422a82a68243119c09041b1831206c2295c18715ed00b60c4802c868f06241a3447588ce2ae2239c1890a550c0e1768302860f0bb41834199830a06620d7c187035d074e0c481d288e3118c23a446f88c611ca232c46308e10f96231846e835b061c0d641ab830e06aa0d4c18703510f261e483e487bf0f241ef43e387920f8a182c2ed06090e26232838888ef118c23b41d5831207520ecc18903b1075e0c481d6871711941c5438788ca0e1a1c6c46507190e3e232838e8aff119c2bf458388ce160a13cc18b04f105be234816e82d311a40b4416b88d205aa0b6c46902d9160623385808b0b119c2c242138312084a133c18704cd182e0c48ad68c0f108c55b417188d205c22fbc15f08520dfa2fac31107620d121eec12900c7105c22d813b07ba018a2f9c34d06ed17c601e80748bdf04a414941218a9e04822f6cb010c1517ae30c86610b5a04ca2f3c62f0ce616a409941a1861a2b0419281a10c39068e0d18322899313242a945e588a20eac1b945e388c2049c0b045e18e4a047c3f545df823a04ca2eec55d0ab6127a2ecc66b0c2d16ee30385ba8baf199c2f743d7878e0f5a2eac44b0ba7047c0cb406f80de03c22e6c4f70931172e26f87dc8b930c34193451d889a14722e3c4bd0ad516f62e083e1052516d6035813a8b631bb404f87c8811f1184166808e8b5f1184164808e8b472b4c2d643e98c0e168a117c6770c4504f60c4822e826704f41f481328b570b2c29b42a787920a9a2d2c09f072e03ba2ccc4df083201bc186839b064d16361e484570a8a16c223fc41308fd14de0ce82928a6304d4226809f0b562b140ab452d8a6615b228ec09f02ad141e2d9815a89eb112c08f8127032d139e2188433055d136e1c280d089932b2433444c7878e0bd41ea44ad8cee17ca254c5190931129633b863707e112662a6854f093d124e2b6856f09ee12e4287448b8cf2))) (q (q (ReplayFast.packedGroup 6 0x278c30182130bae139c31b856d050e25d2042c1b303e207740f986a10d46298c4a485bb09ce084a000c2470a9e15642c18085030213dc000815d051a014c54b8a7f03e228520aec085030200042ac858309ee09c4123854f09260a6c0ae8482853712cc25e829a800315642c184f702a609c40e68493064212cc25e84bb000229aa190c2470ab2160c27b82710556153c2a6850f0642014c58343218d5a1abc5584181810a09c4123854f0ab2160c2b7856b08ae139c2a181cf064207340c0826d16061e6c58387c5033a1f02190c2470ab2160c138856f09ce15ac2a181cf0a9e0c84241cb0303320a6a190c4af048e153c0238b03053729ac50a81e5152d073e0c484ff161607620c0c5590ade1164057856b0a8609c42738457010a091c2a785830302073450084831402137414d84e314d5073630882e883030214123854f16062a5a042c2710ab2160c0e683210ade15ac22c84e71402073c05784af0ace2a6452e8943094613c404285b1156a194c5728181033a1e6a2b3c0af0ace120e24189268acf137414d82850f3606dc4ef44dd8dde1d3404f87d2895f12bc26e8a6d03d6254226ec1ed0406249a257ca9914ba07bc4a141cf8ab2160c0e68271064215bc2738a010ad612bc0e78285142e28140f689de895f1e6c0db8285140a277c241c29b0fa90c8619085590b06073427b8247051a1e6c0db82e7131d0c8613885590b06073427b84930556091c241832104da0a3450289df03d60a6c48682470a9e15342ac85830d8e1b1455880ae864315642c18271039a13dc249848305561374123854f07f2149c257828d140a277c0f5829b121a040408485f51146284c1908818895f09bc0e644938466170c5004483839a0b9c4d481e51379007600e801f0931073e0e78a5d03ce250c08289bc839f07f40f28927020a26a20e6c2470ab20ba4241858309ee0a342a7854d039e0732146c4bd02ba06620e6c2e9048e153c2a685590b0607343cd84af0926159c3a38551051912be35486ab1561120e2b7856b08ae0a14308847b88f6120c50b81f91409120e0f881f5153111ee4f68a8103fe29c20e7c1cf037a06ec0e688bb061301042b941cf89ee09c43cd81cf0ada1164273850f097a0a3423d8309140a0ad43d3447b94e2154415a87a8861307c40ee81f314ba084c4a1428d95062a740f88a18839f13dc29985430a8a143c0e78ab10d0a1a942e986a0839f1a9c3518687051a17520e6c1b7037627b2000c0011429000e14d82a1146d000654b8aab095e0a6c15b80030bfe17f456d8ae5061200040e74003890611ec14d82b70bfe2b6c2eb830900060732586c2850ad52c2e012849896131d143d387a10f3a1edc3be8719057a01fa2d8c5b10e952c1e58382a1052e298a583ca97053629aa582c24503551e16206878485730ba442481730116054415c46fb87560f92372c6e50146027437d4b038966138a537c11f08511d8e47881e511d91b9637280a10ec5291e10089dc8ad3071c52e8925144603dc112895e8a83115c2a0856904e9280611989e989fe07524e9c1bd13a525064f48a0103d2079c4a04a01940207bc48449e994b6276c10089228fb31f644f48a6f03ba28024f4c1e303d227a23ecca5b148e07d44ed47d783661e6a3c1c7d70f9e1f643c1461989ee0a940548151084b05bc23780c50a4d057600a8017093105560aa842502b90126024888c852302340554183809601341ef417f82fe060c14845c385560abc0a781d6884f170c24285c108c202e41868619084e0dfa45ec8bd0b7d19460a6817a886310c421982b08c3f115c154460988ae0a722cdc04500920f7a2c0c4990b0915961b684a98b0212a42c1418f8aca063a22dc17305a60ba21bcc2f5061a110c30f40bf85a605341574083829a05b202ac64b0c1d00d6094854908860f1c20b845b023e19440a0807f0b4e16a41ed82c90e06129408d8ac90c96057c0ab83d715aa0de402a8083006a037418c8357017e0be4304859a95a311641b84ab189ee2ac233ac45915a110a6206844b0746027c236863f0c9210a430e8ac906be19d41ec4b01870a0f0257bc5870e8104c621c8582825f04c40974af5876619aa579c0c302d90ee622883b880ff047c209814100fd2bc61d9847095df11f41fd80a695db15242a3876088df0b5c061816e86df222c23783f907f60dba445c43308620b6c44582db0b01187e56086730c3e2ba62ec83238aa20c8a23bc423077611da193c45d061a0c9a264c41109920f622e9c44b0252174a52bc1410bc50ee61dc84708c2f1074036867c80ff04ac03f861694a70af40e38a5693770fec23748499092294c4dd8a4903fa2482529c1dd03e607c449249bb83ca079c4994849909227ac48381eb13b12126424890503ee277244ac1dd03ea07c4532488783ca07a453c484983c2077c48547e394fa24f40f58a528fb30afc4dd47d1824e01fc2f14717825604a438b44cf89a2133c204473b88860f62398c7d10e76105420e84190e611f462068413081e1cc239dc73b082e21222eec5dd096712cc57647cb825204da379c2f507ad18463f587250de618443ab477f824e1dfc45246f184e604d2308c413023e05dc0bc844b0de21e040a0812703a214cc22983710faa184445285bf0b82046c1ed8157026a027c03687e30c0e1f72379c6f30e49) (ReplayFast.packedGroup 6 0x1e0c144829b0302072c501855113fd072e0e581c3036e22aa0e5ca33036a230a0c0c03f00f50576001801d005e156412383f909660004201858302ba150c2b6856b08a612f425d826f0a420f043cd833d0dfe28c454981b713f905760ae8003003a00bc2ac824707f212cc2a684030b06150c2b6856b08a610c425e82790036004c137879b05ce148403a83c1068a1bfc46d415d8ab2160c119826e805f00742448003048e153c2a684030ab2160c0c08ab1097215b4217802f02ba02ba0cac195039629540fe8922839707940f3893e832b276c4fc81eb1211043e20183f9021d00be2ac8181097215b424484b3048e0fe425e84bb039e10c42208433085e12842a78403080e160c2ba829704da149c017810f87620cf2017c26d056e0e441c2810f021a05c4017819503ca072a0cac8ed03d62632017c989032a08ec0178a6303fa24b2017c02f09d508ee53481fd1261065645981fd110100be01781c30f4e06542e7862f0aa216243cf823b0e350ade1c480fb012b0adc1438483092607f44598a69012a298a249c881125a0254498448393c6279c04a889c856f0a2c15b81eb03ca244c43f8095122d0ade15b8a111416025445042b783ce220c4a78949012b154404a428b851628240f38946852f091c2ac83f9030212f425c856d091212cc25d81cf08a6100c2c1826f0a420f0419e86ff05ce0a1c4e0828b83d60794488428794c224ac0fe89e0839f15642b6842f048e153c2018583046606c40eb8527011a0e24137810f021a073c0e5427792d625744aa8963036e15441e987b88397266c4de898d12b2270c0e589c8839f073c0fe89871326263c4ab888f044a06f43cf8551132d073e48088ed11de23dc47d88df039706dc0cdc225032315443cf41818a8615aa0aec26d059e149a00ec0030002091c2a7854d0806101c1fc85590b06126427684f709fe14642b7856b086210cc22b845308b2138c13f801c810b02140ae892503d2242a0aec1ef148d02164a58a0d03ce299203fc07f03d607f44f2407f925e079448a401d850a00745458a55151a27e45178219036e1e7200ec2850a66007403f8a8f14b228cc14c82190fed01fe03f80850946167432a8adb030209dc0ae828712ed06064fd829913b505760db8190810b2a4414c8a5a80ff0adc2fe860115ca164c2ce8a91146a296c10c81ca803b2504190810101ee04241a2817100fe2c240c0801d09be0ad43b3407f94b207b454a401d904a205452988028007091c2ac8583000612240424003848e12642ac82470b06153c14b8559048e0fe42a0854f0b060ba458281af001e00642dd84590162000c14285c6800721240e64001848e153c2ac8583033613dc145828d00022c140d780850356003c00c850d047202c44244001848e15642c1819b09ee0a340a982710002000c000855904e206240a984e702ba17342b685330d1e1a642e986d6800707640e780110042150c0918288800315642c182470a9e066c02984f7051a000c145800104e20aac00e807f0926120c412449380061e9a241c52109ee153c2a6840307f2156426f88190d8e1b1424c8ab10a8612ec2b68343067a114c1e0810304da212203fca3d13ae0794513401d84e20aac00186c704e20aac2ac8583048e153c0cd84f7051a000c1458153080600742b684590a4e01fc190c0af04de212203fc42f05420b9c445881f0eca20243c687f70e5e0b2403f42cf81ee04241c442a185d22124083899c803b09c415585590b06091c0cd84f70006150c3628498800715642c1819b09ee0004123854f052a0a8400e81cf035e000a150c2950ab2160c0cd84f70002054c13882470a9e150c25e8289053606bc00181d900220084091429b801e006c091428b8ab2160c0cd84f70002054c13882470a9e0734249828b00060a5e11c81aa851709c42ac8583033613dc0a981cd09260aac3ea419b8ab209c42b784e703361f542ac856f048e160c000856b04e2139c2a181cf052d066e2ac856f08b2091c2c18153000215ac229827109ce150c0cd81cf05161b9414bc08500050a2e2ac856f08b2091c2c18153000215ac229827109ce150c0cd80af039e021448f891903da24720cdc1cf0a66153c2a6840307f2021400187d509c6060640d881f0eca1b1c3628825104610440518ab9103a0e541bc867310320bcc1a1833d021a042c17440038006289414b8a22810b153c0d581af0a320072000c55904e2091c2c18001010a15bc2b5845308b2139c2a181cf0516153c0c085170a32066c05783c110120a8414b8a6514c224941ac880c83370a2c27188090516066c1508297160e1e843e6880d0fea1d7c0dd80a30ad229220c0c28b0a9e0a6c1508297050a27742718181160d0a6e35b86b909310216123854f00a6091c2ac858309ee0a34000828b04e2021424982ab05362c1c404429b85162024150829713ba06060db87a0810b0004145808502ba202412385590b06000427b828d052e0604106c1b7037627aa0aec55902a609c415782ab09ce05340c4815c8303000414587a0810b15640a981cd048e160c27b828d00020a2c138808513e629dc0fe81e51272293c1098189055e139c0a6815d8ada173434e85330d761a2427a8692810b15640a981cd05d2091c2c184f7051a000414582710aea08340428a0b052e07dc0ef82cf1226)) (q (ReplayFast.packedGroup 6 0xe5c56044e1872e0dfa1ffc3ff0afd130e24385268393107c0e443af88460c441d7833e84a30e84128446188c20d2c05c83970ba2057c1f586270b7d125e1d783e4890b1214319442b890a10aa24ac07102751236246849509c1123e247849709c5013602684c28c730bd44e5430383020c0a090c121160518de19c84e8801706a40d58061001518c627d81d88c5f016403a46198822107439c46038982100a1fac3f5087d180627d81d48bff15642b745fd8126096a23ac2d508e90b0e16183bc8beb0e2c1c783110789179616c80008547071c15145d7801e004406645d1869602e40af885906fd173e4fa859d14a117363b384df0e89172e49e83d311d1171e5398a7d07a625fa2e1c059007a01e216ec2dd010505be0b6816f086626ea232c3b308ca0fdc1fd8389087605a22ddc4490de516c620e85b4834f103c0d341a3881e068a01fc03f00e916760ee88868b2f04ac5674593883a19f21bec44706f9133626680528b13135c582446f88a21bea013c4ff004d05f60b9846e806705f40194443881a110c46c436f82ee0dba2b4c55f02a5159e0a684690abe116421f41cd869607322a9c5870dc1153617682f10bc9146620f844f04e9126e178849b05de12541d98389018e14941c3428b887a15ba087c10f0a3218e44eb81bf11610a1e14582868a83047c475418d831a02140ff807e8a33043c45f89f3036a28b228bc2db000113f63c2816089e3133427e849e839f024c27f81ce89db023409e82d10425137600784bf803202b225cc33506e90356007801101a912be40288010947161c40144a1831212f427d8ab2893b023409e449982022b62249c49103ad120e023857288db02340e94425896e100e023819887cf134c0d543bd8292178a1cfc5970ba10e66248850e86f3135c0d7405780ae154a1a2c33900f10d0e26981ae867b017402c82568663134c02e81ae86431dcc3b785870ee10c6e26b81aa857308ac2bc8804856f161c42142ab80be06a2150c86f10f206cc438429b80ba06b214bc05d03510a3626981ac8513014426581a484f3024c23942778282111c0ab4247873a1ed211ec40d15a906c627d81b0844b0cc457341cf8496075a0cdc2d703350736186839906fd066e0b98af2832b00f4079888c832306444148399106906461ca839f1055062e1cb8ac482f70f64318851c81930f9c1f6846d047a058204ac93313d6080453c402f89f6008e25e850e800703fc08583748003008c2b58001000615642b78457003714cc00d40278466075a011c02308b20004001849b091a143a011c5590ada14cc000800302a6006e36b86c30d1e174c34c401588ae116457f400180361ac40c4818b055612740c28027002a008c2478001048e153c1ff84070ab2160c2338195005e15bc28782b9020a1862017c01500461164058401b831206140c5800100360654358401b802a008c05440038512150c2ac8289005e160c064801b05d216ec2298521048e153c00e8b03030205ec1de809504f2000c0c886ff015e2a1c5228a1d02ba1f5a0c8c2e9039a08ec0ae80ff011a02c40228191145a27cc5428a89130222fc54383d3036a0c743d54191833607c445389d7143625d450f81b90321066e51e8a9f154e261431c819187a61eda0bdc40307f205ea0c0c4bb097e15aa04ac01b05d203242dd84530ab2160c2908289005e091c2a78b0308060fe404a817b86860cf408583c0812b006c17480c90b76114c2ac85830a420a2401784a1003a060404a81730e6213ac0e5817b0ece20b4399880b006a20ba0bdc4df0e8a1eec3da87b70f62028c1cf8378812b1564144802f0b06032400d82e90b76114c29083bd0866091c2a78b0304f2101c0bd807d0a8605c412581cb015e02520c0c559051200bc2c180c900360ba42dd84530a420ef42198247003a09e40018407039606040b98171015e092c42441818e6205ec112810f01fe06040c881b7051a28a20c8c9ef120e27c41ab831b105106060e081bb120607dc4ea410f821e07040dd81c51135043e14b81c3036e22a2064c559051200bc2448583048e153c00d801d160609e417480030806101c0c085430ada15ac217843308a612ec29381cd019205cc150810f13d2075c0e78731055e0064008809304fa01ec0c8819b04ee1544112828d052f274c44f428d83fa06dc48d427793ee07f449e42258e8e1ecc3d187b90f5e1c6c38b8658833729f44b08a2914e21544112820d0f3d0646146819103e6070413b891d1286066c4a7419192b622844ea8a05142208940e28190851b07c40fb8903121e21fc48b81bb063e15443d740c982f60c840b880c903ad0a2612385590b06006c00e82790002126427b84ff0ad6073413f87d884f30a142b584f70519060600e801b030215642c181cf039a08ee11d8a631416077453b423b8476077c0f889e2847727cc0f28a4e839f13fc5754181803a006c174861102bb0574505894903e629da0aec15d127207c4489415d83fa07dc4f9401d8ab2054a00dc559003a00bc00d815c805f1164286856e8037000c00e802f0ab2160c12384070a9e12241fc85410c22109413685270f3612cc000854d0806150c2b6856b085e12f425d810f0396006c21881b1071204340e7401b8f36060413c801b002601ec0e7c897133e06d44c941cb8f36172c3f841818f36) (ReplayFast.packedGroup 6 0x343c481410e5a049c29986f901362044002880d089a027c02a851903920bcc08e83f10a3a16fc30a85a90b7202040af81350c42203c05a841b06ba09444058349157501563af8005101a1134073800d0f121cb409380631025001637c800d0f12039c04d88110e5a049c299875f054e202c20d8005026a04740e485df1026176402a40058df200343c480e70136204429982a70ebe050439681270b4e0f6c381864b1586057c307880f016a02dc4098acd07561fd40e4831510ae001204dc75f02821cb4093844b023e104c09a85a70b520f6c381811b1592192c56180690a3a0f5c307880f013620341798813069a05a622883ab06e9039e3af800d0f12050439681270a661be407381691022047c20981350b4e16a4381811b02be037403441698df214cc1c8830b0cbe204a073c75f02821cb4093806d01ce0384405815f0b7e046c034881106160a9c409880d0dca0722034c44b023e055a006c6f90e5a01a400640ef8b0e145c40b400d801a0e4439680ef1022104c3af811f089605a437c81cf1026114c0bb8470839f145c40b8391074a0e8c344880b101a032c1a689cf0fea144411e8809029a0b4c2af81ce847b1cb43af814702b2155c16285b30b6e087c1ed83ef0af5003637c8169001a204c0e680b50a6605dc1b7881708a61c6c1fd83711012155c2b6843d02d60aec16b87f5047a1bbc076423d8ebe167c2fd82a30f99073637c872d00d301ac3d040678e5a11fc3af400d8e5a03bc40884130ebe047c0b480b50df21b0435f823d0886193c25583e9039a19cc076863f00d201b40338143028a00320e6c75f0e5a1be40778a6f102103be0b480b50a661be438b8813039a032c3fa80ef06170e941d186fe81df1cb43af860f0c96193c2ec83db07d2177c406809f01de098c3d041cd8e5a204c299875f0df2203c34486c30c1e192c1ed83e3023a07344068133854e04ca0e6c72d0ebe183c32783e90c921874323822f013e0d2c2bf84e1039a03b4179830b10160194210833e87c71cb43af86890c1e192c1ed85d90c921874323822f101e14cc2ef880d0afe0734179880b08420f8a2efc5330e5a0a9c22a85de8e3705dc053471782ee19c2099c13310150946396830b0622202c20d8250810316e431085b70bb21cb43af857f101a0a9c405841b00da0e6c040457f889a027c2bf41698e2e14cc0bb8453014e0fec2b6843d02d11c5e37988128bbf202c03685df10a91bce28b86f28dff2034153880a8deb1bd41d2880a80df099403746fb85e604741f846f587461a2455f880c8de71b1440b46ef8ce61d7a372c11d0a391b162c3881487cb114c1f24673813a1f32326c141013e0e5c339455d8c0e2032078c09d01e10b7606182dc880319342db415988020562272c2c50a26155c2bd440582360df4200c2b50f990ff620083f7080a0ff4267832d09c912ee0a080b9060d025e30584fb012e07621b3c54508ae197c28c856b0ada12ec1b3855d0a1d1b0e1e082a70785059e21381668b3b1b0c44a859d14911b0e4f58a0d03c62772090c5590241188e0d8856a8b2b0c3420e86230b2a120235dc2d50001168e2a485a28d730b8c00042a3828e0ad415143df8c8a0f7a35bc1d705a20762295c24309a614aa29ec4ab0a791ac61aa831d05f114f61e981db15f614f229cc3d303b62bec29c43a786f60e9a357c109015d1026007819880c3001c0d780610811009e04680268d5b05042d146ab81c60dec37a40798032004403c46a9936a06cc4cd40858032004403a407f810a01fc10181ed12091a9e0808663807a0cca19bc33b00f901ce19b84e8806700c40198072832b00440cc40498092065419f43bb8776198a240c41b09011a16117870302821a12062c3b301890bf629782fc873f133c5814033873e00ca352c7bd0d471eec2c387be8127024c0e942bf829204ac15f816687db03944494095812a0fb22fec1d50bfa07620e7c1cf0561013e210804e8a0314040ec459780ba01ea04ac597012a07c40f9894a812b165c49d81fd0129165e0ff820103ea24ca1f6c59707da241c101809487db07e41f6459793ea24540fb8a0c88cb14040ea42c9874626442cb41758a920b22062c0c508ca05d42178433071210140b445038a06075a343c11f0fa1029608f80a48cf308bc381868688cb05d423245c3881a1cea2ddc40f0b7503ce07985c282f7112c0bd44278736109a32cc4130cb106861c981a0890b22bc2c24381817212141c04669800a0c5433c43ed83f6242a11fcabf047e0ea20b2c01f004a0bbc066838882c708bc38180b902ca058c1f686688d430f2c56b469d818e0eb4349c34d07151a261ce880e8d0f02e446783ed070519be0a4866e87530d341d489ce8d0b0d2c05c88d68cdf02dc56542ad855a059a1ecc11f07b10c1615483c908422b9a0f4c1e9134d06060c083048b7b18142ed43df87be19bc15445378a8a0722144c1b905110b2609582c90a6d168e09582c90b5e06742de459b8272168c2e444858c5211e40af4307824e19ec0af4059876e0bfc1ba402b80b200aa180c30706e9056e04e815a83070bd42428376809f0c04322859b0306013a1bbc39306ed19f641484df0f6119ce05c834b155e056a087c10f0e89150e26f87b6890b12142a1465585ea150e208844907a9127e2a1853f093d194e21184968aff)))) (q (q (q (ReplayFast.packedGroup 6 0xac40e5845a858b186c1af4045808a0ca40914055823e112c20c85eb0b92154402a421f843e15ea077c0b901dd0b0e226814108be0d2c1cb85d115860e041f585bf0aee189a154c0b907360c3409385f709010a9e27b84c30c8505860a0837d010e0582151c1290b5509de22282c884eb111c0a089910b5d09865748624843728a44b0821b1491068617a81a0849f093c18d42518282104c34341fd882e07a609485b4839709fc311413982721d5a0e4c1ab0636153c32d413982721c920c5c0250052054435041398272072c0c587e902a615640e4418b8272105c0e485590316054c2f041cb82720f3c39081cb02721e6c0f480010a2e0b643e187270e3a1c4c2a486ac83d31ca439141cb823e07240c5c0010a2e0aec0c5413983fa1e6c338825108a6029c42d847108160e440f487cf0fda1c9c3ef8129023e01c409c85a9159216ec3f283ab0396166c3f341e983fa114c42d82510ce21e6c0f484df0aa21f1c3ed85d30e3d07a60fe86710fd607f422984710722216c05382510f36098438e87c7034e01c43e483b900e607a2130c45308e20e4442d879b04c21f740d3872484c3114c42d87250fba029c229847100e615241e383910816216c3cd812900e20c9c13083b903b61f82130c79b00e207a20d3c071023e069a128c1fd0eb21e6c229885b0e9e137c2388391014e19c43aa8411078e1d2c2a4870d025201c4193875303b60eac03e80730ea20c0c17a88d4847b0e8c1ee41fd85c600043088367039107a603e889683b705e457841cf82920c1a052c44b01490736226864c83931fc43f785870fe5062e3c081410fa1057e29985d280f311742ca4039807201e40f6815f0a0a059c56e89be826300f40808aac807314140af8167026201e40f681e3136a129c212860313862724141896f007209ec4dc852f03160c5c2a88538831715440c5831f1126040403e418b807214f203cc15f0a0a262403c8317039226ac098818b050625b20c5c039031507260af8add131101e60af89890a0a01e44d68425026101e60af8989050601e4448815f13122b744d5831f006214144b6813103172b744d584a70c0626cc1e981db0c1a2be429d852f04f6269203cc079134607e44d3407982be262402085050262040403c405b80b601d20bdc019015101e603c80a8826304c447a88f103da23f20b3c989132a07b44c6415982b2057e0ff81e882b326bc0f289c4826b1c0405186e6826704cc4c481fd134d04ce0f581e7131904c609889af03d62712098c20303de269a078c3d300720bf2077c12b0a960b340b340e7861a0e6c1c1406784c203c2031c11f07ad0076396875f00c6047408f88110a6e00744094063800a018c409845302f20eec338847107722054405881107220ecc406880f061a068c26f87a080c7018c408801d8d8a007440b40638e5a105c3af844700ce16a41ed811b1592192c2e183d70c1e14cc031878904ee0d5c202880d15a22022031c0670b522b242e18533000a05cc031880906e20b4c22d814d02da188c21840638ebe111c03385a90236018a033c72d00ce049c3798788801b0b1415140058df200341c880050cbe204c37a83a507461a24405880d069a0c4417f842108aa0cfc1ba86451559001640880051029018e0a38158800b018c409872d000a1d7c37c81d101de1e2204dc44b07b1018e229800d0722018a040c5450a3101562f383d8801b00343af872d0df201540998081101e181c405806d013605dc25d878881371d7c002872d0df219c4408881508960f643198ad30b321e82040c4510756018e00286f90e5a1d7c32f8471102205dc0e8878880ab1d7c02a8809028e0034002872d0df2203404f80811022073404d85b30b721c0c2d080ed0e2e02d43c480630bc60b0c452880f05761fd440b8521016f04c4242409b8ebe051c04d851c8103047c209817a80ab0204006872d00aa1e24093813301ce19ec05b40e78df21cb403680e682671cb420d80e78c0e202a05bc00d0ebe1be4396800503a22044227841f0282049c561815f101e02d405b83ab157e2b3433487f481031d7c37c872d000a01543c481d110220504093800d101a0204405841b00da14c404dc11d0a6d020602a87890df220343af872d000a0744408800d089e107c0e68063092e203a031c09f0d0a167c0c54055801a00143af872d02ee11f409280550baa204202ac717001b0014396875f1026111c20b860f0c922b241ec8811001a203422a864b0bb21be403182a700aa202c08e832480c70014396875f1026111c20b860f0c922b241ec854510210156002872d0ebe204c22384170c1e192456483d910220034406864b07b604cc37c400d800a1cb43af8813088e105c307864915920f6440885450df21d7c04f835310260014396800d10160f1403689530dda2372006c0050e5a1d7c22384170c1e192456483d910221be4210845705521bec13a40058ebe1cb437c8533001a1e24093814101ce0014036880b00aa204c223860f0c8e1924381811b02be0364034815710220474210861e80ab1be4396800500da202c03280e7001a1e24299855d0ebe0504396809f00aa204408f84130c8201a417985b3075e1a1440740558ebe027c22681410e5a049c28c81c905e604741f8851d0b7e16e4040815f0c42203c05a835d06922af2002c0e70ebe) (ReplayFast.packedGroup 6 0xaba0e7c4390ad905d63b688470e7210b428b80010bca1e4c15d87ff024e2adc2e083e1109600740ba87b6838f07a457082a281cf1ce40e3845101ce11c41d583b90e0a181c0e7884b105a20fc426854708ba01b400e81290b2a01f44294005800a05ba0e7c5170879039e07381c70c0e20b2073c0e7038e05dc3c940e781ce0d340e781c708a205e4237870507ee102c56680b50e7201b409fc55f070604fc18341cf838e181c41681c702ee05e430380e707560d3423783f708162b3405a84410e721e4c382806d024e073c221881f055b05242ab82c70559110e2a3884a839f073c410444188b217942eb8aad0601039e0e381790e0a05dc39c883f05521e4a05dc4e50a2602ec07341c786a6071c4234295803a0a542e28616887b181c228847107720eac38287390f2620b4154883e838f071c3b644318f2619bc3ff4295803a234c3c9415b828e056a0e3c1c70bca10b20e3c431106e116421681390ffe0ad400082950802071c17189a6885b10b44264437871e006a219c09d027110c6216884d0d76207a216c58710950c2e424879a8567157c1b8843305650796185843103ca10b2218c431141110d61558297022102c600780190161085e533821712bd10c618581df13e110b653081dd14e9109e210842703ca07c44d144279316077c4c44421931a269c0ee89b483db167421081ed03be07e44f241ed93ea07b44ec44218b3a22540ff85ce83c7078c09c4213811a084c280856e8823250c49a81f112190c76224831c88031804232856e84070504093840100d107be3f181ef129e078453441ef83ee077c49841e383de078c20881e1040510460f18a6503ee24ba0f1c1f903f6078c492420f841e288a1e4c0410221008622b83c88027008400980a88337066c053440782a61eda202c14d05610e8e37583a30f610e1e3de80010d450ab61c383890a2202d4156857a829f075c14781d5029e10fa1ffc5e50d7607521ccc48707310fd622c837487e7006c29385650a4509a62b0856304d2160219fc33f09d10fc62138ac287b30f6445643ef838626321f5c4bd07d10f661ec8a3c87d3212409c43e38b3a04e21eec8b9037a29da1ecc1c313a90dce1d5834d06e617ca011c4f700450f5e12682aa879f181428a43cd886a0ffa1d7c04100e90e9e1d783a710d610d42168285090615c21d7c3af10e621d442f81f702710f2e07c862e85130844144433f896a0cfa1d3c3a7075f0b9c43243a790e621d40f88138805700f41e583cd011200aa1c1c3f307e90c5607083550629080e0ef894a83df0e0c0f7892103da24ca0f7c20303de29221c1c93b14a207ac53c4381890e1224292437f838e24a218ec40f098d0c5618a831d15be18ac1d3437d8b9624da1aec5050bfd0d2625f8856864b085c3554323883a1f2a091c6bb024508f6222823c80c7104c0314315894e1ac2002c1770009026e209809a85bb01042cb416585e20592164c49b00350a3e04c850284f3153400d416582ca006a02cc45500b1039e24580e6812b025409c42758bda1422050c0a1013a1da2138c24b04f1088e11189a104162662111c211040e26c20e8c2d104da0ba2014c8eb11d207c4472401b84ea1aec00d82230dbd006e014827508a60dc4338801a83370fe432d40298dbe00a42c382750d761b82014c2750abe00a436d845302f215b4040868f0d321a0429981d10dad00a601486c70dbe0c54164868b0d3e0c8c34b86d5023e1af4094814d0abe0b4c15782710a2e1b742a382dd08820bc41e585670d9a107436987cb0ba6169c2d48533095a187414782cb0d66066c33f839706490b26164869e862b0c5434f43298a9204a425243258da60d2c04f866706bd0c8e22b82dc862b1b7c2c38029062a145c36443158dbe161c17883cb0a2e1a6c348856703960b74368868308ae29bc36c431182f211da164c45305b909d601486c6817b049c0a080bc831705dc577402980521b7a0b3c1790ce101560bc83b880530a5436980550051048e233816680ab10542c386990dc2119c28b85e50ab21a7c35a801d031609d422c83950d9d00a636986db0d1e1a6414a82ed002e00a404084530592048c36b86e10efe1a7c0bb847110b60e4424686cb023e25c44b9831f00a90b2622984630591059e28b81668617298452681f113c1088e2a986da81030bb4040418d87260d2c186837706fe08a410b8223144101fe09c818d00fd0bfe093846085bb157c16e42fd80da221216ec469029a1a82164c36f02cf15640c5415982b2059a0e5c1730395056e15a815a851710cc14541d98bba15ba0a5c2e3000a0b5c16d84ae800b230400282d70ff1001616b82db100a0b741e382c902960b5c22f80050dee152c40184530e5611c409481d90ff60eac2ca87fc83b307643ad42dd8ce20b5c3ff42c985a60b5c3fb4253881e19842dd41d9828e106c17a809f023e19020a5c2d705b620140a582d7100205cc1dc84770ce2031422f81d905ae1c6c229840b08e20e4400e88030ffa1ffc3fc87fb0252152c1e3830d05ea16442528ac90c260c8c32a41d985ae1caa0a5c2d705b6052c2c388048297128c40340c3914206e44ea406182e611a406182dd033605f41368253086e052c1fd840700c2124426b81d904b1094e0b980c305ba066c136825304b6052c32e41cb829a157c169816d055e)) (q (ReplayFast.packedGroup 6 0x228201cc2e7007104be50588c9036a28f2087c2611335040e087810314820864533410f94ba2a6c10e8a3680170f34233858507f2002a081c2270442288a055ca0f0452256a018caa104522592016c56b050a07d4229856f0abe00c412e8189015609e408787650ab21dcc0e8828b07c60254046824b049200b40978a70815700c412e81f508a615bc2ad85590ad629e40c4816f098202ac53b876904160eec3b38ae714e60d5418f835b14ea22e408189328417097401881f508a615bc2b5816f0982062453c85590ab602ac53b87690dce082c211865307ca14a4057893303c60d6c1258a7312c20894144420b8ed21d9c5738a7305ea0c7c1ad876d117224cc20f82c507bd02ae27880250d2a02ac105893282df00c412e81f508a615bc2ac855f051606241f1809502de0234125824914e202ac08787730eca00b4097c2c7025e1d0a087c55b096613c2055c017059202aa016c03d005a043a148c1b51171067e0cf89328513036445c42658c0615aa070c0e112c109760fa84530ade15642af8555006214443b287730ee2151c387874504ba0a4c3a182c7158e15ea12ec75b0a52098c0ed86e683eb1dbc2b5818900621dc4190851700021aec2ff85e503ea1d0c15d816f0eca007422b876909821db409581490d3213f41ca853f15721daa0c4c18503120f8a0b7c3e309fe05ba10bc019002201ea107c20f036606ec505420f93aa070451e41d18c0e14a41c083ab0cbe0742104ca3b06aa28e20b8c4b715f904be0978170840f08244af820712b90826104820e81d703ac46380e31111082e1ad835914e60cbc53a41a383460fdc23741f58b0e1dcc22c85fe81cb037c072852b129a252c47a891d09de084414484cb05c6176c1af894281bf037c44180db1111037e06f80e511c100c65868030838b07140dc8a3c837f1c1c38485870e1502de10b820b041225a2018c745006202dc0df825d03ea28a41068a77066e099453a86570dce1dbc1d2839d0ece0ea43b54265867201f212ec0b700620ee404a41f5816e01742f88094837f02dc01880950772025412e80b7806229ec4f5874507c6025404688b9036a070c5148a7706e614ac53889610af208ac05b81bf068e26d434e8107069629d20dfc745006227ac1f188b9036a28a40e18a77012a02340df80a8816f00c445c803114f60f8c4f58745036a28a40e18a7706e629c42bc852b12c202540fa89b5020e29d43b9837b016e1daa0fac03107c627ac3a281b51452070c53b8095011a02ac0dfc00f068500c63a28095027200c40df835d03660ddc04a803d06660f8a0dfc745027200c40fa836f012a0f8c31d866302060cc434981bf0ed6256c1bd8a0883eb025403283e3052203fc4c681b3037e0cc41ae41bf838207d455140318e8a04e412f836f07c60254046838301860ef40df863b12b60dcc23d8579006209941a3869d078a0d2c50443c5820e0ba2132c1390e8a0994373403182720dbc1f1874501860e0c0df863b12b6283404a808d015e26340838a09006219dc503437781fe2632135c37704d50ef61de88a1038a282a1dec1c1037e2322061c0c3037e06cc45643b981fe26d212ec03d04b90a4609c8291007a0e0e45081f511950dde30285e886e709041f34347868e160c3ae40eb81d6037c4b2436f955207d4507435f8af20f3a1aec9d5145207d451f425d85220f8a0a7c6010abe053a098c10104de04c4170825c865f0cbc573434f86720d3a1a2c03d02060d121a7c10d07890d2e1bd876a86931b9c3b3806d0e1d0ca602083ca862b114c2ff42ff91c623e41e98900807300e44e241e9869e182c35b81e884032714100898c85f7283c4a681e714cd0bbe1f688f485270b5c0bb82e884c3271c10e89a684b7080c02b41a581f2096a0cfc8b901b22582028c4f300a2132c10e81a50b7a14520c1c18304c20dda096c19f025a0a4a162c03d069100c6018831480c30b5c03042c3872e1a12031c44b00c50a7e20e8328852b0bbc178843684d309a42544201840223d20ebc459053d0746228837283470eac33640d38a96117c047812b01a5066e18683930345064e225847f0326018a0cac19503ad05f64b789bf07a627220bac96105f6292205ec397017905be0ea83e281cf0bd44a240c58366282202bc76d018a05d40c580570e7102f604f844d06961a14162405781ce20dc0ba80c5017a1c142af84530ada14cc35d8793109a1edc09382c3107e194c416884b0836151c2d8854300ad02f622986bb02f211dc0ed81d102de20b441f83770ffe18a423c80bd0f2505be42683b9107d031640f817502de05dc229885b105a1ce4062870500da13a403e88970a86212a062c0e7106e0dbc0bb80c5107e0d2c22e871b07f605f42948147089a21342ab83b906ee21a4215416f903e1ce40b781750336114c41f86530e0a20b414a884a8337114c0ed883e82df207c39c838302ea114c0738837089a05bc382819b05fe21320cdc397013e0d2c22685e50336186c1ae835e83371c0c218416f81ce20dc1a5845d070605d4226817908ee029c335816f109a155c3c988a50b7e189c416884b00e61edc26f886682df05e423b80e7106e00040cd82bb105a14441bb862908f20ef43c940cb82ee0b5c065816e8773144c3ff42ff8aae0bfc3c943838282051c3c543078bea0f020f4c4390876) (ReplayFast.packedGroup 6 0x75c56e812e80631a94266813904de08cc029808d061200c2046c10505ce04ca029c48303e900b601680db011900b601688e0807b03fc210402b870e014c04a40198056001c27d8019007a11d42fe82d903a902364b080dd14e900f600c8007005611d41e886648033001c0158019097a00f4017402789f6053a00cc02700320254352402d9266038c4a34019805a00ac00381b1004e09b425086a5095e006405582e112ba0ae451b402d805a001c0158309097a009c27d8195007600c61738030805b09bc01381f50075009e003802b0962009c016803d88b200de0cc80110c620a141b8402d8056001c0178027800e12c401584fb0a1e1164013802d006e00f40908099021e13a201ec0070056009c016803702721a940df81ad020d00de046803d024202a2013c02d000e00ac27d803708b21a9c013826d021a0a3c1ba833509d1009e0158007005a06c427d8037004e1a9c274833500a20fd4074c35104fe07a206dc0e901b62592090c4fb0d6e04f40d282e8820f24cc48e81b31215040e436887703e62182016c103005a1a92081c2190d4903160dc81031451014622c81cf07e900ae0158051016701042b9800680a3067c0598175018a15d402881030056001c241817b0f3901465148a4914f622e40dc8050816703140cf80b30d4a040e0dc81b6818b04840de80070056067c0628425038612bc0838102838713a412a82e302320edc1b241bd833e02ca0bdc17b027106ee0f088b2835b027419040c5833e001c015812109061a940df80b304c606b425740b3818a26d405984ae836f071445641b591d625141e9894e835b095417182ee82f703140e881e102f5067e003802b009712f40cc8add00960b9c0c4c285004208020bdca230422299a0bac2d904a9041e171822281670b8c12a4049860e012421784390165012628784f9060d00ae015804907d205d40bd81070f3905ee015803a82eb012401586eb07d2001c09c80af07d20dac0f287bb074a091c1d487ac82e321b443b81dd074d0126015804904da06243ce4049809204e4067c2e70261030e5028a5d03ce250a044c03b04dd0126003804900b70dac3574049805609bc02482e7138101263dd83a30dd6091c1d2823f0f5900ae06783e9005a022406783e9005a00f404a800700b6012404a802d0542123c029863702e21344061802b10c621dc43e838d0649012619e8345009105c602984e90676133a067c0cf02720b9c0da8101026304cc47a40cf819e07d2087c6370971033e00380cf0242086431b84e902720d9417d8287075206fc087884f0af20b9c17089bc821f0e7415b884481e72bdc39f40cf82620862044c0ff0d522632024c25704aa0b5c19e808901e6033c19d832d07520122083c0e501ea043a062ca291492087453d40c394ea031451d4095841e28a41068a76805b082c0618a28804f12c41fe834f06720d840de401994822a940db8a0e800f2c3400c809507c600b40138171030e05d42c482d9048600ec17485850b06001c14a80ff020e0fe426c836d067e03aa0b8c01907c60254016802702571a9403f80eb01fe0ba41208296805b0064013812b03c600b40b881758b1211d431e41718bca00b600c80270256078c04a802d037e05c425786a504c610cc49941718486037c02e83ae816f02dc0ba412b804e04ac26b8171001e06b20b8c02702560064122826507c5056625786a5037e098c0ba412b84ca006401383e302e204ac0ac847508d904ae0b8801907c6009c0c384d30a560a3414a812b09b905c600c83e3004e0904332807f02b32b6435280eb877a27ac45c81c314ed038607580e11171036606c889280ff134c5814019804e01fc116801880ff056403f416185ce036203fcb0d00fd05661328158825711640ec40f191260fbc4e1400f801e05ea06fc0df033d03860708a7481b323d406c895881cb081c10d403b8d4a0b641c3402780761eec013802d0d4a0e1c28b85ff057600743be84570256058402b811f0e3100ee0138171145207ec0b88a3f01ca009c2748637066a082451c803b050a0a0c13d8a4312f203c4517403b947e129c274831706ba275401d827505f105c60138171037607ee586820e837729dc586820c82e32c340728027012a0a840b881b306ee13a419d886d007a016c1cf4171812a0f8c046803d077202a2072c027037628a445680c3038a09940f1899b05c628dc51f891d03f612dc456817109c6290426284ef01ca15e410a826b0a2906ee0138b0d041506e61ee81bb03722322105c0c3052227aa018c031133508060be8056813f00e4190809f037d009e2b58285004d06f61c783c2820b082c48e4039907620e42c3883c804f04e401382e7040100c64e181bd1125009e01c8027045203dc0848105020209b4575828f09120e2c20181b50f3a1eec3da803104260e543d84229807202bc109c459116a084a113c2e1000107d617381f4807300e409c415982b204e2110c2e102dd086617381b59336224c0da898c82b30b9c0ac4031806228ea0b7c16f154a259c1158a968417242c0db894883eb26344cd81b7138506ae0d581a9090e10220e8c94d123a0874492418982060b94087416f82de070c4668889045623120b7ca0f12b608ac502412f825e0f62055c0ab036e2a941148966803306a40d58019092504be09781b7037a))) (q (q (ReplayFast.packedGroup 6 0x243cb814101e60104024809a805b00b401c80570012000415d878d04a21cba024c4590a59010639f883b00d20d5c0314039809a00b6235802c806f11ac001402d808604e2013c19d059628aa004c51708d6000c004804d056a04e2004c46b00120b5c1c3802701e6111c2b4801d00ae04a411e811f032e19d401c402788d6002403081be80270e4c01b400d8aae0032004c46901e600240df80130ad20b4c0a6855f0562015c157811f085200e422c88b506e204e4013849d0502027442e401381e600240df84af082e013400e82bd0d4a07f40e3819d0b4e214425680128013105c0e584af003a04a402682bd0d4a06740168851002617e4004847f026e0104025402d8252105c2c385ab005a17e4418800908fe012409b404d904e161c412404b9066012608e858d00ad010e15a80028083107424a403f8126074c23680da807b09cc191403b872e1daa01bc2f5081e0c340c1403382b6021c0474031843e16ca016c07105462b8409d4007881e001a015c6790af2058a002c1770009008e2a380ba803304a42a48078802b01c412940138a9217ba005c5130e6d001e22481a08007004c0018007001603ec11b826e8017002c0018007002608dc13381c9006e1a92005c0130006001c11b81aa800f004c00182ab000e004c001824300be006407c83af15b20fa2003c013000e00542f2800b09061a9403f80ea802b004c1558002801700540098003048617940df86a50272002c0358040802b004c001801901ea005200cc3d705d100560098003002a18ec1f44015802606ac0098003049a031c2f282e901fa0104190801515ba0a14028401580fe0a0c00a8457050a0c1200ac04d00ae0d0408f80151305002e00588b880070064011800304dd0066009801900ba008c001800705360a3426b81c90d4a056401980308033008c001826f0006008c009802b005a0c6c00c402d81be0b9c06c402b839206fa00cc023000e127400180b700321bda011c02d004600ac24c80128057004c0168023000e0c2409c822d019d008e016802b0006001c0118483011200de17380f0804717940168139002608e411682350006001c025802301860bec2bc81610e1500b601580030026001c2f2803b037e00dc02e85f10026001c01585e50076000c0df803700ba00b402180b3007a0fa412082e9007e01f404280750082012422c8361027218c4081855f01190126183842f009e027c190854100ad010e02e8378807b21ec43c81c110dd00de06f848301d500ae003832b00250066070836b0091000e003801300060064080803d07ce120c01580370d4a0884257403d84da0066009803d0392006201ec5e5003304e400380030906004c03f86a5025600f4075400b8376220a001c0190026000c0058665046a072201bc26d0391002e00180190026001c13682e106561a9425781ab052e05ba001c0190026000c01b800b05c610d201bc0030032004c00386a5095e02dc019807f006100ce27d84bd032900c614b80ea8007006414a8013030e001c00182d904d2121c25e84b1070e06bc02e80ea800700640098007006211642868033048200dc19582e90d4a0c84075805d00820074001812905e60d8c021819300f6016402b404181e61cf2001c10b08b2000c074805080670fa412c858f05c60f22018c007006200bc01984b30272057435280390642028c49981c1121500ce0188ae3000d00c600c83e904b20b8c1418115022208940c4401980260064015c23906350066009858907d2135c003824f0032025c55f83ad05ba044a00cc019000d008e029888280330fac3214015832220bc41c83931081004e0188227002a00ac04c803108ce001c00c84f70ab2145c35d845907fe04e42b6802300660fa40b882a50116004c0a8403389ee0ffc28b84830065008e0188015000e04e400c84f707fe145c0158099004614342418add0332075c02080d5022500ce0c2816509ee00cc068851b093d008e35c8420802b001c00c84cd002a02640188517003a008c04a879d0dd61ef43dd87b10efa105413b403381ca00b437b4015805602640188019000e035c2668015012a0e1c3ce87bd0f761ec415d82db0afa0b5420a84450efa1e9c00e85490d72270c2a88065016a09c415f85bf0b82054c56483db07c21c643db83d5063a164c096898d084200ca032c0e5093a045200ac007099a12f4241802f0ab2145c00086bb05760074032811905060a14020856d0c120054100406580ca03e406287450efa1c64052840680cb039408988030fee1cac3c380650c6a164a015c0990062001c00c84f7099a037401580e305d20e1c04a80c5065202aa071c36b099a13dc16d84db015602541ff830a815712f41ff819901ca0104062879c8057037400380190062026426684f707822c0428d8023012a00ac3ce82d50155037600380190062026426684f701ba0eb41b5852709aa063c071809503aa0c2a071c00701ba0da4018828505390376003801901320a9c003801900620264266851b070a0ec4011809500561e7416a80e5093a11cc17180db842e0442011c00700460062055c1d501c902662f28030812f13dc0c284bd07e5023604b8651087d014e45981e7114100c600c8007099a1a94018809506120312018c6a5099a13dc018826d0a5214941898399075a0d341c482cf01f6) (ReplayFast.packedGroup 6 0x181c39984190e82001409c830d00320ad4397818b003a034c38a4019800e005437186070e660e6c002844b027202743a080190e5e062c38a81410056141a00cc005089604e400380150dc6027439f86070e661d0422880230e56007401982c10e2a05dc0a5829302d611c44a1805b051500560028139002a027400c801b86ce096a00cc139000a005404e860706ce015c00d801700320ad43cc818b104d006e22581390f2e20c40c58825003a051c15a80788033117c08f83c70272027430384510a8e005c15a801d02520c8c0c985d30b4e16a42d682eb0a6612b414f811b0b420dc40bf80691032050c0a2806d00320bdc18783190b1603b403380c0802f047c0aa85b707b60c8c00e4015800a001c09c870b0e1200543748177031619c437e8057028e0ad4225811f007a007200ac45106ce006c02b877f0df9001600386e70ee61dc400b8607069200840bb871b031619ac3b280150eb6052c0028293046201cc2e6807d116e234414c88c88043181c3b383490e1e107422985470dce1d0c09382a90ed611bc1d5834d07ee0e2415680b5027e1d9200bc70f000e1b9c3b981390ed2017c00b87430042007c3b5803b017200ac2cf802d0e8900863b483490ece0d9c057813900be015c18182f500fa221200bc007015e04e402f876908a605dc0c5867110b6014c3b280570ece0c0c06582f50eb610041bf400d82721dbc006801710020b440104017803a081401387950ede050400680171072113409c80a3004a213c04782df0b7e046c0ab8569108e047c39e4027801a1dbc09c82d30043010c411400d804a213c00b81390042003405780b100c21eec400825f005200740d480268053008400b800d015e05cc01a80f7010500360108139002e20e43b780a30052250c15a8823001a05340178011121a07fc4a881b1007e05b2017c943126a10440fc802f12a100a609c801710721dbc0518029007200440314039804200944278035001a020c118801d05962002014c03505ce008439e8139002e20e43b780a30abe02fc13e827b0ad200a408f884680430094427879500720082022c703011e0072010c1390ede005c41c80a3004223dc01fc13905ce004420840218f2a005c41c876f089a04e4051873d007e016408e811f108e1514010858d030100fe012884f00730b3400e40258d7600d200bc139002e00944114035904604e4012c0430edd005e00b876e803715a41b880570a6613d200bc73d08b200742b4837102be015a00ac3ab076a1dac01187668027010409c40118b1e0a14009827b002215ac00a813d05a200d200ac01304f60a14159401385062b7414280210272163c00880470ad618c402b801305ce05f417f81eb135625b41e989b2802707bc00985c7036a07844be83d314bd004e035807506f900362af801a8017005c24f400782f2001c136801306220054005800d004a20ac3da807109d2210c26f88c9021a19aa006c139001a0ad40b38057000e09b400980150016047c188844b004a20ac42288430f6a207426f84530a8e0dc429984c8804b00340b38057000e09b400980150016047c18880250a2620cc3df885109be01540cd883c804b1fe4401879d09be01540cd87fa8017002c3a040158622001c13680130a520034274813902ce05e433580550606042408689d1139a226447f831f014620a2009c17915e900360bc8af500aa0c443b9800704da059c02b875b0ee21d9c3b480130ed5001e00680070ec21dd4576816700ae1c442098749078e05e4053866b08460e441d985cd0095003600387450622001c03b817909d226dc003807702ce015c1e381790272097c3ad87710e1e18643b380610a8e01c43a181270cd60e441d98048800f059c02b81790272029c33580550072108c274839106060aec006802504a2001c12f814b0f1e1e4427581a6800f00e415d816700ae05e402a80a7084613a433583b3060600340128251023e04e400380150f2219f40c5806113020a0c03240158576015c128811f0272028c02282b5003a04a400a881905a61e3a003c83b1062210c0518071000d0096027873e801b00e415d816702f2029c21180550cd60ecc02b81390e32047c1288051031601840a5803f004a1ec43df87ad0b7618b42fd822f001a06343d240138a26004a022c97f008a24ca020c3210086010203bc5cd0ee1009614b802480bf028409a4025835210d40d5805f016207b41b58116802f1b7c0128081002d009600b86db0b0e115c09186e0803f114c329401b85a6101200bc01b0d9e116400b80250d32002409186db059202a403d401b86a601fc00d82ed002e009400f86db0dae114c32986cb05ea1a6409c81db015a028c340807705fa1a3a03fc0090d3101ee00d82ed05e205a203cc40f0252047c03686f080eb077c47383d3125101ae0fb81eb12f60f4c5254065847611b40ae406391e623d40f888ec80bb04cc3b1813080b3050445e8a568017002c395405388a619ac42d83be80a31de43bb84eb03361dea027c7350e66137c31c404b82521d9c0388049864e1daa020c04d104500e60bc82e8806b139c1b8402d80d603b2004c02d00ae00e435d80090082111c4288741023e049c00e80350a6a065a020c6bb0f3100e60168057081a0f1c00484470aea161c2af879702820074069808f059a03242df811b1592)) (q (ReplayFast.packedGroup 4 0x3e0018139056a010416c875a801b0c54005c0110016003400782e707d10036006800f89f60ffc002400d802204e402e800b800e002c241813905c613b4213400b85c2001e0008005800a001c2358320800f04e400382b5000a00242b4804c800f00dc002c00d000e04e4002800b00be02bc007801511ea05dc00c836700ae005c3cb4019800a001c005800f0272017c00d4015800a001c005800f0272017c1b3805708a604e415a8203002a00740bb818b0252216c40c8659103500562298139056a1e3400e815f06e1003e003800b015e04e402f80050e821b8c39a801900ae114c007871502ee062c42d872f0e660c0c15a80e6801f1cd409c800f0e6e007c39983a10029006639a86e30272113c338865f02ee0e4438a800f0e6e194c3998015808a04e42cf806f0e31003e16180bd039a02e42cf81f90b49002e00280070c0e00543a086e30e661cfc20c800b083e11bc38d87370e2a0504077801c8017001402b80150e7e181c39984190e82151c00386e3001611bc38d87370e2a00640a0812507e1002e0028057089604e400380150dc61cfc3a085470d1a181c22883f707f6006439b81a307562b34288866b02ee1c54005872f0aae056c163803080170d342af88b506e20244285800b0a3e03342eb800f060100661e380150e7e) (ReplayFast.packedGroup 1 0x1c002800d05aa002c00087650ad6151400488228003004c0018139056a1dc40018139056a145c000800f003a1d0c0a485a30e89)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17350 : (runProg 6 (evenMask 217) (s17350,get4 s17350 0) p17350).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1.H4 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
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
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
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
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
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
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2174 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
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
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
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
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5965 := (m.poolC false [3, 15] [40] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6273 := (m.poolC false [15, 51] [40] 0 0 (by decide))
  have Z6281 := (m.poolC false [15, 54] [40] 0 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  intro h16 h56 h64 h78 h86 h90 h92 h96 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u26 := (R u90 Z1307 90)
  have u28 := (R u92 Z1413 92)
  have u91 := (R u96 (R u92 (R u90 Z1440 90) 92) 96)
  have u84 := (R u96 (R u92 (R u90 Z1450 90) 92) 96)
  have u76 := (R u96 (R u92 (R u90 Z1451 90) 92) 96)
  have u124 := (R u96 (R u92 (R u90 Z1452 90) 92) 96)
  have u94 := (R u126 (R u96 (R u90 Z1558 90) 96) 126)
  have u32 := (R u96 Z1625 96)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s17350 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5577 u56 56) u120 120),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1114,Z7440,Z1114,Z1114⟩,(R u107 Z2235 107),Z3604⟩,⟨⟨Z194,Z6718,Z194,Z194⟩,⟨(R u90 Z1343 90),Z7663,(R u90 Z1343 90),(R u90 Z1343 90)⟩,(R u49 Z2496 49),(R (R Z4036 u56 56) u120 120)⟩,⟨⟨Z391,(R Z6930 u16 16),Z391,Z391⟩,Z1772,(R u113 Z2725 113),(R (R Z4879 u56 56) u120 120)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z7233,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,Z2020,(R Z3260 u128 128),(R (R (R Z5218 u56 56) u86 86) u120 120)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z5742,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1163,Z7489,Z1163,Z1163⟩,(R u107 Z2270 107),Z3675⟩,⟨⟨Z263,(R Z6784 u94 94),Z263,Z263⟩,⟨Z1477,(R Z7784 u94 94),Z1477,Z1477⟩,Z2522,(R (R Z4266 u84 84) u91 91)⟩,⟨⟨(R Z484 u26 26),Z6959,(R Z484 u26 26),(R Z484 u26 26)⟩,Z1856,Z2833,(R (R Z4960 u76 76) u86 86)⟩,⟨⟨Z957,(R Z7317 u16 16),Z957,Z957⟩,Z2062,Z3395,(R (R (R (R Z5359 u56 56) u84 84) u91 91) u120 120)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5843 u56 56) u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1185,(R Z7536 u94 94),Z1185,Z1185⟩,Z2329,Z3735⟩,⟨⟨Z326,Z6833,Z326,Z326⟩,Z1585,(R u113 Z2557 113),(R (R (R Z4499 u56 56) u91 91) u120 120)⟩,⟨⟨(R u45 Z622 45),Z6988,(R u45 Z622 45),(R u45 Z622 45)⟩,Z1886,(R u126 Z2989 126),(R (R (R Z5053 u56 56) u76 76) u120 120)⟩,⟨⟨Z1002,(R (R Z7364 u16 16) u94 94),Z1002,Z1002⟩,(R Z2099 u120 120),Z3463,(R Z5420 u86 86)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z6066 u94 94),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1204,(R Z7599 u94 94),Z1204,Z1204⟩,(R u45 (R u43 Z2395 43) 45),Z3830⟩,⟨⟨Z360,(R Z6892 u94 94),Z360,Z360⟩,(R u96 (R u92 Z1656 92) 96),(R (R Z2675 u120 120) u124 124),(R (R Z4720 u56 56) u120 120)⟩,⟨⟨(R Z747 u16 16),(R Z7109 u94 94),(R Z747 u16 16),(R Z747 u16 16)⟩,Z1972,(R u109 Z3143 109),(R (R Z5137 u78 78) u91 91)⟩,⟨⟨Z1098,Z7417,Z1098,Z1098⟩,Z2204,Z3521,(R Z5481 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z5659 u56 56) u91 91) u120 120),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1151,(R Z7455 u94 94),Z1151,Z1151⟩,(R u107 Z2241 107),Z3633⟩,⟨⟨(R u65 Z221 65),(R Z6739 u94 94),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R u90 Z1358 90) u94 94),Z7680,(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,(R u113 Z2507 113),(R (R Z4076 u76 76) u91 91)⟩,⟨⟨Z395,Z6935,Z395,Z395⟩,Z1782,(R (R Z2760 u56 56) u62 62),(R (R (R Z4898 u56 56) u120 120) u124 124)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z7294 u16 16),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z2044,(R u64 (R (R Z3287 u32 32) u62 62) 64),(R (R (R Z5254 u56 56) u91 91) u120 120)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5792 u56 56) u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1167,(R Z7503 u94 94),Z1167,Z1167⟩,(R u45 Z2310 45),Z3688⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z6794,(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1509,(R Z7791 u94 94),Z1509,Z1509⟩,(R u49 Z2529 49),(R (R (R Z4298 u56 56) u84 84) u120 120)⟩,⟨⟨(R u43 Z522 43),Z6964,(R u43 Z522 43),(R u43 Z522 43)⟩,Z1863,(R Z2837 u120 120),(R (R Z4965 u76 76) u86 86)⟩,⟨⟨(R (R Z983 u84 84) u91 91),(R Z7324 u16 16),(R (R Z983 u84 84) u91 91),(R (R Z983 u84 84) u91 91)⟩,Z2076,Z3433,(R (R Z5370 u84 84) u124 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5854 u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1189,(R Z7569 u94 94),Z1189,Z1189⟩,(R u45 Z2334 45),Z3759⟩,⟨⟨Z341,(R Z6851 u94 94),Z341,Z341⟩,Z1589,(R u49 Z2579 49),Z4552⟩,⟨⟨(R u45 Z634 45),(R Z7004 u94 94),(R u45 Z634 45),(R u45 Z634 45)⟩,Z1890,(R u43 Z3009 43),(R (R Z5087 u78 78) u84 84)⟩,⟨⟨Z1063,(R (R Z7368 u16 16) u94 94),Z1063,Z1063⟩,(R u109 (R u107 Z2129 107) 109),Z3488,(R (R Z5446 u86 86) u91 91)⟩⟩,⟨⟨⟨Z152,(R Z6281 u16 16),Z152,Z152⟩,⟨(R (R Z1223 u32 32) u56 56),(R Z7603 u94 94),(R (R Z1223 u32 32) u56 56),(R (R Z1223 u32 32) u56 56)⟩,(R u109 (R u107 Z2421 107) 109),Z3859⟩,⟨⟨Z369,Z6905,Z369,Z369⟩,(R (R u96 (R Z1675 u94 94) 96) u128 128),(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R Z4780 u56 56) u120 120)⟩,⟨⟨Z772,(R Z7142 u94 94),Z772,Z772⟩,Z1983,(R (R u126 Z3205 126) u128 128),(R (R (R Z5168 u56 56) u78 78) u120 120)⟩,⟨⟨Z1102,Z7423,Z1102,Z1102⟩,(R u43 Z2214 43),Z3551,(R Z5494 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z5694 u56 56) u91 91) u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1155,(R Z7459 u94 94),Z1155,Z1155⟩,(R u43 Z2245 43),Z3641⟩,⟨⟨(R u65 Z231 65),(R Z6766 u16 16),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1384 u28 28),Z7708,(R Z1384 u28 28),(R Z1384 u28 28)⟩,(R u113 Z2511 113),(R Z4120 u76 76)⟩,⟨⟨Z400,Z6940,Z400,Z400⟩,(R u107 Z1815 107),Z2787,(R (R Z4920 u76 76) u78 78)⟩,⟨⟨(R Z905 u26 26),(R Z7301 u16 16),(R Z905 u26 26),(R Z905 u26 26)⟩,Z2049,Z3327,(R (R Z5288 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z5811 u56 56) u120 120) u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1177,Z7516,Z1177,Z1177⟩,(R u109 Z2316 109),Z3710⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z6801,(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,(R Z1516 u94 94),(R u113 Z2549 113),(R (R (R Z4354 u56 56) u86 86) u120 120)⟩,⟨⟨(R u107 Z556 107),Z6969,(R u107 Z556 107),(R u107 Z556 107)⟩,Z1876,(R u113 Z2934 113),(R Z5024 u76 76)⟩,⟨⟨(R Z988 u91 91),(R Z7329 u16 16),(R Z988 u91 91),(R Z988 u91 91)⟩,Z2082,Z3439,(R (R (R Z5393 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z5870 u56 56) u120 120) u124 124),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1194,Z7574,Z1194,Z1194⟩,(R u109 Z2357 109),Z3769⟩,⟨⟨Z350,Z6858,Z350,Z350⟩,(R u96 Z1600 96),(R u113 Z2604 113),Z4648⟩,⟨⟨(R Z665 u78 78),Z7012,(R Z665 u78 78),(R Z665 u78 78)⟩,(R u109 Z1925 109),(R u64 Z3063 64),(R (R Z5094 u78 78) u86 86)⟩,⟨⟨Z1068,(R Z7389 u16 16),Z1068,Z1068⟩,Z2174,Z3495,(R (R Z5453 u86 86) u91 91)⟩⟩,⟨⟨⟨Z161,(R Z6368 u94 94),Z161,Z161⟩,⟨Z1254,(R Z7652 u94 94),Z1254,Z1254⟩,Z2483,Z3868⟩,⟨⟨(R Z379 u16 16),(R Z6919 u16 16),(R Z379 u16 16),(R Z379 u16 16)⟩,(R u113 (R u65 Z1723 65) 113),(R u49 Z2688 49),(R (R (R Z4809 u56 56) u86 86) u120 120)⟩,⟨⟨Z776,(R Z7181 u16 16),Z776,Z776⟩,Z1989,(R u126 (R Z3209 u94 94) 126),(R (R (R (R Z5187 u56 56) u78 78) u120 120) u124 124)⟩,⟨⟨Z1106,Z7428,Z1106,Z1106⟩,(R u43 Z2225 43),Z3559,(R (R (R (R Z5503 u56 56) u86 86) u120 120) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5721 u56 56) u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1159,Z7466,Z1159,Z1159⟩,(R u43 Z2250 43),Z3656⟩,⟨⟨(R u65 Z239 65),(R Z6776 u16 16),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1468,(R Z7772 u94 94),Z1468,Z1468⟩,(R u113 Z2515 113),(R (R (R Z4176 u56 56) u78 78) u120 120)⟩,⟨⟨Z405,Z6946,Z405,Z405⟩,Z1838,Z2828,(R (R (R (R Z4948 u56 56) u76 76) u84 84) u120 120)⟩,⟨⟨(R (R Z932 u84 84) u86 86),(R Z7307 u16 16),(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,Z2054,Z3375,(R (R Z5309 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5828 u56 56) u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1181,(R Z7532 u94 94),Z1181,Z1181⟩,(R u109 Z2325 109),Z3718⟩,⟨⟨Z309,(R Z6820 u94 94),Z309,Z309⟩,(R (R (R Z1545 u26 26) u32 32) u62 62),(R u113 Z2553 113),(R Z4472 u91 91)⟩,⟨⟨(R Z589 u28 28),Z6977,(R Z589 u28 28),(R Z589 u28 28)⟩,Z1882,(R Z2970 u26 26),(R (R (R Z5043 u56 56) u76 76) u120 120)⟩,⟨⟨Z995,(R (R Z7344 u16 16) u94 94),Z995,Z995⟩,Z2090,Z3455,(R (R Z5405 u84 84) u124 124)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z6007,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1198,Z7583,Z1198,Z1198⟩,(R u126 (R u109 Z2363 109) 126),Z3820⟩,⟨⟨Z354,Z6870,Z354,Z354⟩,(R u96 Z1607 96),(R u113 Z2616 113),Z4692⟩,⟨⟨(R Z694 u16 16),(R (R Z7059 u16 16) u94 94),(R Z694 u16 16),(R Z694 u16 16)⟩,Z1959,(R u126 (R u109 Z3134 109) 126),(R (R (R Z5099 u78 78) u86 86) u124 124)⟩,⟨⟨(R Z1093 u86 86),Z7411,(R Z1093 u86 86),(R Z1093 u86 86)⟩,Z2178,Z3503,(R Z5463 u86 86)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z6460 u94 94),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1306 u91 91),(R Z7656 u94 94),(R Z1306 u91 91),(R Z1306 u91 91)⟩,(R u49 Z2490 49),Z3884⟩,⟨⟨Z384,(R Z6925 u16 16),Z384,Z384⟩,Z1754,(R u113 Z2713 113),(R (R (R Z4845 u56 56) u91 91) u120 120)⟩,⟨⟨(R u96 Z823 96),(R Z7206 u94 94),(R u96 Z823 96),(R u96 Z823 96)⟩,Z2003,(R u64 Z3220 64),(R Z5200 u84 84)⟩,⟨⟨Z1110,(R Z7435 u94 94),Z1110,Z1110⟩,(R u107 Z2229 107),Z3578,(R (R Z5555 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z5581 u56 56) u120 120) u124 124),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1115,Z7442,Z1115,Z1115⟩,(R u107 Z2238 107),Z3609⟩,⟨⟨(R u1 Z195 1),(R Z6722 u94 94),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u92 (R u90 Z1347 90) 92),Z7665,(R u92 (R u90 Z1347 90) 92),(R u92 (R u90 Z1347 90) 92)⟩,(R u49 Z2499 49),Z4048⟩,⟨⟨Z392,Z6932,Z392,Z392⟩,Z1778,(R u113 Z2726 113),(R (R Z4885 u56 56) u120 120)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z7259 u94 94),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,Z2021,(R Z3261 u128 128),(R (R Z5219 u86 86) u124 124)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z5743 u56 56) u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1164,(R Z7492 u94 94),Z1164,Z1164⟩,(R u107 Z2273 107),Z3680⟩,⟨⟨Z267,Z6785,Z267,Z267⟩,⟨Z1490,(R Z7787 u94 94),Z1490,Z1490⟩,(R u49 Z2523 49),(R (R Z4268 u84 84) u91 91)⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z6960,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,Z1858,(R Z2834 u120 120),(R (R Z4961 u76 76) u86 86)⟩,⟨⟨Z958,(R Z7320 u16 16),Z958,Z958⟩,Z2064,Z3399,(R (R (R Z5360 u84 84) u91 91) u124 124)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z5847 u56 56) u120 120) u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1186,(R Z7537 u94 94),Z1186,Z1186⟩,(R u45 Z2330 45),Z3738⟩,⟨⟨Z334,Z6834,Z334,Z334⟩,Z1586,(R u113 Z2558 113),(R (R (R Z4500 u56 56) u91 91) u120 120)⟩,⟨⟨(R u45 Z625 45),(R Z7001 u94 94),(R u45 Z625 45),(R u45 Z625 45)⟩,Z1887,(R u126 (R u90 Z2990 90) 126),(R (R (R Z5069 u56 56) u78 78) u120 120)⟩,⟨⟨Z1005,(R (R Z7365 u16 16) u94 94),Z1005,Z1005⟩,(R Z2100 u120 120),Z3464,(R (R (R Z5427 u56 56) u86 86) u120 120)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z6134 u94 94),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1207,(R Z7600 u94 94),Z1207,Z1207⟩,(R u109 (R u107 Z2409 107) 109),Z3847⟩,⟨⟨Z363,(R Z6901 u16 16),Z363,Z363⟩,(R u96 (R u92 Z1657 92) 96),(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z4747 u56 56) u76 76) u120 120)⟩,⟨⟨(R Z748 u16 16),(R Z7138 u94 94),(R Z748 u16 16),(R Z748 u16 16)⟩,Z1975,(R u109 Z3145 109),(R Z5140 u78 78)⟩,⟨⟨Z1099,Z7418,Z1099,Z1099⟩,Z2205,Z3522,(R (R (R Z5484 u56 56) u86 86) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z5676 u56 56) u91 91) u120 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1152,(R Z7456 u94 94),Z1152,Z1152⟩,Z2242,Z3635⟩,⟨⟨(R u65 Z225 65),Z6742,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1371,(R Z7697 u94 94),Z1371,Z1371⟩,(R u113 Z2508 113),(R Z4104 u76 76)⟩,⟨⟨Z397,(R Z6937 u94 94),Z397,Z397⟩,Z1784,(R u126 Z2768 126),(R (R Z4900 u56 56) u120 120)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z7295 u16 16),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z2046,Z3321,Z5262⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5798 u56 56) u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1168,Z7504,Z1168,Z1168⟩,(R u45 Z2312 45),Z3691⟩,⟨⟨(R Z295 u78 78),Z6795,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R Z1513 u94 94),Z7798,(R Z1513 u94 94),(R Z1513 u94 94)⟩,(R u49 Z2530 49),(R (R (R Z4300 u56 56) u84 84) u120 120)⟩,⟨⟨(R u43 Z531 43),Z6965,(R u43 Z531 43),(R u43 Z531 43)⟩,Z1866,(R Z2838 u120 120),(R (R (R Z4975 u56 56) u76 76) u120 120)⟩,⟨⟨(R (R Z984 u84 84) u91 91),(R Z7325 u16 16),(R (R Z984 u84 84) u91 91),(R (R Z984 u84 84) u91 91)⟩,Z2077,Z3434,(R Z5384 u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z5857 u56 56) u120 120) u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1190,Z7571,Z1190,Z1190⟩,(R u45 Z2336 45),Z3760⟩,⟨⟨Z346,(R Z6852 u94 94),Z346,Z346⟩,Z1590,(R u49 Z2588 49),(R (R Z4608 u56 56) u120 120)⟩,⟨⟨(R u109 Z659 109),(R Z7005 u94 94),(R u109 Z659 109),(R u109 Z659 109)⟩,(R u45 Z1892 45),(R u43 Z3018 43),(R (R (R Z5090 u78 78) u86 86) u91 91)⟩,⟨⟨Z1064,(R Z7378 u16 16),Z1064,Z1064⟩,(R u109 (R u107 Z2139 107) 109),Z3489,(R (R Z5447 u86 86) u91 91)⟩⟩,⟨⟨⟨Z158,Z6298,Z158,Z158⟩,⟨(R (R Z1225 u32 32) u56 56),Z7607,(R (R Z1225 u32 32) u56 56),(R (R Z1225 u32 32) u56 56)⟩,Z2435,Z3861⟩,⟨⟨Z372,(R Z6908 u94 94),Z372,Z372⟩,(R u49 (R u1 Z1688 1) 49),(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z4795 u56 56) u84 84) u120 120)⟩,⟨⟨Z773,(R Z7143 u94 94),Z773,Z773⟩,Z1985,(R (R u126 (R Z3206 u94 94) 126) u128 128),(R (R (R Z5174 u56 56) u78 78) u120 120)⟩,⟨⟨Z1103,(R Z7425 u94 94),Z1103,Z1103⟩,(R u43 Z2216 43),Z3553,(R (R (R Z5495 u56 56) u86 86) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5698 u56 56) u91 91) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1156,Z7462,Z1156,Z1156⟩,(R u43 Z2246 43),Z3652⟩,⟨⟨(R u65 Z232 65),(R (R Z6770 u16 16) u94 94),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1385 u28 28),Z7718,(R Z1385 u28 28),(R Z1385 u28 28)⟩,(R u113 Z2512 113),(R (R Z4144 u78 78) u91 91)⟩,⟨⟨Z402,Z6941,Z402,Z402⟩,(R u107 Z1827 107),Z2807,(R (R Z4922 u76 76) u86 86)⟩,⟨⟨Z906,(R Z7302 u16 16),Z906,Z906⟩,Z2050,Z3328,(R (R Z5299 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5813 u56 56) u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1178,Z7517,Z1178,Z1178⟩,(R u109 Z2317 109),Z3712⟩,⟨⟨(R (R Z299 u78 78) u86 86),(R Z6809 u94 94),(R (R Z299 u78 78) u86 86),(R (R Z299 u78 78) u86 86)⟩,(R Z1517 u94 94),(R u113 Z2550 113),Z4404⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R Z6973 u94 94),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,Z1877,Z2946,(R (R (R Z5025 u56 56) u76 76) u120 120)⟩,⟨⟨Z990,(R Z7330 u16 16),Z990,Z990⟩,Z2084,Z3451,(R (R Z5394 u84 84) u124 124)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5965 u16 16),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1195,Z7576,Z1195,Z1195⟩,(R u126 (R u109 Z2358 109) 126),Z3810⟩,⟨⟨Z351,Z6863,Z351,Z351⟩,(R u96 Z1601 96),(R u113 Z2605 113),(R (R Z4660 u56 56) u120 120)⟩,⟨⟨Z688,Z7025,Z688,Z688⟩,Z1943,(R Z3076 u28 28),(R (R Z5095 u78 78) u86 86)⟩,⟨⟨(R Z1089 u86 86),Z7399,(R Z1089 u86 86),(R Z1089 u86 86)⟩,Z2175,Z3498,(R Z5456 u86 86)⟩⟩,⟨⟨⟨Z164,Z6402,Z164,Z164⟩,⟨(R Z1275 u26 26),(R Z7653 u94 94),(R Z1275 u26 26),(R Z1275 u26 26)⟩,(R Z2484 u128 128),Z3875⟩,⟨⟨Z380,(R Z6920 u16 16),Z380,Z380⟩,Z1731,(R u49 Z2694 49),(R Z4812 u86 86)⟩,⟨⟨(R u96 Z811 96),(R Z7183 u16 16),(R u96 Z811 96),(R u96 Z811 96)⟩,Z1990,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R (R Z5189 u56 56) u78 78) u120 120)⟩,⟨⟨Z1107,Z7429,Z1107,Z1107⟩,(R u107 Z2226 107),Z3572,(R (R (R Z5505 u56 56) u86 86) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5728 u56 56) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1160,Z7469,Z1160,Z1160⟩,(R u43 Z2251 43),Z3671⟩,⟨⟨Z247,Z6779,Z247,Z247⟩,⟨Z1471,(R Z7773 u94 94),Z1471,Z1471⟩,(R u113 Z2516 113),(R Z4188 u78 78)⟩,⟨⟨(R u1 Z414 1),Z6947,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1849,Z2830,(R (R (R Z4949 u76 76) u84 84) u124 124)⟩,⟨⟨Z936,(R (R Z7311 u16 16) u94 94),Z936,Z936⟩,Z2056,Z3384,(R (R (R (R Z5323 u56 56) u84 84) u86 86) u120 120)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z5832 u56 56) u120 120) u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1182,(R Z7533 u94 94),Z1182,Z1182⟩,(R u109 Z2326 109),Z3719⟩,⟨⟨Z310,Z6821,Z310,Z310⟩,Z1572,(R u113 Z2554 113),(R Z4492 u91 91)⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z6978,(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,Z1883,(R (R Z2971 u26 26) u62 62),(R (R Z5044 u76 76) u124 124)⟩,⟨⟨Z996,(R Z7345 u16 16),Z996,Z996⟩,Z2093,Z3458,(R (R (R Z5408 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z6008,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1199,Z7584,Z1199,Z1199⟩,(R u45 (R u43 Z2383 43) 45),Z3821⟩,⟨⟨Z356,Z6871,Z356,Z356⟩,(R u96 Z1608 96),(R u113 Z2617 113),(R (R Z4696 u56 56) u120 120)⟩,⟨⟨(R Z695 u16 16),(R Z7073 u94 94),(R Z695 u16 16),(R Z695 u16 16)⟩,Z1962,(R u126 (R u109 Z3137 109) 126),(R (R (R Z5111 u56 56) u78 78) u120 120)⟩,⟨⟨Z1094,Z7412,Z1094,Z1094⟩,Z2201,Z3506,(R Z5475 u86 86)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z6584 u94 94),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u92 (R u90 Z1335 90) 92),(R Z7657 u94 94),(R u92 (R u90 Z1335 90) 92),(R u92 (R u90 Z1335 90) 92)⟩,(R u49 Z2491 49),Z3885⟩,⟨⟨Z385,(R Z6927 u16 16),Z385,Z385⟩,Z1755,(R u113 Z2714 113),Z4851⟩,⟨⟨(R (R Z825 u76 76) u78 78),Z7215,(R (R Z825 u76 76) u78 78),(R (R Z825 u76 76) u78 78)⟩,Z2006,Z3237,(R Z5201 u84 84)⟩,⟨⟨Z1111,Z7436,Z1111,Z1111⟩,(R u107 Z2230 107),Z3589,(R (R Z5562 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5583 u56 56) u120 120),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1148,(R Z7453 u94 94),Z1148,Z1148⟩,(R u107 Z2239 107),Z3613⟩,⟨⟨(R u1 Z200 1),Z6724,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u92 (R u90 Z1348 90) 92),Z7668,(R u92 (R u90 Z1348 90) 92),(R u92 (R u90 Z1348 90) 92)⟩,(R u49 Z2505 49),(R (R Z4058 u76 76) u84 84)⟩,⟨⟨Z393,Z6933,Z393,Z393⟩,Z1780,Z2734,(R (R Z4890 u56 56) u120 120)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z7260 u94 94),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z2032,(R Z3262 u128 128),(R Z5221 u86 86)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z5747 u56 56) u120 120) u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1165,Z7493,Z1165,Z1165⟩,(R u45 Z2301 45),Z3683⟩,⟨⟨Z268,Z6787,Z268,Z268⟩,⟨Z1503,(R Z7788 u94 94),Z1503,Z1503⟩,(R u49 Z2526 49),(R Z4290 u84 84)⟩,⟨⟨Z512,(R Z6962 u94 94),Z512,Z512⟩,Z1859,(R Z2835 u120 120),(R (R (R (R Z4962 u56 56) u76 76) u86 86) u120 120)⟩,⟨⟨Z959,(R Z7321 u16 16),Z959,Z959⟩,Z2067,Z3418,(R Z5366 u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5849 u56 56) u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1187,Z7552,Z1187,Z1187⟩,(R u45 Z2331 45),Z3756⟩,⟨⟨Z335,(R Z6848 u94 94),Z335,Z335⟩,Z1587,Z2575,(R (R Z4538 u56 56) u120 120)⟩,⟨⟨(R u45 Z627 45),(R Z7002 u94 94),(R u45 Z627 45),(R u45 Z627 45)⟩,Z1888,(R u126 (R u90 Z2991 90) 126),(R (R (R (R Z5084 u56 56) u78 78) u84 84) u120 120)⟩,⟨⟨Z1008,(R (R Z7366 u16 16) u94 94),Z1008,Z1008⟩,(R Z2101 u120 120),Z3465,(R (R Z5443 u86 86) u91 91)⟩⟩,⟨⟨⟨Z141,(R Z6242 u16 16),Z141,Z141⟩,⟨Z1213,(R Z7601 u94 94),Z1213,Z1213⟩,(R u109 (R u107 Z2419 107) 109),Z3848⟩,⟨⟨Z365,Z6902,Z365,Z365⟩,(R u96 Z1659 96),(R (R Z2677 u84 84) u120 120),(R Z4757 u78 78)⟩,⟨⟨(R Z749 u16 16),(R Z7139 u94 94),(R Z749 u16 16),(R Z749 u16 16)⟩,Z1979,(R u109 Z3147 109),(R (R (R Z5144 u56 56) u78 78) u120 120)⟩,⟨⟨Z1100,Z7419,Z1100,Z1100⟩,Z2206,Z3525,(R (R Z5485 u86 86) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z5683 u56 56) u91 91) u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1153,(R Z7457 u94 94),Z1153,Z1153⟩,(R u43 Z2243 43),Z3637⟩,⟨⟨(R u65 Z226 65),Z6758,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1374,(R Z7700 u94 94),Z1374,Z1374⟩,(R u113 Z2509 113),(R (R (R Z4106 u56 56) u76 76) u120 120)⟩,⟨⟨Z398,Z6938,Z398,Z398⟩,(R u43 Z1789 43),(R u126 Z2777 126),(R (R (R Z4906 u76 76) u78 78) u86 86)⟩,⟨⟨Z883,(R (R Z7298 u16 16) u94 94),Z883,Z883⟩,Z2047,Z3322,(R (R Z5264 u56 56) u120 120)⟩⟩,⟨⟨⟨Z35,(R (R Z5803 u56 56) u120 120),Z35,Z35⟩,⟨Z1175,Z7507,Z1175,Z1175⟩,(R u109 Z2314 109),Z3707⟩,⟨⟨(R Z296 u86 86),(R Z6797 u94 94),(R Z296 u86 86),(R Z296 u86 86)⟩,(R Z1514 u94 94),(R u49 Z2531 49),(R Z4326 u86 86)⟩,⟨⟨(R u43 Z532 43),Z6966,(R u43 Z532 43),(R u43 Z532 43)⟩,Z1873,Z2893,(R (R (R (R Z4998 u56 56) u76 76) u91 91) u120 120)⟩,⟨⟨(R Z985 u84 84),(R Z7327 u16 16),(R Z985 u84 84),(R Z985 u84 84)⟩,Z2079,Z3436,(R (R (R Z5386 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5859 u56 56) u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1191,Z7572,Z1191,Z1191⟩,(R u45 Z2338 45),Z3763⟩,⟨⟨Z347,(R Z6853 u94 94),Z347,Z347⟩,Z1591,(R u113 Z2602 113),Z4632⟩,⟨⟨(R u109 Z660 109),(R Z7006 u94 94),(R u109 Z660 109),(R u109 Z660 109)⟩,(R u109 Z1918 109),(R u107 Z3037 107),(R (R Z5091 u78 78) u86 86)⟩,⟨⟨Z1065,(R Z7380 u16 16),Z1065,Z1065⟩,(R u109 (R u107 Z2141 107) 109),Z3491,(R (R (R (R Z5450 u56 56) u86 86) u91 91) u120 120)⟩⟩,⟨⟨⟨Z159,(R Z6314 u94 94),Z159,Z159⟩,⟨(R u96 Z1235 96),Z7608,(R u96 Z1235 96),(R u96 Z1235 96)⟩,(R Z2457 u16 16),Z3863⟩,⟨⟨(R Z375 u16 16),(R Z6917 u16 16),(R Z375 u16 16),(R Z375 u16 16)⟩,(R u113 (R u65 Z1714 65) 113),Z2681,(R (R Z4801 u86 86) u91 91)⟩,⟨⟨Z774,(R Z7175 u16 16),Z774,Z774⟩,Z1986,(R (R u126 (R Z3207 u94 94) 126) u128 128),(R (R (R Z5179 u56 56) u78 78) u120 120)⟩,⟨⟨Z1104,Z7426,Z1104,Z1104⟩,(R u43 Z2223 43),Z3555,(R (R Z5496 u86 86) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R (R Z5702 u56 56) u91 91) u120 120) u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1157,Z7463,Z1157,Z1157⟩,(R u43 Z2248 43),Z3653⟩,⟨⟨(R u65 Z233 65),(R Z6773 u16 16),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1466,Z7723,Z1466,Z1466⟩,(R u113 Z2513 113),(R Z4160 u78 78)⟩,⟨⟨Z403,Z6942,Z403,Z403⟩,(R u107 Z1828 107),(R Z2809 u56 56),(R (R (R Z4933 u56 56) u76 76) u120 120)⟩,⟨⟨(R Z907 u26 26),(R Z7303 u16 16),(R Z907 u26 26),(R Z907 u26 26)⟩,Z2051,Z3339,(R (R Z5303 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5819 u56 56) u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1179,Z7518,Z1179,Z1179⟩,(R u109 Z2323 109),Z3715⟩,⟨⟨Z300,Z6812,Z300,Z300⟩,Z1527,(R u113 Z2551 113),(R (R Z4408 u56 56) u120 120)⟩,⟨⟨(R Z587 u16 16),Z6974,(R Z587 u16 16),(R Z587 u16 16)⟩,Z1879,Z2960,(R (R (R Z5032 u56 56) u76 76) u120 120)⟩,⟨⟨Z992,(R (R Z7334 u16 16) u94 94),Z992,Z992⟩,Z2086,Z3452,(R (R (R Z5399 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z6005,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1196,(R Z7579 u94 94),Z1196,Z1196⟩,(R u109 Z2360 109),Z3813⟩,⟨⟨Z352,Z6864,Z352,Z352⟩,(R u96 Z1602 96),(R u113 Z2612 113),Z4676⟩,⟨⟨(R Z692 u16 16),(R Z7044 u94 94),(R Z692 u16 16),(R Z692 u16 16)⟩,Z1955,Z3105,(R (R Z5096 u78 78) u86 86)⟩,⟨⟨(R Z1090 u86 86),(R Z7402 u94 94),(R Z1090 u86 86),(R Z1090 u86 86)⟩,Z2176,Z3500,(R (R (R Z5460 u56 56) u86 86) u120 120)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z6414 u94 94),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1276 u26 26),(R Z7654 u94 94),(R Z1276 u26 26),(R Z1276 u26 26)⟩,(R Z2485 u128 128),Z3880⟩,⟨⟨Z381,(R (R Z6923 u16 16) u94 94),Z381,Z381⟩,Z1742,(R u49 Z2700 49),Z4819⟩,⟨⟨Z812,Z7197,Z812,Z812⟩,Z1991,Z3211,(R (R Z5191 u78 78) u124 124)⟩,⟨⟨Z1108,Z7430,Z1108,Z1108⟩,(R u107 Z2227 107),Z3574,(R (R (R Z5528 u56 56) u91 91) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5734 u56 56) u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1161,Z7474,Z1161,Z1161⟩,(R u43 Z2252 43),Z3672⟩,⟨⟨Z261,Z6780,Z261,Z261⟩,⟨Z1474,(R Z7774 u94 94),Z1474,Z1474⟩,(R u113 Z2517 113),(R Z4208 u91 91)⟩,⟨⟨Z459,(R Z6950 u94 94),Z459,Z459⟩,Z1850,Z2831,(R (R (R Z4954 u76 76) u86 86) u91 91)⟩,⟨⟨Z941,(R Z7314 u16 16),Z941,Z941⟩,Z2058,Z3385,(R (R (R Z5336 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5834 u56 56) u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1183,(R Z7534 u94 94),Z1183,Z1183⟩,(R u109 Z2327 109),Z3721⟩,⟨⟨Z320,Z6823,Z320,Z320⟩,Z1583,(R u113 Z2555 113),(R Z4496 u91 91)⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z6980,(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,Z1884,(R (R Z2972 u26 26) u62 62),(R (R (R Z5047 u56 56) u76 76) u120 120)⟩,⟨⟨Z999,(R (R Z7362 u16 16) u94 94),Z999,Z999⟩,(R Z2096 u120 120),Z3460,(R (R (R (R Z5412 u56 56) u84 84) u120 120) u124 124)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z6034,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1200,(R Z7597 u94 94),Z1200,Z1200⟩,(R u45 (R u43 Z2393 43) 45),Z3823⟩,⟨⟨Z357,Z6872,Z357,Z357⟩,Z1612,Z2628,Z4708⟩,⟨⟨(R Z697 u16 16),(R Z7086 u94 94),(R Z697 u16 16),(R Z697 u16 16)⟩,Z1965,(R u126 (R u109 Z3139 109) 126),(R Z5114 u78 78)⟩,⟨⟨Z1096,(R Z7414 u94 94),Z1096,Z1096⟩,Z2202,Z3517,(R (R (R Z5477 u56 56) u86 86) u120 120)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z6590 u94 94),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u92 (R u90 Z1336 90) 92),(R Z7658 u94 94),(R u92 (R u90 Z1336 90) 92),(R u92 (R u90 Z1336 90) 92)⟩,(R u49 Z2492 49),Z3890⟩,⟨⟨Z388,(R Z6928 u16 16),Z388,Z388⟩,Z1756,(R u113 Z2718 113),(R (R Z4855 u56 56) u120 120)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z7218 u94 94),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z2017,Z3252,(R (R (R Z5204 u56 56) u84 84) u120 120)⟩,⟨⟨Z1112,Z7438,Z1112,Z1112⟩,(R u107 Z2232 107),Z3598,(R (R Z5568 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z5585 u124 124),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1149,(R Z7454 u94 94),Z1149,Z1149⟩,(R u107 Z2240 107),Z3620⟩,⟨⟨(R u1 Z206 1),Z6725,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u92 (R u90 Z1349 90) 92),Z7673,(R u92 (R u90 Z1349 90) 92),(R u92 (R u90 Z1349 90) 92)⟩,(R u113 Z2506 113),(R (R Z4060 u76 76) u84 84)⟩,⟨⟨Z394,Z6934,Z394,Z394⟩,Z1781,(R (R Z2756 u56 56) u62 62),(R (R Z4894 u56 56) u120 120)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z7293 u16 16),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z2043,(R u64 Z3270 64),(R (R Z5231 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5749 u56 56) u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1166,Z7496,Z1166,Z1166⟩,(R u45 Z2306 45),Z3684⟩,⟨⟨Z272,Z6788,Z272,Z272⟩,⟨Z1504,(R Z7789 u94 94),Z1504,Z1504⟩,(R u49 Z2528 49),(R Z4292 u84 84)⟩,⟨⟨(R u43 Z519 43),Z6963,(R u43 Z519 43),(R u43 Z519 43)⟩,Z1862,(R Z2836 u120 120),(R (R (R Z4963 u76 76) u86 86) u124 124)⟩,⟨⟨Z962,(R (R Z7323 u16 16) u94 94),Z962,Z962⟩,(R Z2072 u56 56),Z3432,(R (R (R Z5369 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5853 u56 56) u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1188,Z7567,Z1188,Z1188⟩,(R u45 Z2333 45),Z3758⟩,⟨⟨Z336,(R Z6850 u94 94),Z336,Z336⟩,Z1588,(R u49 Z2576 49),(R (R Z4540 u56 56) u120 120)⟩,⟨⟨(R u45 Z628 45),(R Z7003 u94 94),(R u45 Z628 45),(R u45 Z628 45)⟩,Z1889,(R u43 Z3005 43),(R (R (R Z5085 u78 78) u84 84) u124 124)⟩,⟨⟨Z1044,(R (R Z7367 u16 16) u94 94),Z1044,Z1044⟩,(R u45 (R u43 Z2103 43) 45),Z3467,(R (R Z5445 u86 86) u91 91)⟩⟩,⟨⟨⟨Z146,(R Z6273 u16 16),Z146,Z146⟩,⟨(R Z1222 u32 32),(R Z7602 u94 94),(R Z1222 u32 32),(R Z1222 u32 32)⟩,(R u109 (R u107 Z2420 107) 109),Z3854⟩,⟨⟨Z366,Z6904,Z366,Z366⟩,(R u96 (R u92 Z1668 92) 96),(R (R Z2678 u84 84) u124 124),(R (R (R Z4764 u56 56) u78 78) u120 120)⟩,⟨⟨Z750,(R Z7140 u94 94),Z750,Z750⟩,Z1981,(R u126 Z3201 126),(R (R (R Z5161 u56 56) u78 78) u120 120)⟩,⟨⟨Z1101,Z7421,Z1101,Z1101⟩,(R u43 Z2212 43),Z3546,(R (R Z5491 u86 86) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z5689 u56 56) u91 91) u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1154,(R Z7458 u94 94),Z1154,Z1154⟩,(R u43 Z2244 43),Z3639⟩,⟨⟨(R u65 Z227 65),(R Z6764 u16 16),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1383 u28 28),Z7707,(R Z1383 u28 28),(R Z1383 u28 28)⟩,(R u113 Z2510 113),(R (R (R Z4108 u56 56) u76 76) u120 120)⟩,⟨⟨Z399,Z6939,Z399,Z399⟩,(R u43 Z1793 43),(R (R Z2783 u86 86) u120 120),(R (R (R (R Z4917 u56 56) u76 76) u78 78) u120 120)⟩,⟨⟨(R Z904 u26 26),(R Z7299 u16 16),(R Z904 u26 26),(R Z904 u26 26)⟩,Z2048,Z3326,(R (R Z5281 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5807 u56 56) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1176,(R Z7513 u94 94),Z1176,Z1176⟩,(R u109 Z2315 109),Z3708⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z6800,(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,(R Z1515 u94 94),(R u49 Z2532 49),(R Z4328 u86 86)⟩,⟨⟨(R u107 Z551 107),Z6967,(R u107 Z551 107),(R u107 Z551 107)⟩,Z1875,(R u49 Z2902 49),(R (R (R Z5008 u56 56) u76 76) u120 120)⟩,⟨⟨(R (R Z986 u84 84) u91 91),(R Z7328 u16 16),(R (R Z986 u84 84) u91 91),(R (R Z986 u84 84) u91 91)⟩,Z2080,Z3437,(R (R Z5387 u84 84) u124 124)⟩⟩,⟨⟨⟨Z87,(R (R Z5865 u56 56) u120 120),Z87,Z87⟩,⟨Z1192,Z7573,Z1192,Z1192⟩,(R u109 Z2356 109),Z3764⟩,⟨⟨Z348,Z6857,Z348,Z348⟩,(R Z1594 u32 32),(R u113 Z2603 113),(R (R Z4636 u56 56) u120 120)⟩,⟨⟨(R u109 Z664 109),(R Z7007 u94 94),(R u109 Z664 109),(R u109 Z664 109)⟩,(R u109 Z1924 109),(R u107 Z3042 107),(R (R Z5093 u78 78) u86 86)⟩,⟨⟨Z1067,(R Z7383 u16 16),Z1067,Z1067⟩,Z2155,Z3493,(R (R (R Z5451 u86 86) u91 91) u124 124)⟩⟩,⟨⟨⟨Z160,(R Z6316 u94 94),Z160,Z160⟩,⟨(R (R (R Z1250 u84 84) u86 86) u120 120),Z7639,(R (R (R Z1250 u84 84) u86 86) u120 120),(R (R (R Z1250 u84 84) u86 86) u120 120)⟩,(R Z2482 u128 128),Z3866⟩,⟨⟨(R Z377 u16 16),(R Z6918 u16 16),(R Z377 u16 16),(R Z377 u16 16)⟩,(R u113 (R u65 Z1720 65) 113),(R u49 Z2682 49),(R Z4802 u86 86)⟩,⟨⟨Z775,(R (R Z7179 u16 16) u94 94),Z775,Z775⟩,Z1988,(R (R u126 (R Z3208 u94 94) 126) u128 128),(R (R (R Z5183 u56 56) u78 78) u120 120)⟩,⟨⟨Z1105,Z7427,Z1105,Z1105⟩,(R u43 Z2224 43),Z3557,(R (R (R Z5499 u56 56) u86 86) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z5704 u56 56) u91 91) u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1158,Z7464,Z1158,Z1158⟩,(R u43 Z2249 43),Z3654⟩,⟨⟨(R u65 Z237 65),(R Z6774 u16 16),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1467,(R Z7771 u94 94),Z1467,Z1467⟩,(R u113 Z2514 113),(R Z4172 u78 78)⟩,⟨⟨Z404,Z6944,Z404,Z404⟩,Z1837,Z2827,(R (R Z4934 u76 76) u124 124)⟩,⟨⟨(R Z908 u26 26),(R Z7305 u16 16),(R Z908 u26 26),(R Z908 u26 26)⟩,Z2053,Z3357,(R (R (R Z5307 u56 56) u120 120) u124 124)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5824 u56 56) u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1180,(R Z7531 u94 94),Z1180,Z1180⟩,(R u109 Z2324 109),Z3716⟩,⟨⟨Z308,Z6813,Z308,Z308⟩,(R (R (R Z1541 u26 26) u32 32) u62 62),(R u113 Z2552 113),(R Z4470 u91 91)⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z6975,(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,Z1880,(R (R Z2968 u26 26) u62 62),(R (R (R Z5038 u56 56) u76 76) u120 120)⟩,⟨⟨Z993,(R Z7338 u16 16),Z993,Z993⟩,Z2088,Z3454,(R (R (R Z5404 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z6006,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1197,Z7580,Z1197,Z1197⟩,(R u126 (R u109 Z2361 109) 126),Z3817⟩,⟨⟨Z353,Z6869,Z353,Z353⟩,(R u96 Z1606 96),(R u113 Z2614 113),(R (R Z4680 u56 56) u120 120)⟩,⟨⟨(R Z693 u16 16),(R Z7053 u16 16),(R Z693 u16 16),(R Z693 u16 16)⟩,Z1956,(R u45 Z3121 45),(R (R (R (R Z5098 u56 56) u78 78) u86 86) u120 120)⟩,⟨⟨(R Z1091 u86 86),Z7406,(R Z1091 u86 86),(R Z1091 u86 86)⟩,Z2177,Z3501,(R (R Z5461 u86 86) u124 124)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z6458 u94 94),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R Z1279 u26 26),(R Z7655 u94 94),(R Z1279 u26 26),(R Z1279 u26 26)⟩,(R Z2486 u128 128),Z3881⟩,⟨⟨Z382,(R Z6924 u16 16),Z382,Z382⟩,Z1746,(R u113 Z2708 113),(R (R Z4822 u56 56) u120 120)⟩,⟨⟨(R u96 Z813 96),Z7204,(R u96 Z813 96),(R u96 Z813 96)⟩,Z1993,(R u64 Z3213 64),(R Z5199 u84 84)⟩,⟨⟨Z1109,Z7432,Z1109,Z1109⟩,(R u107 Z2228 107),Z3575,(R (R Z5538 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5739 u56 56) u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1162,Z7481,Z1162,Z1162⟩,(R u107 Z2269 107),Z3674⟩,⟨⟨Z262,Z6781,Z262,Z262⟩,⟨Z1475,(R Z7777 u94 94),Z1475,Z1475⟩,(R u113 Z2521 113),(R (R Z4240 u56 56) u120 120)⟩,⟨⟨Z472,Z6955,Z472,Z472⟩,Z1853,Z2832,(R (R Z4957 u76 76) u86 86)⟩,⟨⟨Z953,(R Z7315 u16 16),Z953,Z953⟩,Z2060,Z3392,(R (R Z5337 u84 84) u124 124)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5839 u56 56) u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1184,(R Z7535 u94 94),Z1184,Z1184⟩,(R u109 Z2328 109),Z3724⟩,⟨⟨Z323,Z6824,Z323,Z323⟩,Z1584,(R u113 Z2556 113),(R (R (R Z4497 u56 56) u91 91) u120 120)⟩,⟨⟨Z618,(R Z6983 u94 94),Z618,Z618⟩,Z1885,(R u126 (R u90 Z2979 90) 126),(R (R (R (R Z5051 u56 56) u76 76) u120 120) u124 124)⟩,⟨⟨Z1001,(R (R Z7363 u16 16) u94 94),Z1001,Z1001⟩,(R Z2098 u120 120),Z3462,(R (R (R Z5414 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z6050,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1202,(R Z7598 u94 94),Z1202,Z1202⟩,(R u45 (R u43 Z2394 43) 45),Z3825⟩,⟨⟨Z359,(R Z6885 u16 16),Z359,Z359⟩,(R Z1624 u91 91),Z2648,(R (R (R Z4712 u56 56) u120 120) u124 124)⟩,⟨⟨(R Z746 u16 16),(R Z7098 u94 94),(R Z746 u16 16),(R Z746 u16 16)⟩,Z1967,(R u126 (R u109 Z3141 109) 126),(R (R (R (R Z5134 u56 56) u78 78) u91 91) u120 120)⟩,⟨⟨Z1097,Z7415,Z1097,Z1097⟩,Z2203,Z3519,(R (R Z5478 u86 86) u124 124)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z6716,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u92 (R u90 Z1337 90) 92),Z7662,(R u92 (R u90 Z1337 90) 92),(R u92 (R u90 Z1337 90) 92)⟩,(R u49 Z2495 49),Z4032⟩,⟨⟨Z390,(R Z6929 u16 16),Z390,Z390⟩,Z1768,(R u113 Z2720 113),(R (R Z4872 u56 56) u120 120)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z7229 u94 94),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z2018,(R Z3258 u128 128),(R (R Z5210 u86 86) u91 91)⟩,⟨⟨Z1113,Z7439,Z1113,Z1113⟩,(R u107 Z2233 107),Z3601,(R (R Z5573 u56 56) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17350 ok17350)
