import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1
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
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 511)) ||| mkLits n (v >>> 9)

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
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  stepTok depth mask st (w >>> 14)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 16383)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 14) &&& 16383)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 14) >>> 14) &&& 16383)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 14) >>> 14) >>> 14)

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
    let mask : Nat := 72057594037927935
    .w4 (x &&& mask) ((x >>> 56) &&& mask)
      ((x >>> 112) &&& mask) (x >>> 168)
  | d + 1, x =>
    let n := 224 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s28151 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 197939) (lf 3589) (lf 3589)) (node (lf 10351220159693830) (lf 27686640704) (lf 10351220159693830) (lf 10351220159693830)) (node (lf 14649952781) (lf 17069305270336) (lf 14649952781) (lf 14649952781)) (node (lf 6489131342348980264) (lf 5992632319232014) (lf 6489131342348980264) (lf 6489131342348980264))) (node (node (lf 22722974343) (lf 202089) (lf 22722974343) (lf 22722974343)) (node (lf 28595725) (lf 8950594840072216) (lf 28595725) (lf 28595725)) (node (lf 32401363601) (lf 15346491738124) (lf 32401363601) (lf 32401363601)) (node (lf 32409243343) (lf 15966582919216) (lf 32409243343) (lf 32409243343))) (node (node (lf 28097979021) (lf 14178131155998) (lf 28097979021) (lf 28097979021)) (node (lf 5588619149531696150) (lf 8950870523287582) (lf 5588619149531696150) (lf 5588619149531696150)) (node (lf 56994457) (lf 34415140912) (lf 56994457) (lf 56994457)) (node (lf 33353331) (lf 7331428127767588) (lf 33353331) (lf 33353331))) (node (node (lf 6484940155332744) (lf 17070935568468) (lf 6484940155332744) (lf 6484940155332744)) (node (lf 13578310213) (lf 14592978747446) (lf 13578310213) (lf 13578310213)) (node (lf 9022690991120544) (lf 8599298724896776) (lf 9022690991120544) (lf 9022690991120544)) (lf 34560930545))) (node (node (node (lf 99979) (lf 220481) (lf 99979) (lf 99979)) (node (lf 7663276583) (lf 17070116892750) (lf 7663276583) (lf 7663276583)) (node (lf 31867640461) (lf 17070915889216) (lf 31867640461) (lf 31867640461)) (node (lf 8742248285587656) (lf 14315164835860) (lf 8742248285587656) (lf 8742248285587656))) (node (node (lf 7048439728771716) (lf 200053) (lf 7048439728771716) (lf 7048439728771716)) (node (lf 44912271) (lf 17475181279256) (lf 44912271) (lf 44912271)) (node (lf 6128983214411523140) (lf 15349981936654) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 15195218481) (lf 16792290388024) (lf 15195218481) (lf 15195218481))) (node (node (lf 76309) (lf 51211318) (lf 76309) (lf 76309)) (node (lf 94777) (lf 7471616398224424) (lf 94777) (lf 94777)) (node (lf 63003) (lf 34421718636) (lf 63003) (lf 63003)) (node (lf 13237654830231608) (lf 6486041923969066) (lf 13237654830231608) (lf 13237654830231608))) (node (node (lf 79501) (lf 13764334227480) (lf 79501) (lf 79501)) (node (lf 54366919) (lf 17066890424374) (lf 54366919) (lf 54366919)) (node (lf 124651) (lf 14315162738700) (lf 124651) (lf 124651)) (lf 206083))) (node (node (node (lf 43324037) (lf 218445) (lf 43324037) (lf 43324037)) (node (lf 23800925861) (lf 10878110940184) (lf 23800925861) (lf 23800925861)) (node (lf 8389164252632206) (lf 17069306343496) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 62772907) (lf 14315704852516) (lf 62772907) (lf 62772907))) (node (node (lf 38083205) (lf 213919) (lf 38083205) (lf 38083205)) (node (lf 46486161) (lf 12528183700510) (lf 46486161) (lf 46486161)) (node (lf 36375) (lf 29978869816) (lf 36375) (lf 36375)) (node (lf 34557252305) (lf 16248977021032) (lf 34557252305) (lf 34557252305))) (node (node (lf 40184453) (lf 55674452) (lf 40184453) (lf 40184453)) (node (lf 33468804777) (lf 14041341788200) (lf 33468804777) (lf 33468804777)) (node (lf 32817757) (lf 13490527963144) (lf 32817757) (lf 32817757)) (node (lf 8777846451450040) (lf 8316179847344176) (lf 8777846451450040) (lf 8777846451450040))) (node (node (lf 7824008820896918) (lf 44113960) (lf 7824008820896918) (lf 7824008820896918)) (node (lf 5912387943877871624) (lf 33338486856) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 26511909) (lf 6204150601765900) (lf 26511909) (lf 26511909)) (lf 198933))) (node (node (node (lf 43848327) (lf 214359) (lf 43848327) (lf 43848327)) (node (lf 31321318057) (lf 33325903896) (lf 31321318057) (lf 31321318057)) (node (lf 28105874121) (lf 17482429036622) (lf 28105874121) (lf 28105874121)) (node (lf 32274502884) (lf 34403336230) (lf 32274502884) (lf 32274502884))) (node (node (lf 27824824975) (lf 42803264) (lf 27824824975) (lf 27824824975)) (node (lf 125619) (lf 16513910210590) (lf 125619) (lf 125619)) (node (lf 126615) (lf 34418280484) (lf 126615) (lf 126615)) (node (lf 16808995413) (lf 6485628801799204) (lf 16808995413) (lf 16808995413))) (node (node (lf 41758343) (lf 26894700608) (lf 41758343) (lf 41758343)) (node (lf 34141465758) (lf 8742239532539944) (lf 34141465758) (lf 34141465758)) (node (lf 130783) (lf 8385306272746504) (lf 130783) (lf 130783)) (node (lf 13449173917023294) (lf 8319479455993912) (lf 13449173917023294) (lf 13449173917023294))) (node (node (lf 20003) (lf 16517139849270) (lf 20003) (lf 20003)) (node (lf 7614145052117128) (lf 33341632596) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 62771943) (lf 8316587332369420) (lf 62771943) (lf 62771943)) (lf 220447)))) (node (node (node (node (lf 34323) (lf 207155) (lf 34323) (lf 34323)) (node (lf 60641959) (lf 33323806784) (lf 60641959) (lf 60641959)) (node (lf 5984586549879670796) (lf 14595931543616) (lf 5984586549879670796) (lf 5984586549879670796)) (node (lf 33483510503) (lf 8174200843947022) (lf 33483510503) (lf 33483510503))) (node (node (lf 27015844485) (lf 200045) (lf 27015844485) (lf 27015844485)) (node (lf 28592653) (lf 8739763483875352) (lf 28592653) (lf 28592653)) (node (lf 8458639374389392) (lf 14525347691532) (lf 8458639374389392) (lf 8458639374389392)) (node (lf 63299279) (lf 12668316446770) (lf 63299279) (lf 63299279))) (node (node (lf 28097987217) (lf 15419376713758) (lf 28097987217) (lf 28097987217)) (node (lf 33201943223) (lf 7895889108576286) (lf 33201943223) (lf 33201943223)) (node (lf 65385161) (lf 15350798256184) (lf 65385161) (lf 65385161)) (node (lf 66974455) (lf 8319476771639332) (lf 66974455) (lf 66974455))) (node (node (lf 7612490269928584) (lf 17484863044704) (lf 7612490269928584) (lf 7612490269928584)) (node (lf 28642218693) (lf 8739492632498230) (lf 28642218693) (lf 28642218693)) (node (lf 58983) (lf 8172551308057612) (lf 58983) (lf 58983)) (lf 34560667888))) (node (node (node (lf 3412485) (lf 202053) (lf 3412485) (lf 3412485)) (node (lf 14107824679) (lf 17074680295536) (lf 14107824679) (lf 14107824679)) (node (lf 8318658068976780) (lf 17074673999936) (lf 8318658068976780) (lf 8318658068976780)) (node (lf 8742248285573288) (lf 34401757204) (lf 8742248285573288) (lf 8742248285573288))) (node (node (lf 37558923) (lf 203659) (lf 37558923) (lf 37558923)) (node (lf 62738063) (lf 7048440515153950) (lf 62738063) (lf 62738063)) (node (lf 32939281045) (lf 29972572180) (lf 32939281045) (lf 32939281045)) (node (lf 12955629020815408) (lf 16243339876414) (lf 12955629020815408) (lf 12955629020815408))) (node (node (lf 9716662359303172) (lf 16517144830006) (lf 9716662359303172) (lf 9716662359303172)) (node (lf 7664849433) (lf 8949360036965416) (lf 7664849433) (lf 7664849433)) (node (lf 128733) (lf 7327988395808776) (lf 128733) (lf 128733)) (node (lf 34559356649) (lf 8597104265027626) (lf 34559356649) (lf 34559356649))) (node (node (lf 113313) (lf 17062869135384) (lf 113313) (lf 113313)) (node (lf 102985) (lf 54041664) (lf 102985) (lf 102985)) (node (lf 124579) (lf 34401753100) (lf 124579) (lf 124579)) (lf 220075))) (node (node (node (lf 51714693) (lf 216399) (lf 51714693) (lf 51714693)) (node (lf 24876765863) (lf 11565305712664) (lf 24876765863) (lf 24876765863)) (node (lf 10892384841) (lf 8740320219015244) (lf 10892384841) (lf 10892384841)) (node (lf 16806894187) (lf 16789606033444) (lf 16806894187) (lf 16806894187))) (node (node (lf 73231) (lf 221565) (lf 73231) (lf 73231)) (node (lf 32258740368) (lf 27690310686) (lf 32258740368) (lf 32258740368)) (node (lf 114393) (lf 31733923948) (lf 114393) (lf 114393)) (node (lf 9023792654438608) (lf 16799269709932) (lf 9023792654438608) (lf 9023792654438608))) (node (node (lf 109205) (lf 58820192) (lf 109205) (lf 109205)) (node (lf 65368729) (lf 22581116968) (lf 65368729) (lf 65368729)) (node (lf 59095765) (lf 16376746007560) (lf 59095765) (lf 59095765)) (node (lf 33356411) (lf 8386960908909616) (lf 33356411) (lf 33356411))) (node (node (lf 42286745) (lf 14178798574632) (lf 42286745) (lf 42286745)) (node (lf 28104298121) (lf 30118297676) (lf 28104298121) (lf 28104298121)) (node (lf 61196965) (lf 8315212942824460) (lf 61196965) (lf 61196965)) (lf 206101))) (node (node (node (lf 6977933276680327) (lf 211297) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 8175442375036068) (lf 14039194304536) (lf 8175442375036068) (lf 8175442375036068)) (node (lf 30253883081) (lf 17070916956244) (lf 30253883081) (lf 30253883081)) (node (lf 32274499788) (lf 13491876431914) (lf 32274499788) (lf 32274499788))) (node (node (lf 41754247) (lf 51195928) (lf 41754247) (lf 41754247)) (node (lf 125625) (lf 7191377027829790) (lf 125625) (lf 125625)) (node (lf 23374409) (lf 34418281510) (lf 23374409) (lf 23374409)) (node (lf 13097123769010260) (lf 8385584908751908) (lf 13097123769010260) (lf 13097123769010260))) (node (node (lf 78361) (lf 28505319488) (lf 78361) (lf 78361)) (node (lf 42966744120) (lf 47743030) (lf 42966744120) (lf 42966744120)) (node (lf 12391577405141072) (lf 7330462296989704) (lf 12391577405141072) (lf 12391577405141072)) (node (lf 34560931567) (lf 8317006360119358) (lf 34560931567) (lf 34560931567))) (node (node (lf 85667) (lf 73792) (lf 85667) (lf 85667)) (node (lf 8177645701662856) (lf 33344778336) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 64868007) (lf 17623898183692) (lf 64868007) (lf 64868007)) (lf 207141)))) (node (node (node (node (lf 83589) (lf 219447) (lf 83589) (lf 83589)) (node (lf 60649127) (lf 14595410405448) (lf 60649127) (lf 60649127)) (node (lf 27567950477) (lf 27412961344) (lf 27567950477) (lf 27567950477)) (node (lf 33483510501) (lf 8319473818849294) (lf 33483510501) (lf 33483510501))) (node (node (lf 27017945737) (lf 209263) (lf 27017945737) (lf 27017945737)) (node (lf 62743211) (lf 8458838260885528) (lf 62743211) (lf 62743211)) (node (lf 58963) (lf 15972885909516) (lf 58963) (lf 58963)) (node (lf 66969319) (lf 16241729263666) (lf 66969319) (lf 66969319))) (node (node (lf 7330465535302796) (lf 21918971934) (lf 7330465535302796) (lf 7330465535302796)) (node (lf 24608853655) (lf 8951420279105566) (lf 24608853655) (lf 24608853655)) (node (lf 47691) (lf 16247775352888) (lf 47691) (lf 47691)) (node (lf 64874167) (lf 17623904475172) (lf 64874167) (lf 64874167))) (node (node (lf 8140299) (lf 17487002139760) (lf 8140299) (lf 8140299)) (node (lf 28642216581) (lf 14043233425462) (lf 28642216581) (lf 28642216581)) (node (lf 120549) (lf 6906326220285964) (lf 120549) (lf 120549)) (lf 34559090912))) (node (node (node (lf 5511685) (lf 213321) (lf 5511685) (lf 5511685)) (node (lf 14105727525) (lf 17488070900856) (lf 14105727525) (lf 14105727525)) (node (lf 14918913551) (lf 34124396608) (lf 14918913551) (lf 14918913551)) (node (lf 28628523) (lf 8316176089247764) (lf 28628523) (lf 28628523))) (node (node (lf 40705675) (lf 215971) (lf 40705675) (lf 40705675)) (node (lf 16380783056014) (lf 8737290388000798) (lf 16380783056014) (lf 16380783056014)) (node (lf 8599858840176788) (lf 29973626916) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 32409244369) (lf 15969267273796) (lf 32409244369) (lf 32409244369))) (node (node (lf 18977856170500) (lf 34368) (lf 18977856170500) (lf 18977856170500)) (node (lf 16257413673) (lf 27692932136) (lf 16257413673) (lf 16257413673)) (node (lf 128723) (lf 7328538151626760) (lf 128723) (lf 128723)) (node (lf 34559355577) (lf 8316179042037802) (lf 34559355577) (lf 34559355577))) (node (node (lf 81439) (lf 41492510) (lf 81439) (lf 81439)) (node (lf 14114132549) (lf 65073216) (lf 14114132549) (lf 14114132549)) (node (lf 30724709) (lf 6485213263710220) (lf 30724709) (lf 30724709)) (lf 204041))) (node (node (node (lf 6907426824589445) (lf 211285) (lf 6907426824589445) (lf 6907426824589445)) (node (lf 31317118601) (lf 12527378394136) (lf 31317118601) (lf 31317118601)) (node (lf 15187877449) (lf 16520087396428) (lf 15187877449) (lf 15187877449)) (node (lf 29678157) (lf 12254388970534) (lf 29678157) (lf 29678157))) (node (node (lf 18564735573510) (lf 215423) (lf 18564735573510) (lf 18564735573510)) (node (lf 21043474088978) (lf 33327476766) (lf 21043474088978) (lf 21043474088978)) (node (lf 108231) (lf 14523474927652) (lf 108231) (lf 108231)) (node (lf 65923827) (lf 34423783540) (lf 65923827) (lf 65923827))) (node (node (lf 14430743) (lf 63014512) (lf 14430743) (lf 14430743)) (node (lf 8740695583) (lf 8458290652551208) (lf 8740695583) (lf 8740695583)) (node (lf 113365) (lf 6203737748031496) (lf 113365) (lf 113365)) (node (lf 34157225194) (lf 8319478382252080) (lf 34157225194) (lf 34157225194))) (node (node (lf 30241275545) (lf 22586390568) (lf 30241275545) (lf 30241275545)) (node (lf 31329718981) (lf 34144844876) (lf 31329718981) (lf 31329718981)) (node (lf 64342725) (lf 6908250365648908) (lf 64342725) (lf 64342725)) (lf 214297))) (node (node (node (lf 9291426234108932) (lf 218465) (lf 9291426234108932) (lf 9291426234108932)) (node (lf 8175442375035016) (lf 16513104904216) (lf 8175442375035016) (lf 8175442375035016)) (node (lf 32401366673) (lf 17486992439408) (lf 32401366673) (lf 32401366673)) (node (lf 17075330639) (lf 16378094476330) (lf 17075330639) (lf 17075330639))) (node (node (lf 23794622093) (lf 16513104905752) (lf 23794622093) (lf 23794622093)) (node (lf 125589) (lf 8739489411272734) (lf 125589) (lf 125589)) (node (lf 31769177) (lf 15349185540144) (lf 31769177) (lf 31769177)) (node (lf 65399509) (lf 8174890991509540) (lf 65399509) (lf 65399509))) (node (node (lf 9857674860046344) (lf 32263430208) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 99907) (lf 28501911606) (lf 99907) (lf 99907)) (node (lf 34553051857) (lf 7331012052807688) (lf 34553051857) (lf 34553051857)) (node (lf 34560925375) (lf 17623916009552) (lf 34560925375) (lf 34560925375))) (node (node (lf 26497573) (lf 55648340) (lf 26497573) (lf 26497573)) (node (lf 61709003) (lf 62978160) (lf 61709003) (lf 61709003)) (node (lf 16267923017) (lf 11428945218574) (lf 16267923017) (lf 16267923017)) (lf 202023)))) (node (node (node (node (lf 83591) (lf 211265) (lf 83591) (lf 83591)) (node (lf 6587436581) (lf 17481628449864) (lf 6587436581) (lf 6587436581)) (node (lf 29717011085) (lf 17070110579776) (lf 29717011085) (lf 29717011085)) (node (lf 33483510473) (lf 12116141563924) (lf 33483510473) (lf 33483510473))) (node (node (lf 7047339141565572) (lf 216433) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 50160271) (lf 8742237385056280) (lf 50160271) (lf 50160271)) (node (lf 124627) (lf 29972569102) (lf 124627) (lf 124627)) (node (lf 15195757161) (lf 13493755480120) (lf 15195757161) (lf 15195757161))) (node (node (lf 13380115) (lf 17480963652648) (lf 13380115) (lf 13380115)) (node (lf 8668436978558102) (lf 17063669198878) (lf 8668436978558102) (lf 8668436978558102)) (node (lf 63059) (lf 16797534316612) (lf 63059) (lf 63059)) (node (lf 127609) (lf 8316178505166886) (lf 127609) (lf 127609))) (node (node (lf 41760403) (lf 11565310955544) (lf 41760403) (lf 41760403)) (node (lf 8036632260609156) (lf 8740317266225206) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 120551) (lf 12116139466764) (lf 120551) (lf 120551)) (lf 201607))) (node (node (node (lf 18098693) (lf 211277) (lf 18098693) (lf 18098693)) (node (lf 7663276553) (lf 21246262296) (lf 7663276553) (lf 7663276553)) (node (lf 32132931275) (lf 8458844703336520) (lf 32132931275) (lf 32132931275)) (node (lf 62248651) (lf 12254120535076) (lf 62248651) (lf 62248651))) (node (node (lf 72205) (lf 199555) (lf 72205) (lf 72205)) (node (lf 17064489) (lf 7049402587835422) (lf 17064489) (lf 17064489)) (node (lf 45591) (lf 28366159920) (lf 45591) (lf 45591)) (node (lf 34557254377) (lf 15970877886544) (lf 34557254377) (lf 34557254377))) (node (node (lf 55913107) (lf 53560908) (lf 55913107) (lf 55913107)) (node (lf 48590505) (lf 33330098216) (lf 48590505) (lf 48590505)) (node (lf 128667) (lf 12116138418184) (lf 128667) (lf 128667)) (node (lf 33481405113) (lf 8389846321647658) (lf 33481405113) (lf 33481405113))) (node (node (lf 10069198377856014) (lf 16513918623774) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 5912387943877872708) (lf 27701320776) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 28625477) (lf 8174063136557068) (lf 28625477) (lf 28625477)) (lf 203021))) (node (node (node (lf 10231303) (lf 218453) (lf 10231303) (lf 10231303)) (node (lf 24874666633) (lf 27688737816) (lf 24874666633) (lf 24874666633)) (node (lf 15192072781) (lf 8742244632813646) (lf 15192072781) (lf 15192072781)) (node (lf 6561611630829422668) (lf 15965240741926) (lf 6561611630829422668) (lf 6561611630829422668))) (node (node (lf 21378702983) (lf 73763) (lf 21378702983) (lf 21378702983)) (node (lf 94899) (lf 14039999610910) (lf 94899) (lf 94899)) (node (lf 126687) (lf 15350793013284) (lf 126687) (lf 126687)) (node (lf 125557) (lf 8174203796737060) (lf 125557) (lf 125557))) (node (node (lf 40185479) (lf 99964) (lf 40185479) (lf 40185479)) (node (lf 50163359) (lf 8740315387177000) (lf 50163359) (lf 50163359)) (node (lf 65119) (lf 17614233421832) (lf 65119) (lf 65119)) (node (lf 26130210412636) (lf 8176268065409080) (lf 26130210412636) (lf 26130210412636))) (node (node (lf 59064977) (lf 13768360759350) (lf 59064977) (lf 59064977)) (node (lf 29180138121) (lf 54065230) (lf 29180138121) (lf 29180138121)) (node (lf 29151847) (lf 17615845089292) (lf 29151847) (lf 29151847)) (lf 210207))) (node (node (node (lf 9293627408781830) (lf 202083) (lf 9293627408781830) (lf 9293627408781830)) (node (lf 12867085) (lf 7261744967225368) (lf 12867085) (lf 12867085)) (node (lf 30253882001) (lf 15352396292104) (lf 30253882001) (lf 30253882001)) (node (lf 12885191691914318) (lf 12668048011312) (lf 12885191691914318) (lf 12885191691914318))) (node (node (lf 28097979023) (lf 51199006) (lf 28097979023) (lf 28097979023)) (node (lf 7664854567) (lf 7473126884546590) (lf 7664854567) (lf 7664854567)) (node (lf 31765017) (lf 15352406777904) (lf 31765017) (lf 31765017)) (node (lf 31780467) (lf 8315765919867940) (lf 31780467) (lf 31780467))) (node (node (lf 24870465161) (lf 16520106008652) (lf 24870465161) (lf 24870465161)) (node (lf 102083) (lf 47773750) (lf 102083) (lf 102083)) (node (lf 34553045665) (lf 8598474091169800) (lf 34553045665) (lf 34553045665)) (lf 9024756340341950)) (node (node (lf 15690632610948) (lf 73852) (lf 15690632610948) (lf 15690632610948)) (node (lf 105037) (lf 66649212) (lf 105037) (lf 105037)) (node (lf 15194165801) (lf 16239308625934) (lf 15194165801) (lf 15194165801)) (lf 197931))))) (node (node (node (node (node (lf 34309) (lf 199987) (lf 34309) (lf 34309)) (node (lf 5299825683971458054) (lf 28491950144) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 5984586550283113540) (lf 26876088384) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 6489412817325690920) (lf 6696319766251534) (lf 6489412817325690920) (lf 6489412817325690920))) (node (node (lf 27017941639) (lf 204137) (lf 27017941639) (lf 27017941639)) (node (lf 12864013) (lf 7473126079240216) (lf 12864013) (lf 12864013)) (node (lf 32405562001) (lf 15347297047564) (lf 32405562001) (lf 32405562001)) (node (lf 63299303) (lf 16241460828208) (lf 63299303) (lf 63299303))) (node (node (lf 23798817417) (lf 14182426123294) (lf 23798817417) (lf 23798817417)) (node (lf 5588619561984085014) (lf 8458426749328414) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 59093705) (lf 34418286640) (lf 59093705) (lf 59093705)) (node (lf 33353319) (lf 8316590553594916) (lf 33353319) (lf 33353319))) (node (node (lf 7610840062175368) (lf 17072537792608) (lf 7610840062175368) (lf 7610840062175368)) (node (lf 5840188786643076100) (lf 15417615614006) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 9022690990071968) (lf 17620139024392) (lf 9022690990071968) (lf 9022690990071968)) (lf 34560930529))) (node (node (node (lf 99987) (lf 222127) (lf 99987) (lf 99987)) (node (lf 6587436553) (lf 27686664270) (lf 6587436553) (lf 6587436553)) (node (lf 8318658068976836) (lf 28486707264) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 8742248285587624) (lf 15964432289812) (lf 8742248285587624) (lf 8742248285587624))) (node (node (lf 71179) (lf 205173) (lf 71179) (lf 71179)) (node (lf 50157199) (lf 6415121812836382) (lf 50157199) (lf 50157199)) (node (lf 6128138514200037396) (lf 16247764342798) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 12955629021876304) (lf 34408054840) (lf 12955629021876304) (lf 12955629021876304))) (node (node (lf 11415071251) (lf 24470388790) (lf 11415071251) (lf 11415071251)) (node (lf 8739122729) (lf 7893828866436136) (lf 8739122729) (lf 8739122729)) (node (lf 6237280849675981850) (lf 34422242926) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 13237654827085880) (lf 6697148158074922) (lf 13237654827085880) (lf 13237654827085880))) (node (node (lf 42281613) (lf 14039212136472) (lf 42281613) (lf 42281613)) (node (lf 52792967) (lf 17479207811126) (lf 52792967) (lf 52792967)) (node (lf 120515) (lf 15964430192652) (lf 120515) (lf 120515)) (lf 207763))) (node (node (node (lf 51712645) (lf 210255) (lf 51712645) (lf 51712645)) (node (lf 24874667685) (lf 22588444696) (lf 24874667685) (lf 24874667685)) (node (lf 8389164252630158) (lf 8953899817431112) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 65918635) (lf 15964972306468) (lf 65918635) (lf 65918635))) (node (node (lf 53813901) (lf 215421) (lf 53813901) (lf 53813901)) (node (lf 63267497) (lf 41451550) (lf 63267497) (lf 63267497)) (node (lf 60951) (lf 29980442686) (lf 60951) (lf 60951)) (node (lf 34557252273) (lf 16798732839016) (lf 34557252273) (lf 34557252273))) (node (node (lf 55915157) (lf 58769443) (lf 55915157) (lf 55915157)) (node (lf 33468804761) (lf 14591099699240) (lf 33468804761) (lf 33468804761)) (node (lf 24422989) (lf 14315161690120) (lf 24422989) (lf 24422989)) (node (lf 9024343482937528) (lf 17616928272432) (lf 9024343482937528) (lf 9024343482937528))) (node (node (lf 7824008820896910) (lf 22586359848) (lf 7824008820896910) (lf 7824008820896910)) (node (lf 31325523653) (lf 52492360) (lf 31325523653) (lf 31325523653)) (node (lf 62247653) (lf 6274519346467852) (lf 62247653) (lf 62247653)) (lf 199957))) (node (node (node (lf 52236935) (lf 218455) (lf 52236935) (lf 52236935)) (node (lf 31319216777) (lf 39909400) (lf 31319216777) (lf 31319216777)) (node (lf 30253883085) (lf 8741145926484052) (lf 30253883085) (lf 30253883085)) (node (lf 16524545476812) (lf 12117486886954) (lf 16524545476812) (lf 16524545476812))) (node (node (lf 54338191) (lf 51191872) (lf 54338191) (lf 54338191)) (node (lf 64317093) (lf 17063668121630) (lf 64317093) (lf 64317093)) (node (lf 8670640303869078) (lf 15348109172774) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 13097123769017444) (lf 6696735035905060) (lf 13097123769017444) (lf 13097123769017444))) (node (node (lf 48053911) (lf 27431573568) (lf 48053911) (lf 48053911)) (node (lf 8740696625) (lf 16515255558184) (lf 8740696625) (lf 8740696625)) (node (lf 114335) (lf 7330049980126216) (lf 114335) (lf 114335)) (node (lf 13449173914926142) (lf 8389848200695864) (lf 13449173914926142) (lf 13449173914926142))) (node (node (lf 22051) (lf 17066895667254) (lf 22051) (lf 22051)) (node (lf 8177095005538440) (lf 55638100) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 64869095) (lf 8177086793555980) (lf 64869095) (lf 64869095)) (lf 198949)))) (node (node (node (node (lf 4650039322884967428) (lf 208179) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 24606232199) (lf 37812288) (lf 24606232199) (lf 24606232199)) (node (lf 5984586550283110412) (lf 15420568410176) (lf 5984586550283110412) (lf 5984586550283110412)) (node (lf 32407670441) (lf 8174475721856014) (lf 32407670441) (lf 32407670441))) (node (node (lf 22722974341) (lf 197999) (lf 22722974341) (lf 22722974341)) (node (lf 46487207) (lf 14039206893592) (lf 46487207) (lf 46487207)) (node (lf 8459670569717904) (lf 15349981412364) (lf 8459670569717904) (lf 8459670569717904)) (node (lf 34288293583) (lf 13492950173746) (lf 34288293583) (lf 34288293583))) (node (node (lf 6203464102779016) (lf 16514593382430) (lf 6203464102779016) (lf 6203464102779016)) (node (lf 24878337687) (lf 8458839066191902) (lf 24878337687) (lf 24878337687)) (node (lf 56988313) (lf 14318369022008) (lf 56988313) (lf 56988313)) (node (lf 65400551) (lf 8389845516341284) (lf 65400551) (lf 65400551))) (node (node (lf 7612490269927560) (lf 17074685276272) (lf 7612490269927560) (lf 7612490269927560)) (node (lf 27567426181) (lf 13768355516470) (lf 27567426181) (lf 27567426181)) (node (lf 54851) (lf 11015017211916) (lf 54851) (lf 54851)) (lf 34560667872))) (node (node (node (lf 5509637) (lf 204101) (lf 5509637) (lf 5509637)) (node (lf 14103629321) (lf 32250067056) (lf 14103629321) (lf 14103629321)) (node (lf 8318657665534092) (lf 32244817984) (lf 8318657665534092) (lf 8318657665534092)) (node (lf 8742248285049000) (lf 6907426805663764) (lf 8742248285049000) (lf 8742248285049000))) (node (node (lf 40704651) (lf 211321) (lf 40704651) (lf 40704651)) (node (lf 13080367549582) (lf 7189178004557854) (lf 13080367549582) (lf 13080367549582)) (node (lf 8600134121530564) (lf 15348104454164) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 12955628752379952) (lf 16793095694398) (lf 12955628752379952) (lf 12955628752379952))) (node (node (lf 18977856170514) (lf 16518894641206) (lf 18977856170514) (lf 18977856170514)) (node (lf 16255315497) (lf 44073000) (lf 16255315497) (lf 16255315497)) (node (lf 113307) (lf 11014210853896) (lf 113307) (lf 113307)) (node (lf 34559356601) (lf 17615852953642) (lf 34559356601) (lf 34559356601))) (node (node (lf 76429) (lf 20438906904) (lf 76429) (lf 76429)) (node (lf 14112034373) (lf 55617600) (lf 14112034373) (lf 14112034373)) (node (lf 8530729332999330) (lf 5992632050796556) (lf 8530729332999330) (lf 8530729332999330)) (lf 222127))) (node (node (node (lf 43330181) (lf 218447) (lf 43330181) (lf 43330181)) (node (lf 23800925833) (lf 24467500056) (lf 23800925833) (lf 23800925833)) (node (lf 13040393805) (lf 14595942033484) (lf 13040393805) (lf 13040393805)) (node (lf 16805844557) (lf 34402811940) (lf 16805844557) (lf 16805844557))) (node (node (lf 10611334667) (lf 210303) (lf 10611334667) (lf 10611334667)) (node (lf 21035421025298) (lf 28495620126) (lf 21035421025298) (lf 21035421025298)) (node (lf 111303) (lf 67223200) (lf 111303) (lf 111303)) (node (lf 8495820645179568) (lf 34421686380) (lf 8495820645179568) (lf 8495820645179568))) (node (node (lf 55913093) (lf 62971939) (lf 55913093) (lf 55913093)) (node (lf 33468797593) (lf 17477328732200) (lf 33468797593) (lf 33468797593)) (node (lf 59095757) (lf 16789062871048) (lf 59095757) (lf 59095757)) (node (lf 32831083) (lf 17617733581872) (lf 32831083) (lf 32831083))) (node (node (lf 42286737) (lf 14591115438120) (lf 42286737) (lf 42286737)) (node (lf 31325523593) (lf 32265789516) (lf 31325523593) (lf 31325523593)) (node (lf 64346853) (lf 17615039779852) (lf 64346853) (lf 64346853)) (lf 208149))) (node (node (node (lf 70153) (lf 213345) (lf 70153) (lf 70153)) (node (lf 8174891678910600) (lf 14176633782296) (lf 8174891678910600) (lf 8174891678910600)) (node (lf 28105872017) (lf 8953901428043860) (lf 28105872017) (lf 28105872017)) (node (lf 122479) (lf 14316510158890) (lf 122479) (lf 122479))) (node (node (lf 54345359) (lf 21917368344) (lf 54345359) (lf 54345359)) (node (lf 64320165) (lf 7261745772531742) (lf 64320165) (lf 64320165)) (node (lf 31765077) (lf 15348110221354) (lf 31765077) (lf 31765077)) (node (lf 65399539) (lf 8596691142857764) (lf 65399539) (lf 65399539))) (node (node (lf 7656975893) (lf 30107549760) (lf 7656975893) (lf 7656975893)) (node (lf 42966744112) (lf 26891292726) (lf 42966744112) (lf 42966744112)) (node (lf 24202299619416) (lf 8174887233413128) (lf 24202299619416) (lf 24202299619416)) (node (lf 34560931519) (lf 8319481066606660) (lf 34560931519) (lf 34560931519))) (node (node (lf 87715) (lf 52502600) (lf 87715) (lf 87715)) (node (lf 104011) (lf 58783840) (lf 104011) (lf 104011)) (node (lf 60657319) (lf 17624971929612) (lf 60657319) (lf 60657319)) (lf 208165)))) (node (node (node (node (lf 99973) (lf 198969) (lf 99973) (lf 99973)) (node (lf 60640903) (lf 16519555768392) (lf 60640903) (lf 60640903)) (node (lf 31863445133) (lf 17482160576576) (lf 31863445133) (lf 31863445133)) (node (lf 32407669417) (lf 11291507836948) (lf 32407669417) (lf 32407669417))) (node (node (lf 27022140041) (lf 211313) (lf 27022140041) (lf 27022140041)) (node (lf 50160295) (lf 8740313239693336) (lf 50160295) (lf 50160295)) (node (lf 42515) (lf 16247763818508) (lf 42515) (lf 42515)) (node (lf 66969295) (lf 16791485081650) (lf 66969295) (lf 66969295))) (node (node (lf 7330465535302792) (lf 26213939230) (lf 7330465535302792) (lf 7330465535302792)) (node (lf 33199842983) (lf 8742238190362654) (lf 33199842983) (lf 33199842983)) (node (lf 63069) (lf 34418290744) (lf 63069) (lf 63069)) (node (lf 66973415) (lf 17624978221092) (lf 66973415) (lf 66973415))) (node (node (lf 81563) (lf 34134097020) (lf 81563) (lf 81563)) (node (lf 8036632798268098) (lf 8739904949361718) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 124645) (lf 11291505739788) (lf 124645) (lf 124645)) (lf 197891))) (node (node (node (lf 9705989) (lf 214345) (lf 9705989) (lf 9705989)) (node (lf 7661177353) (lf 34129116284) (lf 7661177353) (lf 7661177353)) (node (lf 6020685853485732934) (lf 8458294947518536) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 29152811) (lf 11429486808100) (lf 29152811) (lf 29152811))) (node (node (lf 44899979) (lf 217465) (lf 44899979) (lf 44899979)) (node (lf 16380783053966) (lf 11566111019038) (lf 16380783053966) (lf 16380783053966)) (node (lf 8600133718083732) (lf 29974151206) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 32409244337) (lf 16244145182788) (lf 32409244337) (lf 32409244337))) (node (node (lf 40184467) (lf 99904) (lf 40184467) (lf 40184467)) (node (lf 16257413657) (lf 28498241576) (lf 16257413657) (lf 16257413657)) (node (lf 108187) (lf 11291504691208) (lf 108187) (lf 108187)) (node (lf 33484559033) (lf 17616926699562) (lf 33484559033) (lf 33484559033))) (node (node (lf 10069194215795726) (lf 21244182558) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 10890807817) (lf 63552) (lf 10890807817) (lf 10890807817)) (node (lf 27576901) (lf 6696319497816076) (lf 27576901) (lf 27576901)) (lf 206089))) (node (node (node (lf 69127) (lf 212309) (lf 69127) (lf 69127)) (node (lf 24876765861) (lf 39878680) (lf 24876765861) (lf 24876765861)) (node (lf 15192072783) (lf 8953900354302028) (lf 15192072783) (lf 15192072783)) (node (lf 32823909) (lf 12666705834022) (lf 32823909) (lf 32823909))) (node (node (lf 21378702987) (lf 217471) (lf 21378702987) (lf 21378702987)) (node (lf 48064147) (lf 41482270) (lf 48064147) (lf 48064147)) (node (lf 126675) (lf 15348108648484) (lf 126675) (lf 126675)) (node (lf 64874163) (lf 5992772710976548) (lf 64874163) (lf 64874163))) (node (node (lf 14433815) (lf 65095288) (lf 14433815) (lf 14433815)) (node (lf 17062723127) (lf 14041354377256) (lf 17062723127) (lf 17062723127)) (node (lf 113357) (lf 7329637663262728) (lf 113357) (lf 113357)) (node (lf 13378667733375068) (lf 8601228238968880) (lf 13378667733375068) (lf 13378667733375068))) (node (node (lf 30241275537) (lf 17477333482536) (lf 30241275537) (lf 30241275537)) (node (lf 29178038921) (lf 28508203086) (lf 29178038921) (lf 29178038921)) (node (lf 64342693) (lf 8315625259687948) (lf 64342693) (lf 64342693)) (lf 217369))) (node (node (node (lf 9293625257364484) (lf 220075) (lf 9293625257364484) (lf 9293625257364484)) (node (lf 20492642436106) (lf 17062862815256) (lf 20492642436106) (lf 20492642436106)) (node (lf 30253882057) (lf 29972566024) (lf 30253882057) (lf 30253882057)) (node (lf 17074804303) (lf 16790411339818) (lf 17074804303) (lf 17074804303))) (node (node (lf 28089589389) (lf 17062862816792) (lf 28089589389) (lf 28089589389)) (node (lf 16792295131284) (lf 13765134290974) (lf 16792295131284) (lf 16792295131284)) (node (lf 25473561) (lf 15349990849584) (lf 25473561) (lf 25473561)) (node (lf 64342741) (lf 8315628480913444) (lf 64342741) (lf 64342741))) (node (node (lf 9857679021583380) (lf 42793024) (lf 9857679021583380) (lf 9857679021583380)) (node (lf 35395) (lf 30112530486) (lf 35395) (lf 35395)) (node (lf 34553049809) (lf 17616917786632) (lf 34553049809) (lf 34553049809)) (node (lf 34291445439) (lf 8390129521055848) (lf 34291445439) (lf 34291445439))) (node (node (lf 10280713976038404) (lf 58794080) (lf 10280713976038404) (lf 10280713976038404)) (node (lf 53843595) (lf 34154282096) (lf 53843595) (lf 53843595)) (node (lf 16267921993) (lf 11703823127566) (lf 16267921993) (lf 16267921993)) (lf 204071)))) (node (node (node (node (lf 99975) (lf 213313) (lf 99975) (lf 99975)) (node (lf 7661178405) (lf 16520092639308) (lf 7661178405) (lf 7661178405)) (node (lf 31864494733) (lf 27681397824) (lf 31864494733) (lf 31864494733)) (node (lf 33483510441) (lf 12253580518420) (lf 33483510441) (lf 33483510441))) (node (node (lf 7048438653193348) (lf 218023) (lf 7048438653193348) (lf 7048438653193348)) (node (lf 62750385) (lf 16513108074520) (lf 62750385) (lf 62750385)) (node (lf 108179) (lf 15346492262414) (lf 108179) (lf 108179)) (node (lf 15195757137) (lf 14318389207096) (lf 15195757137) (lf 15195757137))) (node (node (lf 47000211) (lf 47737891) (lf 47000211) (lf 47000211)) (node (lf 8668024526163094) (lf 8953894180286494) (lf 8668024526163094) (lf 8668024526163094)) (node (lf 42523) (lf 16247781644368) (lf 42523) (lf 42523)) (node (lf 16271069753) (lf 8177090283216934) (lf 16271069753) (lf 16271069753))) (node (node (lf 41760395) (lf 12527383637016) (lf 41760395) (lf 41760395)) (node (lf 8036632797480068) (lf 8951423500331062) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 124647) (lf 12253578421260) (lf 124647) (lf 124647)) (lf 203659))) (node (node (node (lf 18106885) (lf 212301) (lf 18106885) (lf 18106885)) (node (lf 14107828777) (lf 10878095211544) (lf 14107828777) (lf 14107828777)) (node (lf 32132931215) (lf 8741144315871304) (lf 32132931215) (lf 32132931215)) (node (lf 62248619) (lf 12666437398564) (lf 62248619) (lf 62248619))) (node (node (lf 18427023725572) (lf 201607) (lf 18427023725572) (lf 18427023725572)) (node (lf 29647401) (lf 7190140077239326) (lf 29647401) (lf 29647401)) (node (lf 61011) (lf 29976772656) (lf 61011) (lf 61011)) (node (lf 32408720049) (lf 16245755795536) (lf 32408720049) (lf 32408720049))) (node (node (lf 40184453) (lf 53577292) (lf 40184453) (lf 40184453)) (node (lf 48590489) (lf 44103720) (lf 48590489) (lf 48590489)) (node (lf 8811378329097370) (lf 12253577372680) (lf 8811378329097370) (lf 8811378329097370)) (node (lf 9024343486091480) (lf 8601227433662506) (lf 9024343486091480) (lf 9024343486091480))) (node (node (lf 5155429569463331854) (lf 17063674441758) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 5911824443228325896) (lf 28506630216) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 28625445) (lf 8314800625960972) (lf 28625445) (lf 28625445)) (lf 197903))) (node (node (node (lf 18619911) (lf 221525) (lf 18619911) (lf 18619911)) (node (lf 31321313957) (lf 28494047256) (lf 31321313957) (lf 31321313957)) (node (lf 15192072777) (lf 16520355831886) (lf 15192072777) (lf 15192072777)) (node (lf 32408721101) (lf 16240118650918) (lf 32408721101) (lf 32408721101))) (node (node (lf 38084231) (lf 83600) (lf 38084231) (lf 38084231)) (node (lf 64320179) (lf 14177439088670) (lf 64320179) (lf 64320179)) (node (lf 114327) (lf 14315684667428) (lf 114327) (lf 114327)) (node (lf 16808995443) (lf 8385310030842916) (lf 16808995443) (lf 16808995443))) (node (node (lf 48050839) (lf 66668158) (lf 48050839) (lf 48050839)) (node (lf 66944695) (lf 8741140020903976) (lf 66944695) (lf 66944695)) (node (lf 48671) (lf 6203875186985992) (lf 48671) (lf 48671)) (node (lf 26130208839772) (lf 8177092699136056) (lf 26130208839772) (lf 26130208839772))) (node (node (lf 30241272465) (lf 14043238668342) (lf 30241272465) (lf 30241272465)) (node (lf 31327621769) (lf 34145369166) (lf 31327621769) (lf 31327621769)) (node (lf 27577927) (lf 8315762698642444) (lf 27577927) (lf 27577927)) (lf 213279))) (node (node (node (lf 9293627408781828) (lf 207203) (lf 9293627408781828) (lf 9293627408781828)) (node (lf 28598827) (lf 7472851201331224) (lf 28598827) (lf 28598827)) (node (lf 32401365649) (lf 34418266120) (lf 32401365649) (lf 32401365649)) (node (lf 34288819947) (lf 13080364874800) (lf 34288819947) (lf 34288819947))) (node (node (lf 23794621065) (lf 26213908510) (lf 23794621065) (lf 23794621065)) (node (lf 8470687271) (lf 8458289310373918) (lf 8470687271) (lf 8470687271)) (node (lf 59093717) (lf 15972895346736) (lf 59093717) (lf 59093717)) (node (lf 33354359) (lf 8175440747327524) (lf 33354359) (lf 33354359))) (node (node (lf 24870464137) (lf 27431598156) (lf 24870464137) (lf 24870464137)) (node (lf 104131) (lf 34139077686) (lf 104131) (lf 104131)) (node (lf 9022690991124688) (lf 8177086256685064) (lf 9022690991124688) (lf 9022690991124688)) (lf 9024756338244798)) (node (node (lf 85543) (lf 66658430) (lf 85543) (lf 85543)) (node (lf 14651005509) (lf 14045636759616) (lf 14651005509) (lf 14651005509)) (node (lf 16267907625) (lf 16789064443918) (lf 16267907625) (lf 16267907625)) (lf 199979))))) (node (node (node (node (node (lf 5639) (lf 202035) (lf 5639) (lf 5639)) (node (lf 10351222038742022) (lf 30102569024) (lf 10351222038742022) (lf 10351222038742022)) (node (lf 5984022775292528652) (lf 17481623703616) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 6489413298765205544) (lf 8174063404992526) (lf 6489413298765205544) (lf 6489413298765205544))) (node (node (lf 20573393541) (lf 207209) (lf 20573393541) (lf 20573393541)) (node (lf 28598821) (lf 7895338547451928) (lf 28598821) (lf 28598821)) (node (lf 8459670569720008) (lf 15348102357004) (lf 8459670569720008) (lf 8459670569720008)) (node (lf 34288819919) (lf 16791216646192) (lf 34288819919) (lf 34288819919))) (node (node (lf 28093784713) (lf 14590448019486) (lf 28093784713) (lf 28093784713)) (node (lf 24878343847) (lf 8739901728136222) (lf 24878343847) (lf 24878343847)) (node (lf 65389273) (lf 34418287666) (lf 65389273) (lf 65389273)) (node (lf 33353271) (lf 8177090014781476) (lf 33353271) (lf 33353271))) (node (node (lf 7612490269928596) (lf 17072546181216) (lf 7612490269928596) (lf 7612490269928596)) (node (lf 5840189336398889988) (lf 16517131436086) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 52837) (lf 8389841758244872) (lf 52837) (lf 52837)) (lf 34560926433))) (node (node (node (lf 6836920372497540) (lf 198981) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 14105727527) (lf 17482433756238) (lf 14105727527) (lf 14105727527)) (node (lf 7754883078391948) (lf 17483234322496) (lf 7754883078391948) (lf 7754883078391948)) (node (lf 8460291869348008) (lf 16239310198804) (lf 8460291869348008) (lf 8460291869348008))) (node (node (lf 3938827) (lf 207221) (lf 3938827) (lf 3938827)) (node (lf 62740111) (lf 22590017566) (lf 62740111) (lf 62740111)) (node (lf 6128983214411523092) (lf 34418269198) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 12955629021876272) (lf 13494560786494) (lf 12955629021876272) (lf 12955629021876272))) (node (node (lf 11415071237) (lf 13768365740086) (lf 11415071237) (lf 11415071237)) (node (lf 8739122713) (lf 8738253802859560) (lf 8739122713) (lf 8739122713)) (node (lf 114397) (lf 34423815796) (lf 114397) (lf 114397)) (node (lf 13237654558650424) (lf 8174891796815914) (lf 13237654558650424) (lf 13237654558650424))) (node (node (lf 82581) (lf 14176651090968) (lf 82581) (lf 82581)) (node (lf 60661447) (lf 52465728) (lf 60661447) (lf 60661447)) (node (lf 120483) (lf 16239308101644) (lf 120483) (lf 120483)) (lf 208131))) (node (node (node (lf 39131781) (lf 213327) (lf 39131781) (lf 39131781)) (node (lf 22726658697) (lf 7048439709847576) (lf 22726658697) (lf 22726658697)) (node (lf 8389164117101710) (lf 17481623730248) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 61707947) (lf 16239850215460) (lf 61707947) (lf 61707947))) (node (node (lf 53811845) (lf 217469) (lf 53811845) (lf 53811845)) (node (lf 63267473) (lf 26885001246) (lf 63267473) (lf 63267473)) (node (lf 6165082517612825622) (lf 26348660292) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 32407659185) (lf 34420637800) (lf 32407659185) (lf 32407659185))) (node (node (lf 76421) (lf 58803808) (lf 76421) (lf 76421)) (node (lf 48583321) (lf 16515252387880) (lf 48583321) (lf 48583321)) (node (lf 32815701) (lf 15964429144072) (lf 32815701) (lf 32815701)) (node (lf 9024343214502072) (lf 8175854674803760) (lf 9024343214502072) (lf 9024343214502072))) (node (node (lf 7824008820894862) (lf 13766481711144) (lf 7824008820894862) (lf 7824008820894862)) (node (lf 27030030985) (lf 34143796296) (lf 27030030985) (lf 27030030985)) (node (lf 64344805) (lf 6485625580573708) (lf 64344805) (lf 64344805)) (lf 202005))) (node (node (node (lf 43855495) (lf 210267) (lf 43855495) (lf 43855495)) (node (lf 31321313929) (lf 34131213336) (lf 31321313929) (lf 31321313929)) (node (lf 32401366733) (lf 15421649502292) (lf 32401366733) (lf 32401366733)) (node (lf 32274502860) (lf 12254925841450) (lf 32274502860) (lf 32274502860))) (node (node (lf 41754251) (lf 32263446640) (lf 41754251) (lf 41754251)) (node (lf 94885) (lf 21238939678) (lf 94885) (lf 94885)) (node (lf 111193) (lf 15349182918694) (lf 111193) (lf 111193)) (node (lf 13096848487663700) (lf 7330053738222628) (lf 13096848487663700) (lf 13096848487663700))) (node (node (lf 48049799) (lf 27700010048) (lf 48049799) (lf 48049799)) (node (lf 21998972989488) (lf 17065011376168) (lf 21998972989488) (lf 21998972989488)) (node (lf 115297) (lf 17615038731272) (lf 115297) (lf 115297)) (node (lf 13449173378055230) (lf 8390123078604856) (lf 13449173378055230) (lf 13449173378055230))) (node (node (lf 26147) (lf 24465438774) (lf 26147) (lf 26147)) (node (lf 8177644761352328) (lf 34146942036) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 61197991) (lf 8389842295115788) (lf 61197991) (lf 61197991)) (lf 202021)))) (node (node (node (node (lf 69253) (lf 210231) (lf 69253) (lf 69253)) (node (lf 31052354215) (lf 34129116224) (lf 31052354215) (lf 31052354215)) (node (lf 28105348749) (lf 16520084232256) (lf 28105348749) (lf 28105348749)) (node (lf 33481412297) (lf 8175437794537486) (lf 33481412297) (lf 33481412297))) (node (node (lf 27017941637) (lf 203119) (lf 27017941637) (lf 27017941637)) (node (lf 50160299) (lf 8739900922829848) (lf 50160299) (lf 50160299)) (node (lf 8459670569193616) (lf 14312463441932) (lf 8459670569193616) (lf 8459670569193616)) (node (lf 66969323) (lf 14317583900722) (lf 66969323) (lf 66969323))) (node (node (lf 7329364009621640) (lf 16518888349726) (lf 7329364009621640) (lf 7329364009621640)) (node (lf 33200369319) (lf 8740314044999710) (lf 33200369319) (lf 33200369319)) (node (lf 65385113) (lf 15352408875064) (lf 65385113) (lf 65385113)) (node (lf 65400503) (lf 8390120394250276) (lf 65400503) (lf 65400503))) (node (node (lf 79387) (lf 17074693664880) (lf 79387) (lf 79387)) (node (lf 28641168005) (lf 8950598866604086) (lf 28641168005) (lf 28641168005)) (node (lf 6381115388755739682) (lf 5780426305054732) (lf 6381115388755739682) (lf 6381115388755739682)) (lf 34560663776))) (node (node (node (lf 9703941) (lf 206149) (lf 9703941) (lf 9703941)) (node (lf 7663276581) (lf 17486997159024) (lf 7663276581) (lf 7663276581)) (node (lf 8318658068973708) (lf 33318563904) (lf 8318658068973708) (lf 8318658068973708)) (node (lf 120427) (lf 17615041877012) (lf 120427) (lf 120427))) (node (node (lf 44898955) (lf 213369) (lf 44898955) (lf 44898955)) (node (lf 16380783056038) (lf 7470652983365662) (lf 16380783056038) (lf 16380783056038)) (node (lf 7755433910044820) (lf 34418272276) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 34557255405) (lf 34409627710) (lf 34557255405) (lf 34557255405))) (node (node (lf 9716662359303172) (lf 32803) (lf 9716662359303172) (lf 9716662359303172)) (node (lf 16255315481) (lf 26887622696) (lf 16255315481) (lf 16255315481)) (node (lf 114379) (lf 7328125834763272) (lf 114379) (lf 114379)) (node (lf 33485083321) (lf 8315766725174314) (lf 33485083321) (lf 33485083321))) (node (node (lf 113293) (lf 17475185998872) (lf 113293) (lf 113293)) (node (lf 9816541705) (lf 58769472) (lf 9816541705) (lf 9816541705)) (node (lf 117349) (lf 6203738284902412) (lf 117349) (lf 117349)) (lf 198921))) (node (node (node (lf 51718789) (lf 198993) (lf 51718789) (lf 51718789)) (node (lf 31319216807) (lf 7190139271932952) (lf 31319216807) (lf 31319216807)) (node (lf 15187877453) (lf 8741144852742220) (lf 15187877453) (lf 15187877453)) (node (lf 16806894157) (lf 11704633152550) (lf 16806894157) (lf 16806894157))) (node (node (lf 10611334663) (lf 211867) (lf 10611334663) (lf 10611334663)) (node (lf 21043474884130) (lf 30106239006) (lf 21043474884130) (lf 21043474884130)) (node (lf 126681) (lf 15346766466084) (lf 126681) (lf 126681)) (node (lf 9023792654426288) (lf 16799538145390) (lf 9023792654426288) (lf 9023792654426288))) (node (node (lf 77335) (lf 62998128) (lf 77335) (lf 77335)) (node (lf 17067308306584) (lf 7191378370007080) (lf 17067308306584) (lf 17067308306584)) (node (lf 115421) (lf 34401751048) (lf 115421) (lf 115421)) (node (lf 66975475) (lf 17618538891312) (lf 66975475) (lf 66975475))) (node (node (lf 59064991) (lf 16515260801064) (lf 59064991) (lf 59064991)) (node (lf 31327621829) (lf 33339535436) (lf 31327621829) (lf 31327621829)) (node (lf 62245573) (lf 6486037897437196) (lf 62245573) (lf 62245573)) (lf 211225))) (node (node (node (lf 9804452357) (lf 215393) (lf 9804452357) (lf 9804452357)) (node (lf 8175441434724488) (lf 14588952215576) (lf 8175441434724488) (lf 8175441434724488)) (node (lf 32405562063) (lf 17483234342996) (lf 32405562063) (lf 32405562063)) (node (lf 15195756111) (lf 15965777612842) (lf 15195756111) (lf 15195756111))) (node (node (lf 7258857692533894) (lf 14040690628632) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 84629) (lf 7472852006637598) (lf 84629) (lf 84629)) (node (lf 23374361) (lf 15349989276714) (lf 23374361) (lf 23374361)) (node (lf 64349909) (lf 17615046071332) (lf 64349909) (lf 64349909))) (node (node (lf 7656974857) (lf 30115938368) (lf 7656974857) (lf 7656974857)) (node (lf 21998972989488) (lf 27428165686) (lf 21998972989488) (lf 21998972989488)) (node (lf 24202299619408) (lf 17615844040712) (lf 24202299619408) (lf 24202299619408)) (node (lf 34560929519) (lf 8319482677219408) (lf 34560929519) (lf 34560929519))) (node (node (lf 91811) (lf 53551180) (lf 91811) (lf 91811)) (node (lf 20748875) (lf 34150087776) (lf 20748875) (lf 20748875)) (node (lf 8671741968485542) (lf 11015017736206) (lf 8671741968485542) (lf 8671741968485542)) (lf 197927)))) (node (node (node (node (lf 71303) (lf 205113) (lf 71303) (lf 71303)) (node (lf 8104935117636742) (lf 17069311586376) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 31864494789) (lf 14596199980096) (lf 31864494789) (lf 31864494789)) (node (lf 33481411273) (lf 11428946791444) (lf 33481411273) (lf 33481411273))) (node (node (lf 27022144137) (lf 213361) (lf 27022144137) (lf 27022144137)) (node (lf 46485135) (lf 14588962711576) (lf 46485135) (lf 46485135)) (node (lf 109267) (lf 16385202773004) (lf 109267) (lf 109267)) (node (lf 8953355324476622) (lf 34406481970) (lf 8953355324476622) (lf 8953355324476622))) (node (node (lf 7330465535301768) (lf 51204136) (lf 7330465535301768) (lf 7330465535301768)) (node (lf 6697699689188502) (lf 16513913380894) (lf 6697699689188502) (lf 6697699689188502)) (node (lf 47643) (lf 16247776925758) (lf 47643) (lf 47643)) (node (lf 66973367) (lf 8174891259944998) (lf 66973367) (lf 66973367))) (node (node (lf 79507) (lf 34142485628) (lf 79507) (lf 79507)) (node (lf 7473132551373956) (lf 14180672379958) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 117443) (lf 11428944694284) (lf 117443) (lf 117443)) (lf 199555))) (node (node (node (lf 18094597) (lf 216393) (lf 18094597) (lf 18094597)) (node (lf 14107824677) (lf 5921852599843864) (lf 14107824677) (lf 14107824677)) (node (lf 6020121941324106766) (lf 8951013599386696) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 62773995) (lf 11704364717092) (lf 62773995) (lf 62773995))) (node (node (lf 44906123) (lf 219513) (lf 44906123) (lf 44906123)) (node (lf 16380781481102) (lf 24469072926) (lf 16380781481102) (lf 16380781481102)) (node (lf 45639) (lf 28364587050) (lf 45639) (lf 45639)) (node (lf 34557255345) (lf 16793901000772) (lf 34557255345) (lf 34557255345))) (node (node (lf 40184467) (lf 52512328) (lf 40184467) (lf 40184467)) (node (lf 16255308313) (lf 30108860456) (lf 16255308313) (lf 16255308313)) (node (lf 128715) (lf 11428943645704) (lf 128715) (lf 128715)) (node (lf 34559349465) (lf 8316591358901290) (lf 34559349465) (lf 34559349465))) (node (node (lf 10069198377858070) (lf 13765139533854) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 14112033289) (lf 66649152) (lf 14112033289) (lf 14112033289)) (node (lf 27576869) (lf 6907425731921932) (lf 27576869) (lf 27576869)) (lf 208137))) (node (node (node (lf 3936775) (lf 214357) (lf 3936775) (lf 3936775)) (node (lf 23800924809) (lf 26883428376) (lf 23800924809) (lf 23800924809)) (node (lf 13040392777) (lf 17482160601164) (lf 13040392777) (lf 13040392777)) (node (lf 28625485) (lf 13491339560998) (lf 28625485) (lf 28625485))) (node (node (lf 38084235) (lf 219519) (lf 38084235) (lf 38084235)) (node (lf 63794867) (lf 34132786206) (lf 63794867) (lf 63794867)) (node (lf 108183) (lf 15349182394404) (lf 108183) (lf 108183)) (node (lf 65922739) (lf 6203878945082404) (lf 65922739) (lf 65922739))) (node (node (lf 40185491) (lf 65111672) (lf 40185491) (lf 40185491)) (node (lf 17062723103) (lf 7895890450753576) (lf 17062723103) (lf 17062723103)) (node (lf 49759) (lf 8174062599686152) (lf 49759) (lf 49759)) (node (lf 26130210416748) (lf 17623907620912) (lf 26130210416748) (lf 26130210416748))) (node (node (lf 42283665) (lf 47783990) (lf 42283665) (lf 42283665)) (node (lf 31325522569) (lf 32266313806) (lf 31325522569) (lf 31325522569)) (node (lf 60132005) (lf 8385994004389900) (lf 60132005) (lf 60132005)) (lf 218393))) (node (node (node (lf 9293627404848132) (lf 221537) (lf 9293627404848132) (lf 9293627404848132)) (node (lf 31451858058) (lf 20433633304) (lf 31451858058) (lf 31451858058)) (node (lf 28105347729) (lf 15349980363784) (lf 28105347729) (lf 28105347729)) (node (lf 17074802255) (lf 34404384810) (lf 17074802255) (lf 17074802255))) (node (node (lf 28089589385) (lf 20433634840) (lf 28089589385) (lf 28089589385)) (node (lf 93751) (lf 8950595645378590) (lf 93751) (lf 93751)) (node (lf 31765065) (lf 14526162438192) (lf 31765065) (lf 31765065)) (node (lf 17075377129684) (lf 8597103459721252) (lf 17075377129684) (lf 17075377129684))) (node (node (lf 9857679021583368) (lf 51181632) (lf 9857679021583368) (lf 9857679021583368)) (node (lf 36419) (lf 32260022326) (lf 36419) (lf 36419)) (node (lf 30255981217) (lf 7331424369671176) (lf 30255981217) (lf 30255981217)) (node (lf 34291441343) (lf 17624997095532) (lf 34291441343) (lf 34291441343))) (node (node (lf 60117669) (lf 62988400) (lf 60117669) (lf 60117669)) (node (lf 54367883) (lf 65075320) (lf 54367883) (lf 54367883)) (node (lf 16270021193) (lf 12116139991054) (lf 16270021193) (lf 16270021193)) (lf 207143)))) (node (node (node (node (lf 75403) (lf 215361) (lf 75403) (lf 75403)) (node (lf 5513169417) (lf 17069848457292) (lf 5513169417) (lf 5513169417)) (node (lf 31867640517) (lf 15421642156096) (lf 31867640517) (lf 31867640517)) (node (lf 32407655081) (lf 12665897381908) (lf 32407655081) (lf 32407655081))) (node (node (lf 7048439726935172) (lf 219505) (lf 7048439726935172) (lf 7048439726935172)) (node (lf 62743183) (lf 8953343619162136) (lf 62743183) (lf 62743183)) (node (lf 109141) (lf 15347297571854) (lf 109141) (lf 109141)) (node (lf 15195230801) (lf 15967656661048) (lf 15195230801) (lf 15195230801))) (node (node (lf 47001235) (lf 47793718) (lf 47001235) (lf 47001235)) (node (lf 8668436978551958) (lf 17475986585630) (lf 8668436978551958) (lf 8668436978551958)) (node (lf 63051) (lf 16248963387475) (lf 63051) (lf 63051)) (node (lf 13237654830239832) (lf 8319477040074790) (lf 13237654830239832) (lf 13237654830239832))) (node (node (lf 82587) (lf 39919640) (lf 82587) (lf 82587)) (node (lf 101959) (lf 15417622970422) (lf 101959) (lf 101959)) (node (lf 118467) (lf 12665895284748) (lf 118467) (lf 118467)) (lf 204035))) (node (node (node (lf 37032581) (lf 215373) (lf 37032581) (lf 37032581)) (node (lf 14105727497) (lf 8455127409114136) (lf 14105727497) (lf 14105727497)) (node (lf 8389164252632262) (lf 8742243827507272) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 65920747) (lf 13078754262052) (lf 65920747) (lf 65920747))) (node (node (lf 38083211) (lf 211325) (lf 38083211) (lf 38083211)) (node (lf 29655601) (lf 7471615056047134) (lf 29655601) (lf 29655601)) (node (lf 48663) (lf 28366684210) (lf 48663) (lf 48663)) (node (lf 34557254353) (lf 16795511613520) (lf 34557254353) (lf 34557254353))) (node (node (lf 78485) (lf 54101582) (lf 78485) (lf 78485)) (node (lf 65368759) (lf 34135407656) (lf 65368759) (lf 65368759)) (node (lf 25475669) (lf 12665894236168) (lf 25475669) (lf 25475669)) (node (lf 9024343486091448) (lf 17624979793962) (lf 9024343486091448) (lf 9024343486091448))) (node (node (lf 25677344399) (lf 21244213278) (lf 25677344399) (lf 25677344399)) (node (lf 5912387942937561096) (lf 30117249096) (lf 5912387942937561096) (lf 5912387942937561096)) (node (lf 30722629) (lf 8385169370662924) (lf 30722629) (lf 30722629)) (lf 200975))) (node (node (node (lf 37556871) (lf 210263) (lf 37556871) (lf 37556871)) (node (lf 31317117577) (lf 30104666136) (lf 31317117577) (lf 31317117577)) (node (lf 11829656495364168) (lf 17070111649870) (lf 11829656495364168) (lf 11829656495364168)) (node (lf 32408718029) (lf 16377557605414) (lf 32408718029) (lf 32408718029))) (node (node (lf 27821153927) (lf 73795) (lf 27821153927) (lf 27821153927)) (node (lf 91813) (lf 14589757521950) (lf 91813) (lf 91813)) (node (lf 126663) (lf 15352403632164) (lf 126663) (lf 126663)) (node (lf 16807945813) (lf 6204153822991396) (lf 16807945813) (lf 16807945813))) (node (node (lf 41758355) (lf 66684542) (lf 41758355) (lf 41758355)) (node (lf 34275683999) (lf 15415743922216) (lf 34275683999) (lf 34275683999)) (node (lf 115423) (lf 7329775102217224) (lf 115423) (lf 115423)) (node (lf 130687) (lf 8317830188539960) (lf 130687) (lf 130687))) (node (node (lf 15414813339792) (lf 14180677622838) (lf 15414813339792) (lf 15414813339792)) (node (lf 31329718921) (lf 30120394836) (lf 31329718921) (lf 31329718921)) (node (lf 27577895) (lf 8175437526102028) (lf 27577895) (lf 27577895)) (lf 215327))) (node (node (node (lf 20573393543) (lf 199017) (lf 20573393543) (lf 20573393543)) (node (lf 11291149) (lf 8739488605966360) (lf 11291149) (lf 11291149)) (node (lf 32405562057) (lf 15343538936844) (lf 32405562057) (lf 32405562057)) (node (lf 63299307) (lf 13492681738288) (lf 63299307) (lf 63299307))) (node (node (lf 28089588361) (lf 13765814292510) (lf 28089588361) (lf 28089588361)) (node (lf 8470160935) (lf 8739764289181726) (lf 8470160935) (lf 8470160935)) (node (lf 56994505) (lf 16247773255728) (lf 56994505) (lf 56994505)) (node (lf 31780455) (lf 8316178236731428) (lf 31780455) (lf 31780455))) (node (node (lf 24872563337) (lf 15421659725908) (lf 24872563337) (lf 24872563337)) (node (lf 100933) (lf 13768341880886) (lf 100933) (lf 100933)) (node (lf 7931769028452512) (lf 8317823746088968) (lf 7931769028452512) (lf 7931769028452512)) (lf 9024755801373886)) (node (node (lf 10347921624810502) (lf 26881331264) (lf 10347921624810502) (lf 10347921624810502)) (node (lf 10891856397) (lf 14595394670656) (lf 10891856397) (lf 10891856397)) (node (lf 6489413298765219912) (lf 34401754126) (lf 6489413298765219912) (lf 6489413298765219912)) (lf 203051))))) (node (node (node (node (node (lf 9735) (lf 205107) (lf 9735) (lf 9735)) (node (lf 48059047) (lf 32250060864) (lf 48059047) (lf 48059047)) (node (lf 5984586550283113484) (lf 14183613110336) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 6489413298764681256) (lf 8314800894396430) (lf 6489413298764681256) (lf 6489413298764681256))) (node (node (lf 22720877189) (lf 209257) (lf 22720877189) (lf 22720877189)) (node (lf 28598797) (lf 8458288505067544) (lf 28598797) (lf 28598797)) (node (lf 7895689420968080) (lf 15349176102924) (lf 7895689420968080) (lf 7895689420968080)) (node (lf 66970351) (lf 34405957680) (lf 66970351) (lf 66970351))) (node (node (lf 28097979017) (lf 15415081746462) (lf 28097979017) (lf 28097979017)) (node (lf 25684176551) (lf 14177451154462) (lf 25684176551) (lf 25684176551)) (node (lf 59093657) (lf 15349992946744) (lf 59093657) (lf 59093657)) (node (lf 65400563) (lf 8317827504185380) (lf 65400563) (lf 65400563))) (node (node (lf 7612489329617032) (lf 17484854656096) (lf 7612489329617032) (lf 7612489329617032)) (node (lf 5840189336935760900) (lf 17066889347126) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 54887) (lf 5780013988191244) (lf 54887) (lf 54887)) (lf 34559353569))) (node (node (node (lf 68101) (lf 200005) (lf 68101) (lf 68101)) (node (lf 7661178377) (lf 17072532811872) (lf 7661178377) (lf 7661178377)) (node (lf 8317833031813260) (lf 17072526508096) (lf 8317833031813260) (lf 8317833031813260)) (node (lf 8741766846058664) (lf 16789066016788) (lf 8741766846058664) (lf 8741766846058664))) (node (node (lf 11279883) (lf 209269) (lf 11279883) (lf 11279883)) (node (lf 50155151) (lf 11566095290398) (lf 50155151) (lf 50155151)) (node (lf 32940337861) (lf 28361959444) (lf 32940337861) (lf 32940337861)) (node (lf 12955629021863984) (lf 15968461967422) (lf 12955629021863984) (lf 12955629021863984))) (node (node (lf 18969802318852) (lf 13770115551286) (lf 18969802318852) (lf 18969802318852)) (node (lf 16257413687) (lf 12529525877800) (lf 16257413687) (lf 16257413687)) (node (lf 113355) (lf 11013942417416) (lf 113355) (lf 113355)) (node (lf 33485089513) (lf 8315629286219818) (lf 33485089513) (lf 33485089513))) (node (node (lf 82573) (lf 14588967954456) (lf 82573) (lf 82573)) (node (lf 54365831) (lf 53516352) (lf 54365831) (lf 54365831)) (node (lf 124611) (lf 16789063919628) (lf 124611) (lf 124611)) (lf 209815))) (node (node (node (lf 43326085) (lf 215375) (lf 43326085) (lf 43326085)) (node (lf 31317118629) (lf 7189177199251480) (lf 31317118629) (lf 31317118629)) (node (lf 107089) (lf 8458845240207436) (lf 107089) (lf 107089)) (node (lf 121453) (lf 16377289169956) (lf 121453) (lf 121453))) (node (node (lf 14038137640068) (lf 219517) (lf 14038137640068) (lf 14038137640068)) (node (lf 32392958609) (lf 27421874206) (lf 32392958609) (lf 32392958609)) (node (lf 111315) (lf 31730778220) (lf 111315) (lf 111315)) (node (lf 34557239985) (lf 16386952846444) (lf 34557239985) (lf 34557239985))) (node (node (lf 55913093) (lf 58769475) (lf 55913093) (lf 55913093)) (node (lf 65368745) (lf 17065010298920) (lf 65368745) (lf 65368745)) (node (lf 32815693) (lf 16239307053064) (lf 32815693) (lf 32815693)) (node (lf 128635) (lf 8316592164207664) (lf 128635) (lf 128635))) (node (node (lf 7824008685366414) (lf 14041359620136) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 31327621831) (lf 28507678796) (lf 31327621831) (lf 31327621831)) (node (lf 61196997) (lf 6696731814679564) (lf 61196997) (lf 61196997)) (lf 205077))) (node (node (node (lf 52252295) (lf 207763) (lf 52252295) (lf 52252295)) (node (lf 6486041818646664) (lf 13764315349016) (lf 6486041818646664) (lf 6486041818646664)) (node (lf 28105874065) (lf 16521161138260) (lf 28105874065) (lf 28105874065)) (node (lf 31871060172) (lf 12667242704938) (lf 31871060172) (lf 31871060172))) (node (node (lf 54337163) (lf 42807320) (lf 54337163) (lf 54337163)) (node (lf 94869) (lf 17475986554910) (lf 94869) (lf 94869)) (node (lf 25473621) (lf 15349988228134) (lf 25473621) (lf 25473621)) (node (lf 13097123365570644) (lf 8315216164049956) (lf 13097123365570644) (lf 13097123365570644))) (node (node (lf 6414433838244998) (lf 28496930880) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 21998972989488) (lf 17477328762920) (lf 21998972989488) (lf 21998972989488)) (node (lf 12391577405141072) (lf 6697143594672136) (lf 12391577405141072) (lf 12391577405141072)) (node (lf 34560931575) (lf 17623909718072) (lf 34560931575) (lf 34560931575))) (node (node (lf 84643) (lf 17479212530742) (lf 84643) (lf 84643)) (node (lf 8177645701663880) (lf 32271032416) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 62770855) (lf 8390117173024780) (lf 62770855) (lf 62770855)) (lf 204069)))) (node (node (node (node (lf 71301) (lf 214327) (lf 71301) (lf 71301)) (node (lf 48057991) (lf 14183093541960) (lf 48057991) (lf 48057991)) (node (lf 31863445189) (lf 17069842143296) (lf 31863445189) (lf 31863445189)) (node (lf 33481412265) (lf 8316175283941390) (lf 33481412265) (lf 33481412265))) (node (node (lf 22722978441) (lf 205711) (lf 22722978441) (lf 22722978441)) (node (lf 46487183) (lf 14176645848088) (lf 46487183) (lf 46487183)) (node (lf 43603) (lf 15352397340684) (lf 43603) (lf 43603)) (node (lf 34288291535) (lf 15966851354674) (lf 34288291535) (lf 34288291535))) (node (node (lf 7330463521249416) (lf 17064349200414) (lf 7330463521249416) (lf 7330463521249416)) (node (lf 25683650215) (lf 14589768017950) (lf 25683650215) (lf 25683650215)) (node (lf 8741146621743256) (lf 15972897443896) (lf 8741146621743256) (lf 8741146621743256)) (node (lf 66973427) (lf 8601226628356132) (lf 66973427) (lf 66973427))) (node (node (lf 8140307) (lf 32263436400) (lf 8140307) (lf 8140307)) (node (lf 30791801541) (lf 8739767510407222) (lf 30791801541) (lf 30791801541)) (node (lf 118501) (lf 6202638773266444) (lf 118501) (lf 118501)) (lf 17695061958880))) (node (node (node (lf 18092549) (lf 211273) (lf 18092549) (lf 18092549)) (node (lf 6587435529) (lf 33323808888) (lf 6587435529) (lf 6587435529)) (node (lf 14919441935) (lf 17488066179136) (lf 14919441935) (lf 14919441935)) (node (lf 29153899) (lf 8315626333429780) (lf 29153899) (lf 29153899))) (node (node (lf 53287563) (lf 214393) (lf 53287563) (lf 53287563)) (node (lf 16378902432910) (lf 8455815409192990) (lf 16378902432910) (lf 16378902432910)) (node (lf 8600134121530516) (lf 28363014180) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 32409246385) (lf 14319999819844) (lf 32409246385) (lf 32409246385))) (node (node (lf 18977855382532) (lf 83520) (lf 18977855382532) (lf 18977855382532)) (node (lf 8739115545) (lf 27424495656) (lf 8739115545) (lf 8739115545)) (node (lf 114331) (lf 11015016163336) (lf 114331) (lf 114331)) (node (lf 34559355625) (lf 8175441552633898) (lf 34559355625) (lf 34559355625))) (node (node (lf 15139800164492) (lf 11566116261918) (lf 15139800164492) (lf 15139800164492)) (node (lf 14112034313) (lf 62971968) (lf 14112034313) (lf 14112034313)) (node (lf 28627557) (lf 6274107029604364) (lf 28627557) (lf 28627557)) (lf 200969))) (node (node (node (lf 51726981) (lf 203089) (lf 51726981) (lf 51726981)) (node (lf 31321313959) (lf 7893826718952472) (lf 31321313959) (lf 31321313959)) (node (lf 13040393801) (lf 8952251086848076) (lf 13040393801) (lf 13040393801)) (node (lf 32825965) (lf 12116950016038) (lf 32825965) (lf 32825965))) (node (node (lf 18564731638790) (lf 213375) (lf 18564731638790) (lf 18564731638790)) (node (lf 10774259140674578) (lf 32253730846) (lf 10774259140674578) (lf 10774259140674578)) (node (lf 111255) (lf 15347303339044) (lf 111255) (lf 111255)) (node (lf 30729779) (lf 34422210670) (lf 30729779) (lf 30729779))) (node (node (lf 8139287) (lf 62971971) (lf 8139287) (lf 8139287)) (node (lf 97855) (lf 7472853348814888) (lf 97855) (lf 97855)) (node (lf 58043085) (lf 5851894024521736) (lf 58043085) (lf 58043085)) (node (lf 66975467) (lf 8317829114798128) (lf 66975467) (lf 66975467))) (node (node (lf 21650813585) (lf 17065016619048) (lf 21650813585) (lf 21650813585)) (node (lf 28104297097) (lf 53540940) (lf 28104297097) (lf 28104297097)) (node (lf 62245541) (lf 6697144131543052) (lf 62245541) (lf 62245541)) (lf 213273))) (node (node (node (lf 9808654857) (lf 217441) (lf 9808654857) (lf 9808654857)) (node (lf 8175442375036040) (lf 15413589082136) (lf 8175442375036040) (lf 8175442375036040)) (node (lf 30253883025) (lf 17074675052656) (lf 30253883025) (lf 30253883025)) (node (lf 15195754063) (lf 16240655521834) (lf 15195754063) (lf 15195754063))) (node (node (lf 19499129481) (lf 14044985595928) (lf 19499129481) (lf 19499129481)) (node (lf 125605) (lf 8458014432464926) (lf 125605) (lf 125605)) (node (lf 25473609) (lf 34418283562) (lf 25473609) (lf 25473609)) (node (lf 65399525) (lf 6697147352768548) (lf 65399525) (lf 65399525))) (node (node (lf 9855475836790792) (lf 32255041600) (lf 9855475836790792) (lf 9855475836790792)) (node (lf 42966741040) (lf 27696602166) (lf 42966741040) (lf 42966741040)) (node (lf 24202299617360) (lf 7330599735944200) (lf 24202299617360) (lf 24202299617360)) (node (lf 34560929471) (lf 8390126299830352) (lf 34560929471) (lf 34560929471))) (node (node (lf 84517) (lf 54075470) (lf 84517) (lf 84517)) (node (lf 54368971) (lf 33348972656) (lf 54368971) (lf 54368971)) (node (lf 119401) (lf 11291506264078) (lf 119401) (lf 119401)) (lf 200999)))) (node (node (node (node (lf 75399) (lf 209815) (lf 75399) (lf 75399)) (node (lf 86569) (lf 26881357896) (lf 86569) (lf 86569)) (node (lf 28105345677) (lf 16520352668736) (lf 28105345677) (lf 28105345677)) (node (lf 33481411241) (lf 11703824700436) (lf 33481411241) (lf 33481411241))) (node (node (lf 5921439234722948) (lf 215409) (lf 5921439234722948) (lf 5921439234722948)) (node (lf 62743207) (lf 8951419473799192) (lf 62743207) (lf 62743207)) (node (lf 108227) (lf 34418268172) (lf 108227) (lf 108227)) (node (lf 123505) (lf 13081438616632) (lf 123505) (lf 123505))) (node (node (lf 75283) (lf 22591340584) (lf 75283) (lf 75283)) (node (lf 8668436978558118) (lf 8953344424468510) (lf 8668436978558118) (lf 8668436978558118)) (node (lf 42571) (lf 34418293822) (lf 42571) (lf 42571)) (node (lf 8953906156129462) (lf 8315628749348902) (lf 8953906156129462) (lf 8953906156129462))) (node (node (lf 79499) (lf 10878116183064) (lf 79499) (lf 79499)) (node (lf 8036082504795268) (lf 8951011183467574) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 117411) (lf 11703822603276) (lf 117411) (lf 117411)) (lf 199939))) (node (node (node (lf 9710085) (lf 218441) (lf 9710085) (lf 9710085)) (node (lf 14103628297) (lf 6414433812757528) (lf 14103628297) (lf 14103628297)) (node (lf 6020685853485730830) (lf 7895894745720904) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 65919723) (lf 12116681580580) (lf 65919723) (lf 65919723))) (node (node (lf 53302923) (lf 221561) (lf 53302923) (lf 53302923)) (node (lf 90673) (lf 12528167971870) (lf 90673) (lf 90673)) (node (lf 61017) (lf 29975199786) (lf 61017) (lf 61017)) (node (lf 32409232049) (lf 34411200580) (lf 32409232049) (lf 32409232049))) (node (node (lf 76435) (lf 52528712) (lf 76435) (lf 76435)) (node (lf 10985778093510680) (lf 32256352296) (lf 10985778093510680) (lf 10985778093510680)) (node (lf 104091) (lf 11703821554696) (lf 104091) (lf 104091)) (node (lf 34559349433) (lf 8177090820087850) (lf 34559349433) (lf 34559349433))) (node (node (lf 10069198377858062) (lf 14177456397342) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 14114132489) (lf 27432884296) (lf 14114132489) (lf 14114132489)) (node (lf 30726757) (lf 7329638200133644) (lf 30726757) (lf 30726757)) (lf 199949))) (node (node (node (lf 10228231) (lf 217429) (lf 10228231) (lf 10228231)) (node (lf 31319216805) (lf 27420301336) (lf 31319216805) (lf 31319216805)) (node (lf 15187876425) (lf 8458845508642894) (lf 15187876425) (lf 15187876425)) (node (lf 32823885) (lf 14315973287974) (lf 32823885) (lf 32823885))) (node (node (lf 27821153931) (lf 99875) (lf 27821153931) (lf 27821153931)) (node (lf 16654588003474) (lf 13765120655390) (lf 16654588003474) (lf 16654588003474)) (node (lf 114375) (lf 15349987703844) (lf 114375) (lf 114375)) (node (lf 8813030826419378) (lf 7329778860313636) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 41759383) (lf 83580) (lf 41759383) (lf 41759383)) (node (lf 17062194719) (lf 8458840408369192) (lf 17062194719) (lf 17062194719)) (node (lf 48719) (lf 8385168833792008) (lf 48719) (lf 48719)) (node (lf 26130210416732) (lf 8319478650687538) (lf 26130210416732) (lf 26130210416732))) (node (node (lf 59064985) (lf 24465408054) (lf 59064985) (lf 59064985)) (node (lf 31329723081) (lf 33340059726) (lf 31329723081) (lf 31329723081)) (node (lf 118375) (lf 8597100238495756) (lf 118375) (lf 118375)) (lf 220441))) (node (node (node (lf 4758337233296296964) (lf 200035) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 12867109) (lf 17475181248536) (lf 12867109) (lf 12867109)) (node (lf 32405562061) (lf 14527762571272) (lf 32405562061) (lf 32405562061)) (node (lf 12886153900119142) (lf 12255731147824) (lf 12886153900119142) (lf 12886153900119142))) (node (node (lf 23798817423) (lf 42810398) (lf 23798817423) (lf 23798817423)) (node (lf 8470687283) (lf 7262020650440734) (lf 8470687283) (lf 8470687283)) (node (lf 23368217) (lf 15350796159024) (lf 23368217) (lf 23368217)) (node (lf 126583) (lf 17615851380772) (lf 126583) (lf 126583))) (node (node (lf 9857679021582344) (lf 34142485568) (lf 9857679021582344) (lf 9857679021582344)) (node (lf 101059) (lf 33333768246) (lf 101059) (lf 101059)) (node (lf 34553049761) (lf 7331836686534664) (lf 34553049761) (lf 34553049761)) (lf 9024756340350174)) (node (node (lf 60115589) (lf 65085560) (lf 60115589) (lf 60115589)) (node (lf 8247326714725514) (lf 34156379256) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 16270021161) (lf 12665895809038) (lf 16270021161) (lf 16270021161)) (lf 208167)))) (node (node (node (node (lf 83595) (lf 219457) (lf 83595) (lf 83595)) (node (lf 14103629349) (lf 14596215711822) (lf 14103629349) (lf 14103629349)) (node (lf 31863442061) (lf 16521157978176) (lf 31863442061) (lf 31863442061)) (node (lf 33481396905) (lf 13490531108884) (lf 33481396905) (lf 33481396905))) (node (node (lf 7048439728771718) (lf 199029) (lf 7048439728771718) (lf 7048439728771718)) (node (lf 50157223) (lf 17062863892504) (lf 50157223) (lf 50157223)) (node (lf 15725791765) (lf 15348102881294) (lf 15725791765) (lf 15725791765)) (node (lf 15195230769) (lf 16242534570040) (lf 15195230769) (lf 15195230769))) (node (node (lf 7400970914441363) (lf 47744566) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 8668436843023510) (lf 24471694376) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 38427) (lf 16799286225004) (lf 38427) (lf 38427)) (node (lf 13237654830239800) (lf 8389845784776742) (lf 13237654830239800) (lf 13237654830239800))) (node (node (lf 79509) (lf 20438876184) (lf 79509) (lf 79509)) (node (lf 20746823) (lf 16517134606390) (lf 20746823) (lf 20746823)) (node (lf 118435) (lf 13490529011724) (lf 118435) (lf 118435)) (lf 205711))) (node (node (node (lf 39129733) (lf 216397) (lf 39129733) (lf 39129733)) (node (lf 14107824649) (lf 8736602387921944) (lf 14107824649) (lf 14107824649)) (node (lf 7825252091006094) (lf 16519550525512) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 62772939) (lf 13491071125540) (lf 62772939) (lf 62772939))) (node (node (lf 53811851) (lf 212349) (lf 53811851) (lf 53811851)) (node (lf 15183667753) (lf 8456777481874462) (lf 15183667753) (lf 15183667753)) (node (lf 60999) (lf 29977296946) (lf 60999) (lf 60999)) (node (lf 34557254321) (lf 34414346320) (lf 34557254321) (lf 34557254321))) (node (node (lf 55915157) (lf 55617571) (lf 55915157) (lf 55915157)) (node (lf 24878338713) (lf 13766462832680) (lf 24878338713) (lf 24878338713)) (node (lf 25475661) (lf 13078211099656) (lf 25475661) (lf 25475661)) (node (lf 9024343486083256) (lf 8315767530480688) (lf 9024343486083256) (lf 9024343486083256))) (node (node (lf 7821947101064334) (lf 17475991305246) (lf 7821947101064334) (lf 7821947101064334)) (node (lf 5912387943877872648) (lf 32264740936) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 30722597) (lf 17614234470412) (lf 30722597) (lf 30722597)) (lf 208143))) (node (node (node (lf 39654023) (lf 213335) (lf 39654023) (lf 39654023)) (node (lf 24876765833) (lf 32252157976) (lf 24876765833) (lf 24876765833)) (node (lf 11829658509417544) (lf 8953900622737486) (lf 11829658509417544) (lf 11829658509417544)) (node (lf 16524545476812) (lf 16789874468902) (lf 16524545476812) (lf 16524545476812))) (node (node (lf 41755279) (lf 99984) (lf 41755279) (lf 41755279)) (node (lf 91797) (lf 15414394388510) (lf 91797) (lf 91797)) (node (lf 102039) (lf 15972892200996) (lf 102039) (lf 102039)) (node (lf 16808995429) (lf 6274522567693348) (lf 16808995429) (lf 16808995429))) (node (node (lf 48049811) (lf 26886312000) (lf 48049811) (lf 48049811)) (node (lf 66944671) (lf 8952246255009832) (lf 66944671) (lf 66944671)) (node (lf 114383) (lf 8174200038640648) (lf 114383) (lf 114383)) (node (lf 13449173917031518) (lf 17620151607352) (lf 13449173917031518) (lf 13449173917031518))) (node (node (lf 18979) (lf 15417628213302) (lf 18979) (lf 18979)) (node (lf 8177645701663940) (lf 32267886676) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 29150759) (lf 8316175015505932) (lf 29150759) (lf 29150759)) (lf 218399))) (node (node (node (lf 22720877191) (lf 201065) (lf 22720877191) (lf 22720877191)) (node (lf 28595749) (lf 13764328984600) (lf 28595749) (lf 28595749)) (node (lf 30253879953) (lf 29972568076) (lf 30253879953) (lf 30253879953)) (node (lf 34288819943) (lf 14317315465264) (lf 34288819943) (lf 34288819943))) (node (node (lf 28093784717) (lf 13770109259806) (lf 28093784717) (lf 28093784717)) (node (lf 5588619561984091158) (lf 14040012199966) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 65385173) (lf 16797529073712) (lf 65385173) (lf 65385173)) (node (lf 31780407) (lf 17616925126692) (lf 31780407) (lf 31780407))) (node (node (lf 29173822089) (lf 15421668114516) (lf 29173822089) (lf 29173822089)) (node (lf 11428729413) (lf 14043220836406) (lf 11428729413) (lf 11428729413)) (node (lf 9022690991124640) (lf 8388192490790920) (lf 9022690991124640) (lf 9022690991124640)) (lf 8989227831901374)) (node (node (lf 10351222039006754) (lf 27418204224) (lf 10351222039006754) (lf 10351222039006754)) (node (lf 14651005453) (lf 16519547359296) (lf 14651005453) (lf 14651005453)) (node (lf 6489413298765219880) (lf 5851894829828110) (lf 6489413298765219880) (lf 6489413298765219880)) (lf 204075))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x14d9a5a6bf8c662ef9f6a3f68fde45c91763f190ee1889b022df8d9e0f980062c6462320e9aa60ef98ee63c804e2e583e62e08cce20f9aed17dc83a6a983d61469ad2141850a7e29a51136c4da7f39ad1136c4da20e9aa67de9a5214684fa6b144db188842e20e9aa66ba85f66bd8b6a1898fd2433905a16c84da7e99afa1459ac613e9a526c18d7e33285c216f87f220f9af1189c83a6a983be1cd45f710b85b26b8849a6ae85f6803883a6a983be0ff83fa2ef80b27fa46237e385b26b8883a6a984366ae846a6bd8bca18983da63b98f28019afa8028d762e18c4a28485c239f8e5216486223308cca1e18c722a9818621246270f68da61899fd210a5f8f20e9aa67e39fde6b15f8f16c9ae27e3a00f3f691723f1883a6a983be17085be6c09a622df806e0f9600b35d8b862f2849a311600720e9aa616c9ae210d9aba7e9c83a6a984fe7e947371cd83e5800c5ea38d866d2bac9962668ae97ffce1a7feca1230f8e817e3c83a6a985161469aba6ba84367e35ff72c384097fcc6e6200870d6bcdaf26bb5fef4339059210dfae3f14827209884229d5feb6bf853a6965fe712484297f8c82229d5fdf13e9f7a6945fdb2f18b557f5c6e624f87097f4c02e16b5fcf0f6883a6a9850613b850a6949ac67e2dafa216c15a7e2473701b80662169a61013cb9620e9aa6013807601b80666bb9a6269486ee25487357f2c9fa271514f3999ae13d3c0ce10a4e8b3d3914d39ece7a2668e89440d1524405fc73568cc17f0cc666bf4f273c98015401cf2e005483b4019ad20f39fc220e5f8f0f085f60ff83fa2ef80b26bf854a696483b4019ad20f398ee63c85da698883a01880726949aee7e39afa13d9fc57e3c83e7e3483b4019ad20f398ee63c883a6be850e13d9a527f1dac63e2c15a0d6834205b84ea3218a7520ec5da698883a694808e17785ba1729b026b79ae23e29f8e1fc883e6bb8b7a7e8cf2a3cc5f8f63b98f23335143450917643f4ccf0d683427ea8ccd7dec34e6a14f8b24e893e6bb8f6f1bb873720f87353ccc6e62de893e1c3483b1769a627e890066b484f26b183ce31d9f7a10b85ba1729ade6b8823233387f213a81463308d2e05d883a3db9f8e3cc875230e90fe6bd8e362c2483b09781763e291523dc481f20e881e29d5f7b4019ad20f39fc60fc808e69484f27de9ac57f1d0066b483ce7f0cb222e79afa14384f66949ac6400c15a13a4faf45c90013d5cf563eb5fbf29a88517eecdce0979fb73d1914939ad00a4548ff9394cbca10a8c4603280ce39a8e522715fb31bb8735451d0563cfd11e4514f2b08c8d9e0f2904a4158f2a3cf90023e391461678dca19682597ebd1723f65fab31b8c7229d5f870b286397dec08e694801e4019ad20f3850e7e29af93fdd1763fd50074019f7a4019f860f19fa57e1c5ca6b89faa17b9f857eac5da40184823229aee17785ba6989b0224f80726b7823216590023ca8f820975fa71459ac5401d0067e8c5de6c0459708c85957e7db0631d8d7e3305f9b3cf900d409d00245c90257e5c6ee0278baa1cb5f932d08cc17e3c93a24f9aee1bb809e2ea87317e2cc7613a50074019ab93e4c3c20ff4f473d18f91401d0067e1c5ba6b74ff345c8ff144fcc7633050070f085da69885ca6b8823236785f216790023ca904a44f90063229aee1b98b7a01c893e372870a38c8e361d49af66c18d8631450071729ae217c83c236785da698823216790063cc8fde10b84ae6bd8bba0ff5f833f79f7f45d90057dec5266ba47d30f2845217c87d1216da520d19a851f4c7d2003859d213c85a293884d7ddc9fa7dccaa225750534549051322c3ce0278baa0fc416f322816e13a4f373cd90f22c65f6f2a489f62be4ccb3328b223345f6b0f180b21005f674668fb17d8ca6e2125f5f02b8bba1005af31b980761c387066bc876224f9a616bcdb021d89af17d6d6c65b08dc25ab42370f69f3a01282360d75f5737d8e461b69563457916240e4aeb2ae8aee2ba8eee29a8879554d56255495e22fb95dd7d4d1667d3d13641a56272ae8a0623f8af906cc1b2769556358995622fa955d589cbf22fd9625315cd82314cc562c78c517c7caba24a89f62715aab11284326aa5da70c9837d67bcabe7c747a30f083be0f19da51e1c7a21e189c567ad9ee67a89c5644d91264589c57d2df4234a5f0f7c3838e7d1c33601247d32ee84051f1c7d226587c53c7cede3c75f4331f8c7a29d5f3f285830d7cec32a0cb80497cdca160c44c0f4358c0b46090a52c2cc0e2c28c097ccd1824355f2f1fa88897cac3ce0f484d9425cac22718ece29d4ee72b089c63b98a753d4cf52425497b261897a3b05f272af87421f788c221f5f232ae88d27c7c7422215f1b1a18a1a0c443173b08fbe43991a90c0c31626783017c5c16a13a5f132ec8c6633c5f0f0ae83320e35f0b2e28c417c1c12a1f25f0327c865a3905eff1a89ef17becaaa2738a7a2b55ef70c983817bcc2a60da5eef2798acd055c1560578a75) (ReplayFast.packedGroup 6 0x69c2ae2b1839e0df83120c281a609aa061826d19a40c91563e686da391847a0ba4bd72ad8bd5825c676216517f390862f18b917d824d00e40d43172ac8315823e066390514f2ac914d822c26e0a28049821c29609c60833438f21696caaa2a08e926964fb33ec91960da8a423b0462f460915918ac62a270862d807e01e38e43170c5836981fc27e0ada07b280830981dc91e370894981cca0e806c2b619da0192c5c36a2c586d981bcb0e1b55f370489f3581adf3a0d760673029159818c10a03e8049817cdf63f84da72aa89e22a08da57ddc92a7dd605b2858309815c07a063501b4669019814d15a3904d1b346a0496b7dade0c0604f694915542ed19a42e8989812ce1e3898b557dcc92a7dc604729098ed810c92a09f8a0225750472ae88fa2818af5410d046410509344d9091696cec26968ad580fc9062c0603b27aa0372fa8e4580cc0c604d60272ae839a8094acf27788b62b3602f2f28c4980ac15601260270b186b27bd60232388885807c97e1df601b09e8309805ce9263b60132a588ee2bd600f33585616bfd03240f919a4398fb24389afe0da4fc3454829e43a836a4118fc1801ca9623c8af9407d1624075ff74368e174588fa1383ce163838b557faca9a7e9427309c80492f5cbd60da5fe7460917e3ac5fdf40c903e46690e63ec90e20da8a2a2b55fd31a9913e63c4b0f2c391957f3ce9e3a68b556aec9323a68dad3efcfbe6ae86d57f0c92a2a7895d7e9c92a2575f9f0618aa623387de2124d432a08aaa40c90d245e86d62b68d423ac5f8f2e18cc17e2c2c66c15f7b24a89557dbd0e64385f330ec8afd6c1c3967bd5b032b086be050cd0e3be413f04f801a0504c133088c116bfc9722b55afb3468d222d55af33758dde2d55aef3438eed6baccf633f8b556b8ca1a0c24f2f2ac8ad6434919a3ec91963cb5adf03e810a7ce5ad32868cd109dcab209d41b30b081b10cdc336069837d3e7c9da2478f9d6b1defa1b490e26aed0e640f50a72848c323a14fcb3f290a5698ce927be98ee696d0d2694d19a46558f32ac8e0a1a98ec163bcab238286ae3b051532798ad5453cec244fd19646690321b450f31aa8ab609dca822098fe245f896e46090d62b5426709d826601250ab1d087cd416cd5e3ab500f460917d402d0a6400d1824184ffb45890a93f9c5c218c4fe32ac8e922098ec23f6d17e3f2d1824674f9f25282e63d3d0a64608f9d3cbc36a2618ec1394c2ae0c24da73ab8ad6357df3245f4c133848ac23048b563a78cf63bb4cd30ad8309333cdb23ab4c734398fbd31bce42316d0e243991692f5c6d22c5cfb22c3d19a40c485b0ad8e2a18c483f1a8864e74b48273a48ead1e1caba7db473727e8aa225646272a78712256462319989f20ba45f72f58bd227144db38a8ef10ffc3d22f58f4d002c83a6a9800a6b484ee14285066b19afa69483e30f588590efd16a051d0e63ea40cf2e18c45013cb8e1e18c4d004c3d6400400b1369ade0139b02367883a6a98b7e0f89aea0ef98ee63c81466b1800a6ae83d214b852a1899afe696814e1398ffa454900a43c859a16885ea17b80126b88b1a13f8bae2ec9afa7f99af680280ce0328e5a39c89c5002c1466b184da6b7804e6c08d9e20e9aa60f89aea0ef85fa166900e4478fe63ff83fe696853a6bf8c662ef80090ffc14e02c9ff613941471369ade0139b02367883a6a983e26ba83be14785161489a5a6ae9afe17e80b22ef859a7e08409013c83a6a9804e0ff8b5a2dd8b6a6be9af635d913e6b1883a6a9804e0ff8b6a6bd8b7617d9af9013cc5a0139afe1889afa2e58d5e330404f1369ade0f89aea1899aba17e8b0e2c58c5a20e9aa60ef8c663179ac66be83d6147804e69680b21028fde45d8f2e13a814600582321789a61189c51614b9fc26b143ff0f89aea1369ade20e9aa60ff873617e85ee6ae9ae2145852e6b19afe2ec9af6399a00a18947372eb883a6a983be1cd9afe148852e14e9ac66ae9a5a2ee80b20539af61398b8a3598ffa4548fe20fe842e10d914e31147372c484da6b7883a6a983be2ef9aba145852a6b19a5a05384e63fe91524028599188c83a6a9852218843ff0ff9afa20e9aa663b98f213f9ac60f58f8a1449a51188c4fe6b143ff20e9aa60ef804e2e586226bd9f9e6b183fe6ae852a696814e1398ffa4548fca209846a1cd482720e9aa60f9c3be0f943ff0f89aea1369ade1889af6013883a6a983be17e843e0ff88420f9462335d8b9620e9aa63308c766b185f717d84fa69445f735d8b963308c6e33298ee63c8342209400b102800a13943e320e9aa60ef862217d9ac613b84fe13e83e26b49afa694852614c85366ae9a5a6bf843610f814e3198bbe6b89af635d84e63fe915243c85d21369ade20e9aa60ef9b0220f8d9e2c6483f2e186e66bb883e33447371749ae1188c83a6a986226ae852614f9ad213b9ac5188c83a6a985f66b18622189c4fe6be462317d9ac61369ade20e9aa60ef84ee13e9ad26948532)) (q (ReplayFast.packedGroup 6 0x807cdc22faa01d870cb963a061bf2828f0e2c151770b2917586ecebe38e8ea63358bde3238d9586dd1aa31c837109cc58e061822a03f810e09c61b3344888186bca7a3709efa303cc0e25042731f78aa60619f9e7ce8852088835e32e81ae09c873181acaa6061a06986ac6fe251880641f90ad866c1b2079817a060a199869c8663518f533d491393eac7723ea8805868c1fa867ca9a81a619b769a1970ae8049864cdf6863ce923b0618b1bf9d65861cbde3a06183169823d85fcba21cb60678198941814c7de21e4f9f2768dc22a2894a3e78c0a261a05185eca9a2be475b37f89da2478dc22a29f02455915a42e8c0a1d6894185dc1920d961730ae823d85bcf422c6616b1d790b9859cb8e1cb4f4f3d382e1858c40e18e5f871059f8584ae12a38e611f433a11e84886fa857cdb2259615b3c98f81855cdc27c061533168add84ac97e1dc61232fa8e49847e0e64338bea1dc897e391610f1f688650a5df7a7e982961cb602310386297fccce22195fdf2e38725401c05609180ea4018f5d7d7c7421ef5f33194a11d7c3c07e02189596bfc2ca6aac0c6271519b1629cfd460ca922bd51770af804945cc89a326880621982ee41c4fa33c08fa1458caae848515f0e5a1293e9ca1a3e951372aa9fdd448caaa6bf511f2b19f0d445ca168434c133c08c11444cabe808510f2ae9f3143dcb727fc44471119aa9165c3ca16550e71159f5d0dbcab60db43fb0f083f92b7caaa2b7459f0f2859d166c3ca16645a30f285a1100c3c2100440b0f08409139c3c613947071b987051c2c6e61c2470f1b9870d21acaae21a494b2478949250c91e2504adb2aa8ad93b0cab23b043772ad83750d9cab60d943732ad83713b1cab23b14ebf2ac8ebd21bcaae21b48672ab886542fd0e642f506f439906d430d176430500745d9005413d1764134f8745d8f8543bd176444507f44d907d262d16226250cf458915d41dd18241d4a474668a4540bd02e44850cb40b910d3d9d0ce3d9502b44790293e3d11e3e34f2745c8f25431d1724454f7745c8f752c6d0f62c650c343b8b19291d0ca291498b430898942fd0c62624f4b42f8989005cf4a0054f3b3ce8015853cbba101c3c21014acf2aa8acd852c2a60dacab60da4ad32aa8ad1835c3260e482ae0e04ecb2ac8ec97c0cdfe7c05eff2ad9efd801caba8016073285a0d57ffc3ae81c5ad31a19ad11cdc92a1cd4f3301c8f317cbc6827ff41b32b181b1769cac67695f172af9f2d1c9c6ee1c947331bb873136bc93236b5aa70f59f1508fc93608f43f30f383f110ac3d210a4b032ae8b012bfcaba2bf4afb2ae8af92bdcaba2bd496724a8965256c92a256496324a89611fbc6f61fb472b1bb87291cbc6ee1cb487f2af887d2c1caba2c144eb0f584e9220cabe220487b2af8879221cabe221488b2af88893bfcac23bf4eef2b08eed3bdcac23bd483b20e9aa516bc3da16b5f1b0ad9f190e2cac60e25ef72b19ef50dfcac60df43832b183810e1cac60e14ef32b08ef13becac23be515328191516aece1e6ae416f0f5816d851c3aa060817a850c04a09982aa0c1603f2a68aba0eca03d84fc086212613b2848c323a06137090835d6bcce9e3a68cfe3049af239e438f2b1838d050cac21a781416c1cac60b186b26c161332b19b05257c9fe2a8892a0a4895d84bc242849612b2b181b205e81de01282ba76961272a981860d761230d98a3e21a495f378895d847c2a27bbc9e62aa82ea7fd9eed846c7de2145f8b2b086ba7e261171088bd9844c07a04b61072a881820a3835d1decbf61de60b32af874227143372b18335804c6fa1f051532ae8a962398af9419e0b241950e34639083439908141ad0b246350032aea0113ead00241d4fa738486923e8ce7e3a18dd630449572aa915243890da439916245a8fa282f477b24a80de27c866a841898625f82ea3e98faa44d90e641a916a1de8e4a1be8db225560bf27c866a0378bf682f4ad72aa8ad5843c902048830626f87cd842c62e3ab610724a89f219a8bf68408e46260916645a9136439906a3ea877a0b786fa0908959840c9f219a80de2fda0ff0ba83be39160fb4568e3981fc67681f60f72ad829e0da60f3227a0b983bc2427e94b0f2c386cd83ad0321b560e74589065838dff60b760df82a82e9836cfa2458903a1b460bf82f82e9835c2ae0e781220c160d306f8225465d19a2ac91963b05aef2b09aed3cbcf2e25c896e0c560cf0e782ae2b1858a06f82260df80fa04283327d160cb195a0c737f8e45830cac683044db2b186ba13660c31af8381417c2ee417494724789452c5cab62c560bf2618e4582ec73e1df60b7355915e82cd16244b609b3848e7d3ecc6aa37d86622ad829e27ca09a3ec4f4300590ce3d04fc32ad8fc182bc29e0b95ef32ad86ae7bc5ac326f830542cd0e642c5aaf3149d89421db0a6ab843e6b042ef46690850b7c2ee25c82dd82ace1640e462724a8625829d0ea828d0421b7513344d9131827c99e2708e7d) (ReplayFast.packedGroup 6 0x8f8c53e18d63cb2b08ac68f263df26c8ac226d8ac61b0854e18d63db1ab95858f5c6c21498635101c0ae10163d32af8ac605481de11d63bf02ca3bd8f3c0c201263cb595954a8f1c6aa59e63c302c84018efcbbe10063bb19ca2f98edcbba1006317273a3158ecc402687cc0267dd0ca3fb447702e81d9118c47668799e211899a966fca0e2bf447711d99f611a99a511dc45a11d99bd8ebdf961cb808613863ab1e79f958e9ca0e0eda005340c73e22788691d2cd021d288798e8c7aa2e380861cc5e5b0eba22d788c9de2278ad1787c9de2b75df327a8bea8ae5deb46991aa4249f6e219896a2b45dd709f8aa2280895a7e98ba2841835e849817a1cb8122850830576fc0862e387aa1cb5b8709f89596adcb462ca8cc56a8d1324375a9f6a88462112847a6a75aa36a8846e10f9ab56a8db866a85b2301f81392e7dc72728843e74740772e783f1019c06e01d80666c85dab7759e1e13d9de96dfddee6df850e7884c8305b8c826a98a756edc4fe7125b871159da96d7db866d784fe13e9bb56d7ddf21409b5d6e1de5a76f85126e163532a489f62bf633f2f18e2d8c7ca7e2b444d70f483ce135615332b9d9583bc2a637f89e21aba33e262e31e2b546eb015a0f60dc8a360c8831e02a898a09786ea85660374338e1683b460327888b6854a0350f2c3c20f286012f8e3524354b1b2f88b198e7c9f20b960ef27c9f0283b82e5813ce92390a04e3af639b1fa8049189c9fa1895f47022809225642c30ae838a0e182c27d163978128ef906ac1aa06d80498e4caa27bd82ba0c9899e0b083860d7895a0548092012638f0cb832a043c10e03f8049346cef23468ef53d1c9e62b54b1b22a8a822798aaa7bb82e6015875e1da90ba28b89262018c962c68f46097638b0888226457c18245740170058c018e1c99e26f87c93ded04e3de63831d381ba21f637f1429dc530ec12630e637b240822985cc33285c6377390862e3ad42bb0ae9ef58dcca6a3bd61970b0a1957fcc8ae1f6873e7fc636f06f83858d8ca968d854f727589ea53d62eb8ba8e45823cdc2823633b2a5a3398daca0623f8b058d9d0ce391636323c8b018d7c6fe75b608f8238941152c4ea1528e9e3bf635b32b8eb130ecc3a24087c58d5c99e2bf47af2898ad51e3c7ae1e389c58d4d076203632f8cb8ad18d3c2a20b949471bf89458d2d06a2095ed332b86fe7b458932a28a8e624634727c90ce3858e4626182e58d0c8da2c0633f28a8a260c5510f2a6910d88fc9d63708a8a88f633b23b8b018cdca062bf63331a882a61c6d1361b4428f1c6828e1cd632f46590d18cace164369ef98c9cdc239047bf2848c321ef5af33848ef26bc8ef98c8c01e04c61ab274a1a9872e1ca301631f81190d1844c0c2844631b1bd8a75855cd0e3be40174328015316e1563169ef98c5ca7a2b46313342887987bcdc287b630f80782da848630b3a18ef23be8dde2f09fcd8c1c9c20e363037f38eed408d0224078c727bcd1a27bc62ff37d8e418bec40e13462f72c69fee1c162f319a8bee3925e871179e85347cc3639e4d173478d162d562ef4038f498bad0be45a62e70a9a016382898a468609b3c1a0998b8df3a012a2df05f835d8b6df6e2b562d71a283018b4c2b204d62cf1d088798b2c1028b1c2b20c162c32a79fc22568db21bea1298afca3a20362bb433a0e684a621f326a21e20162b70ea81220c062b31bf9d318abc7da291628b23da2898aac99a27083058a9c0921ca62a327083098a7ca6e214629b1cfa10d1a5ca1a30d86963a162972a981867e787de8a4c7322e688518a3c1ca07480498a2c18621461b323287de86c62873c08e123a1628343e8bfd3e8ce123e85113344911189fc11e0c042670ab833606c826589ece123bb6277382a18d807e0e6433a01d89ccbaa7ec626f42490dd89ac2ae0c46267225a10d896c27a89661430aca141898c9a629d625f3358efd896c6920c0625703084d1894c6fa36c9f79893c69e7e1624b26e88890e0c6ba0e0624724a8a76256835e024882287d624342491a63b2623f823894988ec0921cb481741d8c0a205894688dc17284d6233054818d88bc8fa2a68a062be622b0c982c6889c6b20e04f4f3d38949888c2c6769621f28e8ea5260c2c638a86ba18c478327b8db225986fa1e089821dd621b38a86ba3bf62133a48df6884621727e829218962133388ebd883c9ba3a1620b19ca161881cbde1f262031aca16187fce2216a8dad87eca423b061f7055818d811df666949ef38119ef1460c9f646061bb37d8e9226290be468918645aa1b987cce9237d8ebd860c07e04c5f0b2e29f0a2cd8de90afc2be86061df05fa1dd423cfba423916187be1da0ef9f01804c9da247829e2ad8dfe7c0915645690ba302873a804894186dc6ae86d98ed260c98238d82e987acdf63b060ef36ca0ed831c65a83161e705f8049878c6fe86b61df1f98849876c2a219682e9875cdf669661d31cf8869873cbfe872d0c243f61c70218729))) (q (q (ReplayFast.packedGroup 6 0x33e8b551b1c40e18d461f5a396863709691183c73221241770238175110cdae2d543c30f090e50fec8420f9429707da111081c3d613a8b4601241772e983f1052cb920fc407705d80762b08ac62928992110814a16e85c216f9fa60d399861b0861e17a9952658996601b82060f98fc67eb83fa02b80b2639a3d264c42072d68b822df8b7668c9a3e0248f6d052c17601d834e66189b601d834e05289b22b08ac60a586c218d853e665997665b84ee13d99620819991110c176052807626c89920d398ea18385ba1708e7e3a0a3fe110999a18799f2679460f05280760d38176661829615c99750f8cb9202383f105dc14a01d89b226d869e672863a18c840e16fa3ca0f88176197834e66043e326d89920d38309052caba2b18a4a264864217385d27e9814a67286728f28572183959a0f89595183cac22ae86aa5f697ca0f8e0a67be41772b081761aa94c905dcac651c414b05280760d39985052c5ca01d8ac22ae8ac61b0867a05283e205d8f1667099de13b9a0505dcac62b086c2183867a05285ea17485ce16c853214d9a1a6569a0a69299d26529a4608c8d9e02c8bbe1679f82102414b172814a6709a4214284fe681851a677414b2b08aba3c540770528c2201d89ae05d993e141850e64d994665282071778a5d05dc9ae01d8c2205289b226d82062af81769058a5e3f986c667e851266985ba9044fe7678850e6884a5f26c8ac22ae89922974abf26c8ac22ae8992679850614399ae68a9a2e1778a5f3c58f1a35c8e8126bc076308814a63e990e64286c6645820708185ba8f7407705289ae26c89b6264807663e853214a991267199c901dca5e3088abe2ae89b62b189923f981ee0eea3e614c852a147830e67180ba67281da676801e13e850266b9a2a12a80753f9cc2205289b226d9662650994a6728fe68ff566363d991e64d4c230528c221729662650993663e99ca65086728f2857213e993e64e8516671566330885ca63f867219d99028f28572671854214a9661640c9ae26c8aba26d8ac6264998664499ae0ee81ee14199e563fc5ca30889ae26c89b626499ca64499ae13e8506676851e6794c23172814a0818c2214c9935308c14a0818c2263e98f713e851a64e4c230528532081446336785a1081c206118993666984f2151999d118c50613e993e15199d5081d8fa642990213b8546641414b2b08aba05282063c58f1a19e89ae26c8ac226d8ac626486c2672991217299ae14199e635f851268a420764b814a2978462681820663d805230885ca17385b217499c26569a0a6928d9e08c8b7e63f85ea183859e6748fae10e8fc60f958ff2b08ac61b04c2368b992e17299c267299c613e851667742072ae8ac60be82060ee4463052992e1728506670414b29789b22b089b62b1814a11898fe681992e64885066708c221b05923681992e13c99dd63fca5e118814a647851a63f992d647c5ba0a5566364299a613e99d5308c5ba8f84463297814a308966264789b22b08aba2648f163a08db217784622b08aba2b1967a59a954a43c9675647c9b22b08aba2b189923c58e82177a3ba1b056635988ac22ae8f1630d8f19598cac22ae8f1a2968d822928d722148a5e0528ac62b08192308991e0d28f721b08abe2ae8f163978c3266a999a5979662596967632b889268d4f732e48f71647c9b6264991e0d2830d647cac22ae8ac60ee821e3608f193dcc4ba02083f1128c4a29014c23052a3fe170829726c8ac226d8ac68f5414b052991664386c6642992e6438ac22ae8f163c6a3ea686a3fe38c8d2e35a8d866479926177992a64899022ec8c5e2178b6a11a8bfe33c90c643e414b902814a68b817768186c6689414b902a40e905814a29689b22b08aba26d8a4a2648f163c68e823608d7230d8c2230c88520a587260d299ca8f2863216e99b201a99ba05d8f7241485726558f3267f641726c89b6170a41318c99c9903e40a679a40e177850666b640f26c8ac22ae89923c58f1a3a08d721439a29902c9b226da40a686a3fe17085de18c99ca68a851266b640b68b89b226d99ca671863214585ba63fd9c213e99dd297d8fe2978a4a0d785da17385e265899968ff850665d63ff26c8ac22ae89923c58f1a3618e818facac22ae8d8e3c65a1b2b08aba35f8f19684cd761645a0f2f3842967cda0e11699ad63acaba2b0a3fd110c42e2b08ac61b099e6683844211c98e9109cb3a109804967acbca10a59cf03080ba15759bb66e99ce11699f21fe9909673d90e1fe9a1966ed9021fe99b966cc9ae26c89b626499b267a845a68459cb2b08ac68fa99ca8f69769672e3ea5b459c726c89b618f85b218e59ab187860e179599b66699e26698436671599b66a999a11699c966ac44210c99a963ad9ce63aa4072f2a40303084298ffcf1666560ff0a7a0fd8fec85e7c440eb02a80e98fdc8428ef63f32df8d9e37163eb2b1a3ea8fbc6aa1a995698facac25bd8ac22b186a256a459b3f18fae16663e72ae8ac609e83b9) (ReplayFast.packedGroup 6 0x2d38b461bd9911310cb2a2ce8c416c2c27a6909b09923cb2e2cf8c45922cb2e2cf83d20f38c42134648700e818d920c4aa05d647f05ea0618dec1228de647b6948ec991dc09e89c6473328a1ad91bce424559f66694a1fa83d646b1ed8c51919cb222c98ea1918c2927dd645f77e85066ef645b27d9fea85f8c21915c79e7c3872d1d1c74664e645305b8a75913cc7613a569f2fb969d859c79a859644b2239eb9911c41e18f6443275a07590fcda23a8643b02e812d540d52e1bf950190de42e74f64332c88b4237a642f712a42b0b69a8d909c2be38a9176012841e18e63ff2e880927ec4cbf32fa3fd908ce925f9641f2a885d68d5641b3329d95264c99229d415b2b0816e0568a763a784e9905df722668efd32fcb262d08cbd904ce2a3bf8e9e78a840e0048559903c9d627a986d8c7c8968c7640b056818d238c8e222064072a8a3577dda3558ffcb9637a5ef33ee9ef18fbd00e8d663eb0ba876e74d63e75de8bf659a63e32fd8a861bf9a49895c16615944e389584e18bfd0ce8bf4e1f387a155895e25604c42bf0ca82bd8e6cdc28e663df32b9a098f6c26681c63d70e5940d8e6ce928e663d3285a019303c8aa1bf8c0e2b463cb32b8a498e6ccae3a9636f1089fcd8d5df96259630b2809a2576dc74676d62f32238bde1f162bf27c82ea39180d62f784dd8a8c9ae3b0628b29f8f457fde0ae7fd8f4589ec57e4e85a9f3709a9d4e2cbea2fb9389878c6a25bd61df8fb95a9876c6ce8248a4986de0921b550ab28188d242a5f571aa919625c9f5586be0b639161a36be8efd7a7de9e7aa61237d99a52848619b1aa8bd6290914d858cdb237099ca5b85e9f7418af27a761432a386de40d9076403a1423ac5ebb7ae9d3d850ca268af519737d86aa1b68b1640c8a4246561231aaa11387a8a4283d5ebb7b38af27ae60ff7d99a520db8a4287a531f2a689f64c760c727c8666391609b27ca0fd309c3d6867815a0124c173058c267f360672368d122be89962215a2b09e9a29815c6f224b89c5813cca23535a4b2759a4979dd8f6280a17e6895e53267a14176ac98e26a83056ebddaa6eb850a13b9e756ebdea613f9e516c7dbae24f9b1d7f2cb222cc8c4d08fc2aa08f5f5326389aa0c25e3f266a2a1109c42610a5e2b2948a720d75dd70f683d218d5ac32659ac176dc7ce1f08b8e7ec5db302e807a04d5b9b09e98f62a88a026898ba21cb9f0e6e1c5d20c05b0b0cb827a1a2a0560c05ad715c96456afc32a0f685ae2d39f3903dcafe2be88fa3c440f30a19a41000c0f200080f538fce3e25b8e496a7ca862759a9d681cdfe1938dc26815a9f2fa86fe692e0663925a471ad8e2a0ad867e8585a431a2a27d68fc18e0d741cf0739f1568dc6a24ea5a330ac81060c15a2f2838a9a2be810a03ea1a168ac12a8b55a2709f9f71688c27a1a283090e2c3860e28a568d55a1b37d86aa3f85a0b2a389e22b490d64038dc23ad59e722687da3268bea6795a07275a37567fca062348af967eca8e1bfa08d67ccdb267259e727a8a8e37086fe8ae907a20159cb2a699c9678c38a0e1899e2958af9677d06a25059db23799d62658af9675c1c63498885674dfa63088db21be8e4a7d48771672c9f60a49fa5671cce22268d4d670c8de2be8996267887e29b837d251ca8625159bb2cf83d20f58b4a34a855966cc3aa77559af37da04d152c16615241ff07fa199099c39609959ab277a1e1669c9f28bc599f0a9a1b53e9cf023e9599b277a1213e2c3d63e244270f48425661c6a68f65983273a1ad659c9f2831595b2a9a289655c9f28764cfb2a68cf9254cba2254594b3a498f10a5c4960a554f727c94f5651caa687743830b1838143dc06a43d59332a69931308c9f630849b30eb89b106cc39606c4f2f3a486aa3cb59433ef836d64fc886220874e8e64ef72b388b643791323554e1f3898e1e7f39aea3bd593b24a9fc964dc89e1cf886545fcdf645f882564cc3b25894e530e48e5145cc7da2a3917164bc39e0ab83120cda06164ac6ee2a8931f0a489594bdc3960c9a36d4bcd2f24bd8ca24c7590f2d18b2a6438cc2649c6ee1bd8aa606188f62124eb72a38eb54bcccae32792f1643caa6643592309e9ad163dcaa263d591f27d8a927de50871bd86f223781c621f48471bb86f62a588f2211445f1179086115846e76d59171bb98f5644cea229d530327489ea4c0590f1bb86f60618855642cbea3db568712a83f1117db0a78f843a78544476a796861119db21179abd641c6ee1bc8a161f259033b098ff261836963ecc3613758f72809b8563ac8e25a458e76e69bbe13d9b895a4c6f61bca3115a1da9e6b59de210e9e291efc6ee1bc87bd598c4ae0f850e7286892e1bc8e1a0ad89c5419c2c618e4fe7199a39d3dbc8a282e90663554eab06b87ea21f4daf3c0a27933ec8de0ec8b01308ca92256495325487312afcbc231e8b55297ca0a3c18e128c2a099292ceaa2898eb526dcc9e35349b32a699bd26bca262908fc1210cd06)) (q (ReplayFast.packedGroup 6 0x53155032fb8e3d203c80e0b299324ce4fcb1aaa191203c2ca540880e67c8fca52a94b667994b167cd4f62a3934e4d086fe3708bea22ba2ba9334fcb3f28a9a38c83b233e99da3c4480f54082ca203933954bc73e3ea480f54b83b23268a8e52a94b267c89ea2fa880e292552f0eca4c1540cfca0b294bd3f2ca8e7d182ca3f2952e53d95024d393424d286fe3709a9d540d28e32b950154bc2ca7f7928e4ce4fcb2a39f460b28a9a2ba9fde53d952e4d3935a4d086fe37086aa3f2552f2a683b21de4fcb8648fca25055032a395021aa8e928649fe6467550353d8a8e540952e37099df6778a497f7c2ca38ca4c64ce5f470b294a5203c73e1f688ae45e918e46282ee420906e44c886a203a0ba355819205c80d615b821550fd43e4ee94465078dfe67e475b1d6a1ed669c9f67fa57734038a4949fd39637093a144bcc8e2924f4f0358f4d3d5c9f67d1a459345d0ce8398e4a89487710b2c9f282c86660b28d163d593f1418c6fe5f14f571fc99320ec928e5e197e22fa88ae3d597c62a186fe7f788de41897b13d5d9325e183b22a689f60a4878667488de1cf97b1345c2ca82c86660a797f22f9cdf686642cb82c82ca3458be63d5912e49f8dc24f8527f4fa8c9a5dc99a6199829e1fc938249f9a363b059a715f8bee82d99a55dcc89a4f7512f3d58be619989f264c83b25dc8dc25dd97a65ef88ae2fa87da326a1a6335912e433a3466598242858a01241e512f22b912e15e8d55804cc9a78a817215ea14177cdd7274d867231457730ec993219987f277c8c9a80497722268cca76485d27ae60133268bea38f915a4038eb577cca8e27c97be5df97aa1bf9a9f22487da25090ae41f8cae2014f573d5993228188d22a389f24f88dc2349a2ce29a907a4eaa1ee035a01141ece2a1ad8efd3d5cbe61998f5641e527f19c8cca7ae50b72fa8d5541ed3e23eed3d66a793e93d5ca9a0ec99d92f9ca9a4a3a4ca2ba8be5325ce2a1ada1552f9c6662a3829e27c93e246e91b24f593de3708f9e1bf889267e873e1f6824609289426928dfa37c90ae3fe8be641f908e20181960668c9685b4d170b287ea19997ca34597e66a78fb9345cf565e28d16241a4d93eed78a3d5d93293643bf39283be1884d1737086662a3829e27c86fe67e89426928dfe42d8bf65bd8f5659e86728fa83b293647eb0b987ea370927d1fac66627c8df61aaa46d1dec1c681942cb938931e1be86ee6728dda3798db227d86662a3829e27c8a9a1de993293291b64fa8c9a0b293de1f6889a201907a41f90ce80d918a39093aa3a98dee1ad8e8e86842cb64c91b60a389f624a86660a78a9a0b28d164ea9a367c8a0360648fba0dc477b938931e1be99ca36c86662a387f21de87ea4f59df24fa47eb67287f20ec87e91ded31e6728de60a489f619989f22a6928e3c28aea4f591824f7877a223873e4e099d22f78586174a3ad938ce32931a4d9937c40e19c84cd936d3f646c82e5935cf0a85560b382c97658e6c1923359f218d0d8462a187f264c83b24a3980661586fe22b8bea7f788de60d90631f6873e1dc906241d8ca22015fdf7579fde75c60b382c93d12bacf0a34288da8d08aea2bd60b382c8a8e64ca39a4a397565d2975e37086fe77cc8ae77ca4cf41e9186887639b64ca0b22a389f25d5976a5d28dc28e686fe67760b338ca0b293393d1934cc9a3a964cf0a489f64c799ca2a687f264c83b2931a17e4a39f0e3328cae90b60b338c93d20eca4c64a387f267287eb3328cae1749d3d0b2ce2a2a68aba82c874223482ca45d8af67ce87ea29d8ed221e64cb3c29045647c6fa36c991d931c3b292d64c3237878592fca4a46190ce392975e92ecbea5d264b78d4878692cc9063c45f833a497694a3cf0a80f441b106863502dc0b60c783223ce8f8e093501f37f864e3904c172faa1ad1d3c74e52e45ff19990ce385901e6599f023f9862217f860636782323054b1792886660a789f22ad96e64a392865f38dfe15e8b161b6832240c903a7d9901a4338e160dc8606391a03a3f9862202a845640186e9305c5a27e083c11d3cc165d68666928874d92bc29267b4c17305975a199874d305d75a30597d592ad0428fbc5721b74c172a3869e199829e38ca4a64a4928a38a8cae3d08e8e3ac918e464814641086221b780d615b857215e966a5f384df19c840e30584dd844cdc23ab4ec32a38ec11d3c29e1b48bd65f5903628a874d820d0362909fe53fac2420a48fea5f54ec31b48ec22f540d3034804967bcde67dc4feb3e797b93d0cef28208efd3b0d0361d3ca428fb44173d08fe90b9c6660a789f22ad8df61aa8e923b0841646891aa4558f9a31c8e4218882e637086e9105df66694a11106ec8d667b40ff7fb8709034d17610580fe06e874e034636736c9f75869cd46869912e25fa365929d75a1aa97d9928c6a25b948e334288e1904c586343a4111d1d1761d1649f3268eb5926ccae63345f717d8429925cb2a2ce8c45924cb3a2d38e2e8155913) (ReplayFast.packedGroup 6 0x1779b3a74f851271d56a327d93321ad840e18a85c216f9fe9345cd165b197a1345d6c6345928e4f64d175b18d1619994ad345d6c65e58d165e38dc282896a25db60a32fa8e3e45b904215e86dd345d7965a8878622399ca36c89f62a6976e3459186647cc9e2924fbf201991e3a94eef3ef83692bacaea34288da2938a5221e89ba3bb60873a38eb17d3c8928a65f3f1038e2a1ad863937bcfae165431727886aa37d829e84889ae4348dee0c55ed727898ad6b5ca966b55e772a2a441753c82e0d75b871c498f56b5d9be4028af9459c7868d4900b23b8f111dfcdfe193a2e90c4cdc22a2873e27a916638f86420c2831209080d6910900a1df51672a289ea45691663029f4e910a0ba09080d60c15a3b0618dc22a28e3e692915a1be8c0a212a44229ba12d651d9b2280827e63d832e0ca8722012a0628b15867065a16d0a3c71218999460a356a364c93d95a6d69a6198bf65a8569b2fb8bea5a648e31f788e1681ce8e3ab59af3149d4d1d1c8c62be428f0a3874682155631a8901e55886d1667d01e455916a7d99f6e7bf8def28a8ad531bcdee38a96e62788c6e62bca822b54d53343907921bcd523d4886d61ce0a245b570b3c2a3395bec57a26d56c72b288615abca8e3ac8a3a201569f44c9189345cbea27a90ce345897e80e568b1a78f4159fc57e1b756532418f0a2c1564322ba0b5589c69e90454a337f86a217f543f1938666528474f278864e8cc40f71d3862e03d8a0e09f83ae1fc98f62a68afa7fa93cf2e8a4566e140f703d9756218c74e18b8a0e2a683ae2be87f209e886263d9fea6e6879e6e148631d3862e0eb8a9a7ff827a03d8a0e2be888e26c8e324f388fe23789066908c5650f8ab65b88dfe0a99626218857a5dd97c627a8c9a86b56271fc8cca61c96ae62ba49a27a8bf61cf9a3a8ba543f198864e59053cf03d93e1495c6a25ba524b37fa1ad305c9ea3054fbb63d9e7609f80860c048632fa969d03dc74e18b8a0e2a683ae2be89b238c8fba03d8f1224193d11abc6ae5b440f73ee874e18b8a0e2a683ae2be89b238ca4b24928fba18b874e7ff83620eb8a9a1b08a0e2be89b238c80f63c48a86360864e1aa9d4e38d9a1a5bc40f749280f63ee862e1d39ffe0eb8a9a2838afa26c8e323c489d624e891e2ad88da49593f250f8dc28b98e9266b8862667525737d89d64ec99fa4fc524b03d8fba18b874e7ff83620eb86c209e893a1fca1e2495924a190866219383025c6965204586fe1ca9d49495c3ae2a68a0e2be89b238ca4b1492cfba18b874e7ff80f627593ce37f924a51940f71d3862e0eb8a9a3ee8a0e38c80f5493c6fe7cf524b67e94313eec93a1d3862e2838a9a0eb8afa26c87f238c8f0a3ee827a7ff924a190830249388fe690810a3328c561ca925632896261bf8bea7b556275be865659f52575c286565a2524f3ee93d1492c74e18b83ae2a69ffe09e8fba26c8f0a275893a2838afa22393d223f9a42492924e370a341493cca2275a0b692f9805492d24e5ffa3e25a24fbb18b874e0eba0b23ee8dc209e924a19086621938302593811e4f2524b1d3862e0eb8a9a2838afa26c8f0a82c8fba09e8dc2275888e492924e15e96f237f9786494cbea91c524f37089d624e891e38c8ab65cf945661f8dfe0a988de69098b67d6873e2fda2e9492c74e18b83ae2a68fba37096264fc4fbb82c862e1d38a0e2a683ae2be888e3eea0b609e9252190864e0c09256492924e68b93b1495d6264ea52531d3862e0eb8a9a09e8a0e2be888e3eea0b682c8a8627592524958c9a6b5965a6909a064ec5257494874e18b83ae2a68a0e2be888e3eea0b65e152531d3862e0eb8a9a3eea0b2275962668a93aa68d8dfe390915a45b900e410a49e89e86cd3eee0b218b874e26c8f0a0eb827a3ee864219383024f092564949a2d3eec74e18b83ae2a6827a26c8f0a2838afa5b1a12a3ee9a425dfa3e259b612b0eb8a9a58993e95b1d45623f9a425b15ad715f8bee6b556c761fa3e25b160b72a186fe2fa98c982cc62e7ff874d813d65a2fb977d7cfc9d62a189416b5e0b6392593b09e993a63d5a272a88a0279d9f0e0c3593b2b082b638a867664e878a7cf59e72e68725632c9ea679462f18b93e55aaca160ea827e0a39a3263d86ee813462f1d3975a18b96aa190827a8ad56ab1d3827a1d39a260ea97ba69097d63708a86275874e28583aa04883060ad9ac292896aa37fa08e39086fa45687c2403890292797cd5aadad632ba1d918bd75a1d383aa82c862e190866259a827a89f462f1d3827a18b97ba37097d518bc74e5aa862d61bcdfe8dd56ab1d383aa690977a2a186fe8f99a4918be40e0ea98ca61b9a425aa8cae2fd8a4a18b8e4982cc7f26e6467f0ad812a19f9f3d819c67e89f604f7ce99b1689ca02689827a174a2b580dc6c27566013467900e7f9ca8e8d65fdf0ea93e5203c2b619d830d1d3c80e1d35a9f15ea04d67ccdf6694a0fe8e68ec9679c94242b8c0a7d3915a84a480f20382ca)))) (q (q (q (ReplayFast.packedGroup 6 0x3d04fbb2809166190866219383020c2963e490923a04a82aa0ac81162a8a2e23ee516728089e262b90ea41090d64038a821d386d2490923a1a7a30a67b8db23769afa6818c6e3bf46eb0ef867681f8a82278814638c86ea3c592b64ae97ca751827a80682be37086620c08a1659e8116040978a7ce804a30397a2379caa68b746eb379866227898ae435900e2a0814638c86ea3709a06406ce2a1ad8f411bae07e1ba4de727898ae43a904219da07e1b486de1a7a0961709d4237085721bada4659943bf1ba83be0518e324068de652e814692886665b98feb1b48fea40e4de737990bf1d39495406c3628788f1680d4de727898ae4368e16199a0ae09090ea4108fea490923a37986de15c963e4ea875b23d87593fac29e5284de727898ae4368e16199a0ae09090ea41090d640381461d386d25b6869e38c8cae7f98a4a3a38db23708f425b8899a7dc46eb0ef814638c86ea19989f237998ae43a90423fa8f1675186728fb96793fac9f219998ae4368e1682b824243a90420d88fea3548a7229886b6343807678aa1263e2817e1b7856e15685620f4841e32f81da23296913fac66627c98ae4368e1682b82423548e8e1ad90ea41090d64038a8290486de3ac8cae15c965d379c66605188624a292925f697923fa8cbf3548b171ad8e2a0af9e2a05f818a909917601285b2911482b379871e25946eb0ef814652e89e22a098ae43594ca1ba900e3709a0635446eb43a904252d82921ada41252186628fb43cb23d82210efc14638c8f220ef8cbe42f866675183ca37085d276843cb051882a19989f20a78ab62c598ae43490da7d9901a385a39e18882422a9916637f86a20f286e9459d6e21898d165b5482b27c829e5ba882a5f350bf42f80b65254cbf38c81463c891663709da232f916637089d605194be52e98ae435900e64751670ef8e320518f2245986660a789f2751867245a8aa645b98ae43690ea38590428e7824246e967e59951bb38c86263458c528139d8945bce325ee966a0a48bee1899aad45ad7be5f3966e0a486262a089565df51670ef814642fd4be42f94b9456c57a1b550bf52d829218994aa2fa8a82327857a3bd482b37f86a220a98ad345c8b68474cbf19985d27514bd7090a3450efce320518f220ef893a3709da232f9d9632b8c9e5e543bf0518bd60ef979652b866627c96da5e397920a48dfe667860236c9f765db43bf38c81463c883be2ad97be03d829227898ae71490d24369f6638594be199829e0ba96ea4a58dfe1a886e92f5ce320518f222f5979652b866627c9d465e486722a098ae59790da2558bee433976e38f8db2918978d2f5ce320518f222f583be5ef4bd738c81463c883be2a380f60a489e262b90da4338e1652f86660a786227518672907966e725895611b977e8d98e3d20ac5fe43643bf326a419051caca05182d22838bd63f2919e302882a4238d162a2a44202d82420ef9165345ca0e85e8aca23e80f66e6978d2f5c1460b48aca20a8bd602d9ffe459970a5bd4bd720a8146283a17a23b915920ac1460b48aca20a80b67ff91668e993a920ac14642f93e245681462838a962be9ffe42f82866458c221c8882e20a8d1619386a20a9835e0c68bd5345ca0e48ea19e8b28d15456c146283a17a2b2915a0518a0e2a4828630893ce7e9516721896d942fca0e85ea3a62b288fe42f915b218978d42fe3a66e6508f2a588ee2be40b73708a8a275891e2ad8dfe19386a20a9901e823a23e45586e601c9f6640690ba7bf83720f280b5392cf820934d1716493c215e8c9e7414cd315c857a4e647eb1be8bde69243bf19d8cd1051ce320518eba0ef87ea0b9a4b646c43bf05183be2a28dc268643bf0518eba38c83be45994b50efc1463ae8aca38c83be92d8c9303d93450efc8625414147345915205188ee8ce87863c294f653286660a797ca4ad92ba5e28dc23e783be090967a936875b061858e849a38e08a43bf19980de2fd83bd051cd1638c81463c4a3621c0e4da4d6414745496a253d875a45b93ea4f88dc22a2829e454870205193d51c0c6663e782460928dc22a2891e0a78ab622388c66768bea6328e4a46c91ba4f78702456916a433873e40390be4238dfa37c819a065a16e3a58c923a959db45493d545bd33a1d6d1525a894f62ad88f282886660a799da45b8a8a370875a05195625b5475b5ba875a5df516f19997be5b897760618dfe1a88bea80ea09a45b80d6410822a15b86d9676c6660a788f22a5915238c99da2a28dc23e7824282a81460619a3a849a04e29b9df182acdc238c977e0619a3a8498bf629b966e77cc84a21486722e69d4290c8cc1676c8f22a5915238c97be5dd8bea77c88a267697a5828ca965a8915223c94be38c94b637094aa2fa9f0a22899da52c41471998e322fa9a4a392916a05186221d99f097fae0aa1b75f0b75e9f0a75c56c72a599d95a8c7865a886665b156a31e188f27fa8642198864e5a893357fac7865b1d31e672882e20a85d2) (ReplayFast.packedGroup 6 0x403907602d85fa5d5a28a4358c0a19a80b638c998266a9e7659586fa5d282da30e81263c89a9917ec29232b8aa22a38a4a3ac8db228e89667dd86fa5d288aa201421728780b65d689563ad91ba27c829e02d8e322a08f464d190d243590da0909f6640390ce38582ea035928e45b939a061a1260c6a0f60d98192086821623d8f227519da21a685b21248dc274a9cc217e97014a3c9f238582ea433939a7dc51bb02d975a27c829e02d8e322a08f464d190d6436824240390ce38582ea4e69f7246e9756370998238f9da21da928e3c5539b36c8e3e36c85de1748a4a71d8c9e11b87593adc9f218b829e8a290da38582ea03590ce25580b64e68eb65d299aa5d5539b27c862e8a2934609090d64039f7236ca3c945bd6fe3169811255c956287c0b6529495738c895628789ca02d916e46e82425d693472a09ff546ed75a466d7565d399822a9818684988ea1be9f6145bc29e38c895628789ca02d862e8a290da4338e160ba80d63add75637099828f78e3e1bea2f1255c0b652989ca27e829245b8eb602d975a2a88a823d190da5d28d16255875b49792665d396561d6975d3adc0b618b94a624e829e8a290d243590da41d900e4338e165d28cae5b492624968eb637f996636d8dbe2c6516f27e80b645b94a602d974a02d8e323c5975a2a089567518672595516f0a489fa27280b638c916e46691ba534519b0a489fa02d8e324a393460a4818638c91994d1c99e6058a8225596824c3c6727cf528f5fd91bb061919b78a901945bc0b618b94a62a38aa20a4a28a436974a32b895634588aa595975e19c9d4674f8d7a74d516b801899a23c878606199322a690228499e2a4a38a6e21288522e68cc21cc8c6a0218efe08a85320865063275a325408d9322a6a4b606188f28d8a1263c48a6e656884a32e8d7e1cc808608a4ff737096413eeca8e8874f9b27a99f9218e1e6867483f3358d49181caa609e868a0c082820409f3a0d7823e879444b5aa9b99051cdc2407411f37a85e502dc8622b2811e11281463ae80b638c83621b08fba1a28f9a20f86053eec11e02d943e3ee48630478e320518eba3c583621aaa035047c8627ff811d3e6ca0e6b54de701683e5047c1461aa8e323ae8f16756844a10b840e730811e743851a14d853273a9d9e6fe814e319a3be3f78ff6139411f112840e21880b615b93f219ca06604785da1334863218866602d94c5218c44a19c81463ae8e327518f1237988621619cf1379ce320518eba112867246e49735e190625e7486315b8146112867202d840e5318df60a7a1224558f9a8af444b02d8de645b80b659d897237981461aa8df602d844a1b691967d590320a98bf62fb9a5283f973e5c58eca23e99f25ca885e46693c9112c97202d81461aa8de611246072189721112cdf63ae8e325bc93f20a99ef2408860692d90ce112916a5f14973379814602d930e19880b60518de64c386aa15c86da465903240f89720a99a527db973a4c4c7ae87a530f593a0ee5ae4de702d8de61989675379cde60518eba02d8e32465829e531867646edd467ff8f15379c0b6379516f198864e593516b2758e452c5e292212414702d81461938b165bc428304582820c04feb3289d052c5c146199866202d97f202d8b1653142cb23c8785051c1460b28fba2b280b603d979e8e993f13eec0b65bc94c61a88fe90b2c14602d97f202d9ffe3ee94c60b2979e454978638a8e321ada4d674b97e219c8bea66b4fbb1a78e2a02d94c60b2a4d65e797e2454978615e8fba40e86dd3eed0ce385a0be59d86724fc858273c414702d97d605180b61d396f10b9c6a25bc414702d8e3205186760b98f1675186625b3827a690946532fc8ce3aa42e702d82e61988b1769196750b9c0b638c86760ad8e2a775a07e09ea01a2858fba5e197c64ac8e2a5a29e2a2c5979e8a9a2b1051c0b65fc80b632f81460b9824227880b653197c6459e32a82b4de715c967532fc29205146eb29c9019051c0b605182e719994c5051c9e202d8e3253181460a786727518f225898719051d4c659d829e1c692ae4ac8e2a5a28b165e7a28a92a90e902dce320d8814602d8eba1aa8f1675686c20b9827a3f291aa7db9ed60b9a07e19d9d46198966a10382b678f86361709da237097b90b9cfca46a9f6e7b592860b994b90efc8f621340b70ef827a32f86ea0ef814602d8642198864e0c0964604793bd02dc2d237997ba02d96e5379d6e621898f68c297921c48db25de89ea5584cbf1ba83be0518e3219d8cbe3c59d4619896be4c4930e19d827a03d82be0c0989e04581023794cbf0ef827a0ef86ea0518cbe1989165379c04a7ce8de5459da4659a4cbf0ef86760ad8e2a77586ea0518e327518f22218929232f97913eec6b674b46eb0ef86ea1d38fba5bd4c6f27898ae435900e2a08eae3a390ea4108e321b48c6e5a24fbb09e8fba198864e58f9a424ea4fbb0518fba27898ae43a9042435900e2a0814638c874e1b496e21a78dc26818c6e)) (q (ReplayFast.packedGroup 6 0x2b283ba034975e43588f606197565d9836b4038dc266086fa44b884d034c9e203496b9085c99e266a209034c9e20618aa60a486265d290da385a0e643390d20bb9f664f282be5d794a623d829e82f965616380d236c82165d940d34979fc225989961be872203497521cf889e1dd91620358192087421719c829e2a9925e435900e4349f6624a82be183976a2b08e2a0858da62928e8e26b8c8e29d869e21387e67e193c1085c31a085a24e0da460f2a090d64038825180d43e1d3943e18386020ea975e45987567be94051d5d75e4598dfe0a989e22ad90d243690ce52896565d5891e42e94161cec73a2788dc26608e3a1be87562f7974a2859f05459c27a2788626459969762b919a60151678c28db209e862637f90da433a4ba38e460350f860e2788aca0d883ba5a582420a4916618094da29e9efa4358c0a81d94e9180e0ee37f89e2196a0ae1808e164369efa2b7984a5fe888e2298b3260a516727894e260f865a45956972a9975e5a596a252956bb62b97655a8d75631697655a5c626529865a59997493f9c29e3f9534719993455a4c29e8ca8fe550fd3aa0ea860e42fc9e25b496ea42f903e7db98ae5bc50bf15e86de1999495357cd5e3ac4c6f3e390552edd6f237096e1183c60e2ed83aa42f94a52edd3d228fc74e4ea4a373a38da5183caca0d882d20ee860e37f96f21838dfe37d8aca28f96d21998a365bd8dc231b4a3f27898ae4368e1643390d20bb9f6637f88f6061829e0a486262ed86225b580d682f963e163821e064836628f81c634096dd2edcdfe5b4460f18382d2278976650fa3325bc460f0a78d2e1fc8ab62ed860e5d58a371d396e1183c9e262b90da38590ce435900e4349f662a088f6061829e2ad8292189860e1d3a0c618896d6035875e16290ba0878a3685d460f0a78ab65d2860e39182ea1db875e42e8a326469a163ac851217299b55a2c4221564bb727898ae43690ce4358c0a4348dc238e8e4219a8bb50d1c7de2308345599c9e22fa919a22d90da2f5a11d2edca82278891e81d998242e80722d98bb61d58c021c1964f41390fd0afc26e0af56471f788c28b3564338a840e159854a15643472a98712189834621248cb1f788ca8c456276bd9e0a10e9e35558cbea3bd42831a2828154bc9aa0aca029541cce2890a10d53dc27a0c054a32fba0c94f3c2aa09a83054f2d9264b853c31c880494efc05a2dd83e532fc64e199949d034ccbe034495302689514e6e28a03d53138d190394a3c51274151bb15e94bd466c8b62b7516f2ea873145ad02e3fb495b256a17e7e951571cf9e1e43482ee89951138b6903d408c9e240c903e6949f6e4c44f4f0f683d218f4eb71aaa1e12e6c8f63664b971aa97892ccc7426754a1f14c8efd03cc0f202d9765238c27a690411f071911103ec0f660840f303c80fa0478a1d03ee3a603e431307188e103cc11e02d8ab603e80f22cc94d2604891e37089d664c97f62e5981a2fa83125bf82a637f8e3a4559a5242ea0161ce873e609980e23799d50c4d81a2fa8a0e0ada17a283888e23783126034b97283890685e48ff1cf88921dd40f303e811e02d8b32534878623f97f6237980e1cf89ea241981a2fa888e2a489f603ca07e0a196825bf86566744b3303e87eb2b280f51f3cbea1f6952d1d6cb9a2e59f79047c0b6047976518bc8a282e41272e68cc1047c0fa02d811e18b812603e80b6370975e80189f623c915238c974a2fa9f0a45a88a20a2a2965d4462f80189f65d5427327c865a37fa2e9049c27202d8126183c65a5b4412703e811e5c289061e18d2e049427304780fa801899e266970a45489061e18d2e27c829e02d8ab6049864219a9dd618392665d5974a595891e2a28dc2163827286e873e5d4460f5c289061e189f238c984a5a581864088a8a370858e0908f4e08a412703e91521fc829e02d860e37d97565d2a1020498759183ce326129022049c2423e7411f02d82d203e9f465d340fb02d80fa18b812638c98164b592da651983a2758dc22a2818609ea1260478a6e45b8eb63c8444b2cc8cc108dc1862a9a1260c0811e29b810a2cb860d047dade84940fb112812602d81862a98a822788e3209ea1266438a6e0cb832a1f387ea3708eb63c8916e0c0810a03ea06208d8b2e0f38b52047516f17485ca6f59e2614484fa7ba9e7a3f0cc766a94eb70618aa623d995a2128c8e1be99dd1fad7561f3d25e651444b04980b611297565d38dc209e8a822788cae3039a0a5d2888e28581228ad9ac21f087ce19087e9112d25e1124c3b2a98a6e84f9f3917ecc8e63985021439e41085caa629b9f3a1c88849049ca1e085812617e49572a08fc117ec0b65d68a823d190da4358c0a17e89f219a80b65d59e7609082da466875a5d288b680745fb02d975a2a08f46435900e02d829219a85fa2928c9e1d645fb2a08f464368e1683980b60a485f91e0cd863c845fb36c9f762a8866a38c875a5d28d2e22d87823c882da7144127085862e8a290d6) (ReplayFast.packedGroup 6 0x48d923e0da869e83d83721b683220c780aa3ce8f8e0978dc266a841a38f436b27898ae435900e1d390be7f9a3ca3438e8e36ca4162ed434738c94ae5b6829e199901a18880d649d92721b7856e15e85725e584de597421727898ae4349a523f297a2532829e1998ec2199869e0da89e262b90d26948fca43a9042435900e8f286de36c834615c9f720859679106c47a401428f5d98a8227880d20a390d640381c60ea8e322b2841a18086264068e8e8d6462718089e2034828e435900e2a09f828d64603034974d106c9e20a390da38590ce4359076434974e5b482a637f94a649692621969f026598c5a36c8dbe36d97567dd8b1a5d241c70d88aca0ee80d218093f218981c638c8aca27898ae1d390d6436900e433841a28f86eb406867f3a39fe5106d3b6691841a59797965e38dc2345462738c8aca278828e5d790d640386265058a824ff867e326901a1d08e8e3a9467f278828e43690ce435900e41d90d25d78ab62a093fe22c8c9a1d096d23a98fba0a98dfe5288a321be965642e98f61ce9755189c9e20a390d640397661d0974e7e08a82934460303493d20718a3e4fc8d523a389e262b90d64039fe64f6441b19d82b664e9a250dac9e262b874e43496f66948fc90a3d8ae2b58a7e608421f15e86661b741af24ba319034c28e0ea93f238c860206b828e0ea841a09e821e2b28f2238a80d22a989e262b90d643a900e410834e4f88dc26608da629286fa3a38c8e3bc88ce1a7867e33486d50a3c21e2b2860206b80d20d883ba0a382420a4831253196925f143132788a8262b90d64368c0a385a0763f994b50a3c9e20a397e2531866615e86de40f9f6e7be919a18997c50a3ce322b28f222788a8262b90d643a900e410828e1b486d619991b90a3c18638a8aa61a78ef23be8e8e29a8eae3ac990e36c8dc232388560c48d220a3431332797bd0a3ce2a7f0871e2678f4e7f3421f06b860238c8aca08783aa10693f24f88dc228d9019087c1ae03486022788aca0d883ba06188f608786ea0a39efa435836a53186661b4428f27887220878e322b2828e0c446eb40f91367db829e62b94c50a3cac22a989e20a386ea531829e19987191bacc8e2a098ae435900e3ac8e8e26b916652d428f38c8aca1ba421f64988f60618e2a38c8aca1a7828e7be90d6436836a38594c64ab829e406858a343862229a80d6656821e32e854a5a29fcd0a3c9e20a38723090829252d93465f1428f38c8aca0a383136568a6a406428f2a98e2a1a787226498ac22788e3232383120a38db21d7918e7db98ae2b797c65ec889e189c6265e1475f3238aca1d797c62a0a086406475f32e8cb638a8ac224a9fc2259881e265899e3a68f4e6ba8b563be8d72845428f64988f6278875e62b8ade5f192ae5ec889e0a397851d7d92623d818643490d64369f660bb900e4338e1629294c65f192ae5ec829e19986220a3858a38f80d65e1875e087889e06491611c8ca6e29c995a3bf8d5a3bc441b0ad8e2a19d9dd609e82be2b08aa624aa30a28098f66e199ee645830e1c89afe04d9f3a01287e629d85c21069fcd345c66254041af03481ae0ea81c707193f50d1cdc25f241c72788df61aa9a5a4fc41af0348aca0d883ba06b834607194ca38e90da43381c61998d164b397ca5f98dc26664e3b27898ae7be8ea9345c1c606190d24358d1623a9789071c9e20c58df61aa9a5a3aa95367be81c691e90d10d1d12e532912e06b80d22a989e219992d262b8ade63888a659998c20d18e394b4c0d2199912e06b8aa64368e163f9824218997e6599978944bc1ae0d88aca0ee80d2278831637d86aa69695360718eca46a9f6e2b7919a2298e3a0d1951d071ccd633881c65474eab54a831663641af27881ae62b92ce03441af06b90d243583622b283ba23d81860348d1769492ce3f2836a5f241af03492ce3aa90d269490da0d88aca0ee80d21808fca8858d162278e16433992623d81860af94ca5ed92b60a7862282f9f9e1f7a382035967a1c8804a16381ae0874eab38c8aca3c580d28858eaa44b92cf53183165fc512f0d88aca0ee88f6034912e180516724a8c8e207a15e292512f4349a523f290ea41090da38590ce532866682f9ebe1b486728f14eab3458e3b622831653f4d174349a523f29789233c85621387de24547573a390191d0cdb2370a30a5d540d303487170ea93d1034c6020af89e22b283620ee80d21d588ce7be8ade46692ce4b497fa22388a660a9f9e1f787428e08eaa1c58049233c6020d88aca0ee80d21d58d165d988b643690ce27888ce5d594a6370a30d345c6020d88aca0ee80d21d5976643581865d5974a23a8369233ca824358c0a278a0765d5475727882921899696436a0e643382921898aa6278974a5298bea22d8d168b08642267976643690ce385a0be59588b62fa90de44c90d26948c9e3518cd61d59f3e5da47578849752071c1c6233860f1f78881034c3622b283ba18089e2034860e62b9efa611460f1808362))) (q (ReplayFast.packedGroup 3 0x8581c609080d2278827a0a4828e4368e163f994c50c4c2165d9428f2b59efa29f9895085c1c6085824209e82920c442170718a82278824262b90d6302a0760a49755071c1c608583aa53181c60a3874e08583aa0348e322b2829e19992ce5bc901a5e7939a43690ea385904218892ae4ac80d61b7856e15e85725f884de59d421703481c60ea828e08589e262b90ea41090da38590d6403874e38c8aca0d183221ba94950c8caca03481c60ea828e1d389e262b90da38590ea41082160d190d64038e321ba89e262b90da3858fe60a78622015866643a904243390d27d9874e) (ReplayFast.packedGroup 0 0x2172358b31071c666198948d065c19633aa16d034c312))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,18151616032777),(2,27952979976),(4,61429389),(5,71118664410674934230664882949124),(19,1173420042735280538865814),(25,13488918383109),(29,114241),(45,21506589215),(51,8742248823245992),(52,21640823327),(58,9293627406422532),(60,21512909343),(61,16265550367),(62,7186149386780703),(63,14256553936849412),(67,3500750621911618697),(71,32400837777),(73,32274502853),(79,13766483845257),(80,17626476175935),(81,6777820212966490679),(82,31316855428),(85,8811378329066123),(86,8987161398162573),(91,104107),(93,32927468173),(101,41286250066942804297684604585511940),(105,1995749638349871723153),(106,6836920374337156),(107,17209723291290),(108,41755271),(110,16383071298190),(113,3680858732066013753),(115,31998184587),(127,7366887130079885),(129,11770662554756),(133,34279887505),(135,22006502556185),(141,513568694146025347489278097),(143,12252776573075),(153,6836922121267857),(156,1117904826879797113366),(157,8744181219902),(160,22724817541),(165,12185801661065),(174,25543392915),(175,93843),(176,3501489495608204420),(178,15490524463249),(183,19248976242696),(185,12523604835871),(187,211791),(192,12665898739848),(197,4476743348141593),(205,11016496292491),(217,19657937923086),(219,19662099985422),(220,19662099983374),(221,10066995192540174),(223,11016497343630),(224,17548070436506),(225,13078217176206),(226,9022686680399502),(227,13078081645710),(239,8495679036007052),(240,39487557129),(242,4348694953204194444),(248,31316855437),(249,20079519484420),(252,30645766788),(254,20285677914628),(255,26757124263),(256,20217226874374),(257,10351222039006729),(258,20217230544390),(261,5316572067735800836),(265,3284542999021292676),(266,15829951401606),(272,1182864974000693092902050),(273,8174891275718697),(274,32274501348),(279,4295601049061874729),(280,41101321746),(285,7258857692533897),(296,31320526473),(309,15966585308808),(310,17626477194911),(312,1097437019286539520254084),(313,40024692234),(314,61429386),(338,17556534023823),(357,41084806677),(358,39355706419),(359,21043474884114),(360,41100535314),(363,32528492178),(381,2051487103507484191878),(382,6486041946020408),(383,3885223525966516335126),(385,3699789717421244569),(387,16383207119502),(391,8740315386380328),(392,9859947972275208),(394,13081444705446),(395,5912705703813616136),(415,51068598861),(421,9024343485272729),(427,12524007226911),(433,8668024526164630),(448,2345479761159598146079),(449,11406618723912196),(450,11406619797654020),(451,11406619798702596),(453,42283584),(457,15696548434117),(458,14595962014340),(459,15695473642116),(460,15696547383940),(461,28641167508),(465,7931631050267296),(466,16592452820682),(469,17556811378299),(470,16317309628629),(478,8494925137920145),(479,572367271574389012065814),(480,17694252712113),(481,30254932128),(483,4439755275993715350),(488,22860613667),(491,47276933720),(495,17143550808771),(497,15970888681608),(499,293094673543910906301551172),(500,5522757997423781415),(506,30230747679),(507,16108059989642),(515,14868009003144),(517,516753680743619362348674882116),(521,26130479638620),(522,15766344014484),(526,14311925762056),(527,12964288078598192),(528,8531211577296034),(529,16248049338001),(531,16245767637132),(534,8985096327357593),(536,1064426750417419538861188),(537,11759150178276422),(538,11757088458443790),(539,1044226288683509637134),(542,16383207118022),(543,14321487285390),(544,16383207117966),(545,16383207115918),(546,16383071587470),(562,17555867409094),(568,22724817553),(575,5911824375046506504),(592,11970670340647492),(593,11968745252885012),(594,11970670340647444),(596,32935873173),(597,4404720629986329),(598,3970782161138690180),(599,127701),(600,16796599290004),(601,16797136160916),(604,14595961976901),(606,26267917777943),(608,17548210693279),(610,4475093415652895),(612,8811240487490714),(619,8465531026969),(620,67224217),(621,12956454058762288),(647,8989227831878287),(657,7444245549811274778),(658,51035564140),(663,4602448016538431650),(687,4530145099213014178),(691,24204447889481),(692,24202299093072),(693,47270115416),(694,47270115408),(695,47270113360),(698,17626474857167),(701,17622442815696),(702,15491466895520),(703,17622442815648),(704,17622442811552),(705,17622441762976),(706,12674635349135400),(707,26328300023856),(709,2032968233056112547972),(741,8950584086658591),(742,4620181839065473169),(743,4185614701918446633),(757,14822876119068697),(760,6362888918982235148),(761,4476739050814998),(770,213845),(771,2093089445217868361),(772,4602449191089046690),(773,1118157698750052855856),(776,30254925972),(777,2078759529145810095236),(782,1922161172281818157702),(784,17074703667395),(788,17074703667368),(789,9059457384681640),(790,4406374609219097),(795,166677),(796,219935),(800,8812546831262891),(802,51728549),(804,3680295232362003992),(805,34426708663),(815,4041639283470139961),(818,63036108),(819,26146317333596),(820,16515260777009),(830,34418826897),(832,11758256689549838),(838,4620675243831819426),(839,9024343216844969),(848,7426338631385907774),(855,24274784540764),(873,8606340933729),(875,17557086397166),(889,20079519484425),(891,52224878101),(899,8777913827689634),(901,215833),(903,4620674625356528802),(911,25854794059832),(914,26666383713284),(916,14868144796308),(922,157483),(926,17625670340792),(930,208757),(941,17479191789087),(943,26267917806702),(944,2254513485438270998),(945,26267917802558),(946,26267916753982),(953,1206236493492571726492822),(955,2291251243922454),(957,2039434103625912880),(958,17626476174526),(959,17557085609150),(967,9059459271868607),(969,7009925527627107332),(970,2999707120820720249348),(971,2292233335369645594),(972,22280833894933),(973,7155734524663464994),(974,7172055114212445188),(975,204661),(976,8989228102435006),(977,47270115353),(978,7498148007314492438),(979,16930540701334),(980,189263),(981,4060994891174455437),(985,207625),(987,1044190260436247273480),(988,61164169),(989,199439),(990,166671),(993,201493),(994,29851473549),(995,204565),(996,20217230544935),(998,2256065243034980920),(999,4406372990988820),(1000,4602449119003898018),(1001,8989158429770905),(1002,261619953289292855430646852),(1003,199475),(1004,4476739046882841),(1007,471221006171961607495065049674),(1008,62215835),(1010,13449174320448031),(1014,196477),(1016,4477021058021438),(1018,8315627945368112),(1020,199467),(1021,4406376756714057),(1022,215893),(1024,17624591610061),(1026,9059871719006925),(1027,213885),(1030,17557086126263),(1031,13237654554444343),(1032,22076029452862),(1033,160563),(1034,204601),(1035,208751),(1040,222017),(1041,17624591612105),(1043,201541),(1044,203589),(1046,24274784544860),(1047,171849),(1048,13237930111314488),(1049,8668436978551967),(1050,195413),(1051,219977),(1053,213837),(1054,34291178679),(1055,217933),(1056,219981),(1057,30253352593),(1059,16591649610400),(1060,217935),(1061,1216004116748851499054230),(1065,9024343485289144),(1066,15973171958408),(1068,219989),(1069,6633563740329513520),(1072,7083676930625537058),(1073,199535),(1074,208745),(1075,215929),(1080,195405),(1081,17140997254809),(1083,201581),(1084,4477020784591391),(1085,22279762250253),(1088,203625),(1091,34418831505),(1092,43109365848),(1093,4349646649239611537),(1095,1792762621681473227908),(1096,11300861594058266),(1100,217969),(1101,11300861057187350),(1103,51422460984),(1104,191337),(1105,191301),(1107,4476814886206520),(1108,30252831392),(1109,3876957477182025),(1110,42979328574),(1111,6836922119166601),(1114,188199),(1115,14595424340612),(1116,2255783217497148484),(1117,6838365632402564),(1119,2292234987865419832),(1120,34418830032),(1125,2292090394021740054),(1170,572450534687663447895600),(1171,11971017158466121),(1172,572496741056340161753136),(1173,8456771295542815),(1183,7470651114056232),(1187,8315627928308237),(1212,32265832045),(1213,49888913),(1216,17070935552585),(1219,34273579670),(1220,11302512470536724),(1223,59091652),(1250,7048438648988265),(1263,20080727443977),(1267,14864921994888),(1341,24738083464),(1345,1173497929046903000126),(1355,605513307808863470144264836),(1364,4476028846138249758),(1368,2183725488440119856),(1417,2143575159334322085929),(1424,8988395667546281),(1425,31998188233),(1427,185157),(1428,8988606532239505),(1432,31319214733),(1439,22005416226857),(1441,15691840557700),(1446,4330647020657496652),(1447,195441),(1450,14664268853905),(1451,6857161249587763780),(1457,8987504601809041),(1470,12956454058762305),(1500,56001620076),(1561,72387552951007012405382079056900),(1563,1155105335647731216439),(1564,50617151536),(1572,8740320220344413),(1579,47277458008),(1594,17555867403921),(1595,26267917774367),(1596,26267917779511),(1597,55937177),(1598,4494077330584849544),(1599,19669758524954),(1600,6891571704803900954),(1601,15969947562632),(1602,1118067449461121245192),(1603,53839505),(1604,8952115817449114),(1605,29583836825),(1608,33468268697),(1609,32400311953),(1610,56732355),(1611,1995749638349871457425),(1612,59085457),(1613,11759152459977801),(1615,2198916836179791387780),(1616,2291251243922446),(1617,3844293032161653393),(1618,26267918565943),(1621,19257708261896),(1622,16593123120273),(1625,25854790888985),(1633,21239725623),(1641,32808217236),(1644,7507624617128593),(1646,8953350883729571),(1647,17622442786969),(1648,4060994472941265550),(1649,6633774846561786416),(1650,64078549),(1651,16378902418055),(1653,17551438220433),(1656,7930802914541198),(1657,16315023724741),(1658,16036109831814),(1661,185127),(1663,15491464532640),(1667,16448426692230),(1668,16317835202704),(1671,5318195439232651304),(1672,14866131792534),(1674,27022147737),(1675,2078759212487132914313),(1676,7613658501032071),(1677,12526289190431),(1679,2032822425506220676228),(1680,11635106588817),(1684,211839),(1686,4477021053038654),(1688,4477018231303711),(1703,12955629014522433),(1704,189281),(1705,61429403),(1706,4439367835568378503),(1709,32274487491),(1710,34289608370),(1711,12531010440324),(1712,13696690890888),(1713,6677214821432),(1716,17135753573012),(1720,8773574548860052),(1723,17626477227249),(1724,2365785690550872666274),(1726,8988677133927586),(1728,17626476176031),(1729,48053905),(1730,7189247013237389),(1735,2253678528049456635916),(1736,7048439730082438),(1751,8315766739900466),(1759,9023440716634148),(1766,14664681472153),(1771,8601228253153396),(1773,8314526804757012),(1875,3970535319828247700),(1897,21516594318),(1898,14521324611720),(1900,7048438654769801),(1901,1996074744839822970500),(1903,31326309001),(1909,16929735394966),(1914,6903391588219657802),(1927,47270109257),(1928,24202299088457),(1930,33730668684),(1935,16998448837268),(1940,1792258147742279864452),(1942,32405557913),(1953,4618172045046598153),(1959,8318997345902640),(1966,8318998419644472),(1972,2180253316437645759038),(1973,47277470305),(1979,1750639122732821512),(1981,25543392918),(1982,92324437),(1983,19662508932634),(1984,25854794034713),(1987,15147331818117),(1988,12885191691639851),(1989,16383070510219),(1990,17135753573000),(1991,16935246204054),(1992,16385488818830),(1993,27836912270),(1994,15967659050632),(1995,17143951617705),(1996,1750639122602799624),(1997,7084724688596113),(1998,13353362459780),(1999,17548210688662),(2000,8425243860378778),(2002,1201699009486669683989658),(2003,22967089928777),(2004,14524547674772),(2006,4476029670761226280),(2007,8177645703238340),(2009,211743),(2010,10351220562611727),(2011,220001),(2012,32805857940),(2013,32805065364),(2015,201523),(2016,34124133952),(2018,34273574545),(2019,32274502889),(2020,32677944036),(2021,27432946341),(2022,204595),(2024,553440731587670350506500),(2026,8354875116201114),(2027,199463),(2028,15696548432516),(2029,191253),(2030,1145809835097247196164),(2031,8847524773337740),(2032,16796599294612),(2033,17693045806308),(2034,17074032578728),(2035,8989294401258658),(2036,8743765176375),(2037,5840788570236004868),(2038,4458087161577702562),(2039,30107054688),(2040,2309849960703314965645),(2041,51035567181),(2042,37732249648),(2043,207685),(2044,11760322838567497),(2046,8777846443307177),(2047,59076249),(2048,5626939129337237528),(2049,15490927116433),(2050,17074301002407),(2051,13080367537263),(2052,51438220365),(2053,26267918560799),(2054,29039083673),(2056,13081444705449),(2057,59076255),(2059,8460291593556135),(2060,7050572180034180),(2063,34423030417),(2064,32806906521),(2065,55465242143),(2066,8989020060222626),(2068,16383207119558),(2069,16934844335766),(2070,7084724688596116),(2071,4477021460674622),(2072,3500503712831706249),(2074,1894291771749365517444),(2075,51422460976),(2076,13833995626641),(2078,7506937153662100),(2079,28636430489),(2080,22075757606939),(2082,13353360888966),(2084,195393),(2087,17625670316183),(2089,47395926064),(2093,2183831383540013641),(2095,13248581618389529),(2096,17544983164054),(2099,4348801743543153297),(2100,7330465538974344),(2101,49888921),(2102,37732252728),(2103,11300238277225480),(2104,24265498044424),(2105,215881),(2106,55314775088),(2108,5912388563428479496),(2110,14645029713793112),(2113,14658763825797),(2114,25924051986524),(2115,11759150178277958),(2116,13378667734677589),(2118,8318658069502604),(2121,14109008013457),(2124,25543126161),(2125,15139800160277),(2126,8777846453801656),(2129,1995748863673328013446),(2130,19662106279450),(2131,10351428197436934),(2132,17623903435341),(2134,4992312894565125124),(2137,16039743163012),(2138,1951427610150745147714569),(2139,276136600307031751799606276),(2140,23932512403),(2142,30255718560),(2143,16863704746628),(2144,7047339814490758),(2145,8777846447239273),(2146,4258305194801273417),(2147,26267918593086),(2148,26267918594622),(2149,6836922120737924),(2150,4476532892384790),(2151,2078759212486459722884),(2154,997784500822728020500),(2155,572496741761678349201456),(2156,32400841358),(2157,51154025520),(2159,17143555268768),(2160,4494256902109507768),(2161,14595962014345),(2162,290681526059101579167420450),(2163,290681581417453893118873634),(2164,11757088458445326),(2165,4477021455691838),(2167,8949358678801950),(2170,26267917808190),(2172,26267918594670),(2173,2309849960703166847620),(2174,26267916729371),(2175,33618519735),(2176,8668024523800214),(2177,7613663612571753),(2179,9024341599686328),(2181,55941833),(2182,17557083483807),(2184,24603868814),(2185,12597180839062),(2186,48054431),(2187,32405557920),(2188,14038138165892),(2189,15139800099341),(2190,15695473642125),(2193,1182643180091748284704912),(2194,17005708940430),(2197,8386960924953739),(2198,33462235784),(2199,17557085584495),(2200,8813096587072666),(2202,7612490271502984),(2203,181071),(2204,14595961211524),(2205,26267918564407),(2208,6993816457030715432),(2209,8989158439760056),(2211,6836922119429764),(2215,8318658068952716),(2216,6885976767811042841),(2217,14595962014349),(2218,16995225774216),(2219,3811453721503374023194),(2221,13837351069841),(2226,7611459477776519),(2228,3608801210791957124),(2229,11635106588808),(2233,1173623361883556310559),(2235,6867644059482622998),(2237,276136600307386213720409092),(2238,8175443316396708),(2239,14821364293742648),(2240,2365785584796439774370),(2241,16999253881998),(2242,64072345),(2245,47270111824),(2247,24202298039885),(2248,7047339142091398),(2251,1173570163732780195902),(2252,3418940145430047),(2253,17622442807968),(2255,8953906156130998),(2258,23450420045916),(2259,9857679029449236),(2260,34418829984),(2261,8600133716494996),(2263,9020689769339465),(2264,17622438854801),(2266,17622437806225),(2267,4602518591439195810),(2268,17626474059454),(2269,1155105406568379756600),(2270,4348554215717937804),(2271,3428728344696873514),(2273,15969947823752),(2274,1921962380580192330382),(2276,3843905729190772372),(2277,2365785303046307806370),(2280,31328406153),(2281,30252806801),(2282,14389802781321),(2284,1034912775658805415430),(2285,20217629527558),(2286,15967526671012),(2287,20218434833935),(2288,20217226874383),(2289,8948384123342879),(2290,51035564109),(2291,3500680253165605508),(2292,27025817753),(2293,16514325209152),(2294,7085412153373329),(2299,42966741033),(2300,13097123768985125),(2301,20149715357199),(2302,6597218146120390159),(2303,16864779537037),(2304,15829951401609),(2305,16796194261652),(2306,14041762306692),(2312,17486992176752),(2314,4257036908131267093),(2315,4257037736536470041),(2316,33350342356),(2317,4257882987718301721),(2318,5921439236297348),(2319,34157226730),(2322,8319001795024952),(2323,62215818),(2324,8811378329081498),(2326,7931148401453188),(2327,4257883261515100209),(2329,66713317),(2330,8742248280051849),(2333,28507736741),(2335,3500503712831707785),(2336,16860071664265),(2337,14038541081220),(2338,4476028848290484899),(2339,17074703650979),(2340,4584398230452530326),(2341,17074703664808),(2345,17484837060127),(2347,60141781),(2348,9059871719006865),(2359,12599330949256)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s28151,get4 s28151 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s28151 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13284fe65b996a185804e734893e1f085ea49890124059fee3a288eb3cc8cae37347c365a996e2f280ca73a8d863c88a0e1a647a336782327ee4617267861603244cb6f79c6a31884c9175ce6e168c516315452372484fe7394113044852a08c8b8a2e19d926fc8d9e145852e7379d8e31984cb05384e639a85a1044cbca08c81121328c463619d95132c52a6fc99926638bca3998e7276480ca17a92627e6851614b8ffe7379d8e319844b05384e5044cd763329a122f28d7631288ea14a83d23308b46061821a030811281a41bb0df80fe06e80cf72d85222e18d7611280cd06ec37e03f85ca71985221329cba13f9c9a1449b2a7308d863148592147820206e9be272b8d3621798b203c960681ca2221a6452339b9cc1132cbc214843ff39b9c51052c60a74a40ff10c837e70c9c9e0ff814a18280fe73b414b2f2842a006814903fcb922f284ca313875265d997217a86160139cfa01c82321759d0a4988b7a24f80fe40444cb2f2997665c8e7219e80c90ffc4ca39b9d0d032c3fe10a80ca27144cb70c9c6e01b9c9e2f2997665c84320df84ca10a869a03282d227f804e3138c522d68b8a2e187a216c9ced1e8dc3273e9d0a24f9d0608c9d0e42f8d821fd9cfd132cbca65d997217a8616182804e73b9cfa13285d274244cb2e0823201b893e367926240490167fb8e8a3cc870a373875232b8c4e2e19d0510cc4324d1837e1868e5a26689c20c1869910cc37e72784321328bc639680ce72d89ba2668c523118b922e39c661f085126ca85370808591148c0ce72d8d661488c467268b9213f9c6510cc37e72784321649c9e132cd8673044333968bc60339cb607d9b2a3dc851271940cf35d80cd018c53214d80610dfc4c21279c9d0bee3f60f9406318493463968bc6132869a0bd82fa17285d20df8b060188c5231180ce3c787b61ea8b221e8851a004884e10c47a3164855d018cb061328e5a4d186121a682f60be85ca17485b201887b61ea8b421579a124e687fa132855e6848c7672580721b987a22e08d9a7649d227379cb67639bf2367823202c8bbe319814e85b4d9b13f9ce931dd1ba7094b431468c762d08d9946ec55e70b9a126ed40632c1861239684ca16c85d2172869a0be82f60b48bc67f28c4e46e93ca2c98b5a2e18e2e3b7806201e801206387f21fe940670b9c4a13f9c25501c0723159d92748893e08c90bd315dcea13f9c951fedc7e019dd6613f9cd1018c0626cf9c7e1449d65018db5201880661468d8a6d78c5608c940624f90be1fe9d7d501dd921449c91315dc2e1409c49019c0667434b071328e5a4d186121a682fa1728bc604894067f28c4e1578b862d080127439b52019c506019437f2f1899a0df81223138c522c9965238b437f669a3a22668b061578c760df87b67f28c523158012423843310c9d0d50fdb164499b3510cdc967659d6e7309b5220084324e34b0726e899a4e699be2c18a4e2a587b6362888a244539b2f18ede3619399501c1221628c510dfc9c22668b062be8ede295837e1b04b432708ede8cf86c22d09aa60df53cb00a801e04d4c770f589c22e18c7613a9aa6010837e81286c14f0c02a007812d4e6e33e2c98c454d1c61a12852d390e80ba83581d94b3c2fe1ee813d49cc2320965263367859d496cb7e01b83e5101c5f2101523f10d83e548dc64a8d351bb2e38c4d202d0763028809466c39676951670b181d6458c3260e341c323781c144dc30a8b4830144bc6b2835512708c893e367825a7ed8dcd42fc25a31b870d42ec232093500700f80220634fe722695053eed5665578c9a5554be31f688963268be22b64ccf33399a5101dfae3eb84062c4859d202c6fe251a23620243cb06183c93cbc3b28d44efb0ea99453bccb5e2ee876e34e8c013adcb660f087064138fdd3aae25613a4e3b32184e936fcac60c981ad36dc9f21998e412bdca0a2a68af5354ca1a39f406771b8a36722406301980626c680726da4063018806a71543870c9838528dc50e6c9496b7249c2624f9c7d094e15a09448c32309f5d219d12644e82ee7db8ada2b78a2225a886521fcaae29fa2ad070c1c228d83a62938a5621f89be0df4d430e6a22d348c39a7bd40530148b5e2008d171da8705306c6a681b99490ccc90686f41a71a481a60cc992d2edca0a3c18afd1a5ce123c086950dbc6aa0db4b3330a8c1a7f3436f6949f660db4b1b5da8ce25d74ab72a08ad928fceb68774a370e999c1251c9d22514a330779db127fca1668c48172a18815235caa289148cf2a08f2d22ccf026bc481f2aca2e5049c12621247af8928ef91d7c996883474f1aa8ce21c647438e880861cc8ba23a0436f0db837229089791cece823608d72213472322996f91c7cc363a1471b7d99a523b18eca29098fd1bada5235046db1aa903240f91366949f6e1eb8979189cbf23bd460332784df3a48eb1106df6e62b436b279864a8cc43477c9853a591432327f9fc10c4c0de7cc40db036824a0b8428f0a78371) (ReplayFast.packedGroup 6 0xc085ca174a30a10980a21e69d02127855e03d938e2fb9435157d35e2fb9371127cbc64fb44273328c520ca80a21c98b1e032844618796710cacc520818e26554856659c8426111415b02183ae09e8a0e0c189b22b0832a3b5849e0f3808e0568de5127cac20eb808609e9daa3e28ac20eb808609e9daa2a689b20ca8ed60559ffe28383060ab8ee20ac93ce3c28bc62d68bce2f4849e31499ea234855d2f4cbce06288c6109855f076855d127c3ae2d69ffe0218a0e4f3827a0c182b226c832a3b88a9a0ab8ac276a8ed60558bce3c28bc61278912076a38664180923994bcf0798182109855d127caca23488de332849e3898566554461f3208566740449f59c8e265148bf25e0432b0eb8086283827a0c182ae0ac9daa0c09ffe26c8f0a2f18b5a2b28ac220d8f8a17285d28c2832a6eb861e2f483d210a849e2ce8bce85185620549e52076818a2348e2655485666008bf26144bd32f183ae26c808609e8302174a30a0ca8ac276a8f8a2d68f0a20d85ca6eb861e0d08a9a1118bd2314432b02183ae09e8ac276a8f8a0d08a0e0c182b27ff8a9a26c8f0a2f18b5a0ca8c5267a8bd34548872156432b02183ae09e8ac276a8f8a2d68a0e26c83420c182ae0ac8a9a0caa3a6231817e20681da4d18a750cac0860eb827a0c085d28c285ca2b09daa3e28b5a28389b23c288360d083060ab82b27ff8a9a2f18872158815207981da2348bd238995520ca92566b3846e777432b0ca8bee2fc86a25c44e2777891467a84bd36eb9f5a0ca8bd2320d5523ee9ea12f4c6a258f48732b08ed2055887229d432b7a29e9234c9e8d056cb2a0fc40870eb8b5a4488242021811a459915226c8f0a3328159021c3ae2d6832a07a80863964a672fc942921dc2b26aa456703d96990cad12209083ae3af8a9a0d783260c69e2a2d68bc626c8f0a91a9b3274095520219bea02e816204d887641e808271b832a3bf8e2610a855a3f0928d0cadbea1a7854e6509c9e10f9385021c3ae44882422a68ebe0d7832a0cb89b23c28a0e2f181921599ffe0218bd2408456744882420eb8ebe78a89b22f18f0a1598efe2a6835e2998a0e2b080863de8c823c7456706485653afc3ae2d689b2283807a07e8a3204d82b203180c22b099723af89c5159cede38a8eda159516707a80ba2a6813645488d2058835e0549a3d058c1620c981d9448c3ae09e9c31056c3ae2d68bc626c8f0a2838a9a021827a2b091220d781fa05691661e49152063a40a05791ba7d4a1f64d3ced64d1ced2158516707e93ca44d813606382f217280c6206916546ec2f217291676689095451c4fe792415b4488a9a0eb827a056835d409c82e1e79b9a1ca415b65c9d060569025448ca0e0eb89b22f18a9a3c280862b08a720d08f7a2f48f1d409c4fe7314f1f3c79c6d408cee215799ce1094bd329c8a6609e9ffe2a68ac23209aa62f48b463994f7b09e83ae28383ce17283f20c28b2a379408709e9f0e0468086020807a3149e2a0d79d023de9c6d3ffc50276e4f7b29b8a662b08f7a2159d0614484fe6e89b823209aa66eaa43234c9b1e6338cae6234f7b3f08f1f73184fa6cc4bd328389b23c783ae2d68ac239a9a2e1598ede271879280c45673bf85662f4a4013c7cac200d8b3a815842a3afcede3b68565399c9b22b08e663798ee239a4e73925a48e3794e670aa82b20eb8de630983d21554de72a683ae0ac8e668674b7f2df8de539ac3d20f5855d20dc8363324e670aa952d21cdf4221c87ed396c3ae6fa4dd340886d5127c49e67a4dcf19b90264984b630158b621da893e1c2964e3014d9b0bb9a52843897e3af4d772a683b22be4c770ad86311d1ca961d1441b106918d319c9e28754c4f44486d5183c8c61834bcb2a6839a2bf4bc73c189b12e0c6be8354b5b283a1792d0c2ae2c1c27a26ec6926b8493703480b51b6d0321b69122694896e87e49331ac916522ec64a7f447c337d8666453478f0b1930d185e3063bf45d71aa871a83a45b732e8b55148df0e25644332a49f0e91643ff1b9a2f50dfcb7a14841bb2cc8efd044d34e4e580de50840ff2e38731033c7f61d98705013c37e10c80fe172811201380ce0ff81ba67a851616d89fe1a645b73148d8672584fe168c5b273241bb1829c7214581b90ffc3fe2f28e6e39c851666580ca1829c7206ec4fe73240cf16c9ca1013c1ba172804e033452324f9fd64518dd1052c93e7f59146372404f01383fe05285b265f43ff24d893265e860a16b414b39c8e6e2f2814a032404f14a8bca8029c8a748998e6649bf201b860a18584a267a878e0139a8e145852e0299d767599cde76385b61d98b82053885e764819e3de9fd506ec5ca654994e7099c3670a860a2f280ca06e8e728029c49044c0fe17281127099c2a06e9c4a0ffa009132cd3614841bb14584fe70b41130df843203f85ca06e811213285d62f28b8a3118d86168452321788b9132c1121328516148478f362878e31444cb0448b6e36785d614a8bca08c8516)) (q (ReplayFast.packedGroup 6 0x396c3aa03c4e271aa849d340ceb23f68ec5288c9e22278a2234082ee42490d24698ad2289a1e9288c9e237d8a3a288a32d379ca320d74d1f0ab839206f9da5345c3262b18c8324b991131fd0a20bb9f4d1ebe3721eb43233788321310d11a33c430f28686920c341a728681a5305c73e064908a21a4bf303480f12f4c1be4664b430e48b412f3c29e19991952f1c2927dc47ef31f87ed238c3aa2384b6b1a792f5299c9b2287c0ca3c449ff2848e85099c1862a98326099835d26ec3da0f48629239cb6634548d32349dae1159625234c3de11b96251e6c392769477f10099f62ff468b03480f5187c6be0758efe29a8a7222289be0e345672a28dc2817449f3a4a06e87a426b0aa826a26e42838388ad5073c68e34741af1939fd1032cbc612780124fb40871a896ed004c1ce12781ae00489b23c283ae2f18b8202d8566563827a15b83ae2d68a0e23185926888282032a2ca0aa80d618780861a292224898861021c08648588611a2c9ea2fa877e218868a480477f481868b3278f6d187d1fe47e8861073c49e00489b23c283ae1fc81ce1599b99073c77e0eb8b5a18788d226c8aca03d87f212781ae004888e3c28a0e2a68bc67ff827a1578b8227f864e1e6842e6888282032849612a868a26f89c23328cae3499dfa78c9c627b09eca0738b6a01b82fa68f9c1e29c8a1d1e6c49e00489b23c285911dfcaca03d849e2e093791b3c3260e0461f0eb89b23c2801212787f218745670eb8565187cb5a1598911127c1ae004856e0eb8b5a22389b23c28a0e07c820e8e99932237849e187829a0ad879a1b380f21df89fe1938dfe23949ff55e9572560957e370a0b5239c0f223995de5858f9a58a48e703c88e658795da3268c15239c0f22758a8623995e63268dc28dd48e727592511dfd5d257b95f257d957627a8bea1cf8aae247877d1b3cbc628383ae26c8f0a1e68b5a223801206b820e8e9993223781f2127861e5e686ce19094f51e6d9328e983ae6e646cf0ad856e5f7879a62e988263496325d087da27486fe1cf8a861a886ce40c903640e82ee41da0e67d3880634c87711e6d7ae5f087da2a38c9a5e089d21bf873e1608faa2fc9671187c27a0c141af004856e0eb8b5a22389b23c28a0e2f18aca18781f2083a3a664c81ae127c2ae46641af09e83020c186420ad976203c849e06b95b2572956e27a8bea3269249187c61e09e9ffe00489b23c283ae2f185921a29a2a0328496157879a0f68b2e2d292be4b792e64918cc22fa8c9e7ab9ec217c9e391e6c3ae00489b23c2859203280d62839a220aa89be09ea2ca0a09a2a2e0861e15b8bc62d68aca1e6891234981ce01291f603d92c51e6ca9a0eb8b5a231886264592ea4b892c24b293023279909187cbc65d8456768a8591157cc5213084c60c0449f5fd80f656b44272a389d21bf894242b8ffa41f91865ab41af606815b03d95c1021d21a02d9319004c08626c8f0a28383ae2a68bc62b0827a004835e78a832606b8426056868a68a82828b2a48a7ce857a472442709e83ae690857a15c96c202d955d06bc27a0eb8aca06ba3a6690842615d981a57080f66144427109954d06bc27a0eb8a0e06b868a68a9a220a0a48a4718de5004c27a02189b23c28a0e0eb8bc62d6801227fa2ca0ac830607e8a3276981ae056c3ae127855e4d7401326c8f0a0eb80128e98b5a2838a9a021815a7ff818207e93ce081827a76a9a420d088722f3401328383ae26c8b5a2a68f0a021815a09e9ffe2f18ac209f868a68a9a220a080ca7d4a48a0aa902601298f62ca8b4e2d186f637a85ae00485e60d0848a29d8ed63b48559157c3ae15e80b65b0449f15f945202d9371109d68e03d9681056c17a0569a2a09fccd206bd38615d940d056c15205e817e0cb804200f803a007827a2b0891206b9f163b4887254b815a76a41af09e89be6b0815b68893c9021c9b23c28a0e0eb8a9a2f18b5a021815a09e868a6909a2a68882828b29f5226f82aa06b88c66c2887268f81527c541af1a2a48a2b0891209f817e081804a0d0934e06b427f05481e62e081d9056c08626c8f0a2f1815a09f812a045810210b8a9a0eb82d27ff827a1a2835e9228a6e6afa19e2ca8b4e2d186ee3108dea33085e6215848a4bc9e2e7a99c5e7a89e7e7a0823238d832b17c8dcd09fc12a04581020eb8a0e64a827e867868a922415b02183ae032c27a8b5408726c8f0a0eb8bc62d6808609e8302174a30a03288e68e98c527429d02056927e4e28bf6509415b5148a664e740cb02183ae09e830205685d28c285ca2a6835e0cb8a0e0c182ae0ac9daa8aa93ce7ff89b23c28bc62b28ac2332842664c8c520ca80a21c98b1e2c880ca6a9844638995521599671109c0860eb827a0c0815a174a30a1728a9a0d7832e78a8a0e0c182ae0ac9daa8aa93ce7ff89b23c28bc62b28ac2109849e39ca3866419fb22cb9f39127c08605683ae283827a0c182ae2a6835e0cb82b22d68ac22b28bc626c8f0a7ff93ce8aa9daa) (ReplayFast.packedGroup 6 0x3229cd22dc805e0149cda2e483e20fc9b2e02585de2009c2e73981023cc40530169c6a176806669b805a71a8c8a734876a0178b7270b83466cb80523229cd2040c5de739893e04043473229cd22dc81760bcdce624f9fd6040c5ba1729cca3ca9ccd01bc06669b805a71a8c8e3c79cc63b8806e0f88c8a7369cd217685ca1da847a70b9cce0c082da522406f3238f1e3b8835610b805a71a8c8e3c78ee202385de7398b6e0199a6e70b805601b9cd245b893a16e85ca7329cce08c8d9e0b6825a3e08f961018e8a7268dca1238ca901bc0560169c6a73185de7398b6e24f806e7fb910a0409cce3ca823f16e9cc9040c42e12184b67269cda2ee876a34f8c0101bc0560169c6a1779ce62db9fd63cc876a32b9cda12d9cce16e82da4499cc9019c05a71a8c8e0208f727368b5e0198f1e7318ee234f85de739806e10b848a12c9c9a7338bba38d8bfe43e90fe7eb904e8f09be607780ba32981328c283561fc916e70b8f32734406f1779ce63c78ee23dc9cda3229cd216e85da1729cca70b9cce367807224f8e363ca814a3cc87621fc9cd607e8ca5019c05a71a8f727368b5e0208faa12a8ba62ea9ce673480666cb85ba17685ca3ee406707d93ca04f818e0b4827a1fc9c2e3cc807224f8c6d016cc8e41f850a2dd84fe144996e7319b2e0169a6e01e81f601984be164812e040813604f8a3202980c603082f60bf89c6726902601b8062408843e2ee83fa10040633598061040c07a73181f612f812e1648d2e65b907e1d483de06383420d5834608f83e67269be60409cda4b382f904bc0be0bc812d0f9c5324b4423f12f807a0f480c20a582f20bf85f6182861a08fa05601243df1d49cc612f81f61648d2e65b907e00a81524f09be60bc82f60bf82fa4088102726867617d42fb359879601389c60fd80630188569040c43e2ee80b28ec406713f85126cb806601b8ff9019c4fe1449b2e3fe83de42884fe0169a6e1449b2e1429cc62dd8c8e09083e63f18fce3f48fd67eb8f8e7fb90ca0be902211a81021d485a21d484fe0169a6e2dd8c8e3288d3a1c19cd61e78065040c1f601e84361259c9a2ee810204c80a610041031259c9a2ee807a0b4810215781528f09be5157d0ba0939cca08b800e0f6804a8538b4e17a85ad10dc1f601e813602980c28ed9c990becb7613f850a73185126cb805a69b83de42883e63f49fee07d807a32384c61ee87fa04d8a3244d80c26f98a1a726855e10d82fa3599ce11fec4fe0169a6e2dd83de32387521ea87b61fe9cd61fd87051eec07a04f93c21d487aa06387fa128c7f21c143e707d807a0f9923e10b846a7269cda12880c20a582b604d87ba0c2449b8e884c61eaa30a04f425f02c877d016c3de23a90a21198c8e09787fa01684fe1449b2e1429cc62dd93be3f18fce3f48f8e7fb8f660339cd63e6870623987527368d8a3fe8f327398b8a1709cca08c8406726849a80b4f9b119805a0d590260b6824e098800e1bf80ed23acc8e0f7825e1fe84fe2dd850a17485ce16c908a40990f6732925a24f8d9e3f38fd23cf9fee23a45a33008bba2ec9c9a14b9ce1097c4fe1449b2e1428c8e4478f9a0d590260b69cce09785d2739425f14284fe32385126cb911e3e6835640982da73385a2323850a13f85126cb911e0d590264968fd64328fce3cf8f8e3f18fae3e682da733805a7318232498825e17a893a448a3f23279cea4519cda1308d8639b96c1451c0922c287521db872a20b9cd5448cc8e14284fe1449b2e4478356409925a3f19fae7318f9a0b69cce0b48e321a684c212490220f09c99118c232118511f0d590f53e6c4fe1449b2e3fe84fe1449b2e2dd8c8e024805a3e683e543dc46e119843a736804e7334f9b3f38fd23e38f6642b8752098893a03f872a408882e3e650af03b800e09350a371d84fe733509341390ca1c18ca2300508b73984fe764507f65a84fe66350276ed9c2d408dcda13f9d81404cb8e1cbc0921cb9f767ec4ffb0d59c2d3eedc2e7329cce24f806a3ca90f53eac0825a14f9b1db9cd53dedfae0f04f6f176a35532ace367364c6f31b8261329cf1e3b88ca632a9cde13b9c8a0d5808e71285de764a40689c9d6624f93e132ac50a13d9c6a023835670b85de9019ce62db85ba7328caa32b85ca733a272734893e01c9fa132adc2e9019ce61e8a2727344ca73c78ee27319d0665d997213f9c6e02383560d69c3287d8ca63de8caa16e85de73b9d0a9018f6e1e8c93e01c87a13dec35602385ba1728f7a6089cee73c85f2192864672795165a9848a0c04ca70d59c320238cae32985ba17785ca3de9cee742a40673c85f217b82327279cf67438ed691983f27ec848a73e9a7224f80720b690bd3dedc3216e85de73b9d0a901823249890127fb8f323dbe27273e4f1f3c7850e1409cc53c7dcde13c9d053b8db326d284f66cb45ff37f85fd3b7e28e447471b1aa87193b6c3ae2d64ebf2a8835d39cc96e0ba4c7f860813201e835d251cc7e2514e6706fa221))) (q (q (ReplayFast.packedGroup 6 0x1709c9225a810238d817604f813644d80c2286809671941771409b26699807a13d9c6e01c842e0fe81766f7834602e87f204c8f320b48c6d05dcbba2dc80b27da877e3f78ca24138f31029da6601e83c608c817642e82d204f813210b83fa02980ba2ee9bde7da814e105417708c9a6601e83c63e08f8e052813628c80a66f7814e3ce414b7eb842e0fe8bba17c8f91040c35a259401701c800e1da87521b9805214084f60f185de16e80167429a967499b4e12a808207d813628c823204f80a66fd82d2053a15a42e401716e8072003876a1d486e6014850213d83c624f801669e9cf26ce9d1212a808207d813628c823204f80a66fb82d20538251005c93e16e807200387621da87522dc805214080160409a4e6d09b3612a820e3ca813e1c382d232b943d040ce3624f808e01980ea69d84aa04d813e44d80c20ac9ae2280809672840eb24f80722dc8f2a1c38cae1e8406707d82026a1401724f807200387621da8b72014850213d8c8e6cc9a7273f9cee07e8f2a32987f21c3400f01484f6016800e71b85de17685ca7429c320bc9cf1003c00e0148c620f180ea10d808e05d83f217685ba1728b1e00583e60ca814e08f837e2ee80b20199c4e7499d4201c85f211483de10240672dc86e60198072040814a4128e363c98232744406770d9c3a3678e36019423f07d80c20a5842a04d82b681640672ee8452872401703a800e10d85ca16e85da05d801669e80666a5401703a800e10d85ca1768176005823e0df401700380ea10d817617685ba172846a14980161189d5674985ee750446300380ea10d817617685ba172846a2dc80660409d124128fae118446b713806670e401700380ea10d817617685ca14a832a02a8052053852e01785ba2dc86e60f1846a7499d42766823211f8d322ec801511ac0ea17285ba1768b7201981027448dee412443701480ea14085da17785ca6c59b4e0bc9b39019ce360529a5e70d8d9e019437f7299c2a0bc9cbd0cadbf66f682f26fb40eb0038052140805a6c9832a71980ea14a9bde14b9c8e0df87f672082020fdc5923639c950dfcb721c18bb234c8c624129fee431910a33b9f122fe9c963ae885e38c8f123639c810cac05a0ca9a6608fc45608f432b0ca8bba01680521409b260038bde07d837e71d81f60f99bde164807a04b83f6658995e2dc835a0d083567699c2610d87f21fd818e720815e4f28d6e1ec879215a89c610fc6123b986c110dc0b205383f61b983c61c1904a7eb8f267da823216c8b9d0f9c07a07d815228c853a0f99646063437f1409b2601e8bba2f786fa19084520f79f6a6f7815228c80ba90e818e285835639488c2076432b01680521409b2603ac07211e400f0148502016800e017807212c80ea14084f612a832903ac50213d837e69c400f01484f6016800e2c48bba03a9c6e727848612285de73c9a720199d0903ac00e2ee8b1201683fa03a84a61209ca6177806672f40eb016800e2ee8bb210d400f10b805214084f601680ea003843e71b9b320df9c9e0ca84861779cf27428e362d8835670c443f03a800e10b8b72014850210f84821009b2a6f88c06023815207890fe063904e128443f01680ea0039bde091c52a71940eb10b83de2dc86e6014850213d83c6016814e7da843e43e90fe442904e3d9870a03a83fa02a80ee3c9824611a848212cdb2611ec356709446b6ca835670a40eb10b805213d805a71b9c9e12280ea69c443f10b8b723018c0234c843e71b9c9e12185de73c8e36742443f1008437719852e723440312984827298e361779cbd0fec3fa69a848269943fb12584aa71943df2dc8fde4248fed003c42e08f8b72014850213d805a0ca837e12a84be0d19b2642887f21c1835641290567fb9c267eb8f8e44284023e48c06003865a093437f71b9b3212c85de73c835674282f270c434712a9b266f7807a07da2310cada6669c9a4e1299a7a17783566a59a5e0bcce36052423f2ee876a0178b723ad83c23289a1d052c0722dc81020df814a7fb8c9e2c4910a2fe409711496b1019ce362dc805e11f80661c18cae3288dc64508b09019d0567fb8f3e4428dc63278b09014c0667348b720148752016809671a410301c9fd5025c096176807270b406701487520169c6a2ea8c8a10b8102733806669b8f723ea848a7369cc67268b5e34f8bba30090fa17785ba7eb8fae7399cca36787d1019c102733805a71a80661779ce5040c05a1729c69019c05a71a8c8a10b80521d4806672684821239cc67368d3e38d8b0a17690fe4429c2e3e18f6601582da42b40670169c6a322842e014875202b806670b80560b680ee3d6823e01bc232101406701685da71a40530169c6a0199a6e01b805210b84ae12084a67369c9a733810273485da0bc9ce638d9c2e0b685ba73282320ca42f30278baa1cc893a25485c670b9cca01582da08c92721018f81040c06e0169c6a01484ae73680662d79a6e1da805e025c5da17782f270b40530199a6e0169c6a) (ReplayFast.packedGroup 6 0x47890a603f40070139c8202486ee658995e0f685be1709c260019c862e3835a0d0849a01c9a660c08daa0b68abe7238d367258d86164953230f895e03f40070139c8234e85c27248b6e16f9c260f680921bb99626578c620f1835a0d0807229a8daa00b806600190fa0b482da7eb9a660a59c662ee9f6a6f7815202ea43a063804a04c823a45487a61e29c9642585863c6402f658995e10b847e1149a6671980c208f829604d842228585ae08e85f5001cd3a2db9c2601990fe44190ee3e1902a19b85ea16b802e00e822e063824e09587f2001805632c8dba4308bae2ee83fa10a9c65019cb0a2ff876e2eb8bba69983fa08f9c65013c092658995e080882e859818e721835a0d5803a05781520559c260199bde1d4879e69982da015847e02a80ee3d78f623e1902a09890ba24e9c728ff8daa724a00216b4003005800e014850213d800273e9b3e74c85de75a96627588e360139d5e080835670f85ba745823201b9d6e363859210b84aa37382da6a0406f17b85f2752852672a404f1409b3e0d584f673e85026cf96627588d3a02385de75a9d3238d8b6e70f804e0fc85ba2c79d16367823201b9a8208f9caa2ee8452040406f11f80b1013c5026cf84f673e9662758842e12a84826a0804e72a4003005805214084f6016809e32285da177842e16e80966cc9cf27429c3273b8b6e36782320009cfe04b9d0212e848e69c9c9e0b6805601b80ae3d68f8203b825a1d4893a45b412f08c8d9e2db842e34e8e3602c9a721229c9e2ee810317c8bfe1679f7e43f40b338d80b1000c09e322842e20ba1667e5a2728ea9d021d4893a69c8e3637282da0008f6645240972ea85ba322842e17785da1408faa12b8482025814a0409a4e6ce9b466d39b166cd812e6ca414b75c9d367469d7a20e9c4272b812f17c8e360b68232373410320b872d025cc8a12084ae2ea8faa16e842e17680967119d1e6a29d3a72c82da015806e02b8f5a038409732284822ea8faa16e842e17785da34e80960fe840270a9ca272980b31db8b0a0b68056029c23243f8f86093409734e8b5e10b8bba0139a7a6a59a7638d8063052a281013c1023bc4017003805214084f601685ca0058b5e6579c6e6c99c7e02480960139c8220b818e0d683420d5815e05480620fd842e1249c662ee83c23fb90ca01987523008c0634b8d3238c9c9672388723c440671caa17e669895a246890e2658d6e22240637209a661e78065013c0960249962657804e69984be04b806271980c20a581360bf878a271861a17d406312f83e66f78592024812e34e888e658995e2d78bde3188c8e0298f8243e80b21d4813e4f281360bf818e03188760d683422d688220188d924258e563c540b302c8bba053840a3fb902e8fe8062723414f2ee8bfa38c84be0f185ea1a682d20bd85d216c9c267249c723679c9635a9c8e2179f124468f3600190b9029dbde0538ff2139404f34e8b5e1db804e6f780a614a9c6605d853a72341772ec8c02040cf7a43e40a71158245013c0d6064814e02a804d025cb5e07d81e20809a666f79c8205380aa34e804f0139c8e2179f12025819d013da666f7876e013852e719406335a9c95013cbba1158c0267d9f69005cc6200585ca71b9b267219c7e1308b8e0299c82173804e02b80620789bde05381760409c8e2f08c4639b8c55040cd36040417734b8d6672381032ef885e0678cf2025d02e3df4063018859101cc0927f8a1f5003c05214084f6016800e0258072172805e2dc8c6271b9b2672184c20299c82033904a3fc806216481e21129bdd029cd8a14d407302580d6003805201680a64289c8601c830270982da13d9c6e01786e604085c271c823239280eb03a9bde14a9c661138405040c6fa25a9c260b685026c9810213d9c6e54a8c9e018952101cc05a0298052140807103ac3c605380aa3c940a7025800e01485020299b460d585de7619d3a0179c460b680ea16e9d1d03ac93e2dc80e9029c0960178b72014850213d85da05d9b3a6c582da17785ba6d39b3624f943e08c80a505dc5da0178b720f885de12b85ba73c9c327429cee0b6893e03ac23244980a732b90bd025c00e014850213d805a00580960299a7269396626a240a73dc9d3a1779d8617685ba71180ea74740970169a66016800e721805213d9c6e1409b2613181f6164800e0169c8601484f671b80633619c95005c5ca657996271b9b266999c8612f807a07d812e4b385920f9801604f8136030806221d401717382f9003c05214084f6016800e1d4876a1d880960058067172995e6589c6e6c99a66720806612f807a164813e4f2813628c812e35b82fe06380c2031879a15a887620688320d0843d025c5da01cc3566c94017003876a1d4805214084f601680167099a5e70e9b1670c84aa020a48207d813e04d913616e9c4e78f80c20ac8a1a70d8e3670a863611485f2592401700387621da87521be86e6014850213d805a01c801671b9b2669990a2019807a0299c72)) (q (ReplayFast.packedGroup 6 0x1a929247c83262a6839a36f8e8e499866605183824ac82ce490928237f8a8a067cdc28429061051d1f201a82524a4401347c806a00b92920048b3a00b8e320ab8ac6283a0562d38e2e0c982ae0e8a22501ad1f200b89e249e86ee1bc926601a91d2199814606780d608c8ad6436824636c824e4a089fa1f289622f78bd5093d266474802e0918dc24ac424700b89e208c8ad643690ce4078db64908df64ae9f8a46f419f06782332a092b1067c66627886ee2b5828243682424338e161cd86224a0898641892b1051d1d249b81460e591bd051c89e78790da38590ce43489e22ab86ee05192420b186ce7bd9da64ae869e0bd41476559966030876a662406b47c926600b89e249e86ee0ab832663da0d60e4879a4a0869e0648a7a01a926e7888a2243692ba43383824ac8146490406b47c8a160e4802e38ca22a0d6402f06791f2499806a4aa802e4ae8f06282910e46f4213330884500bc21201a92aa00b8aba439927a009803647492a208f8246023927649b922a04e889203791be2418009084c6aa49e874e082d032456402f490806a06792aa00b92b24ae86a22ae892e65291aa31c8a9a644831a852402f2828aba3848f0626c802d076c002741419f4aa825601ac06a4a44077282825901ad1be01a807602c92b901dd27a4aa83c246f806a49d8a7e499807633892a208c926e78890d2694839639992421a9a2764ac40772258a7e1f69dea01d8eca1a992420768a12455926d01dc89629f896e25f8ad289ba10d01ac3c249d92aa0f091be01d91f249e819e4a892b2326889629f87da2b68be24359076403880601a92660828cd63368cde0f188961f68a7e2b690d641d880640390d27d991ae2b086e27bf9242439907a4748e8e0a7824e3a9836624889262de819a619420b22588661c8419f4a88b462ce8d2a49e820a6ad88962199a9e22591561bb86f24b08a12328819d082cb2a2d18cc649e8ce24bb8aca22586ee1bc932a3c68c9a7b89d9624282120828a127aa87ca15f8c3e48c419f7b788667638d46082a20501dd1f249e92aa0f091be0f7825e08c927649b926629f89de8c790d243590da694900e8398e1616283e64ae8cea339898a490819e01d91d1067c6aa27791ae34b86e20a7a2a2380819e03580de48a840e1a098f90f9cdae19f92b1097c23209743df08c927a335825f49d926e2779f4e0bb825d0f1ca427f943c364391bd0dfc6ee1bd88f22a588490d6cac60aba0d61afa4910d1d03e7db9efa4f8432b37082950c8c39e0ab9f3509cc2a209c42ff64991dd0becfda13742f70648a21094cb462d382510bcc9060e987850b3c9f664a42973ab900e83e42632738c0d097d0d28c7417705d9dde77184f26d9425b0e9a00504bcce204b42572828ac624b8a9a0c98bca3c19911094cea22a68dbd093c89621f90d22ad424723e87bd08fca0a3c3900108ec3b2801423324087bd067c73e227819e0ba87762d9865e87340471a0804508bca1224541f73848f026c041e3197967d01dc07643940a73788a0202941db3868ac60b1a055067c9de83c417705d850613e9e4505ddb9e13b9b8d057c40e16441576d89b8a13f9bbd053dfaa7e3414b2828f0639d412f1cf86fe45c40178a980160d741031cf86fe1f688fe417886903fc28681e40ef62b896e86340eb17f9039039c6fe7a6408f386868202340e30ec80f1030c2a237f996685a995502cc6be4bd40af3c28ae9029c286258400f688800d027c2860c8409b5aa8efa6e640973c08c95023ca0a3c3871d01cc5664f8406f2268c9a3a484de33880673669179018c2ae1e6405b7968a65015c9d6370986d014e06e3b1404f0e98331011c2c6386a20100fc016871830100ec03200f81da39a402f00d80460b3a055005c09a1ca400f0ab839276983263798305001e43e3a88daa1794003016805214080026c9800e71f801642884f671b804e720800607d81e26999bde02a83560619c260b6805600b80e2039847e1d49c862e3a23900bc35670980560b68f5e3da8f8643290ba71c85c272490127218d3a38d876e11f8b09001c05a01485020009b260039c7e00590a213d9c6e0018e320139962657835a0d0835601c9c2600b9c862e3803a3688dea1e18782725403b38c80924049c961e0915266980fd00bce327208c6234e8e367249c961708ba23688dea71c87863c88f1635a8eba3b59c8e71e8bb217b859633b902e4054007000805a01484f671b85026c98016428800e71f804e7208092658995e0019c7200b9c862d78d3a0d683420d5807270985e636880627238bb200e876e0b680560298bf9018d9626579f423a88ed2725403b6998bb200e9bde0f9842e018403b2ec9a6600e83fa719a3fa030911a04d91021d48bf900ecbba114825d00bc05a014801600090a20039c7e13d9c6e1409b260019c720248356179802e69987aa131a3a204f894e44d402f70982321409b2602484f671b80d60b680560c090ba3e080ea47a91e63278de23978e4e) (ReplayFast.packedGroup 6 0x1f5c85e1db940242a93f911fc58a11f47d37b99e161449bc91f2c7ca13f84fa6f3447f3638d863c28f0e11f85de1768c8a66987c60a5d386504941650693e24fe8df63a489d22a2829511fcf0e3c28d6a35f8d8636393865049416506845e87c8df614591a2433847e7b99e161c4c4fe79c447f11f846e2fd906278693fa4f88cae1f187124ff47cb78685026de47bf537865a5c1402b00aa3210f5d1c250083d686ca4851eeca527ef47b3295a29d15ac0621b085691ebe38624447a78659da51e8d17618d479b0eca3611e5c9962668bda8c04793282910d107d3924d280de50743a710782be012438b0e981be1af8389185c6165f6478b0a780f61998be65e840eb1a880e9048c902048a37916dd5fa16d96191e0d4d203d94e51dfcc924d4477757986fe58746ef1bb96211d9ca8e13747074d8830a8f18b961aa80de532430b1c194a50aad59e5f986aa5d7416b1aa9765059ca0e2ae9f5278f83020c288760aa8aba0f7816e081816605a82222b88a7632180051bbc6ee58d47631778f6d1d6cb267e447533218ea10cacdf63a483291d3d7621cec0f2561473761680f257243e332283e22134657553865655b472f5d5976237097651cac84e2128a6e18747271d6861d1c8c72254d8cae54347233278ca2545471f41a82c11c3c70e3278ca2608470f6158cae606470b3a499a63338db28bf91851c1d38603793f91bdcb1a5d4444f226844d0a5cdc22fd82951bcd69e3ac46ef58e962e5808ff657a46eb0c595a512dc2c61ae8e2a12d40eb0a8866603a86d11b9cdfe1938e45165c5b285c457f22890b5143c7e62c544b7165857d12bd872390406f2a3806d0f5c4ae64f40cf0f584b5017c05e03343d714383d5152c54615244870e58485100c6b2100419b33f8cf634280122d540c327c80c1065c19a06546e32a1880908dc3aa08d40572a2805506ece1206e46db03588d1099c39209946af02d932d1a6e04217480fd1a1c64e199946d0f9c85e0f946831998bee4c481e119fc5be17099a5101c5ce17499a5014c57a014430f1f6830d0cdc2ae0e78336101466f1768429156c6a63a486ea65244171058d190c3c892874409f1a48de202740a71ad907a26e8559027e09e37882860298692027830e76f8e79191c65e8fb463f386867a3a0431322a8311187dfaa33041032748892040461b3388945039c6aa568403f00f80e5185c6a65b946138e88e1a286873a13b460b3868c7517fc04609f45a71ac863218e85a61078edd17dc6a64ea41a33dd81a1130c64a13045f3231a05117be34a25245c7332857a3fa45b71bf95e114ec57214e45a32738c4d167c8c6846459716c863d15fce2a1ae9065157d05a62b44d300c83d200883ce7ca84d21638131156cd260049af914ec6461b244f329284f235245371a882a63bb44db1368a720e0452f3a3a25e1c8450b8249159104c4127f34507192a0da48d44f336ca18513bc6863868d51139c8f683344cb32d85b5131c9c2267868e30d8e81130c6a627986d222e8a2644444bf2a6839a2c044bb19e8a5d12ac64a2c3444f3388e922a38c9a1f68d9a41c917a3ef43a328383a20ab8305060cb4a2cb9fc5055c44e798815613e9df9048c1820488a1685196aa76d447312a8559116c45a77f9dee11c9ab1116c4ba6b9845a6b644bb1199e8512bc6f21bd887a00444ab3448012210447b12a84ad010c47a0109c8a1419b4911edc6e4a39b310f7c3de11e44b312c9ded11ec47a12dc4b61448ffd12ddb5a13f9b8112bc4ae77744b379584fa6ec44af7a384fe79144ab12a9e0613b9e6912ac4f68df44a71f6824d128c56e6df850a1419bd1126ce1227f44932a68b0106cc3960c981b20cda08a0d7448f2be8b022828f11122e01265244870c9a105120c7d621e447b0f79de679384fa6e9419f2a28e921998df6067446b1b5903240f80ef6949f6e03b408702195a1118daa69144453114846277185026d9446314484fe6e344536f09e0613e9e69113c1561408512770444b0d29ef510fc9a67d08e0d10ddfea0ba44334298a121748e7510ac0026d29cde13e9c89105ce9a3a79afa8e5440b22d8311101e0620c141270498cc9100c2c606f838d084c72a08487250fec79e87143f72638991033c7f603343e72efa3be45a8cf10f7c3de141850e13c9dcd0f7c3d66dd84ee6e443d713d850a6d543c7198864e55143c32a98b150edd8061bf98450b6dc5a6b282da79940cf0338766414909e13243673889fd90d6cade2a08d5d0bdca9a8cd42c3370924d0aec6aa1b6428327d8431033cb72033426329f8261052ce12052425f4218011096d8ea00441973398195095c3968e242530ed9a2d036c9da036424f2a1a1a9091ca923d542331aa86ad010c50a28d401f0f582ba007820600d81d20b0401f0f5801e01081660b042132c8801e13a4147349861d01ac6be34981d61eb861e3b3861500bcb462ca8211004c06a004802e4a480e246f406b004802e2fc91bd004c02e00491d2)))) (q (q (q (ReplayFast.packedGroup 6 0x2238e9250a944250e87da2a39fe632b918e42088061be86fe63d93e105cc372017817210d81720228f0e4d482b23a4808a3c388ba80993c505cc37288b82b2022805e3c381721e188ee35e82462a6876201041734fba22e3a4890635d822a089898e2658172061819262484820a395fa16d95e27f98cae45e918e0bb9a5242080e60c38ec6204847e582428f6248aba1aa828e3ed900e1378f8a00044836248e9251f952654494fa1aa86fe7f98cae45e918e0bb9a52420830e3b18812546847f33584810dcc08a3c383b24fb42b30228f0e5fa408b02282b20dc82b20228f0a11f852624193f5149ca9a2be899e2f493f511fc47e0ac8326022a22e14988ee24183064ce819e4f843072a68305149ca9a1e18afa0f5899e1a785662f493e1091c356091451724184ff35d899e2f4447f0ac808a01793f210dc90683443070a482460d742b3022a22e0178f0a10d8eda283827a80693ce23b88da35e83060c09daa1b08a3e6e680120ac85ca11e8aba3e282120288c2510dc08a3c2843602d847e241878611b95a912bc71e068447f022846511bd4720679595119c0b64d844374fc80f256943ff2a3978d022caf23b680890e8c9d63708a8a17b408b0e68089092c6663e7824a2a28dc227c86de04484ae40d903a37e8df2302900e4338942068a3ca38f8b661da8e960ff408b0ec8aee0178f0a02293f63c283b20a58e921f0832b1aa9361022d3564d68e9206b932e4cd808a1aa857215993324f8a4de1778bc50a5c6664de94660a78be5017cf0e0a5805e162941102aca9a06c899e35d405f0178d8e10d80a907bd4ee53a856653640ab3638eda0a5805e3c28f0e0e8858e07b993235d87361e180f2272954e57395ba02a8329115d5ce03d982510ec78251d43a30a593d10dcca0e0e885ce89a42970178d8e3c28f0e0a5837210dc5320f543733b6819215b858616297ee5178e920dc8436197967110dc3721b790327d980e60a393750dcd47e1aa86d640c9f66694897a0dc441f4f885664fc42973c2856e363805e14c83d616282950f5ca9a0e68d222678af90a5ceda4fd808a4d8405f161805d068ca8a844411327c86660a78435022cbce1aa849e4d5405f3638d8635f8d6a15b8f0a3c3805e0448eda022839a0689672552847e59e41a31628eda022839a15b829606883d6183841d0f9c29e1aa86d640e8e160f9441f4d4945e518937650e865e0a786aa3b041a3022839a162856e19886de40e8e164338eda068936a82f932d068c6621b7903a385903269481a10a5c08a0e68eda1629f220a5856e0f5c00a4dd94621aa85d61b590327d983d50f9ce7286643d75109352217828d0a5c08a0e68eda162856e19886de40c903a6948e164d881a3068935a0a78621068cfb23f29355022ca9a3b68d2e88b808a2be899e7698296068800a6a49a8e6958c5e00083e61459a690a5c00a6a49a8e695885e62f960a00086aa1469a7d068c00a6a49a8a695885e2fd986a53c8fb2575408b0228885044c58a4f440ab2fd846619a94cd022c8822658a4e2be405f3638d8635f8d6a15b8f0a3c3808a02a85de162845632287c61768eda0a5811219885ca01741133b682962fd81120e6942e50c8e264da41133b6829666981122a68afa2679da6068429750a80de4d441a32fd94321ab819e50b405f7ad9ec67069ec20179eb102ac08a3638d8635f8d6a15b8f0a3c381a2162845610e834e02a870a78240ab10e839a3b6856e34b8aca0f587d20a5841e02a860e037845f1df932d0a5df220a5443b2a68eda88b8afa265888610e841f0f5841e217845e7b99e161458711068c08a363856e3c28f0e068858a115c46e0e6845511fce262f3949111bca9a2be899e76984574e8939e4e98e264d741a30228d8e3618d7e35a856e3c28f0e11b858a068876e115845e145852677487ca11f942e50a94320d38e26678936911fc34e88b41a3162846e3638d863c286da1fd8526780847e068846e720447f3638d7e88b834e1f94457162846e115808a3638d7e35a856e3c28f0e34b8aca1db847e02a9bfe1499c066f781a33b6839a1c140ab02a885e50b942a50c88be38981a2426447f15b9f220a59c0e6ff8516700a22e0d385026c342972179442511944a3508e264db408b3638d863c28f0e02285de1768c8a66987c616282950caca8a0ca44675fe980a60098060c2ca8a37089d645f408b162847e3638d8635f8d6a3c28f0e11993860c283d6022843b7b69e0a1b684fe1459e6d0f5dc0a708843a13f9c121459c15022c85e0f59402024808a42a8c220a544673c38f0a35a8d7e3618d8e11f830a4e1846e119834e6f7446711b87d60d39c810c2c7f21fe870a1ff938611983091ffdb121449c211c2deda1449bc50c2c85e5049416506940218390aa4ff82964fe830a2a389ea0a187091fedc0a7829b72784885e1ff940218393fd1fcd38611b84561fc87f61f59c021459bfd1fdddca14586d91fcc7e61f59b0e1409c0d1f9db6e1409e0d) (ReplayFast.packedGroup 6 0x50599a619e8c9e0be414f007805e3c4867a017800a2a6848e053801e3c4833e20d82ce08c9d510bed36650694164eb93e28058a8a0be433f017801e3c4800a2a6848e0b3867a1a385ca173814e08c835e7548cca3f088f216481750b3c67a1b0414f1c38c9e0b3401f053801e002805e3c4839a282a26a2a6848e34583261a783720cf835611f807607f870e90d91d511fd4164cf8c9e90d43732828aba3238cca15f8076231941a50593e25008e922a28ce2340433f0e683262a6835e2828aba16685da178816e1519da626a89c229d8e8291987520cf853e1468b361c384ce4548c49055d81e03895b1053c00a05383b24f4414f00786c20178f122a6800a123815611f8a9a05394ea0b38cca1c3833e0d5a435053c47e2a68c9e0538cca0cf8356149433f0d7859a0dc851a7a041570178a9a123801e1b08f12002833e11f815653a82ce332870e90d42cf23c9415055cc9e9128cca053c8f24f4401f0b383d62b9800a0178f1234889c226a839a0e183d62a68aba00781e64f4401f0c9835e0a285da178801e055814e3a0459b0d785da05542cf0b383b2160c00a4f4423308c976914cc14e870861d0b3c00a5da805e3c4895e0178f1214c800a74b8a9a123888e282856e08c975611f94a60b38c9e2a284de46291323558bde18f85e2170a43618a8cca23c815d15fc92a1c942cf05a95c908cc2320b345332a6800a0178f12123a25a4f488f2332870e7a08372149e43652943730d585da91742cf661956d0a9c6a20a9828f327857a4568eee28aa081002c00a01782ce0a38f120dc8a660ec85265b180b219a83b223c818608a82ca327857a64c8532038958a564959615f8dc25dc912914cd7ae5e088a26a180de1609671149c0b210a4057193805510aca660ec866a3328c9e0ec85ee32799320ec84ae08480e25628ff656542135e097c21bf9d668a9a476084842912bd58e0e0c0e25e64373017828e0b3837200b818623c83b24a680aa16d4373017828e2998f120b383b20dc80b212b4373017800a0b383b20a38f1233297de5e585b61998cae0c9838217b96ea01597bd0a3c2ce002805e3c185262a683b212388de282823a89683720a394c90dccc9e15e8cca25783720c99d0607c82020e1835e146866d0dccc9e0dc853228f86c275445336a385ea19e9d3e90d865e17685e216f9c8a7649d222df8dba16643730dc97c9149d9322578a0a08e8a9a0ec848e22388de908830f5e597be5df97aa2a38cae7f986fe1f685250b3c00a017830e29985320b3933a1a9c34a17dc57a32793ee19986de40d900e2928db237099a64f842cf017830e29985f64ce42270c98a9a2ae82ce27d829223582260d7466b53080b651c45f714c800a017830e3c485f60c9838232786a633285d619a46a732785ee19ad3e2183d3ee4ea866601545f70c3846711993ed17bc29267285d290d45d72a682924c79d4e1e145b75f780b6567430f2a6800a0178f060c3853216d8af20d3839a0ce80520accaba1f7859e0498c6a0ac9fa916dca0a1d18a9a123888e257858f4f88a8a4fd8e924f78ce232786f25be40534fd8e920ca80524f7430f3c1800a01785320c3839a4f6857a4fd84820caa1b50c3e25a4ce93da3268a9a123888e332857a0c39d06190a42e164835617685be10a851a4fd9d5280885f514cc05e4fa44a75c69736129972d149d0e220144af51e80b654c44ab65286a612a4483326876511fc3ae7c64053338805110dd3ba01b93b50dcd7a601b978d0a3d4b201b94ad082c3ce0f7400b00283ae017a25a29941731b4903281196f1002c172531800a0a3820a3c180b2517420b2a683262ae8c82017839a1238f124fc993207080762da820a4c9988a07f89ee0d782421418371082d7b208282ee5e19ff25e7437380997450c3cca23329eba7a783071a3859105cc00a05c8f065fa421b32882190acc9a281441735fc805e0a38a9a05c848e4fc88de0a8d5a65ec8ce215e85d50a3c05e5f8421b7fc8f52671400b0028e320178f1205c93f264c80e2086857a02289f219980b209cd5fe5798ca22fa88ae355a1ae44e897e41b87721be931e1dd408b2b280b2022421b64c8a9a2b29536628821a61f89f20c986ce07083065ba98b66338dfe0a88aae1cf87da224891e1b88f49089ced6401a391086d62a03d98a1022d51603d9481002c00a27d823a4fc400b022800a02c93f1002c08a38c805e05c91524fc80f206188f2086962a520961e579822a064857a2478bea5b1960e2ab88a21cf827221b9582335907a160800a14a9e2a314956617686d905cc3b24fc408b0178e323c4405f3c3808a5d8808a3c2805e5da40fb03e95c9017c08a0178f0e05c89060ec993208a82261e1818606f824703c873656b95ba56c8e9212b41734f4808b3c28f0e02281720ac805e091a22e6219462241822a1e181868a998d662986fe32b9d5e6a09d661db8d7275842473c28f0e0ec946105cc2b20228f0e0dca22e05c8eda23b89062368eda)) (q (ReplayFast.packedGroup 6 0x4fa403300193f5003cf0a3c3800600c83ae283908e5e8800a0318eda0fe8d7a241805a0039ffe51986c200d98d602d962100dca3e00d9ed2621403702d937d00cc0323c28f0e001800e56a80e25fb40330018f0e3c28032003937e5188f0a1c040333c280065fc401f579960e57f962a15e8219001c036001801e3ae8a9a0ec848e23788f200c8cca002820e2238f12257993201086c20128e920a0830d012c01e0018eba2a683b212388de00d82a25f840430018eba0028f122828e1a19e8106001801e3ae8a9a0ec848e23c8cca00281fa01940333ae86aa0aa958e564806e5694007007858a00783b22a6877a3ae803600186c200c8f0e007890635d898e0ec8eda5fa8e921e199322a6800a2ae804207781863e29892012919e4038201012c0e68038ec5010c0120398e920358222064804204098f2467913e403864a7f99511010c22202e802201f826e176850e0818175001c03200d8f0e007890635d83b23b697ea1e199322a6800a2ae877a0af80e6267899a2638e923ae8012010807a0d58342061817a3e2804a33587ee7d08ec60fd913e9198ea21908b52001810e0fc404b02f9dd66738049010c0120af80e6088819202e804e008835e624831a01c903245e84de32386d21909dd606a808201040bf19c99ce04e40733a48ab27d99a52863898625d8376291960a1f695f9008e12629b8c3a00883c1013db2216f85ce1b140370c9801e0ec8a9a00280363ae804e12381fa0d785da01d8cca019c20e01040633b681ea018401f3ae806609380720078aba0028a9a28383ae3c499fe80686c228f87462c1827a09a869233289aa26f89c202f811a0d7832e041845208181161648129041c5de041412b04d8cd20209b9e7a38512777411b01e818e87d81527c58c7a90f8006041cf723a0401f019827a0198eda002807205f89121ed8106046812a0048eba3c4824e0eb9ad228f86c20eb8a0e2c1826a1a48cca16489c2309801e3a0417f3ae80720938066058c3ae45480123c48a0e2a6800a2ae8b067ff827a257826a1a489aa27080be1b08742058807a0d0817e3e2886211d8b3e0f49f4a15a41633c48b0602f826a09e80120d78a6e0cb8162215a44e1d685ae0ac8592125860606085690acc01266e85621558606683428315e8c9e7a3424f0198eba0938eba3c3800d040d7325c797120409725093cb423c440670199339071c34e0ce82b1019d3f201c806606bc32a062d3624fa829e0a341731678d5a17c40733c380324fb40674fc800a2a6839a00aa22e67f915205c8eba3c480721c8994a257919e403806505cd3f23a4800a2a6839a00aa22e67f915222e807388a84365ba40333ae8e3200c8eda92c8071031ceda2838a9a002a30a63d9f0e1e7900a85f407300c83ae283824e38c8eba7ff8f120168a3e4239b9a01c8eba28f8aca4de80f605c864e5c8403300c80e20ec824e38c8eba3c489061e1846e031413309b81a9031c032038824e569403300c8eba38c8f12093818a4fc80b611b40333ae8a9a2ae833a320834a0d38aee2bc824e00293f20bea4ae7c3824e0be99ca37685de36c867e101931e3a481ae37d8e323ae8a9a0028306864849e45387c23f8919e15b8a8e4038a4a32381c604f81320a084e200c80c6214a33e1f88365071e2161ea81c68ee94990c1c69e28f862a80889ba4f083a50bec0721aa846d031c0be0319f1d093ce3200dceba003402b0c9802a00d8c7d003c3260e68a9a0028aba3c48c8288b851600a8a0e0ab827a003402b0c98c7e00a801a00c80ba1e9418b27d87864238189089c5720f9418b2a4876227d800a7c388fa3638d8206241ff5388f0e539418b0a0813e17384e1019ce927f98225017c38607a83d5007c5de11e400b017800a0078582019818a3c180ca61480e207f9f8a570418b1609932002805e01997fe0ec8a9a00782fa282848e08e888e237981a60b87da606a25a2578cca538983e1c3a42a093412f53b94ea53494d6113812d019c58264c83b22a6801e002805e0c18cca1c3818a3c1a25a257848e22388de04ba42e0908066618984660198361869821019df820198a8a0dcceb245e976a5d386f63669751019d84a5e3806660a412f53b94ea53494ce536812e535418b002805e160818a3c4433f56b95c63fd95b90c1c3b22a688f208e848e28280b21d342271378a8a5e340673388066120420300084dd07fd4e219696e9076e36e18a41d751d80f253941d30ad9f3d007c5820078f06002818b02c814f0ec874d024c3260e685d6089401f002805e5d78a9a002805e007814e0e682fa39b848e024825e0dc820207f83d20f384d60cf4093017814e0be801e39b800a0dc83060e68a9a12388360d583262ae868e16c85ca320a172024827e76989aa3e281d9024c39a2a6848e024854e1119385024c1d6074815234899ba012818a02487ad0dcc14e0e68a9a0078326173835d0cfc44648b42fb0178f110b3c456617414f007800a0178f12398814e0ec834a) (ReplayFast.packedGroup 6 0x17485b26ae40170058a0a001910e00b403b3628d6200e402f00b800626c933900bc0060058a0a2a68bca2bd93f600b93d206b93f100bc00641193d20b4801600b93f23a488ba4ea402f2828006386867a0238e8639f813e36285de1169381007c02a4f64017007802a00180165fa93ee80f83b233297627658c9e16d40172a68aba2f2839a0c9899e27d8a063209ef676985460138326005943a4f8a35e50a401f00b802a0018aca00789b20108f2e4f4845e1e29361010c00626c802a2b2804264ca03e0ec80f21bb846e019404300189b200a8aca4f48042117401f00b802a00193f280f8cfa64c8aca03880fa007963900bc00600b804a0018bca2678bd20e68bca2679ef61a793e215993f5012c02a0018aba2a68bca0e683262678c827bd9da6151804e0129465013c39a2f2899e76984be2a6a03e07c81e6332820a06c404b1a7841d00bc39a8d4402b00189b2001879a4f4933a00a802e0018a0a2bd88c62f2823e00493f24d8803746d818a1a784ba68d402f001802a2828bca2bd88c608f93f201493e900ad33a00a802e4fc800600d93ea1a9846500dc8ee400918226793e24fb936246c824a15c938203a930e4ea402b00a802f00b800600d8042460a35223b834a17d93e9010c0364f893ee06793f500dc296517402f00184be23b802e2f289f6231888e16393f100bc0062f289f64f8945a514819e515402b0018bca0e680230c9899e830401b1048795003c6b6105400b3848a0a001814a1748e85001c00a001801a016800e0088eda241820e07e802a04280ca28383b209e8b061a48cca2708106059402b016801a002800600380223b68906287402364c83b22a6802238c83323c181fe12388de04b402364c94ce53483b22b2843a539805e070869e535873e02c81c253594ee37d8fe653882f207b401b003800600683b28e9823a23c8a0a13f81d5006c00e001801a032933d006c0220d8801a001800e3c48a0a00a81624cf402300380060028022032802d008c02251d402f00680060028f124d98b42008401b001800e23b8eda4cf400f001802e3c1805a0038362053400f006802e3c18f0a01699320038006002803601081560cf95c1006c02e3c1805a0ec800600683621d3404301680b200b401b016818623c99320ec82ca002837e006807e0f087e229a8a9a14385be08e899e266898e00b8f063c280062ae826e17385da01384620108b2e02a810e5718656012402f01b8f12257805a0038a9a0ec806e12388de223802e00180627e0870e0dc406f00b805a64c83b20018aca3c389061e1806e055806603d976101bc51601640670b38246571402f01699320ec800e0018a9a002823a06182ca23c837e265899a26789ca282801a123817201f85be143802e038985e600984260c891e1cf826e173881e010970d00bca9a003805a0ec88f2123818608e899605c8a0a0b2993200185167e0802e57340632a283fd00ac02a1d1405b00193d100cca4a327975d00bcab257195ae56e95b627c8df60e8830a068891e1cf82d68bb402b2318a9a07140232a6839a4548029003d766001c02200c83b200380062a6800a00b8f06282825e123a0060838cca019805a01894ca7ff86c228f8281018c062532405b55093260164067097953a4c8805b09e825100bc03200883b20038a6600b8669015c08a54f404f1cc8729012cc525549e5e6ee84fa77d4043775a3ce1e8403764c83b22a6804900bc00e3c480b200c4023002803200383b201080223c18a0a801803664c80062578cca87197a232697ca8629789008c0420038f12013803600c99322a6800a008802e332805627d829214840570ec8c9e64c821212b402f64c83b22a680d608e818623c802e0b296c6272801a090807e09b850e015829e0b88e1640e81e24a9810e59c4057578921e582810e2288c525549d71008c04e00d804200c83b2003800a03886660088cca3279d3e17484067648dc2565402319999320ec8a9a06188f200b82ca006824201f826e3e78682143955a482810d006c186849802229b801a0f0404f00c80b200280320ec81c20c9800e0018a9a3c4848e01d81fa07a97a20d7919a0b1824200d8042326800e00c83b22a6848e2238f1264c800625785ce33284a61929eb900dc00e00180363c197e500dc00e5f7800a00380323c4803600c80e2003959d012c9f60a4804900dd9320ec8a9a0c9805e07080367e2869e004931661e96ea45789ee84d8505010c0320ec800e0018a9a00280420138f06282848e801820e17198a9013d7ea00280060038032010866627c803600c80e238c99320ec800e00280d63c495e62fa857a09c86de5b1903a583a0e618b404b0b28521010c0426378f066384043038962a00dc6660ec8a9a0358326017869e1b4903a38582de18882420a6835e0779da500cc032032933a00c8f064fb800a035804200d936215e8111010c0360e6803203286ce3c180924f893f232780424d480564cd4043327860d00dc00e))) (q (q (ReplayFast.packedGroup 6 0x1a78bde20f81b901dca12017863d01bc67a1ad89ba37785c20768055017c67a1ad89ba017406b000867a38a8ac200186ba0b184b67e286ce260832645885920d4834e16e854215483de8868a6229a8e9e14c8126051822d017cc2a2cc805719e805d014c0065d694a6000895e384805a015806a3c080726bb8a6a3a6976656196d2595925e499974a2a0829e19480de7bb83124f4888e227974e5d48052656406b5d9975e56197565958a8232785763d193d201a90d64038eb23a389ae1a78efe0858cd65d488a601b407330c843101be3166a889b501ad6d2595840a5d240670f683ce179406319c8e2a4c386b6808899e1708e81017c0a6375a1fd016c02e5d994a6000868e25797560168db23758dde017925e2a08c363c0819a36b849a1d78e8e5d28eae098918e5d39f6e2329e225d4405f279841a00c405b2a08e121a39ffa013974a5d78c9e2b390d64038eb22908a3a3a38a822b390d20bb805656189561a78efe3358d2664d9751015c0b24f4404f3c081cd012e072173832100ec39e0ab8a020a180fe1658335000c03a00097e900ec04a000803a02c8bf2569403b0008039012c0024fc403b00197d5000c03a00080b24fb403b015805a2a0804e0008006017803a238967215c804a56892aa4a980865bb8c4e14d89ce0c699b25f0403b01780560168a820138002001866a5688f460da90d65bb900e1d5803a7f981865e6405f016804e119405b0009761015c00600097d1013c00201383964fb40531d284c9013c00201383aa4fb404f0d3800200183ba5d8800e00e95a2530836a5bb403b000800e2a080065308f46435900e1d58eb27f98c8e327979a5f788f61ee9019003c0065f440030008b82015800e000827a01680b600e88e2013805247c91ee0269595014c0b60f189e22a08dc20148ad2223805e46190ce4078e3e5518bde2fb8bf65ba911655c405f8f28a4a5638c8e84981861ec404f000803a0158006012c27a19d830280689960ad8e2a775901a0129e2a00481fa675403b015805a02d800e000803a278804e7b5405b015873a4f4405700083920039ed627880020ea80d2561803a013d0da4338052565a30a36c804d014d0da4338dc2013d01e55a403b000800e2a09ed6435900e001901a19d86b63a3885a84485c28c293e1003c0022e0800d00acaa21a6400f001802a0038039012c27a40682be19d9e2a91f830100ec00656f800603c940900ac0020ea800b00193e5000c02a00280061af803a7bd8386270854a3d08e8e2a08002005403b002832601a86be02c802a2aa834a7b590d243682ee4338e1600e933a4ea93de3169f024f88db22f19f7626793d60e3889e030819228ba1d100ec34e00a8a820028006406803a3a3801500ec32601a80121af80064068e2a0af82c612d8f4e0e38542108852a8a39fce0fb80cd00ac00a001802302c93e5002c00a2a0803a24d804a008802a343858a096804e47b80427b5958e43590ea32b900e410801629286d23a38db2370869e3bf95962668bc5010c58a2a98186010402300289e200e8936012834a7b590d643690ea40390ce385904200a8d0e162804e1b786d215c869e51c954a008956a31686e6655901e5658db22f19f76266958a3bf876e3a38a6a0d69fe6323995a563404f19986621a1802251a402b0029ed643a904200e893651c821e567400b00e8006002800f02d9599002c04a00e80060d3800a162825a52e959a4a280f603a97925b988f6406802a32e87b9002c34a00e80063c894ba56692864a292925f380f603a857a5e496e6092800e00297b9012c03a00183ba119404323d83ca08a81b630e835e0a2813100ed3d200b80b25618037034874d00bc0065d6402b343901a1ad8e9a3a79fce1088eaa11c40231ad9641007cc9e005cd5e7b5400b2a78829001c01e0028016001802a0eca03e332879285497e9005c00600a80160e283b2124888e44389ca33ea03e8da87923cb8aca008870e00d802e056403761183b660198366158a861f34023001802a005838a0ec849280f8cca44389ca8da879226c802232b85b610a857a0839ea9008c05619997e2038857a09c400b002801e00893d100bc0f60cf40234fc8cae00a8cca2a6800626c8016008a35212482f62ed93e222393ee3709eea1749ece10986664d040234fc800626c80160e680224fb933a4d891be00d40230d2839a00189b200a8aca38c93ea17d845d002c006007800a00580224f48a9a2ed802e02d93ed00bccae2a68afe272899e124888e2eda35241180ae00b93e24dd942a51086fe0c99da61f68816305402f2a68afe272a35241193e2370a3ca463918642c90ce0b0901e4da84da4ec4023007800a2a680162ed80224de87ea51740230018022002c01602b8012001839a0108a0a0028af600e802d010c0421a293ed010c39a4d840230088015007c01600a801e2a68bb601083822a68bb64ff80b650e4043001801600a958e008ca9a0088afd007c3b2007402f3e88c12) (ReplayFast.packedGroup 6 0x580065f380060088016009805200b857a38997d1014c016327802200180023c680520098e92027802e1aa97ba2a2850a3ac40530058022009800600080320a7975a929828d00cc00652e40270019599008c0220ab80162d08392835802a1a780065ee85665f4402300580065f380060c980165d694ba15e84aa5b984024f9401700080165fc802200597665f8857a569816a1b590320ae9f666948a2a2899901008c01600097f200597e200580220b48b42835976602497ea1a78dd1008c0165d994c615e89e613096f200897ea3748b6a4fc4023005976600180023c6895e5f18a7a313869e2da83260b18e1a19ea22a011838e18e86320d3827e164854216e84b1006c88e8cb4017000800600680220058f1a0098052017a0d61a78055009c0060008f1a0068016008802600c805f0aa805731997dd00cc2c65f7805631940273a48a82386895e19e80260aa975e09d8db239f89ca28498ae69690d243590da2618e023819a524038e163b184de3178b6e52f959e4a5929e5ef977e233836e3cd80da0c7819631040270b1802600c80571a7a1324fa403311aa22a0e585fd009e3d688a40170088e9200680020018f1a00c8026014912e3a48a82327857a00580e611a405319d84ee36c85c209d869e182404f4f885664fb40333a48a8200c89e662b90d6403860100cca82327805200594b625794c1009ca82327805200597562579761008c0025f9801a2a080020018f1a5da8022386895e19e97ca327857a273802653282b613b85c2313869e18c40272a09efa43590ea403904229281e236c967a39e9f2e2f78ef65e240232a097ee327857a24d956200795aa5e294ca0e4a3d1007c9e21998021006c01a009801e5ba84c20248c19007ce92007895e15680525b8401f3a48a82156801e5bb402700097e6000801a2a096f6327857a00994ca00c97ee2578b425f28a3e16840334ae92b62a0893655895aa5e2a3da4fd4027279864a008e0a662b401b5d780025da8e920068a825b48c9e137917a69498ee561401b5da975e5b48a8232784de45e9a5289d869e4bd93d1000c002001801a5f540030008e12006803200180223c0895e4a292925ee8fa652e89da07d8026566966a15c809600194ba59a865e0a796e601c86a201f9779008c0320068002001802201394ba4a497ce5668a1a09e82a65b9992220383aa0d382b61a48a1a023404f00880320068002001895e4a292925f3959a5ee829e27682a65b9805601b966a01d865e078807a5de4023001801a00840273c08e121a386960138c3602190a617780260968586138401b00c8002384895e01a805e3c080624ab97c656992b200689ce3e996765318572197829e05086ca40e8e160ba80de01c9785021cf02384868e30d801a42984d101fc6ca01ec0de83740633c0895e3848a82018869235490a636c9aee3a3805a27389de5dd4063018807a47394b647489ce7be801a43a9486410857231386de1a7864222c407b0da8f4643a904201e8646025963d01ec096490923a006406347c91ee5658fa651c9efa43a90420068646552401b3c08e121a3804e30d9aee377a2863878eea006405f01a80022578e1200c805e5f892ae5f195a64ac857a2738a7a3139efa1a782e643a867a41080561b7967619794c6286827a0ada01a01e880d017c06a00080322a0895e3848062024805e567929a4a897be52f89ce286869209e8c4e1a786a25ba82b6806880e015807b18e83aa0d3815e021405f2a08062024895e2b08c9e029807a0178a1a1a4827a01f90e60ada01a20383aa0d3808901fc2a63278a825b8963e273862631396d68ad9a35017ce1252d91d252189ce1898c4e52a86a2284949619e805e01f407b25780a601e94b623893e101ec68e10b8a822739efa31390d643786a2403913201e40a73278a82384959651c89ce0149efa28686923138e8e43590de1a78efe403913233584f1024c57a15c966e52f88e24fa40632a089e662b90d643a90de403904244c806231386de190864a197807a4a692a25ba805659b407b1a78a823848c9e3ac8a4a3a38db23bf8cd63528d4e2f788b63a08a1259696d649b926a015406315e8572567929a4a8966e0da96ea015c0623078c2e7f3805501ac00207d806a01e80b2515407b01a803215e80022d0895e53197c67be90ea41086de078864a59d878e5bc406b00c80022578b4201e878e01a407b01e80b24fa407b38480b205186be15e807a4f89efa43791325b7852e014407b01e864a4ce407b0d186dd00cc07a00c800249792663e9408f074808b164808738a81061ad806e18e8e82108805e31293ca2c88b8613a83dd01fc06e3a0407b001975a5d9800200c827a1a4807a5d78a82327965615d86265d2a2b64f4407b00c88e24f4405329e8c9e3579ef900cc0065d68052000809600c405b2a0855d00cc002014805a01a95865d994a6595925e499975e2a08f46327857643590de189900e44c974a00c8eb22848db226b863e)) (q (ReplayFast.packedGroup 5 0x8ee402300d80223a4801a005803a1aa88ce43c893611a80560c68db215c9fe68c280464f8938269893aa01493ed011c27a0ea88e2849965d00ece9200e95a23698db2370a30a565403b09e8e921a48a1a25795962739efa01690d24358db2694900e6529fe655a958e806880e18f834e18440370088e92006958600d97620348da601ba07e1cb4037257975669896d21c59921008c01a001802200d83ba3a4803a1aa90f211a8db215c933a119938222e80524ea403b006936200dc01a0088e922a08016000800600d89e622e98ae01690d243590ea36c900e41084de7f98646323803a0c586aa1c6846a335856e0118f162e69799011c016011965e01496d9011c18623d8aa6018403b323958e55a954a0618066656858a19c95a205b866617e40373a48a8251c86aa24d90f201594c236c84de7f9806652b40234f4801a008958600d9761008ce922a080165298f4627990d6016900e36c84de32b80665d3401b00680024fd801a00092b64ae801600894ca01281a600e978a5fb97ca370826213997a1008c01a00089e600898ae43a90426c196f61928b6a1b44023006801f0009769006c01a00782ae2d08392835802a1a7804d007c01a0178e922a0801600080060088f164ce89e622e98ae01690d636c900e13793aa27998ae43a90420c982c60afa22a24c86b211283520d380121ac82c60e38646011850213d801e6ec858659c40233a4933a22e93aa24c8012008401b347805e3a480160e5a22a4bd81be162869e0f282760158db200688ba7f996d9006c39688a8e922a09fe6006405f4f480725d889e23a48a8201740732578e922a0975627393d2017d26649780166c18bd25b48e0a4bd869e0dea32e162805d01bc0021b080063c58232756406b30da3b9019caa6323858a23d8186649995a1ec80620ef87ba296816e1f88d0603383ce16e8c8a0fa843e1104053005858619c8e1a01440633238852365816e30d83e2033401b0e58bd206f92f616282fe26783ca1a78bc652691da5e38e0a09589ce006405f2238255015d17a03b918d014c40e30da2fa13185ba18d404732381ca2b1804617284a2014816e1478e3a6808a75014db961449dd9011c1ca1ac82c62b1806601480468a3405305b854238ea26218e40476e582da144808277640230b186b2458a22a0d3834a0c984022578e1a19e8046775863a18c85a6150842214a85c216e85aa84e83de04f84ca67980a1005c00600597d6005800200197da) (ReplayFast.packedGroup 4 0x16280427a5812262686c261d9b9a19d803e6314027006802d003c01a0078002001800a00b8e9200380221f094b9008e4a6566400b0018e92006800a0aba0d60e4802a1a78022159a1924be92fe467900e7f9978e09993e1008c01a00780060028d1e513400b006800a0c98002001801e0068396009800e37d9b0632f8bd2185830a267a19246890ce00e82922f1a12636c8db6008403b00197b9009c3960c980064b592da613802660e82921218ebe05ea1962f44027001830a10087bd007ce920068016001801e1a4802609e895e00b96e64a4994a467900e7f997924f980338ad88f608d4027006801e0019fde648401f007801a002401f3a4801a001801e00b803222e96e5008ce92537949e1229509007c01a00580062579b060078db2177975a52e80265ee86aa2a28826464904219186d659a856e01a401f6c1867a386801a005800684e805200c975a009977a59a865e0378225006c002006802256a801e00e89365fb403b00e80020068022007895e5f29efa43a90424fd83aa238992259e96f628f853900ec022006800253295aa00e97ee24d801f008801d00ec022000801a56a89e6005976a62b836a43a96f6410864659e803730d805216185de))))) (q (ReplayFast.packedGroup 3 0x297d600280025fc800a4fc801e003800a006801600080060ea88e20048f1616295a603c9d0e15c96c9004c3aa09e8692286895e6488b068969e3e8ad8a3e1b089be1d0811e004803225c9d49007c00a0068d1e4fc401b002800e00684c25bc801e006800a00380221ba97e9008c01e003801a002895e00895a65f196761aa865e6b1402300d8015007c00e00684c200296f20c9800a10093f1006c00a531400f5d9800b0028002001801a5f6400b001801a000801e002800e00980163c5802a00885664f98e5a0ea9212483809a584402b008944e4c293060ea88e25ad8572) (ReplayFast.packedGroup 0 0x6)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  have zu := m.upC
  have zp := m.poolC
  have zl := m.lowC
  have zb := m.bitC
  let f := assign z
  dsimp only
  have Z18:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have Z34:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Z35:=m.sepC 1 (by decide)
  have Z87:=zl 1 1 [3,5,9,17,33] (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z156:=zu 3 0 [1,11,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z163:=zl 3 0 [2,1,7,11,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z180:=zu 3 1 [1,7,35] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z275:=zu 5 1 [4,7,13] (by decide)
  have Z282:=zu 5 1 [4,13,37] (by decide)
  have Z284:=zu 5 1 [7,1,13] (by decide)
  have Z288:=zu 5 1 [7,13,37] (by decide)
  have Z291:=zu 5 1 [1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z315:=zu 6 0 [4,14,38] (by decide)
  have Z318:=zu 6 0 [2,14,38] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z325:=zl 6 0 [7,2,14,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z342:=zu 6 1 [4,22,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z382:=zu 7 1 [6,5,23] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z387:=zu 7 1 [6,15,23] (by decide)
  have Z389:=zu 7 1 [6,23,39] (by decide)
  have Z391:=zu 7 1 [5,3,23] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z394:=zu 7 1 [5,15,39] (by decide)
  have Z395:=zu 7 1 [5,23,39] (by decide)
  have Z396:=zu 7 1 [3,15,23] (by decide)
  have Z397:=zu 7 1 [3,15,39] (by decide)
  have Z398:=zu 7 1 [3,23,39] (by decide)
  have Z399:=zu 7 1 [15,23,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z463:=zu 9 0 [8,11,41] (by decide)
  have Z474:=zu 9 0 [11,1,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z481:=zl 9 0 [8,11,13,1,41] (by decide)
  have Z482:=zl 9 0 [8,11,13,25,41] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z486:=zu 9 1 [8,11,13] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z491:=zu 9 1 [8,13,25] (by decide)
  have Z492:=zu 9 1 [8,13,41] (by decide)
  have Z496:=zu 9 1 [11,13,1] (by decide)
  have Z497:=zu 9 1 [11,13,25] (by decide)
  have Z498:=zu 9 1 [11,13,41] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z502:=zu 9 1 [13,1,25] (by decide)
  have Z503:=zu 9 1 [13,1,41] (by decide)
  have Z504:=zu 9 1 [13,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z568:=zu 11 0 [10,9,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z608:=zu 11 1 [15,3,27] (by decide)
  have Z611:=zu 11 1 [3,27,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z648:=zu 12 1 [13,14,44] (by decide)
  have Z651:=zu 12 1 [13,8,44] (by decide)
  have Z653:=zu 12 1 [13,4,44] (by decide)
  have Z700:=zu 13 1 [12,15,29] (by decide)
  have Z703:=zu 13 1 [12,9,29] (by decide)
  have Z705:=zu 13 1 [12,5,29] (by decide)
  have Z708:=zu 13 1 [15,9,5] (by decide)
  have Z709:=zu 13 1 [15,9,29] (by decide)
  have Z711:=zu 13 1 [15,5,29] (by decide)
  have Z713:=zu 13 1 [15,29,45] (by decide)
  have Z714:=zu 13 1 [9,5,29] (by decide)
  have Z717:=zu 13 1 [5,29,45] (by decide)
  have Z719:=zl 13 1 [12,15,9,5,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z804:=zu 15 1 [14,13,11] (by decide)
  have Z805:=zu 15 1 [14,13,7] (by decide)
  have Z807:=zu 15 1 [14,13,47] (by decide)
  have Z808:=zu 15 1 [14,11,7] (by decide)
  have Z810:=zu 15 1 [14,11,47] (by decide)
  have Z812:=zu 15 1 [14,7,47] (by decide)
  have Z814:=zu 15 1 [13,11,7] (by decide)
  have Z816:=zu 15 1 [13,11,47] (by decide)
  have Z818:=zu 15 1 [13,7,47] (by decide)
  have Z821:=zu 15 1 [11,7,47] (by decide)
  have Z828:=zl 15 1 [14,11,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z896:=zu 17 0 [19,21,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z929:=zu 17 1 [25,1,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z981:=zu 18 1 [22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z994:=zu 19 0 [18,23,27] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
  have Z998:=zu 19 0 [18,27,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1000:=zu 19 0 [17,23,27] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1006:=zu 19 0 [23,27,3] (by decide)
  have Z1007:=zu 19 0 [23,27,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1009:=zu 19 0 [27,3,51] (by decide)
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1017:=zu 19 1 [18,17,27] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1020:=zu 19 1 [18,23,27] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1024:=zu 19 1 [18,27,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1026:=zu 19 1 [17,23,27] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1029:=zu 19 1 [17,27,3] (by decide)
  have Z1030:=zu 19 1 [17,27,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1032:=zu 19 1 [23,27,3] (by decide)
  have Z1033:=zu 19 1 [23,27,51] (by decide)
  have Z1034:=zu 19 1 [23,3,51] (by decide)
  have Z1035:=zu 19 1 [27,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1111:=zu 21 0 [23,5,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1175:=zu 22 1 [23,20,18] (by decide)
  have Z1176:=zu 22 1 [23,20,30] (by decide)
  have Z1177:=zu 22 1 [23,20,6] (by decide)
  have Z1178:=zu 22 1 [23,20,54] (by decide)
  have Z1179:=zu 22 1 [23,18,30] (by decide)
  have Z1180:=zu 22 1 [23,18,6] (by decide)
  have Z1181:=zu 22 1 [23,18,54] (by decide)
  have Z1182:=zu 22 1 [23,30,6] (by decide)
  have Z1183:=zu 22 1 [23,30,54] (by decide)
  have Z1184:=zu 22 1 [23,6,54] (by decide)
  have Z1185:=zu 22 1 [20,18,30] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1191:=zu 22 1 [18,30,6] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1214:=zu 23 0 [21,19,55] (by decide)
  have Z1216:=zu 23 0 [21,31,55] (by decide)
  have Z1219:=zu 23 0 [19,31,55] (by decide)
  have Z1233:=zu 23 1 [22,19,7] (by decide)
  have Z1234:=zu 23 1 [22,19,55] (by decide)
  have Z1237:=zu 23 1 [22,7,55] (by decide)
  have Z1246:=zu 23 1 [19,7,55] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1334:=zu 25 1 [24,27,29] (by decide)
  have Z1337:=zu 25 1 [24,27,57] (by decide)
  have Z1338:=zu 25 1 [24,29,17] (by decide)
  have Z1339:=zu 25 1 [24,29,9] (by decide)
  have Z1340:=zu 25 1 [24,29,57] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1344:=zu 25 1 [27,29,17] (by decide)
  have Z1345:=zu 25 1 [27,29,9] (by decide)
  have Z1346:=zu 25 1 [27,29,57] (by decide)
  have Z1348:=zu 25 1 [27,17,57] (by decide)
  have Z1350:=zu 25 1 [29,17,9] (by decide)
  have Z1351:=zu 25 1 [29,17,57] (by decide)
  have Z1352:=zu 25 1 [29,9,57] (by decide)
  have Z1357:=zl 25 1 [24,27,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1384:=zl 26 0 [27,24,18,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1393:=zu 26 1 [27,30,58] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1400:=zu 26 1 [24,18,10] (by decide)
  have Z1401:=zu 26 1 [24,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1413:=m.sepC 27 (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1431:=zu 27 0 [31,19,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1437:=zl 27 0 [26,25,19,11,59] (by decide)
  have Z1441:=zu 27 1 [26,25,19] (by decide)
  have Z1442:=zu 27 1 [26,25,11] (by decide)
  have Z1443:=zu 27 1 [26,25,59] (by decide)
  have Z1447:=zu 27 1 [26,19,11] (by decide)
  have Z1448:=zu 27 1 [26,19,59] (by decide)
  have Z1449:=zu 27 1 [26,11,59] (by decide)
  have Z1453:=zu 27 1 [25,19,11] (by decide)
  have Z1454:=zu 27 1 [25,19,59] (by decide)
  have Z1455:=zu 27 1 [25,11,59] (by decide)
  have Z1459:=zu 27 1 [19,11,59] (by decide)
  have Z1464:=zl 27 1 [26,31,19,11,59] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1646:=zl 31 0 [30,29,27,23,15] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1648:=zl 31 0 [30,29,27,15,63] (by decide)
  have Z1649:=zl 31 0 [30,29,23,15,63] (by decide)
  have Z1650:=zl 31 0 [30,27,23,15,63] (by decide)
  have Z1651:=zl 31 0 [29,27,23,15,63] (by decide)
  have Z1678:=m.sepC 32 (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1745:=zu 33 0 [35,41,49] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1770:=zu 33 1 [35,37,1] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1861:=zl 35 0 [34,33,43,51,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1878:=zu 35 1 [33,43,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1881:=zu 35 1 [39,43,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1883:=zu 35 1 [43,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1968:=zl 37 0 [36,33,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1984:=zu 37 1 [39,45,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2015:=zu 38 0 [34,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2072:=zl 39 0 [38,37,35,55,7] (by decide)
  have Z2074:=zl 39 0 [38,35,47,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2083:=zu 39 1 [38,47,55] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2085:=zu 39 1 [38,55,7] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2089:=zu 39 1 [37,47,55] (by decide)
  have Z2090:=zu 39 1 [37,47,7] (by decide)
  have Z2091:=zu 39 1 [37,55,7] (by decide)
  have Z2092:=zu 39 1 [35,47,55] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2094:=zu 39 1 [35,55,7] (by decide)
  have Z2095:=zu 39 1 [47,55,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2195:=zu 41 1 [43,33,57] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2294:=zl 43 1 [41,47,35,59,11] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2359:=zu 45 1 [44,47,13] (by decide)
  have Z2362:=zu 45 1 [44,41,13] (by decide)
  have Z2364:=zu 45 1 [44,37,13] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2457:=zl 47 0 [46,45,43,39,15] (by decide)
  have Z2458:=zl 47 0 [46,45,43,63,15] (by decide)
  have Z2459:=zl 47 0 [46,45,39,63,15] (by decide)
  have Z2460:=zl 47 0 [46,43,39,63,15] (by decide)
  have Z2475:=zu 47 1 [45,39,63] (by decide)
  have Z2478:=zu 47 1 [43,39,63] (by decide)
  have Z2479:=zu 47 1 [43,39,15] (by decide)
  have Z2480:=zu 47 1 [43,63,15] (by decide)
  have Z2481:=zu 47 1 [39,63,15] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2636:=zu 51 0 [50,59,35] (by decide)
  have Z2642:=zu 51 0 [49,59,35] (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2649:=zl 51 0 [50,49,55,59,35] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2661:=zu 51 1 [50,55,19] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2667:=zu 51 1 [49,55,19] (by decide)
  have Z2668:=zu 51 1 [49,59,35] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2672:=zu 51 1 [55,59,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2736:=zu 53 0 [52,55,61] (by decide)
  have Z2742:=zu 53 0 [52,61,37] (by decide)
  have Z2748:=zu 53 0 [55,61,37] (by decide)
  have Z2749:=zu 53 0 [55,61,21] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2752:=zu 53 0 [49,61,21] (by decide)
  have Z2753:=zu 53 0 [49,37,21] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2755:=zl 53 0 [52,55,49,61,37] (by decide)
  have Z2763:=zu 53 1 [52,55,37] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2790:=zu 54 0 [55,52,38] (by decide)
  have Z2793:=zu 54 0 [55,50,38] (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2801:=zu 54 0 [52,62,38] (by decide)
  have Z2804:=zu 54 0 [50,62,38] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2817:=zu 54 1 [55,52,22] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2820:=zu 54 1 [55,50,22] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2822:=zu 54 1 [55,62,22] (by decide)
  have Z2823:=zu 54 1 [55,38,22] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2840:=m.sepC 55 (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2843:=zu 55 0 [54,53,39] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2853:=zu 55 0 [53,51,23] (by decide)
  have Z2856:=zu 55 0 [53,39,23] (by decide)
  have Z2861:=zl 55 0 [54,53,51,63,39] (by decide)
  have Z2862:=zl 55 0 [54,53,51,63,23] (by decide)
  have Z2864:=zl 55 0 [54,53,63,39,23] (by decide)
  have Z2865:=zl 55 0 [54,51,63,39,23] (by decide)
  have Z2866:=zl 55 0 [53,51,63,39,23] (by decide)
  have Z2868:=zu 55 1 [54,53,63] (by decide)
  have Z2870:=zu 55 1 [54,53,23] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2873:=zu 55 1 [54,51,23] (by decide)
  have Z2875:=zu 55 1 [54,63,23] (by decide)
  have Z2876:=zu 55 1 [54,39,23] (by decide)
  have Z2877:=zu 55 1 [53,51,63] (by decide)
  have Z2879:=zu 55 1 [53,51,23] (by decide)
  have Z2880:=zu 55 1 [53,63,39] (by decide)
  have Z2881:=zu 55 1 [53,63,23] (by decide)
  have Z2883:=zu 55 1 [51,63,39] (by decide)
  have Z2884:=zu 55 1 [51,63,23] (by decide)
  have Z2885:=zu 55 1 [51,39,23] (by decide)
  have Z2886:=zu 55 1 [63,39,23] (by decide)
  have Z2887:=zl 55 1 [54,53,51,63,39] (by decide)
  have Z2889:=zl 55 1 [54,53,51,39,23] (by decide)
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2947:=zu 57 0 [56,59,61] (by decide)
  have Z2952:=zu 57 0 [56,61,41] (by decide)
  have Z2957:=zu 57 0 [59,61,49] (by decide)
  have Z2958:=zu 57 0 [59,61,41] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2972:=zl 57 0 [59,61,49,41,25] (by decide)
  have Z2976:=zu 57 1 [56,59,25] (by decide)
  have Z2982:=zu 57 1 [56,41,25] (by decide)
  have Z2987:=zu 57 1 [59,49,25] (by decide)
  have Z2988:=zu 57 1 [59,41,25] (by decide)
  have Z2992:=zu 57 1 [49,41,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3073:=zl 59 0 [58,57,63,51,43] (by decide)
  have Z3074:=zl 59 0 [58,57,63,51,27] (by decide)
  have Z3075:=zl 59 0 [58,57,63,43,27] (by decide)
  have Z3077:=zl 59 0 [58,63,51,43,27] (by decide)
  have Z3078:=zl 59 0 [57,63,51,43,27] (by decide)
  have Z3080:=zu 59 1 [58,57,51] (by decide)
  have Z3083:=zu 59 1 [58,63,51] (by decide)
  have Z3085:=zu 59 1 [58,63,27] (by decide)
  have Z3087:=zu 59 1 [58,51,27] (by decide)
  have Z3089:=zu 59 1 [57,63,51] (by decide)
  have Z3091:=zu 59 1 [57,63,27] (by decide)
  have Z3093:=zu 59 1 [57,51,27] (by decide)
  have Z3095:=zu 59 1 [63,51,43] (by decide)
  have Z3096:=zu 59 1 [63,51,27] (by decide)
  have Z3098:=zu 59 1 [51,43,27] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3153:=zl 60 1 [61,62,56,52,28] (by decide)
  have Z3179:=zl 61 0 [60,63,57,53,45] (by decide)
  have Z3180:=zl 61 0 [60,63,57,53,29] (by decide)
  have Z3181:=zl 61 0 [60,63,57,45,29] (by decide)
  have Z3182:=zl 61 0 [60,63,53,45,29] (by decide)
  have Z3184:=zl 61 0 [63,57,53,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3232:=zl 62 0 [63,60,58,54,46] (by decide)
  have Z3234:=zl 62 0 [63,60,58,46,30] (by decide)
  have Z3235:=zl 62 0 [63,60,54,46,30] (by decide)
  have Z3236:=zl 62 0 [63,58,54,46,30] (by decide)
  have Z3238:=zu 62 1 [63,60,58] (by decide)
  have Z3239:=zu 62 1 [63,60,54] (by decide)
  have Z3241:=zu 62 1 [63,60,30] (by decide)
  have Z3242:=zu 62 1 [63,58,54] (by decide)
  have Z3244:=zu 62 1 [63,58,30] (by decide)
  have Z3246:=zu 62 1 [63,54,30] (by decide)
  have Z3250:=zu 62 1 [60,58,30] (by decide)
  have Z3252:=zu 62 1 [60,54,30] (by decide)
  intro h8 h16 h22 h29 h64 h78 h87 h90 h94 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u86 := (R u22 (m.sepC 21 (by decide)) 22)
  have u23 := (R u87 (m.sepC 22 (by decide)) 87)
  have u26 := (R u90 (m.sepC 25 (by decide)) 90)
  have u30 := (R u94 (m.sepC 29 (by decide)) 94)
  have u93 := (R u94 (R u90 (R u78 (zu 29 1 [28,25,13] (by decide)) 78) 90) 94)
  have u96 := (R u94 (R u90 (R u78 (zu 29 1 [31,25,13] (by decide)) 78) 90) 94)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s28151 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 24 0 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨(R Z959 u23 23),(R (R (zp true [7,31,38] [] 0 0 (by decide)) u8 8) u96 96),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1962,(R (zp true [31,35,59] [] 0 0 (by decide)) u96 96),Z1962,Z1962⟩,⟨Z2651,(zp false [6,17,20] [] 0 0 (by decide)),Z2651,Z2651⟩⟩,⟨⟨Z175,(zb 51 2 (by decide)),Z175,Z175⟩,⟨(R u22 Z1105 22),(zp true [11,35,62] [] 0 0 (by decide)),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z2094,(zp false [5,17] [46] 0 1 (by decide)),Z2094,Z2094⟩,⟨Z2819,(R (zp false [15,23,51] [] 0 0 (by decide)) u16 16),Z2819,Z2819⟩⟩,⟨⟨Z395,(zp true [14,38] [16] 1 0 (by decide)),Z395,Z395⟩,⟨Z1384,(zp true [14,37,62] [] 0 0 (by decide)),Z1384,Z1384⟩,⟨bk107.2.1.2.1.1,(R (zp false [23,63] [40] 1 0 (by decide)) u64 64),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨bk43.2.2.2.1.1,(zp false [17,30,39] [] 0 0 (by decide)),bk43.2.2.2.1.1,bk43.2.2.2.1.1⟩⟩,⟨⟨Z612,(zp true [41,59] [32] 0 1 (by decide)),Z612,Z612⟩,⟨Z1745,(R (zp true [26,31,41] [] 0 0 (by decide)) u96 96),Z1745,Z1745⟩,⟨Z2485,(zp false [3,39,57] [] 0 0 (by decide)),Z2485,Z2485⟩,(zu 63 1 [62,59,55] (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 31 5 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨Z994,(R (zp true [7,38,59] [] 0 0 (by decide)) u8 8),Z994,Z994⟩,⟨Z1989,(R (zp true [31,41,59] [] 0 0 (by decide)) u96 96),Z1989,Z1989⟩,⟨Z2675,(R (zp false [9,15,39] [] 0 0 (by decide)) u16 16),Z2675,Z2675⟩⟩,⟨⟨Z193,(zb 57 1 (by decide)),Z193,Z193⟩,⟨(R u87 Z1186 87),(R (zp true [11,61,62] [] 0 0 (by decide)) u126 126),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2176,(zp false [6,30] [46] 0 1 (by decide)),Z2176,Z2176⟩,⟨Z2856,(R (zp false [15,27,57] [] 0 0 (by decide)) u16 16),Z2856,Z2856⟩⟩,⟨⟨Z459,(R (R (zp true [26,28] [32] 0 1 (by decide)) u29 29) u93 93),Z459,Z459⟩,⟨Z1413,(zp true [19,26,41] [] 0 0 (by decide)),Z1413,Z1413⟩,⟨bk45.2.1.1.2.2.2,(R (zp false [53,63] [46] 0 1 (by decide)) u64 64),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨(R Z3075 u64 64),(zp false [20,23,27] [] 0 0 (by decide)),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u94 (R u78 Z705 78) 94),(R (zp true [7,11,35] [] 0 0 (by decide)) u8 8),(R u94 (R u78 Z705 78) 94),(R u94 (R u78 Z705 78) 94)⟩,⟨bk107.1.1.2.1.2.2,(R (zp true [26,59,61] [] 0 0 (by decide)) u126 126),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk113.1.2.1.1.1,(R (zp false [5,15,39] [] 0 0 (by decide)) u16 16),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,(zb 0 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 37 4 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z1016,(R (zp true [11,14,61] [] 0 0 (by decide)) u126 126),Z1016,Z1016⟩,⟨Z2046,(R (zp true [35,59,61] [] 0 0 (by decide)) u126 126),Z2046,Z2046⟩,⟨bk113.2.2.1.2.2.1,(R (zp false [15,17,39] [] 0 0 (by decide)) u16 16),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨(R u78 Z284 78),(m.conC 7 (by decide)),(R u78 Z284 78),(R u78 Z284 78)⟩,⟨(R u87 Z1233 87),(R (zp true [14,26,61] [] 0 0 (by decide)) u126 126),(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨bk43.1.2.1.2.2.1,(R (zp false [15,27] [46] 0 1 (by decide)) u16 16),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨Z2883,(R (zp false [15,51,53] [] 0 0 (by decide)) u16 16),Z2883,Z2883⟩⟩,⟨⟨(R u90 Z499 90),(R (R (zp true [28,41] [32] 0 1 (by decide)) u29 29) u93 93),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1448,(R (zp true [19,31,37] [] 0 0 (by decide)) u96 96),Z1448,Z1448⟩,⟨bk45.2.2.1.1.2.2,(R (zp false [3,15,33] [] 0 0 (by decide)) u16 16),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩,⟨Z3102,(zp false [23,27,53] [] 0 0 (by decide)),Z3102,Z3102⟩⟩,⟨⟨Z773,(R (R (R (zp true [7,19,28] [] 0 0 (by decide)) u8 8) u29 29) u93 93),Z773,Z773⟩,⟨Z1863,(R (R (zp true [28,35,59] [] 0 0 (by decide)) u29 29) u93 93),Z1863,Z1863⟩,⟨bk49.1.2.1.1.2.2,(zp false [5,20,23] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,(zb 9 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 42 2 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z1033,(R (R (zp true [11,28,59] [] 0 0 (by decide)) u29 29) u93 93),Z1033,Z1033⟩,⟨Z2076,(R (zp true [38,61,62] [] 0 0 (by decide)) u126 126),Z2076,Z2076⟩,⟨(R (R Z2782 u86 86) u126 126),(R (R (zp false [15,18,63] [] 0 0 (by decide)) u16 16) u64 64),(R (R Z2782 u86 86) u126 126),(R (R Z2782 u86 86) u126 126)⟩⟩,⟨⟨Z335,(R (R (zp true [7,31] [16] 1 0 (by decide)) u8 8) u96 96),Z335,Z335⟩,⟨(R u94 (R u90 Z1340 90) 94),(R (zp true [14,31,55] [] 0 0 (by decide)) u96 96),(R u94 (R u90 Z1340 90) 94),(R u94 (R u90 Z1340 90) 94)⟩,⟨bk107.2.1.1.2.1.2,(R (zp false [17,63] [46] 0 1 (by decide)) u64 64),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨Z2958,(zp false [17,20,27] [] 0 0 (by decide)),Z2958,Z2958⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(R (zp true [31,35] [32] 0 1 (by decide)) u96 96),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨(R (R Z1621 u93 93) u96 96),(zp true [19,55,59] [] 0 0 (by decide)),(R (R Z1621 u93 93) u96 96),(R (R Z1621 u93 93) u96 96)⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp false [3,18,54] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,⟨(R Z3234 u64 64),(zp false [27,51,53] [] 0 0 (by decide)),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (zp true [7,26,55] [] 0 0 (by decide)) u8 8),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1885,(R (R (zp true [28,41,59] [] 0 0 (by decide)) u29 29) u93 93),Z1885,Z1885⟩,⟨bk113.2.1.2.1.2.2,(zp false [5,30,53] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,(zb 14 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.1.1,(zb 24 4 (by decide)),bk1.1.2.1.1.1,bk1.1.2.1.1.1⟩,⟨(R u87 Z969 87),(R (R (zp true [7,31,59] [] 0 0 (by decide)) u8 8) u96 96),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1968,(R (zp true [31,37,41] [] 0 0 (by decide)) u96 96),Z1968,Z1968⟩,⟨Z2659,(zp false [6,18,51] [] 0 0 (by decide)),Z2659,Z2659⟩⟩,⟨⟨Z180,(zb 53 1 (by decide)),Z180,Z180⟩,⟨(R u22 Z1114 22),(zp true [11,37,59] [] 0 0 (by decide)),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z2098,(zp false [5,30] [40] 1 0 (by decide)),Z2098,Z2098⟩,⟨(R u87 Z2823 87),(R (zp false [15,24,27] [] 0 0 (by decide)) u16 16),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨Z399,(zp true [14,47] [32] 0 1 (by decide)),Z399,Z399⟩,⟨Z1393,(zp true [14,41,47] [] 0 0 (by decide)),Z1393,Z1393⟩,⟨bk107.2.1.1.2.2.2,(zp false [27,33] [46] 0 1 (by decide)),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,⟨bk107.2.2.2.2.1.2,(zp false [17,51,53] [] 0 0 (by decide)),bk107.2.2.2.2.1.2,bk107.2.2.2.2.1.2⟩⟩,⟨⟨Z616,(zp true [47,62] [32] 0 1 (by decide)),Z616,Z616⟩,⟨Z1768,(zp true [26,35,59] [] 0 0 (by decide)),Z1768,Z1768⟩,⟨bk49.1.1.2.1.2.2,(zp false [5,6,51] [] 0 0 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,(R (R (zl 63 1 [62,61,59,55,31] (by decide)) u96 96) u126 126)⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 33 2 (by decide)),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨Z998,(R (zp true [7,55,59] [] 0 0 (by decide)) u8 8),Z998,Z998⟩,⟨Z1993,(R (zp true [31,55,59] [] 0 0 (by decide)) u96 96),Z1993,Z1993⟩,⟨Z2679,(R (R (zp false [9,15,63] [] 0 0 (by decide)) u16 16) u64 64),Z2679,Z2679⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(m.conC 2 (by decide)),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨(R u87 Z1193 87),(zp true [14,19,35] [] 0 0 (by decide)),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2201,(R (zp false [9,15] [46] 0 1 (by decide)) u16 16),Z2201,Z2201⟩,⟨(R Z2865 u64 64),(R (zp false [15,30,53] [] 0 0 (by decide)) u16 16),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R Z481 u14 14),(zp true [26,55] [16] 1 0 (by decide)),(R Z481 u14 14),(R Z481 u14 14)⟩,⟨Z1421,(zp true [19,26,62] [] 0 0 (by decide)),Z1421,Z1421⟩,⟨bk109.2.1.1.1.1,(zp false [3,5,39] [] 0 0 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨Z3083,(zp false [20,23,57] [] 0 0 (by decide)),Z3083,Z3083⟩⟩,⟨⟨(R u94 (R u78 Z713 78) 94),(R (zp true [7,11,59] [] 0 0 (by decide)) u8 8),(R u94 (R u78 Z713 78) 94),(R u94 (R u78 Z713 78) 94)⟩,⟨Z1837,(R (R (R (zp true [28,31,38] [] 0 0 (by decide)) u29 29) u93 93) u96 96),Z1837,Z1837⟩,⟨bk113.1.2.1.1.2.1,(R (R (zp false [5,15,63] [] 0 0 (by decide)) u16 16) u64 64),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,(m.conC 10 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 38 3 (by decide)),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨Z1020,(R (zp true [11,19,61] [] 0 0 (by decide)) u126 126),Z1020,Z1020⟩,⟨Z2050,(zp true [37,41,59] [] 0 0 (by decide)),Z2050,Z2050⟩,⟨Z2736,(R (zp false [15,17,57] [] 0 0 (by decide)) u16 16),Z2736,Z2736⟩⟩,⟨⟨Z300,(zb 61 5 (by decide)),Z300,Z300⟩,⟨(R (R Z1253 u86 86) u96 96),(R (R (zp true [14,28,38] [] 0 0 (by decide)) u29 29) u93 93),(R (R Z1253 u86 86) u96 96),(R (R Z1253 u86 86) u96 96)⟩,⟨bk107.1.2.2.2.2.2,(R (zp false [15,53] [46] 0 1 (by decide)) u16 16),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨Z2887,(R (zp false [15,53,57] [] 0 0 (by decide)) u16 16),Z2887,Z2887⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R (R (zp true [28,47] [32] 0 1 (by decide)) u29 29) u93 93),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨(R u90 Z1455 90),(R (R (zp true [19,31,61] [] 0 0 (by decide)) u96 96) u126 126),(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨bk109.2.2.1.1.1,(R (zp false [3,15,54] [] 0 0 (by decide)) u16 16),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,⟨bk45.2.2.2.2.1.1,(zp false [23,30,54] [] 0 0 (by decide)),bk45.2.2.2.2.1.1,bk45.2.2.2.2.1.1⟩⟩,⟨⟨(R u78 Z804 78),(R (zp true [7,19,38] [] 0 0 (by decide)) u8 8),(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1870,(R (R (zp true [28,37,47] [] 0 0 (by decide)) u29 29) u93 93),Z1870,Z1870⟩,⟨bk113.1.2.1.2.2.1,(zp false [5,20,53] [] 0 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,(zb 9 4 (by decide))⟩⟩,⟨⟨⟨Z139,(zb 47 0 (by decide)),Z139,Z139⟩,⟨Z1037,(R (zp true [11,31,37] [] 0 0 (by decide)) u96 96),Z1037,Z1037⟩,⟨Z2080,(R (zp true [41,59,61] [] 0 0 (by decide)) u126 126),Z2080,Z2080⟩,⟨(R (R Z2786 u86 86) u126 126),(R (zp false [15,20,33] [] 0 0 (by decide)) u16 16),(R (R Z2786 u86 86) u126 126),(R (R Z2786 u86 86) u126 126)⟩⟩,⟨⟨(R u87 Z343 87),(R (R (zp true [11,28] [32] 0 1 (by decide)) u29 29) u93 93),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u94 (R u90 Z1346 90) 94),(zp true [14,35,37] [] 0 0 (by decide)),(R u94 (R u90 Z1346 90) 94),(R u94 (R u90 Z1346 90) 94)⟩,⟨bk43.2.1.2.1.2.1,(R (zp false [18,63] [46] 0 1 (by decide)) u64 64),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨(R Z2972 u26 26),(zp false [17,20,54] [] 0 0 (by decide)),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨Z565,(R (zp true [31,41] [32] 0 1 (by decide)) u96 96),Z565,Z565⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R (zp true [26,28,31] [] 0 0 (by decide)) u29 29) u93 93) u96 96),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R Z2457 u16 16),(zp false [3,23,39] [] 0 0 (by decide)),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3239,(zp false [30,33,53] [] 0 0 (by decide)),Z3239,Z3239⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(R (R (R (R (zp true [7,28,31] [] 0 0 (by decide)) u8 8) u29 29) u93 93) u96 96),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1889,(R (R (zp true [28,47,59] [] 0 0 (by decide)) u29 29) u93 93),Z1889,Z1889⟩,⟨bk113.2.1.1.2.2.2,(R (zp false [5,53,63] [] 0 0 (by decide)) u64 64),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩,(zb 17 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 26 4 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨(R u87 Z980 87),(R (zp true [7,35,41] [] 0 0 (by decide)) u8 8),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1976,(R (R (zp true [31,37,61] [] 0 0 (by decide)) u96 96) u126 126),Z1976,Z1976⟩,⟨Z2665,(zp false [6,51,53] [] 0 0 (by decide)),Z2665,Z2665⟩⟩,⟨⟨Z185,(zb 54 5 (by decide)),Z185,Z185⟩,⟨(R u87 Z1178 87),(zp true [11,41,55] [] 0 0 (by decide)),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u45 bk43.1.2.1.2.1.1 45),(zp false [5,51] [46] 0 1 (by decide)),(R u45 bk43.1.2.1.2.1.1 45),(R u45 bk43.1.2.1.2.1.1 45)⟩,⟨(R u87 Z2831 87),(R (zp false [15,24,53] [] 0 0 (by decide)) u16 16),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z403,(R (zp true [14,61] [16] 1 0 (by decide)) u126 126),Z403,Z403⟩,⟨Z1400,(zp true [14,41,62] [] 0 0 (by decide)),Z1400,Z1400⟩,⟨bk45.1.2.2.2.1,(zp false [27,53] [46] 0 1 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨bk107.2.2.1.2.2.2,(R (zp false [17,53,63] [] 0 0 (by decide)) u64 64),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨bk45.1.1.1.2.2.2,(zp true [55,62] [16] 1 0 (by decide)),bk45.1.1.1.2.2.2,bk45.1.1.1.2.2.2⟩,⟨Z1775,(R (zp true [26,37,61] [] 0 0 (by decide)) u126 126),Z1775,Z1775⟩,⟨bk113.1.1.1.2.2.1,(zp false [5,9,33] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,(R (R (zl 63 1 [61,59,55,47,31] (by decide)) u96 96) u126 126)⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 35 1 (by decide)),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨Z1002,(R (zp true [7,59,62] [] 0 0 (by decide)) u8 8),Z1002,Z1002⟩,⟨Z2015,(R (R (zp true [31,61,62] [] 0 0 (by decide)) u96 96) u126 126),Z2015,Z2015⟩,⟨bk49.2.1.2.2.2.2,(zp false [9,27,53] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(m.conC 8 (by decide)),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨(R u87 Z1198 87),(zp true [14,19,59] [] 0 0 (by decide)),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2205,(R (zp false [15,17] [46] 0 1 (by decide)) u16 16),Z2205,Z2205⟩,⟨Z2872,(R (zp false [15,33,51] [] 0 0 (by decide)) u16 16),Z2872,Z2872⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),(R (R (R (zp true [28,31] [32] 0 0 (by decide)) u29 29) u93 93) u96 96),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨Z1431,(R (R (zp true [19,28,38] [] 0 0 (by decide)) u29 29) u93 93),Z1431,Z1431⟩,⟨bk109.1.2.2.1.1,(zp false [3,9,39] [] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨Z3091,(zp false [20,27,53] [] 0 0 (by decide)),Z3091,Z3091⟩⟩,⟨⟨Z724,(R (R (R (zp true [7,14,28] [] 0 0 (by decide)) u8 8) u29 29) u93 93),Z724,Z724⟩,⟨Z1849,(R (R (R (zp true [28,31,59] [] 0 0 (by decide)) u29 29) u93 93) u96 96),Z1849,Z1849⟩,⟨bk49.1.2.2.1.1,(zp false [5,17,27] [] 0 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,(zb 3 3 (by decide))⟩⟩,⟨⟨⟨Z87,(zb 41 0 (by decide)),Z87,Z87⟩,⟨Z1025,(R (zp true [11,26,61] [] 0 0 (by decide)) u126 126),Z1025,Z1025⟩,⟨Z2055,(R (zp true [37,55,61] [] 0 0 (by decide)) u126 126),Z2055,Z2055⟩,⟨(R u22 Z2750 22),(R (zp false [15,18,24] [] 0 0 (by decide)) u16 16),(R u22 Z2750 22),(R u22 Z2750 22)⟩⟩,⟨⟨(R (R Z325 u8 8) u23 23),(zb 62 2 (by decide)),(R (R Z325 u8 8) u23 23),(R (R Z325 u8 8) u23 23)⟩,⟨(R (R Z1279 u26 26) u29 29),(R (R (zp true [14,28,59] [] 0 0 (by decide)) u29 29) u93 93),(R (R Z1279 u26 26) u29 29),(R (R Z1279 u26 26) u29 29)⟩,⟨bk107.1.2.2.1.2.1,(zp false [17,23] [40] 1 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨bk113.2.2.2.2.1.1,(R (R (zp false [15,57,63] [] 0 0 (by decide)) u16 16) u64 64),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(R (R (zp true [28,55] [32] 0 1 (by decide)) u29 29) u93 93),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1578,(zp true [19,37,55] [] 0 0 (by decide)),Z1578,Z1578⟩,⟨(R u109 (R u78 Z2362 78) 109),(zp false [3,17,23] [] 0 0 (by decide)),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R (R Z3153 u93 93) u126 126),(zp false [23,51,53] [] 0 0 (by decide)),(R (R Z3153 u93 93) u126 126),(R (R Z3153 u93 93) u126 126)⟩⟩,⟨⟨Z810,(R (R (zp true [7,19,61] [] 0 0 (by decide)) u8 8) u126 126),Z810,Z810⟩,⟨Z1877,(R (R (zp true [28,37,62] [] 0 0 (by decide)) u29 29) u93 93),Z1877,Z1877⟩,⟨bk113.2.1.1.1.1,(zp false [5,23,33] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,(zb 11 2 (by decide))⟩⟩,⟨⟨⟨(R Z162 u8 8),(zb 47 4 (by decide)),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1041,(R (zp true [11,31,55] [] 0 0 (by decide)) u96 96),Z1041,Z1041⟩,⟨Z2085,(R (zp true [55,61,62] [] 0 0 (by decide)) u126 126),Z2085,Z2085⟩,⟨Z2795,(R (zp false [15,20,54] [] 0 0 (by decide)) u16 16),Z2795,Z2795⟩⟩,⟨⟨Z382,(zp true [11,55] [32] 0 0 (by decide)),Z382,Z382⟩,⟨(R u94 (R u90 Z1352 90) 94),(zp true [14,35,59] [] 0 0 (by decide)),(R u94 (R u90 Z1352 90) 94),(R u94 (R u90 Z1352 90) 94)⟩,⟨bk43.2.1.2.2.2.2,(zp false [23,27] [46] 0 1 (by decide)),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨(R u90 Z2988 90),(zp false [17,23,51] [] 0 0 (by decide)),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨(R Z587 u16 16),(R (zp true [31,55] [32] 0 1 (by decide)) u96 96),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1678,(R (R (zp true [26,28,41] [] 0 0 (by decide)) u29 29) u93 93),Z1678,Z1678⟩,⟨Z2475,(zp false [3,27,39] [] 0 0 (by decide)),Z2475,Z2475⟩,⟨Z3246,(R (zp false [39,53,63] [] 0 0 (by decide)) u64 64),Z3246,Z3246⟩⟩,⟨⟨(R u22 Z896 22),(R (R (R (zp true [7,28,41] [] 0 0 (by decide)) u8 8) u29 29) u93 93),(R u22 Z896 22),(R u22 Z896 22)⟩,⟨bk109.1.1.2.2.1,(R (R (R (zp true [28,55,61] [] 0 0 (by decide)) u29 29) u93 93) u126 126),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨Z2636,(R (zp false [6,15,18] [] 0 0 (by decide)) u16 16),Z2636,Z2636⟩,(zb 18 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 31 0 (by decide)),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨Z990,(R (zp true [7,35,62] [] 0 0 (by decide)) u8 8),Z990,Z990⟩,⟨Z1984,(R (zp true [31,38,59] [] 0 0 (by decide)) u96 96),Z1984,Z1984⟩,⟨Z2671,(R (zp false [9,15,23] [] 0 0 (by decide)) u16 16),Z2671,Z2671⟩⟩,⟨⟨Z189,(zb 55 3 (by decide)),Z189,Z189⟩,⟨(R u87 Z1182 87),(zp true [11,55,59] [] 0 0 (by decide)),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (zp false [6,15] [46] 0 1 (by decide)) u16 16),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨Z2841,(R (zp false [15,27,33] [] 0 0 (by decide)) u16 16),Z2841,Z2841⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zp true [19,62] [32] 0 1 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1409,(R (zp true [14,59,61] [] 0 0 (by decide)) u126 126),Z1409,Z1409⟩,⟨bk45.1.2.2.1.2.1,(zp false [33,57] [46] 0 1 (by decide)),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩,⟨Z3052,(zp false [18,27,53] [] 0 0 (by decide)),Z3052,Z3052⟩⟩,⟨⟨bk109.1.1.1.2.1,(R (zp true [7,11,19] [] 0 0 (by decide)) u8 8),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1781,(zp true [26,41,59] [] 0 0 (by decide)),Z1781,Z1781⟩,⟨bk113.1.1.2.1.2.2,(R (zp false [5,15,23] [] 0 0 (by decide)) u16 16),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,(m.conC 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 37 0 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z1006,(R (R (zp true [11,14,28] [] 0 0 (by decide)) u29 29) u93 93),Z1006,Z1006⟩,⟨Z2025,(zp true [35,41,55] [] 0 0 (by decide)),Z2025,Z2025⟩,⟨bk113.2.2.1.1.2.1,(R (zp false [15,17,24] [] 0 0 (by decide)) u16 16),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨Z247,(m.conC 0 (by decide)),Z247,Z247⟩,⟨(R u22 Z1212 22),(zp true [14,26,35] [] 0 0 (by decide)),(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨bk43.1.2.2.2.1.1,(R (zp false [15,23] [40] 1 0 (by decide)) u16 16),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨Z2877,(R (zp false [15,39,51] [] 0 0 (by decide)) u16 16),Z2877,Z2877⟩⟩,⟨⟨(R u78 Z492 78),(R (R (zp true [28,37] [16] 1 0 (by decide)) u29 29) u93 93),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u90 Z1441 90),(R (R (zp true [19,28,59] [] 0 0 (by decide)) u29 29) u93 93),(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨bk109.2.1.2.1.1,(R (zp false [3,15,23] [] 0 0 (by decide)) u16 16),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨Z3098,(zp false [20,51,54] [] 0 0 (by decide)),Z3098,Z3098⟩⟩,⟨⟨(R Z749 u16 16),(R (zp true [7,14,55] [] 0 0 (by decide)) u8 8),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1858,(R (R (zp true [28,35,38] [] 0 0 (by decide)) u29 29) u93 93),Z1858,Z1858⟩,⟨bk49.1.2.2.1.2.2,(zp false [5,17,51] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,(zb 5 2 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 41 4 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z1029,(R (R (zp true [11,28,38] [] 0 0 (by decide)) u29 29) u93 93),Z1029,Z1029⟩,⟨Z2063,(zp true [38,55,59] [] 0 0 (by decide)),Z2063,Z2063⟩,⟨Z2755,(R (zp false [15,18,51] [] 0 0 (by decide)) u16 16),Z2755,Z2755⟩⟩,⟨⟨Z331,(R (R (R (zp true [7,28] [16] 0 0 (by decide)) u8 8) u29 29) u93 93),Z331,Z331⟩,⟨(R u94 (R u90 Z1334 90) 94),(R (zp true [14,31,37] [] 0 0 (by decide)) u96 96),(R u94 (R u90 Z1334 90) 94),(R u94 (R u90 Z1334 90) 94)⟩,⟨bk107.2.1.1.2.1.1,(zp false [17,33] [46] 0 1 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨Z2946,(zp false [17,18,51] [] 0 0 (by decide)),Z2946,Z2946⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(R (R (R (zp true [28,61] [32] 0 1 (by decide)) u29 29) u93 93) u126 126),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨(R u87 Z1615 87),(zp true [19,41,59] [] 0 0 (by decide)),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(R (zp false [3,17,63] [] 0 0 (by decide)) u64 64),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨(R (R Z3182 u30 30) u64 64),(zp false [27,33,51] [] 0 0 (by decide)),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R u78 Z818 78),(R (zp true [7,26,35] [] 0 0 (by decide)) u8 8),(R u78 Z818 78),(R u78 Z818 78)⟩,⟨Z1881,(R (R (R (zp true [28,38,61] [] 0 0 (by decide)) u29 29) u93 93) u126 126),Z1881,Z1881⟩,⟨bk49.2.1.2.1.2.1,(R (zp false [5,23,63] [] 0 0 (by decide)) u64 64),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,(zb 14 0 (by decide))⟩⟩,⟨⟨⟨(R Z166 u8 8),(zb 48 2 (by decide)),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u22 Z1098 22),(zp true [11,35,38] [] 0 0 (by decide)),(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z2090,(zp false [3,39] [46] 0 1 (by decide)),Z2090,Z2090⟩,⟨(R Z2810 u23 23),(R (zp false [15,23,27] [] 0 0 (by decide)) u16 16),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨Z389,(R (R (zp true [14,28] [32] 0 1 (by decide)) u29 29) u93 93),Z389,Z389⟩,⟨Z1362,(zp true [14,37,41] [] 0 0 (by decide)),Z1362,Z1362⟩,⟨bk43.2.2.1.1.1,(zp false [23,39] [46] 0 1 (by decide)),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨bk43.2.2.2.2.1.1,(zp false [17,24,53] [] 0 0 (by decide)),bk43.2.2.2.2.1.1,bk43.2.2.2.2.1.1⟩⟩,⟨⟨Z599,(zp true [37,55] [32] 0 1 (by decide)),Z599,Z599⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (R (R (zp true [26,28,61] [] 0 0 (by decide)) u29 29) u93 93) u126 126),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨Z2481,(zp false [3,33,57] [] 0 0 (by decide)),Z2481,Z2481⟩,(zl 62 1 [63,60,58,46,30] (by decide))⟩,⟨⟨(R Z932 u86 86),(R (R (R (R (zp true [7,28,61] [] 0 0 (by decide)) u8 8) u29 29) u93 93) u126 126),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1943,(R (R (R (zp true [28,61,62] [] 0 0 (by decide)) u29 29) u93 93) u126 126),Z1943,Z1943⟩,⟨Z2647,(R (zp false [6,15,53] [] 0 0 (by decide)) u16 16),Z2647,Z2647⟩,(zb 20 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.1.2.2,(zb 24 1 (by decide)),bk1.1.1.1.1.2.2,bk1.1.1.1.1.2.2⟩,⟨Z960,(R (R (zp true [7,31,41] [] 0 0 (by decide)) u8 8) u96 96),Z960,Z960⟩,⟨Z1964,(R (R (zp true [31,35,61] [] 0 0 (by decide)) u96 96) u126 126),Z1964,Z1964⟩,⟨Z2652,(zp false [6,17,30] [] 0 0 (by decide)),Z2652,Z2652⟩⟩,⟨⟨Z176,(zb 51 3 (by decide)),Z176,Z176⟩,⟨(R u22 Z1107 22),(zp true [11,37,41] [] 0 0 (by decide)),(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨Z2095,(zp false [5,20] [46] 0 1 (by decide)),Z2095,Z2095⟩,⟨(R u87 Z2820 87),(R (zp false [15,23,53] [] 0 0 (by decide)) u16 16),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨Z396,(zp true [14,38] [32] 0 1 (by decide)),Z396,Z396⟩,⟨Z1385,(zp true [14,38,55] [] 0 0 (by decide)),Z1385,Z1385⟩,⟨bk107.2.1.2.2.2.1,(R (zp false [23,63] [46] 0 1 (by decide)) u64 64),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨bk43.2.2.2.2.2.2,(zp false [17,30,53] [] 0 0 (by decide)),bk43.2.2.2.2.2.2,bk43.2.2.2.2.2.2⟩⟩,⟨⟨Z613,(zp true [47,59] [16] 1 0 (by decide)),Z613,Z613⟩,⟨Z1754,(R (zp true [26,31,47] [] 0 0 (by decide)) u96 96),Z1754,Z1754⟩,⟨Z2486,(R (zp false [3,39,63] [] 0 0 (by decide)) u64 64),Z2486,Z2486⟩,(zu 63 1 [62,59,47] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(m.conC 11 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨Z995,(R (R (zp true [7,38,61] [] 0 0 (by decide)) u8 8) u126 126),Z995,Z995⟩,⟨Z1990,(R (R (zp true [31,41,61] [] 0 0 (by decide)) u96 96) u126 126),Z1990,Z1990⟩,⟨Z2676,(R (zp false [9,15,51] [] 0 0 (by decide)) u16 16),Z2676,Z2676⟩⟩,⟨⟨Z194,(zb 57 3 (by decide)),Z194,Z194⟩,⟨(R u87 Z1188 87),(zp true [14,19,26] [] 0 0 (by decide)),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2177,(zp false [6,53] [46] 0 1 (by decide)),Z2177,Z2177⟩,⟨(R Z2861 u64 64),(R (R (zp false [15,27,63] [] 0 0 (by decide)) u16 16) u64 64),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z463,(R (zp true [26,31] [16] 1 0 (by decide)) u96 96),Z463,Z463⟩,⟨Z1418,(zp true [19,26,47] [] 0 0 (by decide)),Z1418,Z1418⟩,⟨(R u45 Z2312 45),(R (zp false [54,63] [46] 0 1 (by decide)) u64 64),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3077 u64 64),(zp false [20,23,30] [] 0 0 (by decide)),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u78 Z708 78),(R (zp true [7,11,37] [] 0 0 (by decide)) u8 8),(R u78 Z708 78),(R u78 Z708 78)⟩,⟨bk107.1.1.2.2.1.1,(R (zp true [26,61,62] [] 0 0 (by decide)) u126 126),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk113.1.1.2.2.2.2,(R (zp false [5,15,51] [] 0 0 (by decide)) u16 16),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,(m.conC 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 38 0 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z1017,(R (R (zp true [11,19,28] [] 0 0 (by decide)) u29 29) u93 93),Z1017,Z1017⟩,⟨Z2047,(zp true [35,59,62] [] 0 0 (by decide)),Z2047,Z2047⟩,⟨bk113.2.1.2.2.2.2,(R (zp false [15,17,51] [] 0 0 (by decide)) u16 16),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨(R u78 Z288 78),(zb 61 2 (by decide)),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R u87 Z1234 87),(R (R (R (zp true [14,28,31] [] 0 0 (by decide)) u29 29) u93 93) u96 96),(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨bk43.2.1.1.2.1.2,(R (zp false [15,30] [46] 0 1 (by decide)) u16 16),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨Z2884,(R (zp false [15,51,57] [] 0 0 (by decide)) u16 16),Z2884,Z2884⟩⟩,⟨⟨(R u90 Z501 90),(R (R (zp true [28,47] [16] 0 0 (by decide)) u29 29) u93 93),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1449,(R (zp true [19,31,41] [] 0 0 (by decide)) u96 96),Z1449,Z1449⟩,⟨bk45.2.1.2.2.1,(R (zp false [3,15,39] [] 0 0 (by decide)) u16 16),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨Z3103,(R (zp false [23,27,63] [] 0 0 (by decide)) u64 64),Z3103,Z3103⟩⟩,⟨⟨Z774,(R (R (zp true [7,19,31] [] 0 0 (by decide)) u8 8) u96 96),Z774,Z774⟩,⟨Z1866,(R (R (R (zp true [28,35,61] [] 0 0 (by decide)) u29 29) u93 93) u126 126),Z1866,Z1866⟩,⟨bk113.1.2.2.1.1,(zp false [5,20,24] [] 0 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,(zb 9 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 42 4 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z1034,(R (R (R (zp true [11,28,61] [] 0 0 (by decide)) u29 29) u93 93) u126 126),Z1034,Z1034⟩,⟨Z2077,(zp true [41,47,59] [] 0 0 (by decide)),Z2077,Z2077⟩,⟨(R Z2783 u86 86),(R (zp false [15,20,23] [] 0 0 (by decide)) u16 16),(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨(R u87 Z336 87),(R (R (zp true [7,31] [32] 0 1 (by decide)) u8 8) u96 96),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u90 Z1342 90),(R (zp true [14,31,59] [] 0 0 (by decide)) u96 96),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u107 Z2241 107),(zp false [18,23] [46] 0 1 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R Z2968 u26 26),(zp false [17,20,30] [] 0 0 (by decide)),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(R (zp true [31,37] [32] 0 1 (by decide)) u96 96),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1630,(R (zp true [19,55,61] [] 0 0 (by decide)) u126 126),Z1630,Z1630⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [3,20,39] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,⟨(R Z3235 u64 64),(zp false [27,51,54] [] 0 0 (by decide)),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (zp true [7,26,59] [] 0 0 (by decide)) u8 8),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1886,(R (R (R (zp true [28,41,61] [] 0 0 (by decide)) u29 29) u93 93) u126 126),Z1886,Z1886⟩,⟨bk113.2.1.2.2.1,(zp false [5,39,51] [] 0 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩,(zb 17 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 24 5 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z970,(R (R (R (zp true [7,31,61] [] 0 0 (by decide)) u8 8) u96 96) u126 126),Z970,Z970⟩,⟨Z1969,(R (zp true [31,37,47] [] 0 0 (by decide)) u96 96),Z1969,Z1969⟩,⟨Z2661,(zp false [6,20,51] [] 0 0 (by decide)),Z2661,Z2661⟩⟩,⟨⟨Z181,(zb 54 0 (by decide)),Z181,Z181⟩,⟨(R u87 Z1175 87),(R (zp true [11,37,61] [] 0 0 (by decide)) u126 126),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2100,(zp false [5,30] [46] 0 1 (by decide)),Z2100,Z2100⟩,⟨Z2827,(R (zp false [15,24,33] [] 0 0 (by decide)) u16 16),Z2827,Z2827⟩⟩,⟨⟨Z400,(zp true [14,55] [16] 1 0 (by decide)),Z400,Z400⟩,⟨Z1394,(zp true [14,41,55] [] 0 0 (by decide)),Z1394,Z1394⟩,⟨bk107.2.1.1.2.2.1,(zp false [27,39] [40] 0 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨bk107.2.2.2.1.2.2,(zp false [17,51,54] [] 0 0 (by decide)),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩,⟨⟨Z617,(zp true [55,59] [16] 1 0 (by decide)),Z617,Z617⟩,⟨Z1770,(R (zp true [26,35,61] [] 0 0 (by decide)) u126 126),Z1770,Z1770⟩,⟨bk49.1.1.2.2.2.1,(R (zp false [5,9,15] [] 0 0 (by decide)) u16 16),bk49.1.1.2.2.2.1,bk49.1.1.2.2.2.1⟩,(R (R (zl 63 1 [62,61,59,47,31] (by decide)) u96 96) u126 126)⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 33 3 (by decide)),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨Z999,(R (R (zp true [7,55,61] [] 0 0 (by decide)) u8 8) u126 126),Z999,Z999⟩,⟨Z1994,(R (R (zp true [31,55,61] [] 0 0 (by decide)) u96 96) u126 126),Z1994,Z1994⟩,⟨Z2680,(zp false [9,17,33] [] 0 0 (by decide)),Z2680,Z2680⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(zb 59 0 (by decide)),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨(R u87 Z1195 87),(zp true [14,19,37] [] 0 0 (by decide)),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2202,(zp false [9,23] [46] 0 1 (by decide)),Z2202,Z2202⟩,⟨(R Z2866 u64 64),(R (zp false [15,30,57] [] 0 0 (by decide)) u16 16),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R (R Z482 u14 14) u26 26),(zp true [26,55] [32] 0 1 (by decide)),(R (R Z482 u14 14) u26 26),(R (R Z482 u14 14) u26 26)⟩,⟨Z1422,(R (R (R (zp true [19,28,31] [] 0 0 (by decide)) u29 29) u93 93) u96 96),Z1422,Z1422⟩,⟨bk109.1.2.2.1.2,(R (zp false [3,6,15] [] 0 0 (by decide)) u16 16),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨Z3085,(R (zp false [20,23,63] [] 0 0 (by decide)) u64 64),Z3085,Z3085⟩⟩,⟨⟨(R u94 (R u78 Z714 78) 94),(R (R (zp true [7,11,61] [] 0 0 (by decide)) u8 8) u126 126),(R u94 (R u78 Z714 78) 94),(R u94 (R u78 Z714 78) 94)⟩,⟨Z1840,(R (R (R (zp true [28,31,41] [] 0 0 (by decide)) u29 29) u93 93) u96 96),Z1840,Z1840⟩,⟨(R u113 Z2521 113),(zp false [5,17,20] [] 0 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩,(m.conC 11 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 38 4 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z1021,(R (R (zp true [11,26,28] [] 0 0 (by decide)) u29 29) u93 93),Z1021,Z1021⟩,⟨Z2051,(R (zp true [37,41,61] [] 0 0 (by decide)) u126 126),Z2051,Z2051⟩,⟨Z2742,(R (R (zp false [15,17,63] [] 0 0 (by decide)) u16 16) u64 64),Z2742,Z2742⟩⟩,⟨⟨Z315,(zb 62 0 (by decide)),Z315,Z315⟩,⟨(R (R Z1275 u26 26) u29 29),(R (R (zp true [14,28,41] [] 0 0 (by decide)) u29 29) u93 93),(R (R Z1275 u26 26) u29 29),(R (R Z1275 u26 26) u29 29)⟩,⟨bk107.1.2.2.2.1.2,(R (R (zp false [15,63] [46] 0 1 (by decide)) u16 16) u64 64),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨Z2889,(R (R (zp false [15,53,63] [] 0 0 (by decide)) u16 16) u64 64),Z2889,Z2889⟩⟩,⟨⟨(R u90 Z505 90),(R (R (zp true [28,55] [16] 0 0 (by decide)) u29 29) u93 93),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1459,(R (zp true [19,31,62] [] 0 0 (by decide)) u96 96),Z1459,Z1459⟩,⟨bk109.2.1.2.2.2.2,(R (zp false [3,15,57] [] 0 0 (by decide)) u16 16),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩,⟨bk45.2.2.2.1.2.1,(R (zp false [23,30,63] [] 0 0 (by decide)) u64 64),bk45.2.2.2.1.2.1,bk45.2.2.2.1.2.1⟩⟩,⟨⟨(R u78 Z805 78),(R (zp true [7,19,41] [] 0 0 (by decide)) u8 8),(R u78 Z805 78),(R u78 Z805 78)⟩,⟨Z1873,(R (R (zp true [28,37,55] [] 0 0 (by decide)) u29 29) u93 93),Z1873,Z1873⟩,⟨bk113.1.2.2.2.2.1,(R (zp false [5,20,63] [] 0 0 (by decide)) u64 64),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,(zb 9 5 (by decide))⟩⟩,⟨⟨⟨Z141,(zb 47 1 (by decide)),Z141,Z141⟩,⟨Z1038,(R (zp true [11,31,38] [] 0 0 (by decide)) u96 96),Z1038,Z1038⟩,⟨Z2082,(zp true [41,59,62] [] 0 0 (by decide)),Z2082,Z2082⟩,⟨Z2787,(R (zp false [15,20,39] [] 0 0 (by decide)) u16 16),Z2787,Z2787⟩⟩,⟨⟨(R u87 Z346 87),(R (zp true [11,31] [16] 1 0 (by decide)) u96 96),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u90 Z1348 90),(zp true [14,35,38] [] 0 0 (by decide)),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨bk43.2.1.2.2.1.1,(zp false [20,23] [46] 0 1 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨(R u90 Z2976 90),(zp false [17,20,57] [] 0 0 (by decide)),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨Z568,(R (zp true [31,47] [16] 1 0 (by decide)) u96 96),Z568,Z568⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (zp true [26,28,35] [] 0 0 (by decide)) u29 29) u93 93),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R (R Z2458 u16 16) u64 64),(zp false [3,23,51] [] 0 0 (by decide)),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3241,(zp false [33,51,53] [] 0 0 (by decide)),Z3241,Z3241⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(R (R (R (zp true [7,28,35] [] 0 0 (by decide)) u8 8) u29 29) u93 93),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1890,(R (R (R (zp true [28,47,61] [] 0 0 (by decide)) u29 29) u93 93) u126 126),Z1890,Z1890⟩,⟨bk113.2.1.1.1.2.1,(R (zp false [5,57,63] [] 0 0 (by decide)) u64 64),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩,(zb 17 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 27 0 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨(R u87 Z981 87),(R (zp true [7,35,55] [] 0 0 (by decide)) u8 8),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1979,(R (zp true [31,37,62] [] 0 0 (by decide)) u96 96),Z1979,Z1979⟩,⟨Z2667,(R (zp false [9,15,17] [] 0 0 (by decide)) u16 16),Z2667,Z2667⟩⟩,⟨⟨Z186,(zb 55 0 (by decide)),Z186,Z186⟩,⟨(R u87 Z1179 87),(zp true [11,41,59] [] 0 0 (by decide)),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R u45 bk43.1.2.1.2.1.2 45),(zp false [5,53] [46] 0 1 (by decide)),(R u45 bk43.1.2.1.2.1.2 45),(R u45 bk43.1.2.1.2.1.2 45)⟩,⟨(R u87 Z2833 87),(R (zp false [15,24,57] [] 0 0 (by decide)) u16 16),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z404,(R (zp true [14,61] [32] 0 1 (by decide)) u126 126),Z404,Z404⟩,⟨Z1401,(zp true [14,55,59] [] 0 0 (by decide)),Z1401,Z1401⟩,⟨bk45.2.1.1.1.1,(R (zp false [27,63] [46] 0 1 (by decide)) u64 64),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨bk107.2.2.2.2.2.2,(R (zp false [17,57,63] [] 0 0 (by decide)) u64 64),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (zp true [61,62] [16] 1 0 (by decide)) u126 126),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1778,(zp true [26,38,59] [] 0 0 (by decide)),Z1778,Z1778⟩,⟨bk113.1.1.1.2.2.2,(R (zp false [5,15,17] [] 0 0 (by decide)) u16 16),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,(zb 0 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 35 2 (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨Z1003,(R (R (zp true [7,61,62] [] 0 0 (by decide)) u8 8) u126 126),Z1003,Z1003⟩,⟨Z2017,(zp true [35,37,55] [] 0 0 (by decide)),Z2017,Z2017⟩,⟨bk49.2.2.1.2.1,(R (zp false [15,17,18] [] 0 0 (by decide)) u16 16),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 59 3 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨(R u87 Z1199 87),(R (zp true [14,19,61] [] 0 0 (by decide)) u126 126),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2206,(R (zp false [15,18] [46] 0 1 (by decide)) u16 16),Z2206,Z2206⟩,⟨Z2873,(R (zp false [15,33,53] [] 0 0 (by decide)) u16 16),Z2873,Z2873⟩⟩,⟨⟨(R u78 Z486 78),(R (R (R (zp true [28,31] [32] 0 1 (by decide)) u29 29) u93 93) u96 96),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1432,(R (R (zp true [19,28,41] [] 0 0 (by decide)) u29 29) u93 93),Z1432,Z1432⟩,⟨bk109.1.2.1.2.2.1,(R (zp false [3,15,17] [] 0 0 (by decide)) u16 16),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨Z3093,(R (zp false [20,27,63] [] 0 0 (by decide)) u64 64),Z3093,Z3093⟩⟩,⟨⟨(R Z746 u16 16),(R (R (zp true [7,14,31] [] 0 0 (by decide)) u8 8) u96 96),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1850,(R (R (R (R (zp true [28,31,61] [] 0 0 (by decide)) u29 29) u93 93) u96 96) u126 126),Z1850,Z1850⟩,⟨bk49.1.2.1.2.2.1,(zp false [5,17,30] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,(zb 3 4 (by decide))⟩⟩,⟨⟨⟨Z88,(zb 41 1 (by decide)),Z88,Z88⟩,⟨Z1026,(R (R (R (zp true [11,28,31] [] 0 0 (by decide)) u29 29) u93 93) u96 96),Z1026,Z1026⟩,⟨Z2057,(zp true [37,59,62] [] 0 0 (by decide)),Z2057,Z2057⟩,⟨(R u22 Z2752 22),(R (zp false [15,18,27] [] 0 0 (by decide)) u16 16),(R u22 Z2752 22),(R u22 Z2752 22)⟩⟩,⟨⟨Z328,(zb 62 3 (by decide)),Z328,Z328⟩,⟨(R u90 Z1283 90),(R (R (R (zp true [14,28,61] [] 0 0 (by decide)) u29 29) u93 93) u126 126),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨bk107.1.2.2.1.2.2,(zp false [17,23] [46] 0 1 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨bk113.2.2.2.2.1.2,(zp false [17,18,20] [] 0 0 (by decide)),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(R (R (zp true [28,59] [16] 1 0 (by decide)) u29 29) u93 93),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1579,(R (zp true [19,37,61] [] 0 0 (by decide)) u126 126),Z1579,Z1579⟩,⟨(R u109 (R u78 Z2364 78) 109),(zp false [3,17,39] [] 0 0 (by decide)),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R Z3179 u64 64),(zp false [23,53,57] [] 0 0 (by decide)),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z812,(R (zp true [7,19,62] [] 0 0 (by decide)) u8 8),Z812,Z812⟩,⟨Z1878,(R (R (zp true [28,38,41] [] 0 0 (by decide)) u29 29) u93 93),Z1878,Z1878⟩,⟨bk113.1.2.2.2.2.2,(zp false [5,23,53] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,(zb 11 3 (by decide))⟩⟩,⟨⟨⟨(R Z163 u8 8),(m.conC 10 (by decide)),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R (R Z1068 u23 23) u29 29),(R (zp true [11,31,59] [] 0 0 (by decide)) u96 96),(R (R Z1068 u23 23) u29 29),(R (R Z1068 u23 23) u29 29)⟩,⟨Z2086,(R (zp false [3,15] [46] 0 1 (by decide)) u16 16),Z2086,Z2086⟩,⟨Z2801,(R (zp false [15,20,57] [] 0 0 (by decide)) u16 16),Z2801,Z2801⟩⟩,⟨⟨Z383,(zp true [11,59] [32] 0 0 (by decide)),Z383,Z383⟩,⟨(R u90 Z1357 90),(R (zp true [14,35,61] [] 0 0 (by decide)) u126 126),(R u90 Z1357 90),(R u90 Z1357 90)⟩,⟨bk43.2.1.2.2.1.2,(zp false [23,30] [46] 0 1 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨(R u90 Z2992 90),(zp false [17,23,53] [] 0 0 (by decide)),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨(R Z588 u16 16),(R (R (zp true [31,61] [16] 1 0 (by decide)) u96 96) u126 126),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (R (zp true [26,28,47] [] 0 0 (by decide)) u29 29) u93 93),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨Z2478,(R (zp false [3,27,63] [] 0 0 (by decide)) u64 64),Z2478,Z2478⟩,⟨Z3250,(zp false [51,53,54] [] 0 0 (by decide)),Z3250,Z3250⟩⟩,⟨⟨(R Z907 u26 26),(R (R (R (zp true [7,28,47] [] 0 0 (by decide)) u8 8) u29 29) u93 93),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨bk109.1.1.2.1.2,(R (R (zp true [28,55,62] [] 0 0 (by decide)) u29 29) u93 93),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨Z2642,(R (zp false [6,15,20] [] 0 0 (by decide)) u16 16),Z2642,Z2642⟩,(zb 18 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 31 1 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z991,(R (zp true [7,37,55] [] 0 0 (by decide)) u8 8),Z991,Z991⟩,⟨Z1985,(R (R (zp true [31,38,61] [] 0 0 (by decide)) u96 96) u126 126),Z1985,Z1985⟩,⟨Z2672,(R (zp false [9,15,24] [] 0 0 (by decide)) u16 16),Z2672,Z2672⟩⟩,⟨⟨Z190,(m.conC 9 (by decide)),Z190,Z190⟩,⟨(R u87 Z1183 87),(R (zp true [11,55,61] [] 0 0 (by decide)) u126 126),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [6,17] [46] 0 1 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨Z2843,(R (zp false [15,27,39] [] 0 0 (by decide)) u16 16),Z2843,Z2843⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(R (R (zp true [26,28] [16] 0 0 (by decide)) u29 29) u93 93),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1410,(zp true [14,59,62] [] 0 0 (by decide)),Z1410,Z1410⟩,⟨bk45.1.2.1.2.2.2,(zp false [39,53] [46] 0 1 (by decide)),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,⟨Z3067,(zp false [18,39,51] [] 0 0 (by decide)),Z3067,Z3067⟩⟩,⟨⟨bk109.1.1.1.1.2,(R (zp true [7,11,26] [] 0 0 (by decide)) u8 8),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1782,(zp true [26,41,62] [] 0 0 (by decide)),Z1782,Z1782⟩,⟨bk113.1.1.2.2.1,(R (zp false [5,15,24] [] 0 0 (by decide)) u16 16),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,(m.conC 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 37 1 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z1007,(R (zp true [11,14,31] [] 0 0 (by decide)) u96 96),Z1007,Z1007⟩,⟨Z2032,(zp true [35,47,59] [] 0 0 (by decide)),Z2032,Z2032⟩,⟨bk113.2.2.1.1.1,(R (zp false [15,17,27] [] 0 0 (by decide)) u16 16),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),(m.conC 1 (by decide)),(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨(R u22 Z1214 22),(zp true [14,26,37] [] 0 0 (by decide)),(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨bk43.1.2.2.1.2.2,(R (zp false [15,23] [46] 0 1 (by decide)) u16 16),bk43.1.2.2.1.2.2,bk43.1.2.2.1.2.2⟩,⟨Z2879,(R (zp false [15,39,53] [] 0 0 (by decide)) u16 16),Z2879,Z2879⟩⟩,⟨⟨(R u78 Z496 78),(R (R (zp true [28,37] [32] 0 1 (by decide)) u29 29) u93 93),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u90 Z1442 90),(R (R (R (zp true [19,28,61] [] 0 0 (by decide)) u29 29) u93 93) u126 126),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u109 Z2328 109),(R (zp false [3,15,24] [] 0 0 (by decide)) u16 16),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3099,(zp false [20,53,57] [] 0 0 (by decide)),Z3099,Z3099⟩⟩,⟨⟨Z750,(R (zp true [7,14,59] [] 0 0 (by decide)) u8 8),Z750,Z750⟩,⟨Z1859,(R (R (zp true [28,35,41] [] 0 0 (by decide)) u29 29) u93 93),Z1859,Z1859⟩,⟨bk49.1.2.2.1.2.1,(zp false [5,17,53] [] 0 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,(zb 6 0 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.2.1,(zb 41 5 (by decide)),bk1.2.1.1.2.2.1,bk1.2.1.1.2.2.1⟩,⟨Z1030,(R (R (zp true [11,28,41] [] 0 0 (by decide)) u29 29) u93 93),Z1030,Z1030⟩,⟨Z2066,(R (zp true [38,55,61] [] 0 0 (by decide)) u126 126),Z2066,Z2066⟩,⟨Z2763,(R (zp false [15,18,53] [] 0 0 (by decide)) u16 16),Z2763,Z2763⟩⟩,⟨⟨(R u87 Z332 87),(R (R (R (zp true [7,28] [16] 1 0 (by decide)) u8 8) u29 29) u93 93),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u90 Z1337 90),(R (zp true [14,31,38] [] 0 0 (by decide)) u96 96),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨bk107.2.1.1.1.2.1,(zp false [17,39] [40] 0 0 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨Z2947,(zp false [17,18,54] [] 0 0 (by decide)),Z2947,Z2947⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(R (R (zp true [28,62] [16] 1 0 (by decide)) u29 29) u93 93),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨(R u87 Z1616 87),(zp true [19,47,59] [] 0 0 (by decide)),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [3,18,23] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨(R (R Z3184 u30 30) u64 64),(zp false [27,39,51] [] 0 0 (by decide)),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨Z821,(R (zp true [7,26,37] [] 0 0 (by decide)) u8 8),Z821,Z821⟩,⟨Z1882,(R (R (zp true [28,38,62] [] 0 0 (by decide)) u29 29) u93 93),Z1882,Z1882⟩,⟨bk49.2.1.2.1.1,(zp false [5,24,53] [] 0 0 (by decide)),bk49.2.1.2.1.1,bk49.2.1.2.1.1⟩,(zb 14 1 (by decide))⟩⟩,⟨⟨⟨(R Z167 u8 8),(zb 48 4 (by decide)),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u22 Z1099 22),(zp true [11,35,41] [] 0 0 (by decide)),(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z2091,(R (zp false [3,63] [46] 0 1 (by decide)) u64 64),Z2091,Z2091⟩,⟨Z2815,(R (zp false [15,23,30] [] 0 0 (by decide)) u16 16),Z2815,Z2815⟩⟩,⟨⟨Z391,(R (zp true [14,31] [32] 0 1 (by decide)) u96 96),Z391,Z391⟩,⟨Z1365,(zp true [14,37,55] [] 0 0 (by decide)),Z1365,Z1365⟩,⟨bk107.2.1.2.1.2.2,(zp false [23,51] [46] 0 1 (by decide)),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨bk43.2.2.2.2.1.2,(zp false [17,27,51] [] 0 0 (by decide)),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨Z605,(R (zp true [37,61] [32] 0 1 (by decide)) u126 126),Z605,Z605⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (R (zp true [26,28,62] [] 0 0 (by decide)) u29 29) u93 93),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨Z2482,(zp false [3,39,51] [] 0 0 (by decide)),Z2482,Z2482⟩,(zl 62 1 [63,60,54,46,30] (by decide))⟩,⟨⟨Z936,(R (R (R (zp true [7,28,62] [] 0 0 (by decide)) u8 8) u29 29) u93 93),Z936,Z936⟩,⟨Z1955,(R (zp true [31,35,37] [] 0 0 (by decide)) u96 96),Z1955,Z1955⟩,⟨Z2648,(R (zp false [6,15,57] [] 0 0 (by decide)) u16 16),Z2648,Z2648⟩,(zb 20 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 24 2 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨(R Z962 u23 23),(R (R (zp true [7,31,47] [] 0 0 (by decide)) u8 8) u96 96),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1965,(R (zp true [31,35,62] [] 0 0 (by decide)) u96 96),Z1965,Z1965⟩,⟨Z2653,(zp false [6,17,51] [] 0 0 (by decide)),Z2653,Z2653⟩⟩,⟨⟨Z178,(zb 51 4 (by decide)),Z178,Z178⟩,⟨(R u22 Z1108 22),(zp true [11,37,47] [] 0 0 (by decide)),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z2096,(zp false [5,23] [46] 0 1 (by decide)),Z2096,Z2096⟩,⟨Z2821,(R (zp false [15,23,57] [] 0 0 (by decide)) u16 16),Z2821,Z2821⟩⟩,⟨⟨Z397,(zp true [14,41] [16] 1 0 (by decide)),Z397,Z397⟩,⟨Z1388,(zp true [14,38,59] [] 0 0 (by decide)),Z1388,Z1388⟩,⟨bk107.2.1.2.2.2.2,(R (zp false [24,63] [46] 0 1 (by decide)) u64 64),bk107.2.1.2.2.2.2,bk107.2.1.2.2.2.2⟩,⟨bk43.2.2.2.2.2.1,(zp false [17,39,51] [] 0 0 (by decide)),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨Z614,(zp true [47,59] [32] 0 1 (by decide)),Z614,Z614⟩,⟨Z1755,(R (zp true [26,31,55] [] 0 0 (by decide)) u96 96),Z1755,Z1755⟩,⟨bk49.1.1.1.1.2.2,(zp false [3,51,54] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,(zu 63 1 [62,55,47] (by decide))⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 33 0 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z996,(R (zp true [7,38,62] [] 0 0 (by decide)) u8 8),Z996,Z996⟩,⟨Z1991,(R (zp true [31,41,62] [] 0 0 (by decide)) u96 96),Z1991,Z1991⟩,⟨Z2677,(R (zp false [9,15,53] [] 0 0 (by decide)) u16 16),Z2677,Z2677⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 57 4 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨(R u87 Z1190 87),(R (R (zp true [14,19,28] [] 0 0 (by decide)) u29 29) u93 93),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2178,(R (zp false [6,63] [46] 0 1 (by decide)) u64 64),Z2178,Z2178⟩,⟨(R Z2862 u64 64),(R (zp false [15,30,33] [] 0 0 (by decide)) u16 16),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨Z474,(zp true [26,35] [16] 1 0 (by decide)),Z474,Z474⟩,⟨Z1419,(zp true [19,26,59] [] 0 0 (by decide)),Z1419,Z1419⟩,⟨bk109.1.2.2.2.2.2,(R (zp false [57,63] [46] 0 1 (by decide)) u64 64),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,⟨(R Z3078 u64 64),(zp false [20,23,51] [] 0 0 (by decide)),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u94 (R u78 Z709 78) 94),(R (zp true [7,11,38] [] 0 0 (by decide)) u8 8),(R u94 (R u78 Z709 78) 94),(R u94 (R u78 Z709 78) 94)⟩,⟨bk107.1.1.2.2.2.2,(R (R (R (zp true [28,31,35] [] 0 0 (by decide)) u29 29) u93 93) u96 96),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk113.1.1.2.2.2.1,(R (zp false [5,15,53] [] 0 0 (by decide)) u16 16),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,(zb 0 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zb 38 1 (by decide)),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨Z1018,(zp true [11,19,35] [] 0 0 (by decide)),Z1018,Z1018⟩,⟨Z2048,(R (zp true [35,61,62] [] 0 0 (by decide)) u126 126),Z2048,Z2048⟩,⟨bk113.2.1.2.2.2.1,(R (zp false [15,17,53] [] 0 0 (by decide)) u16 16),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨(R u78 Z291 78),(zb 61 3 (by decide)),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u87 Z1237 87),(R (R (zp true [14,28,35] [] 0 0 (by decide)) u29 29) u93 93),(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨(R u43 Z2225 43),(R (zp false [15,33] [40] 0 0 (by decide)) u16 16),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2885,(R (R (zp false [15,51,63] [] 0 0 (by decide)) u16 16) u64 64),Z2885,Z2885⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R (R (zp true [28,47] [16] 1 0 (by decide)) u29 29) u93 93),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨(R u90 Z1453 90),(R (zp true [19,31,55] [] 0 0 (by decide)) u96 96),(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨bk45.2.1.2.2.2.1,(R (zp false [3,15,51] [] 0 0 (by decide)) u16 16),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,⟨Z3104,(zp false [23,30,51] [] 0 0 (by decide)),Z3104,Z3104⟩⟩,⟨⟨Z775,(R (zp true [7,19,35] [] 0 0 (by decide)) u8 8),Z775,Z775⟩,⟨Z1867,(R (R (zp true [28,35,62] [] 0 0 (by decide)) u29 29) u93 93),Z1867,Z1867⟩,⟨bk113.1.2.2.1.2.1,(zp false [5,20,27] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,(zb 9 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 44 0 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z1035,(R (R (zp true [11,28,62] [] 0 0 (by decide)) u29 29) u93 93),Z1035,Z1035⟩,⟨Z2078,(R (zp true [41,47,61] [] 0 0 (by decide)) u126 126),Z2078,Z2078⟩,⟨(R (R Z2784 u86 86) u126 126),(R (zp false [15,20,24] [] 0 0 (by decide)) u16 16),(R (R Z2784 u86 86) u126 126),(R (R Z2784 u86 86) u126 126)⟩⟩,⟨⟨(R u87 Z340 87),(R (zp true [7,55] [32] 0 1 (by decide)) u8 8),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u94 (R u90 Z1344 90) 94),(R (R (zp true [14,31,61] [] 0 0 (by decide)) u96 96) u126 126),(R u94 (R u90 Z1344 90) 94),(R u94 (R u90 Z1344 90) 94)⟩,⟨Z2242,(zp false [18,27] [46] 0 1 (by decide)),Z2242,Z2242⟩,⟨(R Z2970 u26 26),(zp false [17,20,39] [] 0 0 (by decide)),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(R (zp true [31,38] [32] 0 1 (by decide)) u96 96),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨(R (R Z1646 u16 16) u30 30),(R (zp true [19,59,61] [] 0 0 (by decide)) u126 126),(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨Z2435,(R (zp false [3,20,63] [] 0 0 (by decide)) u64 64),Z2435,Z2435⟩,⟨(R Z3236 u64 64),(zp false [27,53,54] [] 0 0 (by decide)),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (R (zp true [7,26,61] [] 0 0 (by decide)) u8 8) u126 126),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1887,(R (R (zp true [28,41,62] [] 0 0 (by decide)) u29 29) u93 93),Z1887,Z1887⟩,⟨bk113.2.1.2.1.1,(zp false [5,51,54] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,(zb 17 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 26 0 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨Z971,(R (R (zp true [7,31,62] [] 0 0 (by decide)) u8 8) u96 96),Z971,Z971⟩,⟨Z1973,(R (zp true [31,37,55] [] 0 0 (by decide)) u96 96),Z1973,Z1973⟩,⟨Z2662,(zp false [6,27,51] [] 0 0 (by decide)),Z2662,Z2662⟩⟩,⟨⟨Z182,(zb 54 2 (by decide)),Z182,Z182⟩,⟨(R u87 Z1176 87),(zp true [11,38,59] [] 0 0 (by decide)),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2101,(zp false [5,39] [40] 0 0 (by decide)),Z2101,Z2101⟩,⟨(R u87 Z2828 87),(R (zp false [15,24,39] [] 0 0 (by decide)) u16 16),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z401,(zp true [14,55] [32] 0 1 (by decide)),Z401,Z401⟩,⟨Z1395,(zp true [14,41,59] [] 0 0 (by decide)),Z1395,Z1395⟩,⟨bk107.2.2.1.1.1,(zp false [27,39] [46] 0 1 (by decide)),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,⟨bk107.2.2.2.1.2.1,(zp false [17,53,54] [] 0 0 (by decide)),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩,⟨⟨Z618,(zp true [55,59] [32] 0 1 (by decide)),Z618,Z618⟩,⟨Z1772,(zp true [26,35,62] [] 0 0 (by decide)),Z1772,Z1772⟩,⟨(R u49 Z2505 49),(zp false [5,9,17] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R (R (zl 63 1 [62,61,55,47,31] (by decide)) u96 96) u126 126)⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 33 4 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z1000,(R (zp true [7,55,62] [] 0 0 (by decide)) u8 8),Z1000,Z1000⟩,⟨Z1995,(R (R (zp true [31,59,61] [] 0 0 (by decide)) u96 96) u126 126),Z1995,Z1995⟩,⟨Z2681,(R (zp false [9,20,63] [] 0 0 (by decide)) u64 64),Z2681,Z2681⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(zb 59 1 (by decide)),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨(R u87 Z1196 87),(zp true [14,19,41] [] 0 0 (by decide)),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2203,(R (zp false [9,63] [46] 0 1 (by decide)) u64 64),Z2203,Z2203⟩,⟨Z2868,(R (R (zp false [15,30,63] [] 0 0 (by decide)) u16 16) u64 64),Z2868,Z2868⟩⟩,⟨⟨(R Z483 u26 26),(R (R (R (zp true [28,31] [16] 0 0 (by decide)) u29 29) u93 93) u96 96),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1423,(R (R (zp true [19,28,35] [] 0 0 (by decide)) u29 29) u93 93),Z1423,Z1423⟩,⟨bk109.2.1.1.2.1,(zp false [3,6,39] [] 0 0 (by decide)),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,⟨Z3087,(zp false [20,24,53] [] 0 0 (by decide)),Z3087,Z3087⟩⟩,⟨⟨(R u94 (R u78 Z717 78) 94),(R (zp true [7,11,62] [] 0 0 (by decide)) u8 8),(R u94 (R u78 Z717 78) 94),(R u94 (R u78 Z717 78) 94)⟩,⟨Z1841,(R (R (R (zp true [28,31,47] [] 0 0 (by decide)) u29 29) u93 93) u96 96),Z1841,Z1841⟩,⟨Z2522,(zp false [5,17,23] [] 0 0 (by decide)),Z2522,Z2522⟩,(zb 3 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 39 0 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z1022,(zp true [11,26,37] [] 0 0 (by decide)),Z1022,Z1022⟩,⟨Z2052,(zp true [37,47,59] [] 0 0 (by decide)),Z2052,Z2052⟩,⟨Z2748,(R (zp false [15,18,20] [] 0 0 (by decide)) u16 16),Z2748,Z2748⟩⟩,⟨⟨Z318,(m.conC 6 (by decide)),Z318,Z318⟩,⟨(R (R Z1276 u26 26) u29 29),(R (R (zp true [14,28,47] [] 0 0 (by decide)) u29 29) u93 93),(R (R Z1276 u26 26) u29 29),(R (R Z1276 u26 26) u29 29)⟩,⟨bk107.2.1.1.1.1,(zp false [17,18] [46] 0 1 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨Z2890,(R (zp false [15,54,57] [] 0 0 (by decide)) u16 16),Z2890,Z2890⟩⟩,⟨⟨Z512,(R (R (zp true [28,55] [16] 1 0 (by decide)) u29 29) u93 93),Z512,Z512⟩,⟨(R Z1464 u96 96),(zp true [19,35,37] [] 0 0 (by decide)),(R Z1464 u96 96),(R Z1464 u96 96)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (R (zp false [3,15,63] [] 0 0 (by decide)) u16 16) u64 64),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨bk109.2.2.2.2.2.2,(R (zp false [23,33,63] [] 0 0 (by decide)) u64 64),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩,⟨⟨(R u78 Z807 78),(R (zp true [7,19,55] [] 0 0 (by decide)) u8 8),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1875,(R (R (zp true [28,37,59] [] 0 0 (by decide)) u29 29) u93 93),Z1875,Z1875⟩,⟨bk113.1.2.2.2.1,(zp false [5,23,27] [] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,(zb 11 0 (by decide))⟩⟩,⟨⟨⟨Z156,(zb 47 2 (by decide)),Z156,Z156⟩,⟨Z1039,(R (zp true [11,31,41] [] 0 0 (by decide)) u96 96),Z1039,Z1039⟩,⟨Z2083,(R (zp true [41,61,62] [] 0 0 (by decide)) u126 126),Z2083,Z2083⟩,⟨Z2790,(R (zp false [15,20,51] [] 0 0 (by decide)) u16 16),Z2790,Z2790⟩⟩,⟨⟨Z348,(zp true [11,37] [16] 1 0 (by decide)),Z348,Z348⟩,⟨(R u94 (R u90 Z1350 90) 94),(zp true [14,35,41] [] 0 0 (by decide)),(R u94 (R u90 Z1350 90) 94),(R u94 (R u90 Z1350 90) 94)⟩,⟨bk43.2.1.2.1.1,(zp false [20,30] [46] 0 1 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨(R u90 Z2982 90),(R (zp false [17,20,63] [] 0 0 (by decide)) u64 64),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨Z579,(R (zp true [31,47] [32] 0 1 (by decide)) u96 96),Z579,Z579⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R (zp true [26,28,37] [] 0 0 (by decide)) u29 29) u93 93),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (zp false [3,23,63] [] 0 0 (by decide)) u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3242,(zp false [39,51,53] [] 0 0 (by decide)),Z3242,Z3242⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (R (R (zp true [7,28,37] [] 0 0 (by decide)) u8 8) u29 29) u93 93),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨bk45.1.1.2.2.1,(R (R (zp true [28,47,62] [] 0 0 (by decide)) u29 29) u93 93),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨Z2626,(R (zp false [6,9,15] [] 0 0 (by decide)) u16 16),Z2626,Z2626⟩,(zb 18 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 27 3 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨Z986,(R (zp true [7,35,59] [] 0 0 (by decide)) u8 8),Z986,Z986⟩,⟨Z1981,(R (zp true [31,38,41] [] 0 0 (by decide)) u96 96),Z1981,Z1981⟩,⟨Z2668,(R (zp false [9,15,18] [] 0 0 (by decide)) u16 16),Z2668,Z2668⟩⟩,⟨⟨Z187,(zb 55 1 (by decide)),Z187,Z187⟩,⟨(R u87 Z1180 87),(R (zp true [11,41,61] [] 0 0 (by decide)) u126 126),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [5,54] [46] 0 1 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨Z2834,(R (R (zp false [15,24,63] [] 0 0 (by decide)) u16 16) u64 64),Z2834,Z2834⟩⟩,⟨⟨Z405,(R (R (zp true [19,28] [32] 0 1 (by decide)) u29 29) u93 93),Z405,Z405⟩,⟨Z1407,(R (zp true [14,55,61] [] 0 0 (by decide)) u126 126),Z1407,Z1407⟩,⟨bk45.1.2.2.1.2.2,(zp false [30,53] [46] 0 1 (by decide)),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨bk107.2.2.2.2.2.1,(zp false [18,23,51] [] 0 0 (by decide)),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (zp true [61,62] [32] 0 1 (by decide)) u126 126),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1779,(R (zp true [26,38,61] [] 0 0 (by decide)) u126 126),Z1779,Z1779⟩,⟨bk113.1.1.1.1.2.2,(R (zp false [5,15,18] [] 0 0 (by decide)) u16 16),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,(m.conC 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 35 3 (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨Z1004,(zp true [11,14,19] [] 0 0 (by decide)),Z1004,Z1004⟩,⟨Z2018,(zp true [35,38,62] [] 0 0 (by decide)),Z2018,Z2018⟩,⟨bk113.2.2.1.2.1,(R (zp false [15,17,20] [] 0 0 (by decide)) u16 16),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 59 4 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨(R u87 Z1200 87),(R (R (zp true [14,26,28] [] 0 0 (by decide)) u29 29) u93 93),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨bk43.1.2.2.2.1.2,(R (zp false [15,20] [40] 1 0 (by decide)) u16 16),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨Z2875,(R (zp false [15,33,57] [] 0 0 (by decide)) u16 16),Z2875,Z2875⟩⟩,⟨⟨(R u90 Z488 90),(R (R (zp true [28,35] [16] 1 0 (by decide)) u29 29) u93 93),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1433,(R (R (zp true [19,28,47] [] 0 0 (by decide)) u29 29) u93 93),Z1433,Z1433⟩,⟨bk109.1.2.1.2.1,(R (zp false [3,15,18] [] 0 0 (by decide)) u16 16),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨Z3095,(zp false [20,30,53] [] 0 0 (by decide)),Z3095,Z3095⟩⟩,⟨⟨(R Z747 u16 16),(R (zp true [7,14,35] [] 0 0 (by decide)) u8 8),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1853,(R (R (R (zp true [28,31,62] [] 0 0 (by decide)) u29 29) u93 93) u96 96),Z1853,Z1853⟩,⟨bk49.1.2.1.2.1,(zp false [5,17,33] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,(zb 3 5 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 41 2 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z1027,(R (R (zp true [11,28,35] [] 0 0 (by decide)) u29 29) u93 93),Z1027,Z1027⟩,⟨Z2060,(R (zp true [37,61,62] [] 0 0 (by decide)) u126 126),Z2060,Z2060⟩,⟨(R u22 Z2753 22),(R (zp false [15,18,33] [] 0 0 (by decide)) u16 16),(R u22 Z2753 22),(R u22 Z2753 22)⟩⟩,⟨⟨(R u87 Z329 87),(zb 62 4 (by decide)),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u90 Z1284 90),(R (R (zp true [14,28,62] [] 0 0 (by decide)) u29 29) u93 93),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨bk107.1.2.2.1.1,(zp false [17,27] [46] 0 1 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨bk113.2.2.2.2.2.2,(zp false [17,18,23] [] 0 0 (by decide)),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(R (R (zp true [28,59] [32] 0 1 (by decide)) u29 29) u93 93),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1582,(zp true [19,41,47] [] 0 0 (by decide)),Z1582,Z1582⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp false [3,17,51] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,⟨(R (R Z3180 u30 30) u64 64),(R (zp false [23,53,63] [] 0 0 (by decide)) u64 64),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u78 Z814 78),(R (R (R (zp true [7,26,28] [] 0 0 (by decide)) u8 8) u29 29) u93 93),(R u78 Z814 78),(R u78 Z814 78)⟩,⟨Z1879,(R (R (zp true [28,38,55] [] 0 0 (by decide)) u29 29) u93 93),Z1879,Z1879⟩,⟨bk113.1.2.1.2.1,(zp false [5,23,54] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,(zb 11 4 (by decide))⟩⟩,⟨⟨⟨(R Z164 u8 8),(zb 47 5 (by decide)),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R (R Z1093 u86 86) u93 93),(R (R (zp true [11,31,61] [] 0 0 (by decide)) u96 96) u126 126),(R (R Z1093 u86 86) u93 93),(R (R Z1093 u86 86) u93 93)⟩,⟨Z2088,(zp false [3,30] [46] 0 1 (by decide)),Z2088,Z2088⟩,⟨Z2804,(R (R (zp false [15,20,63] [] 0 0 (by decide)) u16 16) u64 64),Z2804,Z2804⟩⟩,⟨⟨Z386,(R (zp true [11,61] [32] 0 0 (by decide)) u126 126),Z386,Z386⟩,⟨Z1360,(zp true [14,35,62] [] 0 0 (by decide)),Z1360,Z1360⟩,⟨bk43.2.1.1.2.2.2,(zp false [23,33] [40] 1 0 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨(R Z2993 u126 126),(zp false [17,23,57] [] 0 0 (by decide)),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨(R Z590 u16 16),(R (R (zp true [31,61] [32] 0 1 (by decide)) u96 96) u126 126),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u49 bk1.2.1.2.2.1.2 49),(R (R (zp true [26,28,55] [] 0 0 (by decide)) u29 29) u93 93),(R u49 bk1.2.1.2.2.1.2 49),(R u49 bk1.2.1.2.2.1.2 49)⟩,⟨Z2479,(zp false [3,30,39] [] 0 0 (by decide)),Z2479,Z2479⟩,⟨Z3252,(R (zp false [53,57,63] [] 0 0 (by decide)) u64 64),Z3252,Z3252⟩⟩,⟨⟨(R u90 Z924 90),(R (R (R (zp true [7,28,55] [] 0 0 (by decide)) u8 8) u29 29) u93 93),(R u90 Z924 90),(R u90 Z924 90)⟩,⟨bk109.1.1.2.2.2.1,(R (R (R (zp true [28,59,61] [] 0 0 (by decide)) u29 29) u93 93) u126 126),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨Z2645,(R (zp false [6,15,23] [] 0 0 (by decide)) u16 16),Z2645,Z2645⟩,(zb 18 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 31 2 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨Z992,(R (zp true [7,37,59] [] 0 0 (by decide)) u8 8),Z992,Z992⟩,⟨Z1986,(R (zp true [31,41,47] [] 0 0 (by decide)) u96 96),Z1986,Z1986⟩,⟨Z2673,(R (zp false [9,15,27] [] 0 0 (by decide)) u16 16),Z2673,Z2673⟩⟩,⟨⟨Z191,(zb 55 4 (by decide)),Z191,Z191⟩,⟨(R u87 Z1184 87),(zp true [11,55,62] [] 0 0 (by decide)),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2155,(zp false [6,20] [46] 0 1 (by decide)),Z2155,Z2155⟩,⟨Z2852,(R (zp false [15,27,51] [] 0 0 (by decide)) u16 16),Z2852,Z2852⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(R (R (zp true [26,28] [16] 1 0 (by decide)) u29 29) u93 93),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨Z1411,(R (zp true [14,61,62] [] 0 0 (by decide)) u126 126),Z1411,Z1411⟩,⟨bk45.1.2.1.2.2.1,(zp false [51,53] [40] 0 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨(R Z3073 u64 64),(zp false [18,51,53] [] 0 0 (by decide)),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u94 (R u78 Z700 78) 94),(R (R (R (zp true [7,11,28] [] 0 0 (by decide)) u8 8) u29 29) u93 93),(R u94 (R u78 Z700 78) 94),(R u94 (R u78 Z700 78) 94)⟩,⟨Z1784,(R (zp true [26,47,61] [] 0 0 (by decide)) u126 126),Z1784,Z1784⟩,⟨bk113.1.1.2.1.2.1,(R (zp false [5,15,27] [] 0 0 (by decide)) u16 16),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,(zb 0 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zb 37 2 (by decide)),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨Z1008,(zp true [11,14,55] [] 0 0 (by decide)),Z1008,Z1008⟩,⟨Z2043,(zp true [35,55,59] [] 0 0 (by decide)),Z2043,Z2043⟩,⟨bk113.2.2.2.1.1,(R (zp false [15,17,30] [] 0 0 (by decide)) u16 16),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨(R u78 Z275 78),(zb 61 0 (by decide)),(R u78 Z275 78),(R u78 Z275 78)⟩,⟨(R u22 Z1216 22),(zp true [14,26,41] [] 0 0 (by decide)),(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨bk43.2.1.1.1.2.1,(R (zp false [15,24] [40] 1 0 (by decide)) u16 16),bk43.2.1.1.1.2.1,bk43.2.1.1.1.2.1⟩,⟨Z2880,(R (zp false [15,39,57] [] 0 0 (by decide)) u16 16),Z2880,Z2880⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(R (R (zp true [28,38] [32] 0 1 (by decide)) u29 29) u93 93),(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨(R u90 Z1443 90),(R (R (zp true [19,28,62] [] 0 0 (by decide)) u29 29) u93 93),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨bk45.2.2.1.1.2.1,(R (zp false [3,15,27] [] 0 0 (by decide)) u16 16),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨Z3100,(R (zp false [20,57,63] [] 0 0 (by decide)) u64 64),Z3100,Z3100⟩⟩,⟨⟨Z767,(R (R (zp true [7,14,61] [] 0 0 (by decide)) u8 8) u126 126),Z767,Z767⟩,⟨Z1861,(R (R (zp true [28,35,47] [] 0 0 (by decide)) u29 29) u93 93),Z1861,Z1861⟩,⟨bk49.1.2.2.2.2.2,(zp false [5,17,54] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,(zb 6 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 42 0 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z1031,(R (R (zp true [11,28,47] [] 0 0 (by decide)) u29 29) u93 93),Z1031,Z1031⟩,⟨(R Z2072 u8 8),(R (zp true [38,59,61] [] 0 0 (by decide)) u126 126),(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨Z2772,(R (zp false [15,18,54] [] 0 0 (by decide)) u16 16),Z2772,Z2772⟩⟩,⟨⟨Z333,(R (R (R (zp true [7,28] [32] 0 0 (by decide)) u8 8) u29 29) u93 93),Z333,Z333⟩,⟨(R u94 (R u90 Z1338 90) 94),(R (zp true [14,31,41] [] 0 0 (by decide)) u96 96),(R u94 (R u90 Z1338 90) 94),(R u94 (R u90 Z1338 90) 94)⟩,⟨bk107.1.2.1.2.2.2,(zp false [17,39] [46] 0 1 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨Z2952,(zp false [17,20,23] [] 0 0 (by decide)),Z2952,Z2952⟩⟩,⟨⟨bk107.1.1.2.1.1,(R (R (zp true [28,62] [32] 0 1 (by decide)) u29 29) u93 93),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1617,(R (zp true [19,47,61] [] 0 0 (by decide)) u126 126),Z1617,Z1617⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(zp false [3,18,39] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,⟨Z3211,(zp false [27,39,53] [] 0 0 (by decide)),Z3211,Z3211⟩⟩,⟨⟨(R Z828 u96 96),(R (zp true [7,26,38] [] 0 0 (by decide)) u8 8),(R Z828 u96 96),(R Z828 u96 96)⟩,⟨Z1883,(R (R (zp true [28,41,47] [] 0 0 (by decide)) u29 29) u93 93),Z1883,Z1883⟩,⟨bk49.2.1.1.2.2.2,(zp false [5,27,51] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,(zb 14 2 (by decide))⟩⟩,⟨⟨⟨Z172,(zb 51 0 (by decide)),Z172,Z172⟩,⟨(R u22 Z1101 22),(zp true [11,35,59] [] 0 0 (by decide)),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z2092,(zp false [5,6] [46] 0 1 (by decide)),Z2092,Z2092⟩,⟨(R u87 Z2817 87),(R (zp false [15,23,33] [] 0 0 (by decide)) u16 16),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨Z392,(zp true [14,35] [16] 1 0 (by decide)),Z392,Z392⟩,⟨Z1371,(zp true [14,37,59] [] 0 0 (by decide)),Z1371,Z1371⟩,⟨bk107.2.1.2.1.2.1,(zp false [23,53] [46] 0 1 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨bk43.2.2.2.1.2.2,(zp false [17,27,53] [] 0 0 (by decide)),bk43.2.2.2.1.2.2,bk43.2.2.2.1.2.2⟩⟩,⟨⟨Z608,(zp true [41,47] [16] 1 0 (by decide)),Z608,Z608⟩,⟨Z1731,(R (zp true [26,31,35] [] 0 0 (by decide)) u96 96),Z1731,Z1731⟩,⟨Z2483,(zp false [3,39,53] [] 0 0 (by decide)),Z2483,Z2483⟩,(zl 62 1 [63,58,54,46,30] (by decide))⟩,⟨⟨(R Z957 u23 23),(R (R (zp true [7,31,35] [] 0 0 (by decide)) u8 8) u96 96),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1956,(R (zp true [31,35,41] [] 0 0 (by decide)) u96 96),Z1956,Z1956⟩,⟨Z2649,(R (R (zp false [6,15,63] [] 0 0 (by decide)) u16 16) u64 64),Z2649,Z2649⟩,(zb 20 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 24 3 (by decide)),bk1.1.1.2.1.2.2,bk1.1.1.2.1.2.2⟩,⟨(R u87 Z967 87),(R (R (zp true [7,31,55] [] 0 0 (by decide)) u8 8) u96 96),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1967,(R (zp true [31,37,38] [] 0 0 (by decide)) u96 96),Z1967,Z1967⟩,⟨Z2654,(zp false [6,17,53] [] 0 0 (by decide)),Z2654,Z2654⟩⟩,⟨⟨Z179,(zb 51 5 (by decide)),Z179,Z179⟩,⟨(R u22 Z1111 22),(zp true [11,37,55] [] 0 0 (by decide)),(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨Z2097,(zp false [5,27] [46] 0 1 (by decide)),Z2097,Z2097⟩,⟨(R u87 Z2822 87),(R (R (zp false [15,23,63] [] 0 0 (by decide)) u16 16) u64 64),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨Z398,(zp true [14,47] [16] 1 0 (by decide)),Z398,Z398⟩,⟨Z1391,(R (zp true [14,38,61] [] 0 0 (by decide)) u126 126),Z1391,Z1391⟩,⟨bk107.2.1.2.2.1.2,(zp false [27,30] [46] 0 1 (by decide)),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,⟨bk107.2.2.2.2.1.1,(zp false [17,39,53] [] 0 0 (by decide)),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩,⟨⟨Z615,(zp true [47,62] [16] 1 0 (by decide)),Z615,Z615⟩,⟨Z1756,(R (zp true [26,31,59] [] 0 0 (by decide)) u96 96),Z1756,Z1756⟩,⟨bk49.1.1.2.1.2.1,(zp false [5,6,17] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,(zu 63 1 [59,55,47] (by decide))⟩⟩,⟨⟨⟨Z35,(zb 33 1 (by decide)),Z35,Z35⟩,⟨Z997,(R (zp true [7,47,59] [] 0 0 (by decide)) u8 8),Z997,Z997⟩,⟨Z1992,(R (zp true [31,47,59] [] 0 0 (by decide)) u96 96),Z1992,Z1992⟩,⟨Z2678,(R (zp false [9,15,57] [] 0 0 (by decide)) u16 16),Z2678,Z2678⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 57 5 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨(R u87 Z1191 87),(R (zp true [14,19,31] [] 0 0 (by decide)) u96 96),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2195,(R (zp false [9,15] [40] 1 0 (by decide)) u16 16),Z2195,Z2195⟩,⟨(R Z2864 u64 64),(R (zp false [15,30,51] [] 0 0 (by decide)) u16 16),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(zp true [26,35] [32] 0 1 (by decide)),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1420,(R (zp true [19,26,61] [] 0 0 (by decide)) u126 126),Z1420,Z1420⟩,⟨bk109.1.2.2.2.1,(R (zp false [3,5,15] [] 0 0 (by decide)) u16 16),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨Z3080,(zp false [20,23,53] [] 0 0 (by decide)),Z3080,Z3080⟩⟩,⟨⟨(R u94 (R u78 Z711 78) 94),(R (zp true [7,11,41] [] 0 0 (by decide)) u8 8),(R u94 (R u78 Z711 78) 94),(R u94 (R u78 Z711 78) 94)⟩,⟨bk107.1.1.2.2.2.1,(R (R (R (zp true [28,31,37] [] 0 0 (by decide)) u29 29) u93 93) u96 96),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk113.1.2.1.1.2.2,(R (zp false [5,15,57] [] 0 0 (by decide)) u16 16),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,(m.conC 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zb 38 2 (by decide)),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨Z1019,(zp true [11,19,37] [] 0 0 (by decide)),Z1019,Z1019⟩,⟨Z2049,(zp true [37,41,55] [] 0 0 (by decide)),Z2049,Z2049⟩,⟨Z2734,(R (zp false [15,17,54] [] 0 0 (by decide)) u16 16),Z2734,Z2734⟩⟩,⟨⟨(R Z296 u86 86),(zb 61 4 (by decide)),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1246,(R (R (zp true [14,28,37] [] 0 0 (by decide)) u29 29) u93 93),Z1246,Z1246⟩,⟨bk107.1.2.2.2.2.1,(R (zp false [15,53] [40] 1 0 (by decide)) u16 16),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨Z2886,(R (zp false [15,53,54] [] 0 0 (by decide)) u16 16),Z2886,Z2886⟩⟩,⟨⟨(R u78 Z503 78),(R (R (zp true [28,47] [32] 0 0 (by decide)) u29 29) u93 93),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u90 Z1454 90),(R (zp true [19,31,59] [] 0 0 (by decide)) u96 96),(R u90 Z1454 90),(R u90 Z1454 90)⟩,⟨bk45.2.1.2.1.2.1,(R (zp false [3,15,53] [] 0 0 (by decide)) u16 16),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,⟨Z3105,(zp false [23,30,53] [] 0 0 (by decide)),Z3105,Z3105⟩⟩,⟨⟨Z776,(R (zp true [7,19,37] [] 0 0 (by decide)) u8 8),Z776,Z776⟩,⟨Z1869,(R (R (zp true [28,37,41] [] 0 0 (by decide)) u29 29) u93 93),Z1869,Z1869⟩,⟨bk113.1.2.1.2.2.2,(zp false [5,20,30] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,(zb 9 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(m.conC 4 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1036,(R (zp true [11,31,35] [] 0 0 (by decide)) u96 96),Z1036,Z1036⟩,⟨Z2079,(R (zp true [41,55,61] [] 0 0 (by decide)) u126 126),Z2079,Z2079⟩,⟨(R (R Z2785 u86 86) u126 126),(R (zp false [15,20,27] [] 0 0 (by decide)) u16 16),(R (R Z2785 u86 86) u126 126),(R (R Z2785 u86 86) u126 126)⟩⟩,⟨⟨(R u87 Z342 87),(R (R (zp true [11,28] [16] 1 0 (by decide)) u29 29) u93 93),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u94 (R u90 Z1345 90) 94),(R (zp true [14,31,62] [] 0 0 (by decide)) u96 96),(R u94 (R u90 Z1345 90) 94),(R u94 (R u90 Z1345 90) 94)⟩,⟨bk43.2.1.2.1.2.2,(zp false [18,30] [46] 0 1 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨(R Z2971 u26 26),(zp false [17,20,53] [] 0 0 (by decide)),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨Z559,(R (zp true [31,41] [16] 1 0 (by decide)) u96 96),Z559,Z559⟩,⟨(R (R Z1647 u30 30) u64 64),(R (zp true [19,61,62] [] 0 0 (by decide)) u126 126),(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R Z2456 u64 64),(zp false [3,23,30] [] 0 0 (by decide)),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3238,(R (zp false [27,53,63] [] 0 0 (by decide)) u64 64),Z3238,Z3238⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(R (zp true [7,26,62] [] 0 0 (by decide)) u8 8),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1888,(R (R (zp true [28,47,55] [] 0 0 (by decide)) u29 29) u93 93),Z1888,Z1888⟩,⟨bk113.2.1.1.1.2.2,(zp false [5,53,54] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩,(zb 17 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 26 2 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨(R u87 Z979 87),(R (zp true [7,35,38] [] 0 0 (by decide)) u8 8),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1975,(R (zp true [31,37,59] [] 0 0 (by decide)) u96 96),Z1975,Z1975⟩,⟨Z2663,(zp false [6,27,53] [] 0 0 (by decide)),Z2663,Z2663⟩⟩,⟨⟨Z184,(m.conC 3 (by decide)),Z184,Z184⟩,⟨(R u87 Z1177 87),(R (zp true [11,38,61] [] 0 0 (by decide)) u126 126),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [5,39] [46] 0 1 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨Z2830,(R (zp false [15,24,51] [] 0 0 (by decide)) u16 16),Z2830,Z2830⟩⟩,⟨⟨Z402,(zp true [14,59] [16] 1 0 (by decide)),Z402,Z402⟩,⟨Z1397,(R (zp true [14,41,61] [] 0 0 (by decide)) u126 126),Z1397,Z1397⟩,⟨Z2294,(zp false [27,51] [46] 0 1 (by decide)),Z2294,Z2294⟩,⟨bk107.2.2.2.1.1,(zp false [17,53,57] [] 0 0 (by decide)),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨bk45.1.1.2.1.1,(R (zp true [55,61] [32] 0 1 (by decide)) u126 126),bk45.1.1.2.1.1,bk45.1.1.2.1.1⟩,⟨Z1774,(zp true [26,37,59] [] 0 0 (by decide)),Z1774,Z1774⟩,⟨bk113.1.1.1.2.1,(zp false [5,9,23] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,(R (zl 63 1 [62,59,55,47,31] (by decide)) u96 96)⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 35 0 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z1001,(R (R (zp true [7,59,61] [] 0 0 (by decide)) u8 8) u126 126),Z1001,Z1001⟩,⟨Z2006,(R (zp true [31,59,62] [] 0 0 (by decide)) u96 96),Z2006,Z2006⟩,⟨bk49.2.2.1.1.2.2,(zp false [9,23,53] [] 0 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(zb 59 2 (by decide)),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨(R u87 Z1197 87),(zp true [14,19,55] [] 0 0 (by decide)),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2204,(R (zp false [15,17] [40] 1 0 (by decide)) u16 16),Z2204,Z2204⟩,⟨Z2870,(R (zp false [15,33,39] [] 0 0 (by decide)) u16 16),Z2870,Z2870⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R (R (R (zp true [28,31] [16] 1 0 (by decide)) u29 29) u93 93) u96 96),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1430,(R (R (zp true [19,28,37] [] 0 0 (by decide)) u29 29) u93 93),Z1430,Z1430⟩,⟨bk109.2.1.1.1.2,(R (zp false [3,9,15] [] 0 0 (by decide)) u16 16),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,⟨Z3089,(zp false [20,27,51] [] 0 0 (by decide)),Z3089,Z3089⟩⟩,⟨⟨(R u78 Z719 78),(R (zp true [7,14,19] [] 0 0 (by decide)) u8 8),(R u78 Z719 78),(R u78 Z719 78)⟩,⟨Z1847,(R (R (R (zp true [28,31,55] [] 0 0 (by decide)) u29 29) u93 93) u96 96),Z1847,Z1847⟩,⟨bk49.1.2.1.2.2.2,(zp false [5,17,24] [] 0 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,(zb 3 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 39 2 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z1024,(zp true [11,26,47] [] 0 0 (by decide)),Z1024,Z1024⟩,⟨Z2054,(zp true [37,47,62] [] 0 0 (by decide)),Z2054,Z2054⟩,⟨(R u22 Z2749 22),(R (zp false [15,18,23] [] 0 0 (by decide)) u16 16),(R u22 Z2749 22),(R u22 Z2749 22)⟩⟩,⟨⟨(R (R Z323 u8 8) u23 23),(zb 62 1 (by decide)),(R (R Z323 u8 8) u23 23),(R (R Z323 u8 8) u23 23)⟩,⟨(R Z1278 u26 26),(R (R (zp true [14,28,55] [] 0 0 (by decide)) u29 29) u93 93),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨bk107.1.2.2.2.1.1,(zp false [17,20] [46] 0 1 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨bk49.2.2.2.1.1,(R (R (zp false [15,54,63] [] 0 0 (by decide)) u16 16) u64 64),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨bk43.1.1.1.1.1,(R (R (zp true [28,55] [32] 0 0 (by decide)) u29 29) u93 93),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1572,(zp true [19,35,41] [] 0 0 (by decide)),Z1572,Z1572⟩,⟨bk109.2.1.2.2.1,(zp false [3,17,18] [] 0 0 (by decide)),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,⟨bk109.2.2.2.2.2.1,(zp false [23,39,53] [] 0 0 (by decide)),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩,⟨⟨Z808,(R (zp true [7,19,59] [] 0 0 (by decide)) u8 8),Z808,Z808⟩,⟨Z1876,(R (R (R (zp true [28,37,61] [] 0 0 (by decide)) u29 29) u93 93) u126 126),Z1876,Z1876⟩,⟨bk113.1.2.2.1.2.2,(zp false [5,23,30] [] 0 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,(zb 11 1 (by decide))⟩⟩,⟨⟨⟨Z161,(zb 47 3 (by decide)),Z161,Z161⟩,⟨Z1040,(R (zp true [11,31,47] [] 0 0 (by decide)) u96 96),Z1040,Z1040⟩,⟨Z2084,(R (zp true [55,59,61] [] 0 0 (by decide)) u126 126),Z2084,Z2084⟩,⟨Z2793,(R (zp false [15,20,53] [] 0 0 (by decide)) u16 16),Z2793,Z2793⟩⟩,⟨⟨Z380,(zp true [11,37] [32] 0 1 (by decide)),Z380,Z380⟩,⟨(R u94 (R u90 Z1351 90) 94),(zp true [14,35,55] [] 0 0 (by decide)),(R u94 (R u90 Z1351 90) 94),(R u94 (R u90 Z1351 90) 94)⟩,⟨bk43.2.1.2.2.2.1,(R (zp false [20,63] [46] 0 1 (by decide)) u64 64),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨(R u90 Z2987 90),(zp false [17,23,30] [] 0 0 (by decide)),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R Z586 u16 16),(R (zp true [31,55] [16] 1 0 (by decide)) u96 96),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (zp true [26,28,38] [] 0 0 (by decide)) u29 29) u93 93),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R (R Z2460 u16 16) u64 64),(zp false [3,24,39] [] 0 0 (by decide)),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3244,(zp false [39,53,54] [] 0 0 (by decide)),Z3244,Z3244⟩⟩,⟨⟨Z883,(R (R (R (zp true [7,28,38] [] 0 0 (by decide)) u8 8) u29 29) u93 93),Z883,Z883⟩,⟨bk109.1.1.2.1.1,(R (R (zp true [28,55,59] [] 0 0 (by decide)) u29 29) u93 93),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨Z2628,(R (zp false [6,15,17] [] 0 0 (by decide)) u16 16),Z2628,Z2628⟩,(zb 18 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(m.conC 5 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨Z989,(R (R (zp true [7,35,61] [] 0 0 (by decide)) u8 8) u126 126),Z989,Z989⟩,⟨Z1982,(R (zp true [31,38,55] [] 0 0 (by decide)) u96 96),Z1982,Z1982⟩,⟨Z2669,(R (zp false [9,15,20] [] 0 0 (by decide)) u16 16),Z2669,Z2669⟩⟩,⟨⟨Z188,(zb 55 2 (by decide)),Z188,Z188⟩,⟨(R u87 Z1181 87),(zp true [11,41,62] [] 0 0 (by decide)),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (zp false [5,63] [46] 0 1 (by decide)) u64 64),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨Z2840,(R (zp false [15,27,30] [] 0 0 (by decide)) u16 16),Z2840,Z2840⟩⟩,⟨⟨Z406,(R (zp true [19,31] [16] 1 0 (by decide)) u96 96),Z406,Z406⟩,⟨Z1408,(zp true [14,55,62] [] 0 0 (by decide)),Z1408,Z1408⟩,⟨bk45.1.2.2.1.1,(R (zp false [30,63] [46] 0 1 (by decide)) u64 64),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,⟨Z3047,(zp false [18,23,53] [] 0 0 (by decide)),Z3047,Z3047⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (zp true [7,11,14] [] 0 0 (by decide)) u8 8),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1780,(zp true [26,38,62] [] 0 0 (by decide)),Z1780,Z1780⟩,⟨bk113.1.1.1.1.2.1,(R (zp false [5,15,20] [] 0 0 (by decide)) u16 16),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,(zb 0 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 35 4 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z1005,(zp true [11,14,26] [] 0 0 (by decide)),Z1005,Z1005⟩,⟨Z2021,(zp true [35,41,47] [] 0 0 (by decide)),Z2021,Z2021⟩,⟨bk113.2.2.1.1.2.2,(R (zp false [15,17,23] [] 0 0 (by decide)) u16 16),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 59 5 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1201,(R (zp true [14,26,31] [] 0 0 (by decide)) u96 96),Z1201,Z1201⟩,⟨bk43.2.1.1.1.1,(R (zp false [15,20] [46] 0 1 (by decide)) u16 16),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨Z2876,(R (R (zp false [15,33,63] [] 0 0 (by decide)) u16 16) u64 64),Z2876,Z2876⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R (R (zp true [28,35] [32] 0 1 (by decide)) u29 29) u93 93),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨(R Z1437 u26 26),(R (R (zp true [19,28,55] [] 0 0 (by decide)) u29 29) u93 93),(R Z1437 u26 26),(R Z1437 u26 26)⟩,⟨bk109.1.2.1.1.2,(R (zp false [3,15,20] [] 0 0 (by decide)) u16 16),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨Z3096,(zp false [20,39,51] [] 0 0 (by decide)),Z3096,Z3096⟩⟩,⟨⟨(R Z748 u16 16),(R (zp true [7,14,38] [] 0 0 (by decide)) u8 8),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1856,(R (R (zp true [28,35,37] [] 0 0 (by decide)) u29 29) u93 93),Z1856,Z1856⟩,⟨bk49.1.2.2.2.1,(zp false [5,17,39] [] 0 0 (by decide)),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩,(zb 5 1 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 41 3 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z1028,(R (R (zp true [11,28,37] [] 0 0 (by decide)) u29 29) u93 93),Z1028,Z1028⟩,⟨Z2061,(zp true [38,41,55] [] 0 0 (by decide)),Z2061,Z2061⟩,⟨(R u22 Z2754 22),(R (zp false [15,18,39] [] 0 0 (by decide)) u16 16),(R u22 Z2754 22),(R u22 Z2754 22)⟩⟩,⟨⟨Z330,(R (R (zp true [28] [16,32] 0 1 (by decide)) u29 29) u93 93),Z330,Z330⟩,⟨(R Z1306 u93 93),(R (zp true [14,31,35] [] 0 0 (by decide)) u96 96),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨bk107.2.1.1.1.2.2,(zp false [17,30] [46] 0 1 (by decide)),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨Z2942,(zp false [17,18,39] [] 0 0 (by decide)),Z2942,Z2942⟩⟩,⟨⟨bk107.1.1.1.1.1,(R (R (R (zp true [28,61] [16] 1 0 (by decide)) u29 29) u93 93) u126 126),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1591,(zp true [19,41,55] [] 0 0 (by decide)),Z1591,Z1591⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [3,17,54] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨(R (R Z3181 u30 30) u64 64),(zp false [24,51,53] [] 0 0 (by decide)),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R u78 Z816 78),(R (R (zp true [7,26,31] [] 0 0 (by decide)) u8 8) u96 96),(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1880,(R (R (zp true [28,38,59] [] 0 0 (by decide)) u29 29) u93 93),Z1880,Z1880⟩,⟨Z2575,(zp false [5,23,57] [] 0 0 (by decide)),Z2575,Z2575⟩,(zb 11 5 (by decide))⟩⟩,⟨⟨⟨Z165,(zb 48 1 (by decide)),Z165,Z165⟩,⟨(R u22 Z1096 22),(R (zp true [11,31,62] [] 0 0 (by decide)) u96 96),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2089,(zp false [3,39] [40] 1 0 (by decide)),Z2089,Z2089⟩,⟨(R Z2809 u23 23),(R (zp false [15,23,24] [] 0 0 (by decide)) u16 16),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨Z387,(R (R (zp true [14,28] [16] 1 0 (by decide)) u29 29) u93 93),Z387,Z387⟩,⟨Z1361,(zp true [14,37,38] [] 0 0 (by decide)),Z1361,Z1361⟩,⟨bk43.2.1.1.2.2.1,(zp false [23,33] [46] 0 1 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨Z2999,(R (zp false [17,23,63] [] 0 0 (by decide)) u64 64),Z2999,Z2999⟩⟩,⟨⟨(R Z591 u16 16),(R (zp true [31,62] [32] 0 1 (by decide)) u96 96),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (R (zp true [26,28,59] [] 0 0 (by decide)) u29 29) u93 93),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨Z2480,(zp false [3,33,39] [] 0 0 (by decide)),Z2480,Z2480⟩,(zl 62 1 [63,60,58,54,46] (by decide))⟩,⟨⟨(R u90 Z929 90),(R (R (R (zp true [7,28,59] [] 0 0 (by decide)) u8 8) u29 29) u93 93),(R u90 Z929 90),(R u90 Z929 90)⟩,⟨Z1939,(R (R (zp true [28,59,62] [] 0 0 (by decide)) u29 29) u93 93),Z1939,Z1939⟩,⟨Z2646,(R (zp false [6,15,27] [] 0 0 (by decide)) u16 16),Z2646,Z2646⟩,(zb 18 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(zb 31 4 (by decide)),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨Z993,(R (zp true [7,38,41] [] 0 0 (by decide)) u8 8),Z993,Z993⟩,⟨Z1988,(R (zp true [31,41,55] [] 0 0 (by decide)) u96 96),Z1988,Z1988⟩,⟨Z2674,(R (zp false [9,15,33] [] 0 0 (by decide)) u16 16),Z2674,Z2674⟩⟩,⟨⟨Z192,(zb 57 0 (by decide)),Z192,Z192⟩,⟨(R u87 Z1185 87),(R (zp true [11,59,61] [] 0 0 (by decide)) u126 126),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2175,(zp false [6,23] [46] 0 1 (by decide)),Z2175,Z2175⟩,⟨Z2853,(R (zp false [15,27,53] [] 0 0 (by decide)) u16 16),Z2853,Z2853⟩⟩,⟨⟨Z455,(R (R (zp true [26,28] [32] 0 0 (by decide)) u29 29) u93 93),Z455,Z455⟩,⟨Z1412,(R (R (zp true [19,26,28] [] 0 0 (by decide)) u29 29) u93 93),Z1412,Z1412⟩,⟨bk45.1.2.1.2.1,(zp false [53,57] [46] 0 1 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,⟨(R Z3074 u64 64),(zp false [18,51,54] [] 0 0 (by decide)),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u94 (R u78 Z703 78) 94),(R (R (zp true [7,11,31] [] 0 0 (by decide)) u8 8) u96 96),(R u94 (R u78 Z703 78) 94),(R u94 (R u78 Z703 78) 94)⟩,⟨bk43.1.1.2.1.2.2,(R (zp true [26,55,61] [] 0 0 (by decide)) u126 126),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk113.1.1.2.1.1,(R (zp false [5,15,33] [] 0 0 (by decide)) u16 16),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,(m.conC 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 37 3 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z1009,(zp true [11,14,59] [] 0 0 (by decide)),Z1009,Z1009⟩,⟨Z2044,(R (zp true [35,55,61] [] 0 0 (by decide)) u126 126),Z2044,Z2044⟩,⟨bk113.2.2.1.2.2.2,(R (zp false [15,17,33] [] 0 0 (by decide)) u16 16),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨(R u78 Z282 78),(zb 61 1 (by decide)),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1219,(zp true [14,26,55] [] 0 0 (by decide)),Z1219,Z1219⟩,⟨bk43.1.2.1.2.2.2,(R (zp false [15,24] [46] 0 1 (by decide)) u16 16),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨Z2881,(R (R (zp false [15,39,63] [] 0 0 (by decide)) u16 16) u64 64),Z2881,Z2881⟩⟩,⟨⟨(R u78 Z498 78),(R (R (zp true [28,41] [16] 0 0 (by decide)) u29 29) u93 93),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1447,(R (zp true [19,31,35] [] 0 0 (by decide)) u96 96),Z1447,Z1447⟩,⟨bk45.2.2.1.1.1,(R (zp false [3,15,30] [] 0 0 (by decide)) u16 16),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,⟨Z3101,(zp false [23,24,53] [] 0 0 (by decide)),Z3101,Z3101⟩⟩,⟨⟨Z772,(R (zp true [7,14,62] [] 0 0 (by decide)) u8 8),Z772,Z772⟩,⟨Z1862,(R (R (zp true [28,35,55] [] 0 0 (by decide)) u29 29) u93 93),Z1862,Z1862⟩,⟨bk49.1.2.2.2.2.1,(R (zp false [5,17,63] [] 0 0 (by decide)) u64 64),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,(zb 6 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 42 1 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨Z1032,(R (R (zp true [11,28,55] [] 0 0 (by decide)) u29 29) u93 93),Z1032,Z1032⟩,⟨(R Z2074 u8 8),(zp true [38,59,62] [] 0 0 (by decide)),(R Z2074 u8 8),(R Z2074 u8 8)⟩,⟨(R Z2781 u126 126),(R (zp false [15,18,57] [] 0 0 (by decide)) u16 16),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u87 Z334 87),(R (R (R (zp true [7,28] [32] 0 1 (by decide)) u8 8) u29 29) u93 93),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u94 (R u90 Z1339 90) 94),(R (zp true [14,31,47] [] 0 0 (by decide)) u96 96),(R u94 (R u90 Z1339 90) 94),(R u94 (R u90 Z1339 90) 94)⟩,⟨bk107.1.2.1.2.2.1,(zp false [17,51] [46] 0 1 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨Z2957,(zp false [17,20,24] [] 0 0 (by decide)),Z2957,Z2957⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(R (zp true [31,35] [16] 1 0 (by decide)) u96 96),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨(R u87 Z1618 87),(zp true [19,47,62] [] 0 0 (by decide)),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [3,18,51] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨(R Z3232 u64 64),(R (zp false [27,39,63] [] 0 0 (by decide)) u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (zp true [7,26,47] [] 0 0 (by decide)) u8 8),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1884,(R (R (zp true [28,41,55] [] 0 0 (by decide)) u29 29) u93 93),Z1884,Z1884⟩,⟨bk49.2.1.1.1.2.1,(zp false [5,27,53] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,(zb 14 4 (by decide))⟩⟩,⟨⟨⟨Z173,(zb 51 1 (by decide)),Z173,Z173⟩,⟨(R u22 Z1102 22),(R (zp true [11,35,61] [] 0 0 (by decide)) u126 126),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z2093,(R (zp false [5,15] [46] 0 1 (by decide)) u16 16),Z2093,Z2093⟩,⟨Z2818,(R (zp false [15,23,39] [] 0 0 (by decide)) u16 16),Z2818,Z2818⟩⟩,⟨⟨Z394,(zp true [14,35] [32] 0 1 (by decide)),Z394,Z394⟩,⟨Z1383,(R (zp true [14,37,61] [] 0 0 (by decide)) u126 126),Z1383,Z1383⟩,⟨bk107.2.1.2.2.1.1,(zp false [23,57] [46] 0 1 (by decide)),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,⟨bk43.2.2.2.1.2.1,(R (zp false [17,27,63] [] 0 0 (by decide)) u64 64),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨Z611,(zp true [41,47] [32] 0 1 (by decide)),Z611,Z611⟩,⟨Z1742,(R (zp true [26,31,37] [] 0 0 (by decide)) u96 96),Z1742,Z1742⟩,⟨Z2484,(zp false [3,39,54] [] 0 0 (by decide)),Z2484,Z2484⟩,(zl 62 1 [60,58,54,46,30] (by decide))⟩,⟨⟨(R Z958 u23 23),(R (R (zp true [7,31,37] [] 0 0 (by decide)) u8 8) u96 96),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1959,(R (zp true [31,35,55] [] 0 0 (by decide)) u96 96),Z1959,Z1959⟩,⟨Z2650,(zp false [6,17,18] [] 0 0 (by decide)),Z2650,Z2650⟩,(zb 20 3 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
