import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1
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
private def s35669 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16443580633) (lf 8707655911099364409352) (lf 57349)) (node (lf 1351717) (lf 138549404860456) (lf 882798990016872490) (lf 1351717)) (node (lf 69823350956063) (lf 1008893184392413214) (lf 69823350956063) (lf 69823350956063)) (node (lf 679963) (lf 8855392030659290234956) (lf 679963) (lf 679963))) (node (node (lf 79791760605869319544422404) (lf 3293461) (lf 936825693676208140) (lf 79791760605869319544422404)) (node (lf 33538393350187) (lf 900827140743299136) (lf 33538393350187) (lf 33538393350187)) (node (lf 13490512007) (lf 954868679756480552) (lf 13490512007) (lf 13490512007)) (node (lf 1990887) (lf 1004393985898496014) (lf 1990887) (lf 1990887))) (node (node (lf 927828394321764486) (lf 3375433) (lf 127554489745446) (lf 927828394321764486)) (node (lf 62125695688721) (lf 1008885487810969616) (lf 62125695688721) (lf 62125695688721)) (node (lf 8707854109071898132620) (lf 9298086849239174463532) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906726091) (lf 1004417077253636134) (lf 15906726091) (lf 15906726091))) (node (node (lf 12282159251) (lf 10939293742) (lf 8560081973902582349860) (lf 12282159251)) (node (lf 101717107957927) (lf 83565971046424) (lf 101717107957927) (lf 101717107957927)) (node (lf 8855446076609906966672) (lf 7822338321638029361206) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 62129856913489) (lf 1062972121565462608) (lf 62129856913489) (lf 62129856913489)))) (node (node (node (lf 1204363) (lf 16980598971) (lf 7231979435594699227144) (lf 1204363)) (node (lf 88859811120682653817520134) (lf 1080971124496269356) (lf 936845484885508144) (lf 88859811120682653817520134)) (node (lf 105565935583414) (lf 9298023791147809767454) (lf 105565935583414) (lf 105565935583414)) (node (lf 2056395) (lf 9298239993616737894484) (lf 2056395) (lf 2056395))) (node (node (lf 2885804043) (lf 3260709) (lf 130851414065166) (lf 2885804043)) (node (lf 59927477723173) (lf 1080973874818842696) (lf 59927477723173) (lf 59927477723173)) (node (lf 128107132035271) (lf 1008919572671741992) (lf 128107132035271) (lf 128107132035271)) (node (lf 7315693637) (lf 1004403881905946644) (lf 7315693637) (lf 7315693637))) (node (node (lf 10035389090457605750792) (lf 3424599) (lf 107763951239216) (lf 10035389090457605750792)) (node (lf 91882494649641645356941328) (lf 1080943082922688528) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 131405532684431) (lf 1080963973643681838) (lf 131405532684431) (lf 131405532684431)) (node (lf 110016382146554406048989228) (lf 1004403883784994864) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 828746454143238280) (lf 1080971122617221136) (lf 8707718976887310499876) (lf 828746454143238280)) (node (lf 1405154423445192728) (lf 1080947480969199640) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 9003002018649834406036) (lf 9298086856935755857978) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507192107185) (lf 7010402333927667777544) (lf 132507192107185) (lf 132507192107185)))) (node (node (node (lf 4630814725) (lf 139105000063196) (lf 97865930522636) (lf 4630814725)) (node (lf 57728185999399) (lf 123158389325870) (lf 1044936275599523896) (lf 57728185999399)) (node (lf 106115624272048) (lf 9298239963929923944478) (lf 106115624272048) (lf 106115624272048)) (node (lf 1810645) (lf 950360685572194312) (lf 1810645) (lf 1810645))) (node (node (lf 9887797105876965343236) (lf 3457327) (lf 1044913185855340558) (lf 9887797105876965343236)) (node (lf 1062944631225090188) (lf 1080980471888609364) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8560262142083443753096) (lf 927836086473179180) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7449944167) (lf 1728572) (lf 7449944167) (lf 7449944167))) (node (node (lf 936845489248239752) (lf 3228009) (lf 13153894460) (lf 936845489248239752)) (node (lf 11289920815357025861650) (lf 864770301748576272) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 62127843434513) (lf 1008916274136809518) (lf 62127843434513) (lf 62127843434513)) (node (lf 139104127590573) (lf 1071979318806954034) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 12550627475) (lf 1080971123154092056) (lf 8560118003799113007142) (lf 12550627475)) (node (lf 67624059232299) (lf 7822338305145354944536) (lf 67624059232299) (lf 67624059232299)) (node (lf 1728711) (lf 8855355995265201438784) (lf 1728711) (lf 1728711)) (node (lf 16443662515) (lf 134149546344456) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 9597689991) (lf 3187075) (lf 6789149493632830849036) (lf 9597689991)) (node (lf 32438613270539) (lf 1080971125167358006) (lf 1062963868517138492) (lf 32438613270539)) (node (lf 125907840344261) (lf 131948911902760) (lf 125907840344261) (lf 125907840344261)) (node (lf 123709958095064) (lf 1004396184787566604) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 25840603766799) (lf 3211577) (lf 1062930883168141332) (lf 25840603766799)) (node (lf 61027123585067) (lf 7084234350616960499728) (lf 61027123585067) (lf 61027123585067)) (node (lf 100344237589254090412032012) (lf 7379562415175108132908) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 13282160193960349040680) (lf 122606552842276) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 1253525) (lf 3228021) (lf 747687702123823140) (lf 1253525)) (node (lf 16443187349) (lf 8265096187314162008080) (lf 16443187349) (lf 16443187349)) (node (lf 132505178595529) (lf 1135039055815114798) (lf 132505178595529) (lf 132505178595529)) (node (lf 110620845065368920025317422) (lf 129756532932668) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 86441664369572064459407374) (lf 1008913529518686238) (lf 8707800042780114944038) (lf 86441664369572064459407374)) (node (lf 68723570860077) (lf 900806791724859422) (lf 68723570860077) (lf 68723570860077)) (node (lf 5973286937) (lf 7600977402648716738632) (lf 5973286937) (lf 5973286937)) (node (lf 16443547861) (lf 7674593206973476683784) (lf 16443547861) (lf 16443547861))))) (node (node (node (node (lf 155655) (lf 135256306680024) (lf 7674674271766769500168) (lf 155655)) (node (lf 10773348921001831055364) (lf 94568939110444) (lf 1071950177185005610) (lf 10773348921001831055364)) (node (lf 34638576082975) (lf 6863008537417445982238) (lf 34638576082975) (lf 34638576082975)) (node (lf 104576584825608356753915930) (lf 9298167931624653324364) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 110511187370119) (lf 3473689) (lf 1098955282677465100) (lf 110511187370119)) (node (lf 24741897609229) (lf 1008911880586788928) (lf 24741897609229) (lf 24741897609229)) (node (lf 1646665) (lf 105561572507688) (lf 1646665) (lf 1646665)) (node (lf 1925315) (lf 1004403881503293454) (lf 1925315) (lf 1925315))) (node (node (lf 26939175854093) (lf 3391821) (lf 101166478721066) (lf 26939175854093)) (node (lf 35737416605713) (lf 774698303832293392) (lf 35737416605713) (lf 35737416605713)) (node (lf 61028331806735) (lf 9298113870836938735660) (lf 61028331806735) (lf 61028331806735)) (node (lf 16040943787) (lf 1099000915765919782) (lf 16040943787) (lf 16040943787))) (node (node (lf 1253401) (lf 107212047761424) (lf 7231952429390097743908) (lf 1253401)) (node (lf 105015642841255) (lf 1008889885857480728) (lf 105015642841255) (lf 105015642841255)) (node (lf 1745107) (lf 8855446061760190873654) (lf 1745107) (lf 1745107)) (node (lf 62129856716849) (lf 1099005867393450088) (lf 62129856716849) (lf 62129856716849)))) (node (node (node (lf 1597587) (lf 2072701) (lf 8560172030501967134728) (lf 1597587)) (node (lf 126456052375714) (lf 107213927465004) (lf 1098975073886765104) (lf 126456052375714)) (node (lf 105015844192414) (lf 900806795349000222) (lf 105015844192414) (lf 105015844192414)) (node (lf 6510321749) (lf 1080987064327864416) (lf 6510321749) (lf 6510321749))) (node (node (lf 10403029131) (lf 3211559) (lf 8781397854696597929998) (lf 10403029131)) (node (lf 97318390292621) (lf 954875282128011340) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912455598217) (lf 1008922871206674472) (lf 114912455598217) (lf 114912455598217)) (node (lf 6778560549) (lf 1004410478975811604) (lf 6778560549) (lf 6778560549))) (node (node (lf 114908697059469) (lf 3391835) (lf 130853695766576) (lf 114908697059469)) (node (lf 132504104607889) (lf 8855256889685120040976) (lf 132504104607889) (lf 132504104607889)) (node (lf 8781650092566125265038) (lf 927843783054671918) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507057873101) (lf 950367285326413872) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 972878684850667656) (lf 107212048416784) (lf 8781695104366632828964) (lf 972878684850667656)) (node (lf 106115288719513) (lf 8855256894083166552088) (lf 106115288719513) (lf 106115288719513)) (node (lf 729159) (lf 9298239979323086733370) (lf 729159) (lf 729159)) (node (lf 132507057856721) (lf 91268592222216) (lf 132507057856721) (lf 132507057856721)))) (node (node (node (lf 13221568645) (lf 8523735103) (lf 114358605185036) (lf 13221568645)) (node (lf 57727649128485) (lf 138551552344110) (lf 9003074058645175894072) (lf 57727649128485)) (node (lf 1597507) (lf 1008900880973791272) (lf 1597507) (lf 1597507)) (node (lf 1826911) (lf 1004407179635572744) (lf 1826911) (lf 1826911))) (node (node (lf 11610988683) (lf 3309873) (lf 8781505941087655018510) (lf 11610988683)) (node (lf 26941189349391) (lf 1080987066810892384) (lf 26941189349391) (lf 26941189349391)) (node (lf 15772262603) (lf 1135001672419229740) (lf 15772262603) (lf 15772262603)) (node (lf 16040927463) (lf 15571083368) (lf 16040927463) (lf 16040927463))) (node (node (lf 12013707411) (lf 3178861) (lf 15972810812) (lf 12013707411)) (node (lf 12550824083) (lf 8855337954478412857360) (lf 12550824083) (lf 12550824083)) (node (lf 62128917192781) (lf 1080976068271767598) (lf 62128917192781) (lf 62128917192781)) (node (lf 9298240007368016167084) (lf 1004417078461595704) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 10335977612) (lf 878296495940796446) (lf 855775192826740774) (lf 10335977612)) (node (lf 105015911276715) (lf 9298086838244058185752) (lf 105015911276715) (lf 105015911276715)) (node (lf 2023647) (lf 9298086860234290741312) (lf 2023647) (lf 2023647)) (node (lf 2007157) (lf 6789140484234552836104) (lf 2007157) (lf 2007157)))) (node (node (node (lf 10134610055) (lf 3350935) (lf 7010528436916257636364) (lf 10134610055)) (node (lf 90068884478223274941366282) (lf 864793393975787578) (lf 1071984262045827132) (lf 90068884478223274941366282)) (node (lf 125908377247941) (lf 900819985864507432) (lf 125908377247941) (lf 125908377247941)) (node (lf 876645) (lf 116007872462860) (lf 876645) (lf 876645))) (node (node (lf 81605370723237347941498886) (lf 3244349) (lf 101166076067876) (lf 81605370723237347941498886)) (node (lf 61026049777679) (lf 9297843639466133225488) (lf 61026049777679) (lf 61026049777679)) (node (lf 130305886871749) (lf 8855301941074556616748) (lf 130305886871749) (lf 130305886871749)) (node (lf 16175145191) (lf 1062965521542905892) (lf 16175145191) (lf 16175145191))) (node (node (lf 14295408773) (lf 3449251) (lf 8781397866791225835556) (lf 14295408773)) (node (lf 134152768077972) (lf 8855446040869469945872) (lf 134152768077972) (lf 134152768077972)) (node (lf 132505178595473) (lf 8264979114614571089974) (lf 132505178595473) (lf 132505178595473)) (node (lf 132507192058063) (lf 134154579509308) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 999903581552459926) (lf 89620801896478) (lf 792726996932493354) (lf 999903581552459926)) (node (lf 1423205656064114732) (lf 86869874638878) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 14564368537) (lf 918844283602698312) (lf 14564368537) (lf 14564368537)) (node (lf 16980549845) (lf 6494019600652427411464) (lf 16980549845) (lf 16980549845))))) (node (node (node (node (lf 1138821) (lf 135255501242552) (lf 9002839845076273135624) (lf 1138821)) (node (lf 1026915284114751620) (lf 864785697394393132) (lf 801737494722134064) (lf 1026915284114751620)) (node (lf 69823216672815) (lf 819742002056183838) (lf 69823216672815) (lf 69823216672815)) (node (lf 2056413) (lf 1135019264740130892) (lf 2056413) (lf 2056413))) (node (node (lf 7379382255801213173892) (lf 3408159) (lf 90169483231246) (lf 7379382255801213173892)) (node (lf 59926403964941) (lf 1135012670153392192) (lf 59926403964941) (lf 59926403964941)) (node (lf 57729259970569) (lf 1080973869248479272) (lf 57729259970569) (lf 57729259970569)) (node (lf 1597603) (lf 1004410478573158414) (lf 1597603) (lf 1597603))) (node (node (lf 44533509398543) (lf 3490127) (lf 127554758180906) (lf 44533509398543)) (node (lf 62126769446953) (lf 774698309201002512) (lf 62126769446953) (lf 62126769446953)) (node (lf 100949364644900102929465358) (lf 1008900882987483180) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1941613) (lf 1004407181917274154) (lf 1941613) (lf 1941613))) (node (node (lf 10330573011789929414664) (lf 878307490117713936) (lf 9002839860469435924516) (lf 10330573011789929414664)) (node (lf 9076653869361651925142) (lf 7084324427007554584600) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1744981) (lf 1080963974583681078) (lf 1744981) (lf 1744981)) (node (lf 7584194609) (lf 6051162634893771505672) (lf 7584194609) (lf 7584194609)))) (node (node (node (lf 1409359877) (lf 8389500989) (lf 8781695088973470040072) (lf 1409359877)) (node (lf 26940786663461) (lf 105564055535662) (lf 8560226095687728234544) (lf 26940786663461)) (node (lf 4362592317) (lf 918821193858514974) (lf 4362592317) (lf 4362592317)) (node (lf 8389369941) (lf 1004380791356112904) (lf 8389369941) (lf 8389369941))) (node (node (lf 11476787339) (lf 3457321) (lf 8707655914397899292686) (lf 11476787339)) (node (lf 130303739125901) (lf 1135019269370642508) (lf 130303739125901) (lf 130303739125901)) (node (lf 119311039013001) (lf 1080987063388209192) (lf 119311039013001) (lf 119311039013001)) (node (lf 15638241445) (lf 14161313828) (lf 15638241445) (lf 15638241445))) (node (node (lf 114908697043081) (lf 3440993) (lf 12348522552) (lf 114908697043081)) (node (lf 131954281685136) (lf 9297996761853464100880) (lf 131954281685136) (lf 131954281685136)) (node (lf 53331750412365) (lf 102263037575214) (lf 53331750412365) (lf 53331750412365)) (node (lf 130307900154029) (lf 1062965522348212272) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 3959676955) (lf 878301993096364056) (lf 6789194543922755797030) (lf 3959676955)) (node (lf 1581241) (lf 9297996766251510611992) (lf 1581241) (lf 1581241)) (node (lf 581655) (lf 7600959383852160712768) (lf 581655) (lf 581655)) (node (lf 1085498367919587536) (lf 101164197019656) (lf 1085498367919587536) (lf 1085498367919587536)))) (node (node (node (lf 11074183301) (lf 8523849793) (lf 6125057699778824273932) (lf 11074183301)) (node (lf 31339370061833) (lf 864791194952532022) (lf 1062953972912341052) (lf 31339370061833)) (node (lf 1663171) (lf 100059182383144) (lf 1663171) (lf 1663171)) (node (lf 778271) (lf 1071979315988381704) (lf 778271) (lf 778271))) (node (node (lf 11611021453) (lf 3227955) (lf 9932603412) (lf 11611021453)) (node (lf 61026184060967) (lf 123156242088032) (lf 61026184060967) (lf 61026184060967)) (node (lf 8634004080183119200394) (lf 8855256905078282829868) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16577847527) (lf 16376389748) (lf 16577847527) (lf 16577847527))) (node (node (lf 46730922074117) (lf 3309933) (lf 129755123646526) (lf 46730922074117)) (node (lf 12416606373) (lf 8265060158517142978576) (lf 12416606373) (lf 12416606373)) (node (lf 53331750363153) (lf 1080977167783411758) (lf 53331750363153) (lf 53331750363153)) (node (lf 9298240007367613317292) (lf 1099000916973879352) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 120956615032972) (lf 878304192522305566) (lf 1062940778772791334) (lf 120956615032972)) (node (lf 138001260109995) (lf 1008889887871205400) (lf 138001260109995) (lf 138001260109995)) (node (lf 2023575) (lf 9298113881832055013440) (lf 2023575) (lf 2023575)) (node (lf 1675407238955302996) (lf 8707601867903835865096) (lf 1675407238955302996) (lf 1675407238955302996)))) (node (node (node (lf 13356032135) (lf 3260685) (lf 792710504258076684) (lf 13356032135)) (node (lf 129205167022219) (lf 927848738104918074) (lf 1099009158747635772) (lf 129205167022219)) (node (lf 8412634141899923931268) (lf 100064014286888) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 942187) (lf 1004410478438940684) (lf 942187) (lf 942187))) (node (node (lf 113809185431687) (lf 3547567) (lf 114360215797796) (lf 113809185431687)) (node (lf 26941189365801) (lf 8264852992934283558928) (lf 26941189365801) (lf 26941189365801)) (node (lf 121510062301325) (lf 8265042159511796252716) (lf 121510062301325) (lf 121510062301325)) (node (lf 16175145161) (lf 1004399485067329574) (lf 16175145161) (lf 16175145161))) (node (node (lf 2080579607) (lf 3359103) (lf 7010528450110397169700) (lf 2080579607)) (node (lf 31339772796967) (lf 1080943083862753296) (lf 31339772796967) (lf 31339772796967)) (node (lf 132505178579089) (lf 7379562420672666271798) (lf 132505178579089) (lf 132505178579089)) (node (lf 131957436235982) (lf 1044957721847988286) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 303139) (lf 10939121704) (lf 8560081977201117233194) (lf 303139)) (node (lf 35738356244527) (lf 8264916051025648255006) (lf 35738356244527) (lf 35738356244527)) (node (lf 1777865) (lf 8855446071655795523656) (lf 1777865) (lf 1777865)) (node (lf 2023667) (lf 7231889363602151653384) (lf 2023667) (lf 2023667))))) (node (node (node (node (lf 1138823) (lf 8389615675) (lf 1044909887320457224) (lf 1138823)) (node (lf 56628540153895) (lf 927848737165393964) (lf 8560118009296671146032) (lf 56628540153895)) (node (lf 106115691405471) (lf 9297996769550045495326) (lf 106115691405471) (lf 106115691405471)) (node (lf 1826971) (lf 1135020364251758670) (lf 1826971) (lf 1826971))) (node (node (lf 900803498022609028) (lf 3522847) (lf 101164599672846) (lf 900803498022609028)) (node (lf 33538393350157) (lf 918844288233209928) (lf 33538393350157) (lf 33538393350157)) (node (lf 99135754527527676485877768) (lf 1008918473160097832) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7852597349) (lf 1071979316391034894) (lf 7852597349) (lf 7852597349))) (node (node (lf 44533509398537) (lf 3391829) (lf 97868346441776) (lf 44533509398537)) (node (lf 91882494649641645491191848) (lf 900799095143514128) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 114912858300559) (lf 837769590141796398) (lf 114912858300559) (lf 114912858300559)) (node (lf 62129722466349) (lf 1062972119015325738) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 10330573028832560971784) (lf 954852740864573456) (lf 1044925280483246116) (lf 10330573028832560971784)) (node (lf 35737953558553) (lf 9297933715856727310360) (lf 35737953558553) (lf 35737953558553)) (node (lf 102762974726248130400632852) (lf 864793391492759610) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129454063665) (lf 6272532570977943535624) (lf 62129454063665) (lf 62129454063665)))) (node (node (node (lf 2483134469) (lf 139104664527069) (lf 90169349013516) (lf 2483134469)) (node (lf 31339370061863) (lf 112163272884270) (lf 828760191998033970) (lf 31339370061863)) (node (lf 4362575929) (lf 954849990877544478) (lf 4362575929) (lf 4362575929)) (node (lf 16980386013) (lf 1004393985495842824) (lf 16980386013) (lf 16980386013))) (node (node (lf 7453250302387237781643) (lf 3260715) (lf 8781478919489890746382) (lf 7453250302387237781643)) (node (lf 130303739076749) (lf 1080977173353726030) (lf 130303739076749) (lf 130303739076749)) (node (lf 7969930299079227113608) (lf 131949851967528) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16443547845) (lf 14966669354) (lf 16443547845) (lf 16443547845))) (node (node (lf 936828446616682632) (lf 3539297) (lf 129754720993336) (lf 936828446616682632)) (node (lf 63225878470707) (lf 7822284257551779889168) (lf 63225878470707) (lf 63225878470707)) (node (lf 62127843434569) (lf 1080969471201902638) (lf 62127843434569) (lf 62127843434569)) (node (lf 139104396091597) (lf 1004403883919212594) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1532059) (lf 927848735823216664) (lf 801731997163995174) (lf 1532059)) (node (lf 34638710399027) (lf 8855301930079440338968) (lf 34638710399027) (lf 34638710399027)) (node (lf 1827033) (lf 9298059838636526469184) (lf 1827033) (lf 1827033)) (node (lf 1085497268139327664) (lf 114358336749576) (lf 1085497268139327664) (lf 1085497268139327664)))) (node (node (node (lf 1006706695) (lf 8389533793) (lf 7010501415318493364236) (lf 1006706695)) (node (lf 89462576903014139050622984) (lf 927848737836482614) (lf 1044942872669356092) (lf 89462576903014139050622984)) (node (lf 46734412128261) (lf 112155286683688) (lf 46734412128261) (lf 46734412128261)) (node (lf 1843297) (lf 14966423564) (lf 1843297) (lf 1843297))) (node (node (lf 13758472325) (lf 3424567) (lf 792714902304587796) (lf 13758472325)) (node (lf 34637770743847) (lf 131954482593904) (lf 34637770743847) (lf 34637770743847)) (node (lf 44535388872717) (lf 8264979109117012951084) (lf 44535388872717) (lf 44535388872717)) (node (lf 15503777959) (lf 1004399484933111844) (lf 15503777959) (lf 15503777959))) (node (node (lf 10268876947) (lf 3342703) (lf 134154378182736) (lf 10268876947)) (node (lf 16443138213) (lf 8265069165716397735952) (lf 16443138213) (lf 16443138213)) (node (lf 114912858317001) (lf 1135023662652096558) (lf 114912858317001) (lf 114912858317001)) (node (lf 62129856700463) (lf 116012436029500) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 10551960965571011592206) (lf 918841536971112478) (lf 8707718977986822127654) (lf 10551960965571011592206)) (node (lf 1126004372998013082) (lf 86864505929758) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 5973385289) (lf 1008911878103760960) (lf 5973385289) (lf 5973385289)) (node (lf 16980549875) (lf 6789149491433807593480) (lf 16980549875) (lf 16980549875)))) (node (node (node (lf 40133852274697) (lf 3375377) (lf 828739301277106188) (lf 40133852274697)) (node (lf 8633913990596238000266) (lf 1135009371618508858) (lf 8560226103384309628990) (lf 8633913990596238000266)) (node (lf 5302198343) (lf 102263037575208) (lf 5302198343) (lf 5302198343)) (node (lf 1990885) (lf 1071979316256817164) (lf 1990885) (lf 1990885))) (node (node (lf 711647915559436422) (lf 3260741) (lf 96768163708966) (lf 711647915559436422)) (node (lf 26941189333009) (lf 864770297587630096) (lf 26941189333009) (lf 26941189333009)) (node (lf 130306960629901) (lf 8265060173910305767468) (lf 130306960629901) (lf 130306960629901)) (node (lf 7315742763) (lf 122606687060006) (lf 7315742763) (lf 7315742763))) (node (node (lf 10671562903) (lf 3473791) (lf 6789194542823244169252) (lf 10671562903)) (node (lf 93696104730989123407855654) (lf 7379409281792660979736) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 132506252353681) (lf 8855301946572114755638) (lf 132506252353681) (lf 132506252353681)) (node (lf 7584211053) (lf 1004417079266902084) (lf 7584211053) (lf 7584211053))) (node (node (lf 1351843) (lf 123156241842216) (lf 8560118005998136262698) (lf 1351843)) (node (lf 35738356211743) (lf 819741997224280094) (lf 35738356211743) (lf 35738356211743)) (node (lf 761883) (lf 8265069198701746569292) (lf 761883) (lf 761883)) (node (lf 16577781943) (lf 7010555456314998652936) (lf 16577781943) (lf 16577781943)))))) (node (node (node (node (node (lf 90117) (lf 16443580601) (lf 9002803816279254106120) (lf 90117)) (node (lf 10773096719422698307588) (lf 138551552344104) (lf 936842186350624810) (lf 10773096719422698307588)) (node (lf 34638576148527) (lf 1080950779504082974) (lf 34638576148527) (lf 34638576148527)) (node (lf 1007691) (lf 9298113888429124780108) (lf 1007691) (lf 1007691))) (node (node (lf 79791760605869320014209030) (lf 3375385) (lf 1044912086343712780) (lf 79791760605869320014209030)) (node (lf 26941055131661) (lf 918841539252813888) (lf 26941055131661) (lf 26941055131661)) (node (lf 15503843527) (lf 1008911876090232872) (lf 15503843527) (lf 15503843527)) (node (lf 1892547) (lf 1004396184921784334) (lf 1892547) (lf 1892547))) (node (node (lf 927828394254614662) (lf 3408201) (lf 130853024677926) (lf 927828394254614662)) (node (lf 35737416605737) (lf 1080943082922639376) (lf 35737416605737) (lf 35737416605737)) (node (lf 8707854107422429315212) (lf 927836089694666796) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906726059) (lf 1044957720237375526) (lf 15906726059) (lf 15906726059))) (node (node (lf 10671546503) (lf 878285499884830736) (lf 8707655926492527198244) (lf 10671546503)) (node (lf 105015777091751) (lf 837753097467265048) (lf 105015777091751) (lf 105015777091751)) (node (lf 8855446076609906933904) (lf 8855355989767643299894) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 62129856913457) (lf 1071979320820219984) (lf 62129856913457) (lf 62129856913457)))) (node (node (node (lf 1335435) (lf 16846315707) (lf 7674701293364533772296) (lf 1335435)) (node (lf 88859811120685952352403462) (lf 1135001675037114412) (lf 1044931877553012784) (lf 88859811120685952352403462)) (node (lf 864796144299327646) (lf 864777998329970718) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1663131) (lf 1080980467258097748) (lf 1663131) (lf 1663131))) (node (node (lf 2885902347) (lf 3309861) (lf 738668408241160206) (lf 2885902347)) (node (lf 59926403915789) (lf 1135017070347386952) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912455614601) (lf 1080977167783411752) (lf 114912455614601) (lf 114912455614601)) (node (lf 7315693605) (lf 116008409333780) (lf 7315693605) (lf 7315693605))) (node (node (lf 10035389090457605734408) (lf 3490135) (lf 114361021104176) (lf 10035389090457605734408)) (node (lf 106114751766673) (lf 1134986279256440848) (lf 106114751766673) (lf 106114751766673)) (node (lf 8781650092566125297862) (lf 1135007169977434158) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 110016824881924623630434348) (lf 116010288382000) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 972861642219094152) (lf 1134996725959720976) (lf 8560226089090658467876) (lf 972861642219094152)) (node (lf 12953526455) (lf 1134990677302951960) (lf 12953526455) (lf 12953526455)) (node (lf 9002984002601856041108) (lf 8855446063959214129210) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 132507192074449) (lf 8781289765007005958152) (lf 132507192074449) (lf 132507192074449)))) (node (node (node (lf 9463472261) (lf 1139548161054703836) (lf 101164465455116) (lf 9463472261)) (node (lf 57727112241161) (lf 131952334995502) (lf 1062950674377441336) (lf 57727112241161)) (node (lf 12953567416) (lf 1080950780444147742) (lf 12953567416) (lf 12953567416)) (node (lf 16980353229) (lf 1004403881100640264) (lf 16980353229) (lf 16980353229))) (node (node (lf 9887797121270128132100) (lf 3178801) (lf 1062927584633257998) (lf 9887797121270128132100)) (node (lf 1062946280693858444) (lf 1135023667417153620) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 5302231115) (lf 954857684640055340) (lf 5302231115) (lf 5302231115)) (node (lf 7047274535) (lf 1826876) (lf 7047274535) (lf 7047274535))) (node (node (lf 1204243) (lf 3260777) (lf 13959299132) (lf 1204243)) (node (lf 12550856883) (lf 7527172381168909221904) (lf 12550856883) (lf 12550856883)) (node (lf 53331750395977) (lf 1080973869248479278) (lf 53331750395977) (lf 53331750395977)) (node (lf 130307497500845) (lf 116010825252920) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 12550627467) (lf 1134996726496591896) (lf 8707691956389057855526) (lf 12550627467)) (node (lf 32439015923739) (lf 8265060162915189489688) (lf 32439015923739) (lf 32439015923739)) (node (lf 2023635) (lf 9298077853035035983936) (lf 2023635) (lf 2023635)) (node (lf 16577880243) (lf 6125057697579801018376) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 10134560903) (lf 3252619) (lf 747674507984289804) (lf 10134560903)) (node (lf 58827831877675) (lf 1135014320695902262) (lf 1071971067906097212) (lf 58827831877675)) (node (lf 112713432342661) (lf 138546786975784) (lf 112713432342661) (lf 112713432342661)) (node (lf 123709958095056) (lf 950356287794053132) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 43432789811215) (lf 3277113) (lf 91270471270436) (lf 43432789811215)) (node (lf 61026049810447) (lf 7526956208386795044880) (lf 61026049810447) (lf 61026049810447)) (node (lf 100344827939109294114947084) (lf 7527136367765052981292) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 108807456308923179341512744) (lf 1004407181514620964) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 14295441557) (lf 3277173) (lf 7674593222366639472676) (lf 14295441557)) (node (lf 16443023509) (lf 8855391997673941401616) (lf 16443023509) (lf 16443023509)) (node (lf 114912858284177) (lf 131949851967534) (lf 114912858284177) (lf 114912858284177)) (node (lf 110621361578709332567638062) (lf 129757338239036) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 105014032031887) (lf 1080971123556745246) (lf 8781587019075087368230) (lf 105014032031887)) (node (lf 68723839311917) (lf 927828389891735582) (lf 68723839311917) (lf 68723839311917)) (node (lf 15101272277) (lf 8265060189303468556360) (lf 15101272277) (lf 15101272277)) (node (lf 2007269) (lf 8560036922513145774088) (lf 2007269) (lf 2007269))))) (node (node (node (node (lf 155659) (lf 135256306679992) (lf 8560117987306438590472) (lf 155659)) (node (lf 10773348923200854310916) (lf 819749701120606252) (lf 8707718980185845383210) (lf 10773348923200854310916)) (node (lf 69823216705583) (lf 7084369466302363254814) (lf 69823216705583) (lf 69823216705583)) (node (lf 1827037) (lf 1008918475173527628) (lf 1827037) (lf 1827037))) (node (node (lf 84122371432581) (lf 3490073) (lf 8707718963693170966540) (lf 84122371432581)) (node (lf 59926403964965) (lf 1008913531800387648) (lf 59926403964965) (lf 59926403964965)) (node (lf 44535120453641) (lf 918844280247222312) (lf 44535120453641) (lf 44535120453641)) (node (lf 1925283) (lf 116008006680590) (lf 1925283) (lf 1925283))) (node (node (lf 44531361898509) (lf 3359055) (lf 11408998442) (lf 44531361898509)) (node (lf 62126769446957) (lf 8264916043329066860560) (lf 62126769446957) (lf 62126769446957)) (node (lf 61028197556295) (lf 954857687458938924) (lf 61028197556295) (lf 61028197556295)) (node (lf 16846250155) (lf 1004399485335765034) (lf 16846250155) (lf 16846250155))) (node (node (lf 31337759301641) (lf 878301992559493136) (lf 7674674287159932289060) (lf 31337759301641)) (node (lf 135802505322663) (lf 1080947480969150488) (lf 135802505322663) (lf 135802505322663)) (node (lf 1728707) (lf 9298167919530025418806) (lf 1728707) (lf 1728707)) (node (lf 7584194665) (lf 1071986468652433516) (lf 7584194665) (lf 7584194665)))) (node (node (node (lf 7158066364012550996100) (lf 8389615677) (lf 8707745983091911983112) (lf 7158066364012550996100)) (node (lf 126455045701766) (lf 107214597963822) (lf 7674701315354766327856) (lf 126455045701766)) (node (lf 1581121) (lf 7822338308443889827870) (lf 1581121) (lf 1581121)) (node (lf 6510321741) (lf 1135030259856408672) (lf 6510321741) (lf 6510321741))) (node (node (lf 11476770955) (lf 3227943) (lf 765690006005432334) (lf 11476770955)) (node (lf 130304007577771) (lf 954875284275494988) (lf 130304007577771) (lf 130304007577771)) (node (lf 128107668906181) (lf 1080980466318344232) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906709733) (lf 1004417076045676564) (lf 15906709733) (lf 15906709733))) (node (node (lf 97316511015049) (lf 3318163) (lf 11945869362) (lf 97316511015049)) (node (lf 105564995944592) (lf 9297978747454954586128) (lf 105564995944592) (lf 105564995944592)) (node (lf 8781650092016033906830) (lf 1008908577555300398) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507057873069) (lf 1004410480854859824) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 972878684850651272) (lf 878288798956634136) (lf 6494019617145101828134) (lf 972878684850651272)) (node (lf 12953526455) (lf 7084387477402337886232) (lf 12953526455) (lf 12953526455)) (node (lf 729111) (lf 1080966173606936634) (lf 729111) (lf 729111)) (node (lf 132507057856689) (lf 93467615510536) (lf 132507057856689) (lf 132507057856689)))) (node (node (node (lf 10000375941) (lf 115457101795695841518534718) (lf 129751768203276) (lf 10000375941)) (node (lf 31338833158153) (lf 10939777070) (lf 882809985133166652) (lf 31338833158153)) (node (lf 565315) (lf 1080958476085461032) (lf 565315) (lf 565315)) (node (lf 794719) (lf 1004417075240370184) (lf 794719) (lf 794719))) (node (node (lf 13758472331) (lf 3326257) (lf 7674728318260832927758) (lf 13758472331)) (node (lf 61026184060971) (lf 1080987068958376032) (lf 61026184060971) (lf 61026184060971)) (node (lf 13758980235) (lf 94566456082476) (lf 13758980235) (lf 13758980235)) (node (lf 16577798375) (lf 15839420524) (lf 16577798375) (lf 16577798375))) (node (node (lf 7748434236364146507923) (lf 3195245) (lf 16375513148) (lf 7748434236364146507923)) (node (lf 16308986035) (lf 9298059812248247402512) (lf 16308986035) (lf 16308986035)) (node (lf 53331750395921) (lf 1135019264605519918) (lf 53331750395921) (lf 53331750395921)) (node (lf 8855504637150434525356) (lf 1044957721445335096) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 120956615032972) (lf 107212987285534) (lf 882796790993616934) (lf 120956615032972)) (node (lf 105015911211163) (lf 9298113859841822457880) (lf 105015911211163) (lf 105015911211163)) (node (lf 1826967) (lf 927847084810944576) (lf 1826967) (lf 1826967)) (node (lf 1675407238955417700) (lf 738665109706276872) (lf 1675407238955417700) (lf 1675407238955417700)))) (node (node (node (lf 11208351879) (lf 3547567) (lf 7674611223571009454092) (lf 11208351879)) (node (lf 90068884532266470469812234) (lf 878307492936286266) (lf 1099005860212703292) (lf 90068884532266470469812234)) (node (lf 117111747289221) (lf 1008906378532012072) (lf 117111747289221) (lf 117111747289221)) (node (lf 942181) (lf 122604942229516) (lf 942181) (lf 942181))) (node (node (lf 87420906365067) (lf 3277117) (lf 11006345252) (lf 87420906365067)) (node (lf 61027123585039) (lf 684626316653428752) (lf 61027123585039) (lf 61027123585039)) (node (lf 130305886871693) (lf 9298023798844391161900) (lf 130305886871693) (lf 130305886871693)) (node (lf 15638257865) (lf 1062972118612672548) (lf 15638257865) (lf 15638257865))) (node (node (lf 1745045) (lf 3187075) (lf 6494019616045590200356) (lf 1745045)) (node (lf 134152365310100) (lf 9298167898639304491024) (lf 134152365310100) (lf 134152365310100)) (node (lf 132505178579145) (lf 8855274924974350483510) (lf 132505178579145) (lf 132505178579145)) (node (lf 1080995317913796814) (lf 134155384815676) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 999903581552459918) (lf 107212987940894) (lf 7010555475006696325162) (lf 999903581552459918)) (node (lf 1423205656265465900) (lf 774706000413687838) (lf 1423205656265465900) (lf 1423205656265465900)) (node (lf 15101272265) (lf 8265069196502723313736) (lf 15101272265) (lf 15101272265)) (node (lf 2023543) (lf 6789167505832317108232) (lf 2023543) (lf 2023543))))) (node (node (node (node (lf 1204357) (lf 134155989614776) (lf 855758700152324104) (lf 1204357)) (node (lf 1368103) (lf 878307491996762156) (lf 828759092486406192) (lf 1368103)) (node (lf 69823216672799) (lf 7084387480700872769566) (lf 69823216672799) (lf 69823216672799)) (node (lf 1810587) (lf 8855446074954330406990) (lf 1810587) (lf 1810587))) (node (node (lf 900799099506311300) (lf 3440927) (lf 91268994875406) (lf 900799099506311300)) (node (lf 33538393350181) (lf 1135014321366990912) (lf 33538393350181) (lf 33538393350181)) (node (lf 57729796874249) (lf 1135017065582231592) (lf 57729796874249) (lf 57729796874249)) (node (lf 8929278100447367282850) (lf 1004417075643023374) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 26939175837705) (lf 3539279) (lf 129753781469226) (lf 26939175837705)) (node (lf 62125695639569) (lf 819734300642885648) (lf 62125695639569) (lf 62125695639569)) (node (lf 100949364644900102929432590) (lf 9298239971626505338924) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 68726792478765) (lf 1004410480452206634) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 10330573028832560988180) (lf 900827137522073616) (lf 855774093315112996) (lf 10330573028832560988180)) (node (lf 9076626847213796245654) (lf 7822194189957278826520) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 64327135043605) (lf 1135007170112225334) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129722499121) (lf 6789032397843495747592) (lf 62129722499121) (lf 62129722499121)))) (node (node (node (lf 2483101701) (lf 8389369917) (lf 78074720927756) (lf 2483101701)) (node (lf 31338833174565) (lf 107215269134382) (lf 8707800048277673082928) (lf 31338833174565)) (node (lf 35738356228145) (lf 9298086841542593069086) (lf 35738356228145) (lf 35738356228145)) (node (lf 8389369933) (lf 1004384089891045384) (lf 8389369933) (lf 8389369933))) (node (node (lf 13624270987) (lf 3162411) (lf 8781451897892126474254) (lf 13624270987)) (node (lf 97318390243469) (lf 112163273293900) (lf 97318390243469) (lf 97318390243469)) (node (lf 128107132035209) (lf 1135030259721961512) (lf 128107132035209) (lf 128107132035209)) (node (lf 16443613413) (lf 14966620196) (lf 16443613413) (lf 16443613413))) (node (node (lf 114910844559501) (lf 3473761) (lf 104465953177656) (lf 114910844559501)) (node (lf 1080969475564863632) (lf 837748703984304144) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 62127843434573) (lf 900825483422728238) (lf 62127843434573) (lf 62127843434573)) (node (lf 139104396091621) (lf 1062972119417978928) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1302683) (lf 878304192119652376) (lf 792724797909237798) (lf 1302683)) (node (lf 1515673) (lf 837753102030815256) (lf 1515673) (lf 1515673)) (node (lf 974871) (lf 7822320312737077985344) (lf 974871) (lf 974871)) (node (lf 1085498367919587504) (lf 9127297032) (lf 1085498367919587504) (lf 1085498367919587504)))) (node (node (node (lf 13221666949) (lf 8523751521) (lf 6272631652368769122316) (lf 13221666949)) (node (lf 57728186064937) (lf 878307492667850806) (lf 1071961172301299772) (lf 57728186064937)) (node (lf 1613893) (lf 102258474074152) (lf 1613893) (lf 1613893)) (node (lf 1843423) (lf 1099000913752653832) (lf 1843423) (lf 1843423))) (node (node (lf 13758505101) (lf 3309875) (lf 129752305074196) (lf 13758505101)) (node (lf 34637904994319) (lf 123158389571680) (lf 34637904994319) (lf 34637904994319)) (node (lf 1679437) (lf 9297978762848117375020) (lf 1679437) (lf 1679437)) (node (lf 16040911047) (lf 1004393987374891044) (lf 16040911047) (lf 16040911047))) (node (node (lf 1243039678052057092) (lf 3342701) (lf 130854635290686) (lf 1243039678052057092)) (node (lf 12416606357) (lf 8855355968876922372112) (lf 12416606357) (lf 12416606357)) (node (lf 62127843385361) (lf 1135020364117164078) (lf 62127843385361) (lf 62127843385361)) (node (lf 1957999) (lf 122608297689148) (lf 1957999) (lf 1957999))) (node (node (lf 14765162636) (lf 864780749256523806) (lf 1071947978161750054) (lf 14765162636)) (node (lf 855786745484361882) (lf 9298239960631389061144) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 9076798002143725928598) (lf 954868682575216704) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16980549875) (lf 8781388844198808289288) (lf 16980549875) (lf 16980549875)))) (node (node (node (lf 7305658333200028598407) (lf 3293453) (lf 7010555458514021908492) (lf 7305658333200028598407)) (node (lf 837764100167843978) (lf 954870335869190202) (lf 7674728344649111994430) (lf 837764100167843978)) (node (lf 8412670170696942895236) (lf 900822184887795752) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 106994141370981130044981282) (lf 1004417075508805644) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 113810124972175) (lf 3178821) (lf 127554355527716) (lf 113810124972175)) (node (lf 35737416622125) (lf 9297870661063897497616) (lf 35737416622125) (lf 35737416622125)) (node (lf 130306155323533) (lf 8855337969871575646252) (lf 130306155323533) (lf 130306155323533)) (node (lf 1080992019110461640) (lf 1004400584578973734) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 3691192343) (lf 3383707) (lf 7674611236765148987428) (lf 3691192343)) (node (lf 34638441930791) (lf 1134986279391297552) (lf 34638441930791) (lf 34638441930791)) (node (lf 132506252353737) (lf 7527136373262611120182) (lf 132506252353737) (lf 132506252353737)) (node (lf 131407344877774) (lf 1062972120357503038) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 319523) (lf 13086605352) (lf 8707655929791062081578) (lf 319523)) (node (lf 35738356244511) (lf 8855211861385427648542) (lf 35738356244511) (lf 35738356244511)) (node (lf 14564270233) (lf 9298167929425630068808) (lf 14564270233) (lf 14564270233)) (node (lf 2023655) (lf 8707628889501600137224) (lf 2023655) (lf 2023655))))) (node (node (node (node (lf 1204359) (lf 8523833403) (lf 1062924286098374664) (lf 1204359)) (node (lf 88858040197222780681601030) (lf 954857689941966892) (lf 8707691961886615994416) (lf 88858040197222780681601030)) (node (lf 106115691372703) (lf 837756400565698590) (lf 106115691372703) (lf 106115691372703)) (node (lf 1728715) (lf 8855446078252865290324) (lf 1728715) (lf 1728715))) (node (node (lf 1138699) (lf 3178789) (lf 9529950222) (lf 1138699)) (node (lf 59927477755949) (lf 927851487487967304) (lf 59927477755949) (lf 59927477755949)) (node (lf 99135754527527676485861384) (lf 1080976068271767592) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7047258181) (lf 1004393986301149204) (lf 7047258181) (lf 7047258181))) (node (node (lf 10035244958226898321416) (lf 3539285) (lf 101166881374256) (lf 10035244958226898321416)) (node (lf 91882494582086001678942224) (lf 918813493921431568) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 131405666967751) (lf 864791188308672558) (lf 131405666967751) (lf 131405666967751)) (node (lf 68726792233005) (lf 1071979318270083114) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 101715094462601) (lf 954870333050617872) (lf 1062939679261163556) (lf 101715094462601)) (node (lf 31339772715033) (lf 774702707247513624) (lf 31339772715033) (lf 31339772715033)) (node (lf 134704470204565) (lf 8265042167208377647162) (lf 134704470204565) (lf 134704470204565)) (node (lf 7583965233) (lf 6493893499862860808200) (lf 7583965233) (lf 7583965233)))) (node (node (node (lf 4630618117) (lf 1139548161054703836) (lf 91268860657676) (lf 4630618117)) (node (lf 26940786663433) (lf 116559171977262) (lf 855785088431390776) (lf 26940786663433)) (node (lf 4362575921) (lf 8855446048566051340318) (lf 4362575921) (lf 4362575921)) (node (lf 1843421) (lf 1004396184519131144) (lf 1843421) (lf 1843421))) (node (node (lf 1155085) (lf 3309867) (lf 855761998687207438) (lf 1155085)) (node (lf 792728653582860428) (lf 1135020368882270286) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8560226109437932765320) (lf 138546921832488) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16443547813) (lf 14966718512) (lf 16443547813) (lf 16443547813))) (node (node (lf 7674638247921714299016) (lf 3309923) (lf 130854232637496) (lf 7674638247921714299016)) (node (lf 11289668611578869858322) (lf 8265006115321614434320) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 44535523123217) (lf 1135012667535654958) (lf 44535523123217) (lf 44535523123217)) (node (lf 139104396091565) (lf 1004407182454145074) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10671579283) (lf 954870333587488792) (lf 828753594928267302) (lf 10671579283)) (node (lf 34638710399019) (lf 9298023787849274884120) (lf 34638710399019) (lf 34638710399019)) (node (lf 1777863) (lf 900825487046672448) (lf 1777863) (lf 1777863)) (node (lf 1990771) (lf 127552476479496) (lf 1990771) (lf 1990771)))) (node (node (node (lf 2617319431) (lf 8389533761) (lf 7674584201973245181964) (lf 2617319431)) (node (lf 89464347826477860678582280) (lf 1008906383028650038) (lf 1062957271447273532) (lf 89464347826477860678582280)) (node (lf 97926681079912863791333380) (lf 113254932529192) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 12986944728738600517712) (lf 950349690724188172) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 13758734477) (lf 3473719) (lf 855765297222090772) (lf 13758734477)) (node (lf 25841409253391) (lf 138549404876924) (lf 25841409253391) (lf 25841409253391)) (node (lf 59928820162573) (lf 8855274919476792344620) (lf 59928820162573) (lf 59928820162573)) (node (lf 9076870068535266164902) (lf 1004400584444756004) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1220755) (lf 3482023) (lf 6272640672762163413028) (lf 1220755)) (node (lf 16443138197) (lf 8855364976076177129488) (lf 16443138197) (lf 16443138197)) (node (lf 132505178595533) (lf 1080987063388209198) (lf 132505178595533) (lf 132505178595533)) (node (lf 69826438291503) (lf 122609505796156) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10551960982613777399830) (lf 927848736225869854) (lf 8781505954281794551846) (lf 10551960982613777399830)) (node (lf 1126002723126591642) (lf 819741997224230942) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 5973385241) (lf 9298239982621621616704) (lf 5973385241) (lf 5973385241)) (node (lf 16980549861) (lf 747672308961034248) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 40134926016521) (lf 3457297) (lf 8707691942095406694412) (lf 40134926016521)) (node (lf 1053944578863022218) (lf 1135014320964337722) (lf 8781713133058793504830) (lf 1053944578863022218)) (node (lf 98531217785703672605851654) (lf 900825483422728232) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1876163) (lf 1099000914021089292) (lf 1876163) (lf 1876163))) (node (node (lf 7600770206283894702214) (lf 3293509) (lf 101166210285606) (lf 7600770206283894702214)) (node (lf 62125695688745) (lf 900799095143464976) (lf 62125695688745) (lf 62125695688745)) (node (lf 8707854109071898132676) (lf 8855355984270085161004) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449960491) (lf 1004407181648838694) (lf 7449960491) (lf 7449960491))) (node (node (lf 10268893319) (lf 3506559) (lf 792723698397610020) (lf 10268893319)) (node (lf 93696104730989123407855638) (lf 8264852997332330070040) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8855446076609906966728) (lf 9298023804341949300790) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 62129856946257) (lf 1062972120760156228) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1368227) (lf 123158389325864) (lf 8707691958588081111082) (lf 1368227)) (node (lf 69823350956087) (lf 837756396002197534) (lf 69823350956087) (lf 69823350956087)) (node (lf 778315) (lf 8855365009061525962828) (lf 778315) (lf 778315)) (node (lf 16577896681) (lf 7231916385199915925512) (lf 16577896681) (lf 16577896681)))))) (node (node (node (node (node (lf 155653) (lf 16443449529) (lf 801715504489578504) (lf 155653)) (node (lf 10773348923201055662114) (lf 10939777064) (lf 1044928579018129450) (lf 10773348923201055662114)) (node (lf 34638576148511) (lf 1134993975837835294) (lf 34638576148511) (lf 34638576148511)) (node (lf 614427) (lf 954875279644983372) (lf 614427) (lf 614427))) (node (node (lf 79791760605869320014209028) (lf 3408153) (lf 1062926485121630220) (lf 79791760605869320014209028)) (node (lf 59926672416811) (lf 927848738507571264) (lf 59926672416811) (lf 59926672416811)) (node (lf 13893165191) (lf 1080969471201902632) (lf 13893165191) (lf 13893165191)) (node (lf 1892515) (lf 1004399483456716814) (lf 1892515) (lf 1892515))) (node (node (lf 1187857) (lf 3424585) (lf 96768432144426) (lf 1187857)) (node (lf 26941055115281) (lf 1134986279256391696) (lf 26941055115281) (lf 26941055115281)) (node (lf 8707854109071898083468) (lf 8265096202707324796972) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16846282987) (lf 1062972118746890278) (lf 16846282987) (lf 16846282987))) (node (node (lf 12282224791) (lf 878288798419763216) (lf 801730897652367396) (lf 12282224791)) (node (lf 101717107859607) (lf 864774695634141208) (lf 101717107859607) (lf 101717107859607)) (node (lf 8855446076609772716176) (lf 8855364996966898057270) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 7584211025) (lf 1062977070374420584) (lf 7584211025) (lf 7584211025)))) (node (node (node (lf 1597579) (lf 16846250171) (lf 8560145008904202862600) (lf 1597579)) (node (lf 127005875298439) (lf 1135014320024813612) (lf 1062946276330930224) (lf 127005875298439)) (node (lf 105565935583390) (lf 8265042151815214858270) (lf 105565935583390) (lf 105565935583390)) (node (lf 2056347) (lf 1135023662786642004) (lf 2056347) (lf 2056347))) (node (node (lf 5033517067) (lf 3326245) (lf 747675607495917582) (lf 5033517067)) (node (lf 59927477723149) (lf 109964250038344) (lf 59927477723149) (lf 59927477723149)) (node (lf 128106595147913) (lf 1135020364117164072) (lf 128106595147913) (lf 128106595147913)) (node (lf 7852564549) (lf 122605479100436) (lf 7852564549) (lf 7852564549))) (node (node (lf 79724190736521) (lf 3539287) (lf 127555160834096) (lf 79724190736521)) (node (lf 132504104607917) (lf 79173293293584) (lf 132504104607917) (lf 132504104607917)) (node (lf 8191291231262545068174) (lf 100064014286894) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 110016824868412175078228012) (lf 122607358148656) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 972878684850667668) (lf 1135014318145765392) (lf 8781587017975575740452) (lf 972878684850667668)) (node (lf 12416639129) (lf 83571339804696) (lf 12416639129) (lf 12416639129)) (node (lf 9003002017000365523092) (lf 9298167921729048674362) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507192074417) (lf 666607515668217864) (lf 132507192074417) (lf 132507192074417)))) (node (node (node (lf 10000343173) (lf 139104597410012) (lf 9395732492) (lf 10000343173)) (node (lf 31339370061861) (lf 131954482479150) (lf 1071957873766400056) (lf 31339370061861)) (node (lf 12953567408) (lf 1134993975972691998) (lf 12953567408) (lf 12953567408)) (node (lf 1810637) (lf 116007604027400) (lf 1810637) (lf 1810637))) (node (node (lf 9887797121270329483268) (lf 3211569) (lf 1071934784022216718) (lf 9887797121270329483268)) (node (lf 26941189349415) (lf 116559172321364) (lf 26941189349415) (lf 26941189349415)) (node (lf 7181279307) (lf 1008900880973807660) (lf 7181279307) (lf 7181279307)) (node (lf 7449927751) (lf 14966833214) (lf 7449927751) (lf 7449927751))) (node (node (lf 3422724115) (lf 3309929) (lf 15570108476) (lf 3422724115)) (node (lf 12282388627) (lf 7600959357463881646096) (lf 12282388627) (lf 12282388627)) (node (lf 62127843418185) (lf 927853678659469358) (lf 62127843418185) (lf 62127843418185)) (node (lf 139104127393965) (lf 122607895019576) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10403094669) (lf 1135014318682636312) (lf 8781478932684030279718) (lf 10403094669)) (node (lf 94905178124558541550600218) (lf 8855355973274968883224) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1728663) (lf 918839885556187200) (lf 1728663) (lf 1728663)) (node (lf 16846315699) (lf 6272631650169745866760) (lf 16846315699) (lf 16846315699)))) (node (node (node (lf 11208302727) (lf 3293443) (lf 6494019602851450667020) (lf 11208302727)) (node (lf 90067113590792198824411146) (lf 100066497904694) (lf 1098992666072973372) (lf 90067113590792198824411146)) (node (lf 125908377215173) (lf 8456093736) (lf 125908377215173) (lf 125908377215173)) (node (lf 123709958062288) (lf 1004399483322499084) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 43433863553039) (lf 3391803) (lf 93469494558756) (lf 43433863553039)) (node (lf 34637770711055) (lf 8264825971336519286800) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912724082885) (lf 7822284272944942678060) (lf 114912724082885) (lf 114912724082885)) (node (lf 13282160193960348811304) (lf 950373881590972452) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 14295441557) (lf 3309941) (lf 8560036937906308562980) (lf 14295441557)) (node (lf 101167016476820) (lf 9298113855443775946768) (lf 101167016476820) (lf 101167016476820)) (node (lf 132506252353743) (lf 138546921832494) (lf 132506252353743) (lf 132506252353743)) (node (lf 110621361578709332299202606) (lf 130856044576828) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 105014031999119) (lf 1134996726899245086) (lf 8781695105466144456742) (lf 105014031999119)) (node (lf 1423172670715281452) (lf 1008893184392364062) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 14564368585) (lf 8855355999663247949896) (lf 14564368585) (lf 14564368585)) (node (lf 2007253) (lf 8707610875103090622472) (lf 2007253) (lf 2007253))))) (node (node (node (node (lf 77978150488493595035746308) (lf 135256306548920) (lf 8707691939896383438856) (lf 77978150488493595035746308)) (node (lf 11611185285) (lf 837764099630121004) (lf 8707800044979138199594) (lf 11611185285)) (node (lf 69823216705567) (lf 8264961087021922041886) (lf 69823216705567) (lf 69823216705567)) (node (lf 1810643) (lf 9298239989218691383372) (lf 1810643) (lf 1810643))) (node (node (lf 110511187435657) (lf 3522841) (lf 8707908114877520871436) (lf 110511187435657)) (node (lf 33538124898317) (lf 1080969474624847936) (lf 33538124898317) (lf 33538124898317)) (node (lf 57729796874309) (lf 927851479636181032) (lf 57729796874309) (lf 57729796874309)) (node (lf 1990851) (lf 122605076447246) (lf 1990851) (lf 1990851))) (node (node (lf 26939175854089) (lf 3408207) (lf 107763548586026) (lf 26939175854089)) (node (lf 62125695672337) (lf 8855211853688846254096) (lf 62125695672337) (lf 62125695672337)) (node (lf 100949364644900102929465414) (lf 8855446056262632734764) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15772246187) (lf 1004403883382341674) (lf 15772246187) (lf 15772246187))) (node (node (lf 31337759285257) (lf 878304191582781456) (lf 8560118002699601379364) (lf 31337759285257)) (node (lf 7010591510958326464662) (lf 1134990677302902808) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1990867) (lf 1008906380545622070) (lf 1990867) (lf 1990867)) (node (lf 62129722695729) (lf 1099008066416705644) (lf 62129722695729) (lf 62129722695729)))) (node (node (node (lf 1089541) (lf 8389566573) (lf 8781532959386884407304) (lf 1089541)) (node (lf 1035927981061849222) (lf 102265520603182) (lf 8781505959779352690736) (lf 1035927981061849222)) (node (lf 35738356260921) (lf 8265060166213724373022) (lf 35738356260921) (lf 35738356260921)) (node (lf 8389402717) (lf 1135039055949430896) (lf 8389402717) (lf 8389402717))) (node (node (lf 13624254603) (lf 3309863) (lf 792711603769704462) (lf 13624254603)) (node (lf 95119232770189) (lf 1008918479804039244) (lf 95119232770189) (lf 95119232770189)) (node (lf 128106595131529) (lf 1135023662652096552) (lf 128106595131529) (lf 128106595131529)) (node (lf 16443580645) (lf 1044957719029415956) (lf 16443580645) (lf 16443580645))) (node (node (lf 114908697059465) (lf 3375457) (lf 104465550524466) (lf 114908697059465)) (node (lf 131954281685164) (lf 819734305474789392) (lf 131954281685164) (lf 131954281685164)) (node (lf 1712209) (lf 1080966172666970158) (lf 1712209) (lf 1712209)) (node (lf 139104127639757) (lf 1004417077924724784) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1269787) (lf 89620398587928) (lf 6789167522324991524902) (lf 1269787)) (node (lf 12416639129) (lf 8264979098121896673304) (lf 12416639129) (lf 12416639129)) (node (lf 680007) (lf 1135009369135480890) (lf 680007) (lf 680007)) (node (lf 132507057660081) (lf 96766150443016) (lf 132507057660081) (lf 132507057660081)))) (node (node (node (lf 11074117765) (lf 8523849841) (lf 130851279847436) (lf 11074117765)) (node (lf 57728185999397) (lf 13087260718) (lf 936853181466918972) (lf 57728185999397)) (node (lf 1614019) (lf 1135001672419213352) (lf 1614019) (lf 1614019)) (node (lf 778319) (lf 1044957718224109576) (lf 778319) (lf 778319))) (node (node (lf 9731940485) (lf 3162419) (lf 8781587005880947834894) (lf 9731940485)) (node (lf 34637904994343) (lf 1135030262339436640) (lf 34637904994343) (lf 34637904994343)) (node (lf 15772278987) (lf 7084369473998944649260) (lf 15772278987) (lf 15772278987)) (node (lf 15638257863) (lf 15839518828) (lf 15638257863) (lf 15638257863))) (node (node (lf 1220629) (lf 3244397) (lf 107764890763326) (lf 1220629)) (node (lf 133603213631667) (lf 900799098767605776) (lf 133603213631667) (lf 133603213631667)) (node (lf 62127843418129) (lf 112158642372654) (lf 62127843418129) (lf 62127843418129)) (node (lf 9298240007368015970476) (lf 1062972119954849848) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 14765211796) (lf 819744752982736926) (lf 936839987327369254) (lf 14765211796)) (node (lf 138001528610987) (lf 8855446045267516456984) (lf 138001528610987) (lf 138001528610987)) (node (lf 2023623) (lf 8265096213702441074752) (lf 2023623) (lf 2023623)) (node (lf 1675403390463279188) (lf 7010501413119470108680) (lf 1675403390463279188) (lf 1675403390463279188)))) (node (node (node (lf 13355835527) (lf 3293449) (lf 8707628891700623392780) (lf 13355835527)) (node (lf 102815948431499) (lf 900827140340645946) (lf 1071986461069115452) (lf 102815948431499)) (node (lf 8412670172896167502018) (lf 1080963973643681832) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 876647) (lf 950363984375562252) (lf 876647) (lf 876647))) (node (node (lf 113809185431691) (lf 3309885) (lf 104464611000356) (lf 113809185431691)) (node (lf 91277957943850287122137102) (lf 6862900443329807499280) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 130306155323589) (lf 864785694911365164) (lf 130306155323589) (lf 130306155323589)) (node (lf 16175145189) (lf 1071979317867429924) (lf 16175145189) (lf 16175145189))) (node (node (lf 14295408773) (lf 3219847) (lf 6789167521225479897124) (lf 14295408773)) (node (lf 134152767963284) (lf 1008885489824694288) (lf 134152767963284) (lf 134152767963284)) (node (lf 132506252353741) (lf 9297996782744185028662) (lf 132506252353741) (lf 132506252353741)) (node (lf 131957436268774) (lf 1004410481794383934) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 999903581552427150) (lf 94568939094056) (lf 7231916403891613597738) (lf 999903581552427150)) (node (lf 1564735) (lf 6715389548831227346974) (lf 1564735) (lf 1564735)) (node (lf 1843417) (lf 8855365006862502707272) (lf 1843417) (lf 1843417)) (node (lf 7986896951) (lf 765686707470549000) (lf 7986896951) (lf 7986896951))))) (node (node (node (node (lf 1335429) (lf 2056315) (lf 882780298319200264) (lf 1335429)) (node (lf 30239724216359) (lf 900814494413422636) (lf 7231952435987167510576) (lf 30239724216359)) (node (lf 69823216607263) (lf 7379535385880762466334) (lf 69823216607263) (lf 69823216607263)) (node (lf 1827019) (lf 1008919574685155406) (lf 1827019) (lf 1827019))) (node (node (lf 900803497552822404) (lf 3473695) (lf 93468018163726) (lf 900803497552822404)) (node (lf 26941055082509) (lf 105564056043584) (lf 26941055082509) (lf 26941055082509)) (node (lf 99135754527527676485877828) (lf 109959619084328) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1876069) (lf 1044957718626762766) (lf 1876069) (lf 1876069))) (node (node (lf 44531361882121) (lf 3244369) (lf 130853293113386) (lf 44531361882121)) (node (lf 62126769446929) (lf 837748699420803088) (lf 62126769446929) (lf 62126769446929)) (node (lf 100949364644899552838074382) (lf 1080958477025542188) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 68727060930637) (lf 1004417077522071594) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 84628054252196339615170568) (lf 918841536031588368) (lf 882795691481989156) (lf 84628054252196339615170568)) (node (lf 9076653869361651826838) (lf 8264916047727113371672) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 102762974726248130400632900) (lf 7379562422871689527354) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7584161873) (lf 630578718649188360) (lf 7584161873) (lf 7584161873)))) (node (node (node (lf 4630585349) (lf 68727329366077) (lf 639588116927201292) (lf 4630585349)) (node (lf 22542605918217) (lf 109964249595950) (lf 8781695110963702595632) (lf 22542605918217)) (node (lf 4362592305) (lf 8265096195010743402526) (lf 4362592305) (lf 4362592305)) (node (lf 15101305045) (lf 14966390792) (lf 15101305045) (lf 15101305045))) (node (node (lf 11476885643) (lf 3195179) (lf 828740400788733966) (lf 11476885643)) (node (lf 130304007577765) (lf 954876383787122766) (lf 130304007577765) (lf 130304007577765)) (node (lf 128107668906121) (lf 123153758814248) (lf 128107668906121) (lf 128107668906121)) (node (lf 15906676933) (lf 14966636582) (lf 15906676933) (lf 15906676933))) (node (node (lf 114910844559497) (lf 3490145) (lf 107764488110136) (lf 114910844559497)) (node (lf 1466419) (lf 7379562399781945344016) (lf 1466419) (lf 1466419)) (node (lf 44535523155985) (lf 927847081589604398) (lf 44535523155985) (lf 44535523155985)) (node (lf 132507057823949) (lf 1071979318672736304) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1269907) (lf 878307490654584856) (lf 7674638259462424887334) (lf 1269907)) (node (lf 12953526425) (lf 7379562404179991855128) (lf 12953526425) (lf 12953526425)) (node (lf 103367511432038938879508502) (lf 8265042170506912530496) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 1085498367919390896) (lf 104462731952136) (lf 1085498367919390896) (lf 1085498367919390896)))) (node (node (node (lf 13221798021) (lf 8523751489) (lf 6493992581253686394892) (lf 13221798021)) (node (lf 57727649128457) (lf 900827140072210486) (lf 1098982770468175932) (lf 57727649128457)) (node (lf 46734412161093) (lf 105557411610664) (lf 46734412161093) (lf 46734412161093)) (node (lf 1827023) (lf 1004380791624548364) (lf 1827023) (lf 1827023))) (node (node (lf 112711552868493) (lf 3359031) (lf 738671706776043540) (lf 112711552868493)) (node (lf 61027123601455) (lf 1135039060579942512) (lf 61027123601455) (lf 61027123601455)) (node (lf 44535388921869) (lf 819749698637578284) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040911015) (lf 1004396186398179364) (lf 16040911015) (lf 16040911015))) (node (node (lf 1243039678253408260) (lf 3162479) (lf 114362363281476) (lf 1243039678253408260)) (node (lf 16443187379) (lf 9298077826646756917264) (lf 16443187379) (lf 16443187379)) (node (lf 62128917192721) (lf 113258154016814) (lf 62128917192721) (lf 62128917192721)) (node (lf 69826572574799) (lf 116011630624828) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1302559) (lf 878307491057238046) (lf 1098969576328626214) (lf 1302559)) (node (lf 1126004372998078634) (lf 1080947481909264408) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1777753) (lf 8855446067257749012544) (lf 1777753) (lf 1777753)) (node (lf 16443662549) (lf 6272640657369000624136) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 1122313) (lf 3326221) (lf 7674638245168773726220) (lf 1122313)) (node (lf 1053944578930204834) (lf 1008913531397734458) (lf 8560172060188781084734) (lf 1053944578930204834)) (node (lf 8412670172895966150788) (lf 1008908577555300392) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892581) (lf 1044957718492545036) (lf 1892581) (lf 1892581))) (node (node (lf 113810124955787) (lf 3195205) (lf 129753378816036) (lf 113810124955787)) (node (lf 26941189365777) (lf 711647914417700880) (lf 26941189365777) (lf 26941189365777)) (node (lf 130306960629957) (lf 9298059827641410191404) (lf 130306960629957) (lf 130306960629957)) (node (lf 1925227) (lf 1004403883113906214) (lf 1925227) (lf 1925227))) (node (node (lf 3691241495) (lf 3408255) (lf 8560054952304818077732) (lf 3691241495)) (node (lf 34638441930775) (lf 711652306692849688) (lf 34638441930775) (lf 34638441930775)) (node (lf 123709085524113) (lf 7822284278442500816950) (lf 123709085524113) (lf 123709085524113)) (node (lf 1974385) (lf 1071979319612260414) (lf 1974385) (lf 1974385))) (node (node (lf 352291) (lf 107214597963816) (lf 801734196187250730) (lf 352291)) (node (lf 69823350956091) (lf 9297933719155262193694) (lf 69823350956091) (lf 69823350956091)) (node (lf 1777817) (lf 1008916276150272072) (lf 1777817) (lf 1777817)) (node (lf 2023607) (lf 6789194527430081380360) (lf 2023607) (lf 2023607))))) (node (node (node (node (lf 1335431) (lf 16980599027) (lf 1071931485487333384) (lf 1335431)) (node (lf 88859811120685952419553314) (lf 1008900885470511148) (lf 855780690384879664) (lf 88859811120685952419553314)) (node (lf 105015911309471) (lf 7379562407478526738462) (lf 105015911309471) (lf 105015911309471)) (node (lf 2056403) (lf 9298167936022699835476) (lf 2056403) (lf 2056403))) (node (node (lf 1006739467) (lf 3195173) (lf 114358739402766) (lf 1006739467)) (node (lf 59926672416781) (lf 954873085252239432) (lf 59926672416781) (lf 59926672416781)) (node (lf 128106595147973) (lf 1135019264605519912) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047258149) (lf 1004396185324437524) (lf 7047258149) (lf 7047258149))) (node (node (lf 10035389073414974177288) (lf 3359063) (lf 11811651632) (lf 10035389073414974177288)) (node (lf 91882494649641645491191824) (lf 927820693310390288) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 131405666967695) (lf 927841584031383598) (lf 131405666967695) (lf 131405666967695)) (node (lf 110016824881924623630630988) (lf 1099000916034355242) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 101715094446217) (lf 1008895936393117712) (lf 1071946878650122276) (lf 101715094446217)) (node (lf 35737953443865) (lf 900803493190025240) (lf 35737953443865) (lf 35737953443865)) (node (lf 9003002018649834406084) (lf 900822188511789114) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507192107241) (lf 6789041405042750504968) (lf 132507192107241) (lf 132507192107241)))) (node (node (node (lf 2483200005) (lf 139105000128748) (lf 93467883945996) (lf 2483200005)) (node (lf 57727649128487) (lf 116561319460910) (lf 882806686598266936) (lf 57727649128487)) (node (lf 4362543153) (lf 9298167906335885885470) (lf 4362543153) (lf 4362543153)) (node (lf 14832804045) (lf 1004399483054063624) (lf 14832804045) (lf 14832804045))) (node (node (lf 42334217707533) (lf 3326251) (lf 882783596854083598) (lf 42334217707533)) (node (lf 1062946280693907620) (lf 113262784921678) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8560262138234951729288) (lf 819749693805674540) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15369543845) (lf 14966734898) (lf 15369543845) (lf 15369543845))) (node (node (lf 936845489248256140) (lf 3178857) (lf 134152767569976) (lf 936845489248256140)) (node (lf 11289920815357227327522) (lf 8855301925681393827856) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 62128917192783) (lf 105561572507694) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507057627309) (lf 1004410480989077554) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 10671579275) (lf 1008913529116033048) (lf 7010591501604692099110) (lf 10671579275)) (node (lf 33539064487979) (lf 864774699795087384) (lf 33539064487979) (lf 33539064487979)) (node (lf 2023641) (lf 7822338327135587500096) (lf 2023641) (lf 2023641)) (node (lf 7852679219) (lf 129751499767816) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 4764803079) (lf 8389402689) (lf 8560027917512914272268) (lf 4764803079)) (node (lf 1400875) (lf 1008913531129298998) (lf 1071964470836232252) (lf 1400875)) (node (lf 97926681115941660810297348) (lf 116553870065704) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1013431976714764496) (lf 1004392886252634124) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 7527046280383705464964) (lf 3506487) (lf 882786895388966932) (lf 7527046280383705464964)) (node (lf 61026049810471) (lf 138551552360572) (lf 61026049810471) (lf 61026049810471)) (node (lf 59928551661581) (lf 9297996777246626889772) (lf 59928551661581) (lf 59928551661581)) (node (lf 1908841) (lf 1004403882979688484) (lf 1908841) (lf 1908841))) (node (node (lf 14295408787) (lf 3178869) (lf 6494001601647080685604) (lf 14295408787)) (node (lf 12416491669) (lf 9298086833846011674640) (lf 12416491669) (lf 12416491669)) (node (lf 114912858316945) (lf 1135030259721961518) (lf 114912858316945) (lf 114912858316945)) (node (lf 69826438094895) (lf 127557509644348) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 10551960982613777399822) (lf 954870333990141982) (lf 9002866883166711824422) (lf 10551960982613777399822)) (node (lf 35738222026797) (lf 837756396002148382) (lf 35738222026797) (lf 35738222026797)) (node (lf 6510288969) (lf 1080969472141819968) (lf 6510288969) (lf 6510288969)) (node (lf 16980549845) (lf 7010510420318724866056) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 40134926082057) (lf 3522833) (lf 855760899175579660) (lf 40134926082057)) (node (lf 1417261) (lf 107214866989114) (lf 8781713136357328388164) (lf 1417261)) (node (lf 13893181639) (lf 918839882200645672) (lf 13893181639) (lf 13893181639)) (node (lf 1876131) (lf 14966439950) (lf 1876131) (lf 1876131))) (node (node (lf 927820697673220230) (lf 3342661) (lf 11140562982) (lf 927820697673220230)) (node (lf 35737416622097) (lf 918813493921382416) (lf 35737416622097) (lf 35737416622097)) (node (lf 8117504253868195217548) (lf 918828890439909420) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040960235) (lf 1004410480183771174) (lf 16040960235) (lf 16040960235))) (node (node (lf 12282175639) (lf 3539327) (lf 7010555471708161441828) (lf 12282175639)) (node (lf 93696104730989123407757334) (lf 9297870665461944008728) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8265082710607389065360) (lf 864791192469504054) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 62129856946225) (lf 1099000917779185732) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1400995) (lf 131952334995496) (lf 9002839863767970807850) (lf 1400995)) (node (lf 35738356146207) (lf 864777994169073694) (lf 35738356146207) (lf 35738356146207)) (node (lf 680011) (lf 9298086866831360507980) (lf 680011) (lf 680011)) (node (lf 16577896633) (lf 7674638242969750470664) (lf 16577896633) (lf 16577896633)))))) (node (node (node (node (node (lf 90119) (lf 15638143161) (lf 828737102253850632) (lf 90119)) (node (lf 88255274378863047984037892) (lf 13087260712) (lf 1062942977796046890) (lf 88255274378863047984037892)) (node (lf 69823216705591) (lf 86869874688030) (lf 69823216705591) (lf 69823216705591)) (node (lf 1007643) (lf 8855446073854818779212) (lf 1007643) (lf 1007643))) (node (node (lf 84122371432583) (lf 3424537) (lf 1071933684510588940) (lf 84122371432583)) (node (lf 33538124898341) (lf 954870336271843392) (lf 33538124898341) (lf 33538124898341)) (node (lf 8486430125394151096454) (lf 1135012667535654952) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1990891) (lf 1004400582968360974) (lf 1990891) (lf 1990891))) (node (node (lf 9346855575561) (lf 3375437) (lf 97867943788586) (lf 9346855575561)) (node (lf 62125695672361) (lf 79173293244432) (lf 62125695672361) (lf 62125695672361)) (node (lf 1695823) (lf 8855392013067104190508) (lf 1695823) (lf 1695823)) (node (lf 16040943819) (lf 1071979318001647654) (lf 16040943819) (lf 16040943819))) (node (node (lf 12282159239) (lf 107212047712272) (lf 828752495416639524) (lf 12282159239)) (node (lf 135802102669479) (lf 900803493189976088) (lf 135802102669479) (lf 135802102669479)) (node (lf 696403) (lf 8855392018564662329398) (lf 696403) (lf 696403)) (node (lf 7584210993) (lf 1071984269629177960) (lf 7584210993) (lf 7584210993)))) (node (node (node (lf 1335443) (lf 1135045111048913082) (lf 7674728314962298044424) (lf 1335443)) (node (lf 100066766635142) (lf 94568939765804) (lf 1071953475719888944) (lf 100066766635142)) (node (lf 105565935550622) (lf 9298059819944828796958) (lf 105565935550622) (lf 105565935550622)) (node (lf 9224371956932425629850) (lf 9298240000213807661152) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 9597722763) (lf 3162407) (lf 7010510423617259749390) (lf 9597722763)) (node (lf 97318390292645) (lf 927853686511222860) (lf 97318390292645) (lf 97318390292645)) (node (lf 128107132035269) (lf 113258154016808) (lf 128107132035269) (lf 128107132035269)) (node (lf 7852564517) (lf 1004407180440879124) (lf 7852564517) (lf 7852564517))) (node (node (lf 97316511015053) (lf 3359067) (lf 129754184122416) (lf 97316511015053)) (node (lf 132503030833297) (lf 8264961079325340647440) (lf 132503030833297) (lf 132503030833297)) (node (lf 8781650092566125297806) (lf 864793387331960878) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 139104396091627) (lf 1004407182319927344) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 7969822186296669536392) (lf 89619862372368) (lf 8707908128071660404772) (lf 7969822186296669536392)) (node (lf 1515703) (lf 7084369463003828371480) (lf 1515703) (lf 1515703)) (node (lf 729171) (lf 1008908579568877626) (lf 729171) (lf 729171)) (node (lf 132507191877809) (lf 90169080578056) (lf 132507191877809) (lf 132507191877809)))) (node (node (node (lf 11074084997) (lf 8523800687) (lf 104463000387596) (lf 11074084997)) (node (lf 26940786647049) (lf 138549404860462) (lf 8707908139066776682552) (lf 26940786647049)) (node (lf 12953518256) (lf 864785690750451752) (lf 12953518256) (lf 12953518256)) (node (lf 2072797) (lf 122604673794056) (lf 2072797) (lf 2072797))) (node (node (lf 9731940491) (lf 3244337) (lf 1098956382189092878) (lf 9731940491)) (node (lf 34637904994347) (lf 116561319805012) (lf 34637904994347) (lf 34637904994347)) (node (lf 13893214411) (lf 1080958476085477420) (lf 13893214411) (lf 13893214411)) (node (lf 7449927719) (lf 14966980688) (lf 7449927719) (lf 7449927719))) (node (node (lf 10134659219) (lf 3342697) (lf 15838576700) (lf 10134659219)) (node (lf 16308953267) (lf 8265042144118633463824) (lf 16308953267) (lf 16308953267)) (node (lf 44535388905489) (lf 1008918473160097838) (lf 44535388905489) (lf 44535388905489)) (node (lf 9298240007368016167116) (lf 1004407182856798264) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 14832279693) (lf 107212585287704) (lf 9002839861568947552294) (lf 14832279693)) (node (lf 94905178124557991190806554) (lf 9298077831044803428376) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1827015) (lf 8265069192104676802624) (lf 1827015) (lf 1827015)) (node (lf 9224480056519836713138) (lf 6493992579054663139336) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 13355786375) (lf 3318163) (lf 765688906493804556) (lf 13355786375)) (node (lf 90068884532267570048622626) (lf 107214598553654) (lf 1062977062656868412) (lf 90068884532267570048622626)) (node (lf 117111478853765) (lf 864791188308672552) (lf 117111478853765) (lf 117111478853765)) (node (lf 843877) (lf 1004403881369075724) (lf 843877) (lf 843877))) (node (node (lf 43433863667727) (lf 3178813) (lf 96768029491236) (lf 43433863667727)) (node (lf 61027123585063) (lf 8855121781696298680336) (lf 61027123585063) (lf 61027123585063)) (node (lf 130306155323595) (lf 8265006130714777223212) (lf 130306155323595) (lf 130306155323595)) (node (lf 13282160193960214593576) (lf 1044957720103157796) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 1220741) (lf 3252619) (lf 8707610890496253411364) (lf 1220741)) (node (lf 134152768077988) (lf 954842294296150032) (lf 134152768077988) (lf 134152768077988)) (node (lf 123709085573265) (lf 7084387493895012302902) (lf 123709085573265) (lf 123709085573265)) (node (lf 132507192090831) (lf 130856849883196) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 999886538786652302) (lf 1135014319085289502) (lf 6789194546121779052586) (lf 999886538786652302)) (node (lf 11658900736126696767532) (lf 1134993975837786142) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 1777877) (lf 9298077857433082495048) (lf 1777877) (lf 1777877)) (node (lf 16980549861) (lf 8781397851398063046664) (lf 16980549861) (lf 16980549861))))) (node (node (node (node (lf 1106053) (lf 1108019664322756792) (lf 8781478916191355863048) (lf 1106053)) (node (lf 15369347237) (lf 878304193461829676) (lf 8707908131370195288106) (lf 15369347237)) (node (lf 34638307647519) (lf 8855256897381701435422) (lf 34638307647519) (lf 34638307647519)) (node (lf 1810635) (lf 1080976069211586636) (lf 1810635) (lf 1810635))) (node (node (lf 684626317392527492) (lf 3359007) (lf 666610814203101198) (lf 684626317392527492)) (node (lf 59927477723179) (lf 1080971125838446656) (lf 59927477723179) (lf 59927477723179)) (node (lf 44535120437257) (lf 1008916274136809512) (lf 44535120437257) (lf 44535120437257)) (node (lf 1990819) (lf 1004407180038225934) (lf 1990819) (lf 1990819))) (node (node (lf 44531361898505) (lf 3457359) (lf 114360618450986) (lf 44531361898505)) (node (lf 35737416572945) (lf 9297933711458680799248) (lf 35737416572945) (lf 35737416572945)) (node (lf 100948774286038799349235726) (lf 9298167914032467279916) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 9224444023324234301610) (lf 122606955495466) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10330428896601853558792) (lf 864780748316999696) (lf 8707691955289546227748) (lf 10330428896601853558792)) (node (lf 9076653869361651925158) (lf 83571339755544) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1728659) (lf 9298239977124063477814) (lf 1728659) (lf 1728659)) (node (lf 7584194641) (lf 76974940848136) (lf 7584194641) (lf 7584194641)))) (node (node (node (lf 872488965) (lf 8389566525) (lf 8781587002582412951560) (lf 872488965)) (node (lf 1035927981061849222) (lf 107214866432046) (lf 7674728336952530599984) (lf 1035927981061849222)) (node (lf 35738356260913) (lf 9298077834343338311710) (lf 35738356260913) (lf 35738356260913)) (node (lf 6241820749) (lf 1004379691844468744) (lf 6241820749) (lf 6241820749))) (node (node (lf 10403045515) (lf 3326247) (lf 7010555459613533536270) (lf 10403045515)) (node (lf 130303739125925) (lf 1080976073842098252) (lf 130303739125925) (lf 130303739125925)) (node (lf 128107668971721) (lf 116556688949288) (lf 128107668971721) (lf 128107668971721)) (node (lf 15638241477) (lf 1062972117538930708) (lf 15638241477) (lf 15638241477))) (node (node (lf 97316510998665) (lf 3408225) (lf 130853829984306) (lf 97316510998665)) (node (lf 131953275011216) (lf 8264979093723850162192) (lf 131953275011216) (lf 131953275011216)) (node (lf 44535523156041) (lf 1135009369000722478) (lf 44535523156041) (lf 44535523156041)) (node (lf 139104127639725) (lf 1044957720908464176) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 2080595979) (lf 107212584632344) (lf 765703200144965670) (lf 2080595979)) (node (lf 12953526425) (lf 8855274908481676066840) (lf 12953526425) (lf 12953526425)) (node (lf 974919) (lf 7527172407557188288576) (lf 974919) (lf 974919)) (node (lf 132506789224625) (lf 97865662087176) (lf 132506789224625) (lf 132506789224625)))) (node (node (node (lf 13221601413) (lf 8523849825) (lf 134149814779916) (lf 13221601413)) (node (lf 57727112224777) (lf 878304194132918326) (lf 1044939574134423612) (lf 57727112224777)) (node (lf 1630403) (lf 94566456066088) (lf 1630403) (lf 1630403)) (node (lf 1040479) (lf 1062972116733624328) (lf 1040479) (lf 1040479))) (node (node (lf 95117487743109) (lf 3195187) (lf 93468420816916) (lf 95117487743109)) (node (lf 26941189316623) (lf 1135030264486920288) (lf 26941189316623) (lf 26941189316623)) (node (lf 13893197963) (lf 8264961094718503436332) (lf 13893197963) (lf 13893197963)) (node (lf 15638257831) (lf 15973736558) (lf 15638257831) (lf 15638257831))) (node (node (lf 46730922074131) (lf 3260781) (lf 114361960628286) (lf 46730922074131)) (node (lf 8929061901273685835922) (lf 7600977371862391160848) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 62128917192777) (lf 1008919572671741998) (lf 62128917192777) (lf 62128917192777)) (node (lf 9298226494919463764140) (lf 1071979319209607224) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 14765211788) (lf 878301993499017246) (lf 1044926379994873894) (lf 14765211788)) (node (lf 102816351084699) (lf 9298167903037351002136) (lf 102816351084699) (lf 102816351084699)) (node (lf 1630359) (lf 8855392024062220468288) (lf 1630359) (lf 1630359)) (node (lf 13724936101522781798484) (lf 8560027915313891016712) (lf 13724936101522781798484) (lf 13724936101522781798484)))) (node (node (node (lf 11208417415) (lf 3244301) (lf 6789194529629104635916) (lf 11208417415)) (node (lf 129205167038635) (lf 918841538850160698) (lf 1099008059235991612) (lf 129205167038635)) (node (lf 7822338331541218279556) (lf 1135007169977434152) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 942183) (lf 1004407179904008204) (lf 942183) (lf 942183))) (node (node (lf 87420906365063) (lf 3350935) (lf 107763145932836) (lf 87420906365063)) (node (lf 1450033) (lf 7379409277394614468624) (lf 1450033) (lf 1450033)) (node (lf 114912724033677) (lf 7822320301741961707564) (lf 114912724033677) (lf 114912724033677)) (node (lf 15638241481) (lf 1004396186532397094) (lf 15638241481) (lf 15638241481))) (node (node (lf 1237015) (lf 3416479) (lf 765702100633337892) (lf 1237015)) (node (lf 1499191) (lf 9298239956233342550032) (lf 1499191) (lf 1499191)) (node (lf 123709085556881) (lf 837769594705231926) (lf 123709085556881) (lf 123709085556881)) (node (lf 131957436268750) (lf 1004417078864248894) (lf 131957436268750) (lf 131957436268750))) (node (node (lf 1335331) (lf 107213926793256) (lf 7674638261661448142890) (lf 1335331)) (node (lf 35738356244535) (lf 6862963501421172195358) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101272217) (lf 927851482857455688) (lf 15101272217) (lf 15101272217)) (node (lf 8523800631) (lf 7010528434717234380808) (lf 8523800631) (lf 8523800631))))) (node (node (node (node (lf 1597573) (lf 8523849851) (lf 936823494652952584) (lf 1597573)) (node (lf 30239321546759) (lf 900827139401121836) (lf 7674674293757002055728) (lf 30239321546759)) (node (lf 106115691405495) (lf 8264979101420431556638) (lf 106115691405495) (lf 106115691405495)) (node (lf 2056415) (lf 9298239990318203011150) (lf 2056415) (lf 2056415))) (node (node (lf 900803498022609030) (lf 3490079) (lf 96766553096206) (lf 900803498022609030)) (node (lf 59926672416805) (lf 107215269642304) (lf 59926672416805) (lf 59926672416805)) (node (lf 99135164195684672269221896) (lf 954875276826345512) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7315726437) (lf 1062972117136277518) (lf 7315726437) (lf 7315726437))) (node (node (lf 44533509398541) (lf 3375445) (lf 134151828045866) (lf 44533509398541)) (node (lf 91880723694654925561987088) (lf 864770297587679248) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 131405666967755) (lf 1135001672554086444) (lf 131405666967755) (lf 131405666967755)) (node (lf 68727060930605) (lf 1044957720505810986) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10330573028832560988168) (lf 927848735286345744) (lf 936838887815741476) (lf 10330573028832560988168)) (node (lf 1515577) (lf 8855211858086892765208) (lf 1515577) (lf 1515577)) (node (lf 102762089264516544363790356) (lf 8265006138411358617658) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7584161841) (lf 78074452492296) (lf 7584161841) (lf 7584161841)))) (node (node (node (lf 1409392645) (lf 139105067245805) (lf 666609714691473420) (lf 1409392645)) (node (lf 57727112241189) (lf 112161125400622) (lf 8781713125362212110384) (lf 57727112241189)) (node (lf 35738222010417) (lf 9298113863140357341214) (lf 35738222010417) (lf 35738222010417)) (node (lf 15101305037) (lf 1004392885984198664) (lf 15101305037) (lf 15101305037))) (node (node (lf 13624500363) (lf 3244331) (lf 7010591488410552565774) (lf 13624500363)) (node (lf 130304007577741) (lf 1008919579315667022) (lf 130304007577741) (lf 130304007577741)) (node (lf 8560262142083443769540) (lf 1135039055815114792) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15906676901) (lf 14161362986) (lf 15906676901) (lf 15906676901))) (node (node (lf 792713258540826760) (lf 3514795) (lf 127555697705016) (lf 792713258540826760)) (node (lf 32439284424723) (lf 7527136352371890192400) (lf 32439284424723) (lf 32439284424723)) (node (lf 53331750412361) (lf 1008911876090232878) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507057823917) (lf 1099000916437008432) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1269899) (lf 918841536568459288) (lf 8560081975002093977638) (lf 1269899)) (node (lf 1531963) (lf 8265006119719660945432) (lf 1531963) (lf 1531963)) (node (lf 1777875) (lf 8855337980866691924032) (lf 1777875) (lf 1777875)) (node (lf 1085498367650955440) (lf 107761266884616) (lf 1085498367650955440) (lf 1085498367650955440)))) (node (node (node (lf 1105927) (lf 8523620417) (lf 738667308729532428) (lf 1105927)) (node (lf 57728185999369) (lf 918841538581725238) (lf 936856480001851452) (lf 57728185999369)) (node (lf 55531042086981) (lf 109955994992680) (lf 55531042086981) (lf 55531042086981)) (node (lf 1826975) (lf 1004384090159480844) (lf 1826975) (lf 1826975))) (node (node (lf 11610988677) (lf 3408183) (lf 747678906030800916) (lf 11610988677)) (node (lf 61026184060943) (lf 131952335110256) (lf 61026184060943) (lf 61026184060943)) (node (lf 59928820162629) (lf 7822257251347178405932) (lf 59928820162629) (lf 59928820162629)) (node (lf 16577781927) (lf 950356289404665892) (lf 16577781927) (lf 16577781927))) (node (node (lf 10268876947) (lf 3285391) (lf 130855843250256) (lf 10268876947)) (node (lf 12013838485) (lf 918813497277120528) (lf 12013838485) (lf 12013838485)) (node (lf 101553901283135817486237712) (lf 1008922871206674478) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 69826572574767) (lf 122608700391484) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 34636696870935) (lf 900827138461597726) (lf 7231979452087373643814) (lf 34636696870935)) (node (lf 1126004372998078618) (lf 1134990677437808664) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6510288981) (lf 9298167925027583557696) (lf 6510288981) (lf 6510288981)) (node (lf 2007283) (lf 6494001586253917896712) (lf 2007283) (lf 2007283)))) (node (node (node (lf 22541666230281) (lf 3293455) (lf 8707655913298387664908) (lf 22541666230281)) (node (lf 1053936882281627786) (lf 1080971125435793466) (lf 8781532989073698357310) (lf 1053936882281627786)) (node (lf 1630279) (lf 1135009369000722472) (lf 1630279) (lf 1630279)) (node (lf 1925349) (lf 1062972117002059788) (lf 1925349) (lf 1925349))) (node (node (lf 113810124955783) (lf 3227973) (lf 93469628776486) (lf 113810124955783)) (node (lf 35737416622121) (lf 79167924535312) (lf 35737416622121) (lf 35737416622121)) (node (lf 130305886822541) (lf 900814491930394668) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449976939) (lf 116009617293350) (lf 7449976939) (lf 7449976939))) (node (node (lf 10268893331) (lf 3441023) (lf 8707628904894762926116) (lf 10268893331)) (node (lf 93694038668630720082395158) (lf 7084261376612771282968) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 132505178546321) (lf 8265006136212335362102) (lf 132505178546321) (lf 132505178546321)) (node (lf 62129856946281) (lf 1099000917376532542) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 417827) (lf 109964249595944) (lf 828755793951522858) (lf 417827)) (node (lf 35738356211759) (lf 774706005782396958) (lf 35738356211759) (lf 35738356211759)) (node (lf 761931) (lf 1135017065716875336) (lf 761931) (lf 761931)) (node (lf 16577880247) (lf 792708305234821128) (lf 16577880247) (lf 16577880247))))) (node (node (node (node (lf 1597575) (lf 16980599019) (lf 1098953083654209544) (lf 1597575)) (node (lf 88859811084653856798556166) (lf 1008913530458210348) (lf 882802288551755824) (lf 88859811084653856798556166)) (node (lf 864796144299327646) (lf 8265006123018195828766) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1728667) (lf 1008922873220038740) (lf 1728667) (lf 1728667))) (node (node (lf 2885787659) (lf 3227941) (lf 129751902421006) (lf 2885787659)) (node (lf 33538124849165) (lf 1008916280780783688) (lf 33538124849165) (lf 33538124849165)) (node (lf 110514274869385) (lf 112158642372648) (lf 110514274869385) (lf 110514274869385)) (node (lf 7852630117) (lf 1004399483859370004) (lf 7852630117) (lf 7852630117))) (node (node (lf 10035389090457605750796) (lf 3408215) (lf 104465416306736) (lf 10035389090457605750796)) (node (lf 91882494649641645491159056) (lf 1008885487811018768) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 131405532717199) (lf 1008906378532012078) (lf 131405532717199) (lf 131405532717199)) (node (lf 110016824881924623630630956) (lf 1004400585250062384) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 119309428007049) (lf 1008913528579162128) (lf 1098968476816998436) (lf 119309428007049)) (node (lf 1405158271937331240) (lf 1008889885857529880) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 8117540287063797563540) (lf 7822338323837052616762) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 132507192107217) (lf 639585917903945736) (lf 132507192107217) (lf 132507192107217)))) (node (node (node (lf 4630683653) (lf 139105000128732) (lf 96766418878476) (lf 4630683653)) (node (lf 31338833174537) (lf 123156241842222) (lf 936849882932019256) (lf 31338833174537)) (node (lf 106115691389105) (lf 1008893186406088734) (lf 106115691389105) (lf 106115691389105)) (node (lf 16980353237) (lf 1004400582565707784) (lf 16980353237) (lf 16980353237))) (node (node (lf 9887652990688889487364) (lf 3359023) (lf 936826793187835918) (lf 9887652990688889487364)) (node (lf 1062946280693907596) (lf 1008922877850550356) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 8560262142083443769480) (lf 837764092583591980) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1892455) (lf 14966784056) (lf 1892455) (lf 1892455))) (node (node (lf 936845489248256136) (lf 3211625) (lf 12751192124) (lf 936845489248256136)) (node (lf 11289920813158002606098) (lf 9298023783451228373008) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 53331750412305) (lf 927851479636181038) (lf 53331750412305) (lf 53331750412305)) (node (lf 139104127590605) (lf 1044957721042681906) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 12550660251) (lf 1080953530968047640) (lf 7674674288259443916838) (lf 12550660251)) (node (lf 33539064487963) (lf 8265042148516679974936) (lf 33539064487963) (lf 33539064487963)) (node (lf 1777815) (lf 8265060184905422045248) (lf 1777815) (lf 1777815)) (node (lf 16846332147) (lf 130851011411976) (lf 16846332147) (lf 16846332147)))) (node (node (node (lf 2617368583) (lf 7584096321) (lf 8707601870102859120652) (lf 2617368583)) (node (lf 32438747504683) (lf 1080963977066709046) (lf 1044949469739221052) (lf 32438747504683)) (node (lf 97926681115943859833552900) (lf 123151745138728) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1013431976714764496) (lf 1004393985764278284) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 1171471) (lf 3522871) (lf 936830091722719252) (lf 1171471)) (node (lf 34637770743823) (lf 684626311284719632) (lf 34637770743823) (lf 34637770743823)) (node (lf 100344827939109294114947140) (lf 837764097147093036) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13282160193960349040712) (lf 116009483075620) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 10268876933) (lf 3195253) (lf 6789149506826970382372) (lf 10268876933)) (node (lf 16443187365) (lf 927820696531877904) (lf 16443187365) (lf 16443187365)) (node (lf 123709085573321) (lf 123153758814254) (lf 123709085573321) (lf 123709085573321)) (node (lf 110621361578709332567834670) (lf 127558314950716) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 10551960982613777367054) (lf 1008895937332641822) (lf 8560226090190170095654) (lf 10551960982613777367054)) (node (lf 68723839311931) (lf 864777994169024542) (lf 68723839311931) (lf 68723839311931)) (node (lf 6510288921) (lf 1135012667670364224) (lf 6510288921) (lf 6510288921)) (node (lf 2072821) (lf 7231871349203642138632) (lf 2072821) (lf 2072821)))) (node (node (node (lf 79791760605864921497911300) (lf 3277077) (lf 882782497342455820) (lf 79791760605864921497911300)) (node (lf 26941055131685) (lf 900825489529700416) (lf 8781713142954398154832) (lf 26941055131685)) (node (lf 15503794375) (lf 927847081589604392) (lf 15503794375) (lf 15503794375)) (node (lf 1925351) (lf 1004392886386851854) (lf 1925351) (lf 1925351))) (node (node (lf 927828394321764490) (lf 3293511) (lf 104464745218086) (lf 927828394321764490)) (node (lf 62126769446959) (lf 927820693310341136) (lf 62126769446959) (lf 62126769446959)) (node (lf 8707800064226900869260) (lf 8855364991469339918380) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16846266603) (lf 950373881725190182) (lf 16846266603) (lf 16846266603))) (node (node (lf 10671546515) (lf 13086605347) (lf 7674638258362913259556) (lf 10671546515)) (node (lf 105015777091763) (lf 711652312464211992) (lf 105015777091763) (lf 105015777091763)) (node (lf 8855378520966094717072) (lf 8855337975369133785142) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 7584211049) (lf 1044957723055947856) (lf 7584211049) (lf 7584211049))) (node (node (lf 1466531) (lf 131954482479144) (lf 855777391849996330) (lf 1466531)) (node (lf 69823350956079) (lf 927828389891784734) (lf 69823350956079) (lf 69823350956079)) (node (lf 1007699) (lf 8265096220299510841420) (lf 1007699) (lf 1007699)) (node (lf 16577798329) (lf 8560081958509419560968) (lf 16577798329) (lf 16577798329)))))))
set_option maxRecDepth 524288 in
private def p35669 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4f460ae802aa75f191c9c2c821107d311e6239385189d25864b38960a75b192c0d8865b125a25cc0b884092759223e9d7888ea79f1aac37953cd85c6489a9e5c5890c7a16829e4c5890b414f1e0698645278b157426384fca7871aac3a453c1a26610dc88f459d8b12167249ac93712694efe323883aa77b05c49c54099830612042e94097812e003c04c53278d921aac9935387a70e313a9ddc079092d4ee63eb87e30d254ede1a183d2a76b191c42053b386860f5a9d8c5f503494e1695e9384a75f25cc49653ad911e076a9d5c657083606140f453a98bea4df2961c18325854e9e0de80eb03cd4e0e2ed858727054b9e0e892e706c9237e47888dea74b1fd49d1c5f10de220429d0c17702f600aa9c3d2bd270e31224b8c97312e14e7e37887b8a73b0d0c1c8539b90424e66321873910814e5e1a183a707214e560b081cca727058c0e65391883a0614943538f8de21eda0abc15f02ae00aa9bfc65326fd4e263299388a57b194c31d92bca71b11f425f538b8ca20fcc0d881daa71318ec33049198936240e48c896f12054e1e3ef884f18994e1642b8c48a70716640c99381923225bc442537f8bda4de29bec17d03494dee3e987db0d25225e49b8896a6f318e433047518ca61d429bbc7e526eb179c40653738bbe196a9b8c1bd03d1081e0208206a6df1794320859ea59702ac965536d8db21b5c2e9536b8e121db234cc6990dc108b60fd86d904594da6345867f00ca08aa445c93711154d9e435889aa6cb1aac3a5536390921dfc3af5361809600aa9afc70301560ac413c5305a60a2272990c6cf26414d7636a876ca6b702d431353598d6620fa9abc5f10ba54d563818274a6a717440d348eb83fe0e243678228916b1bf416048a78df60b8c0508268913f1b3c967466780be0b6c0f8889f043e199c3368205268e4d4244fc1f1114e22a44b5896d113622d4102866926a1218e431889e91c3255c475439f873e22744b688e0a6a3028416d8268a69f20c41f3534d816209da9a5c647107d4d2631f883ea68f4b8444d48fb925623ea9a2d3031135082e0f8820aa68713ac27c8626a683191c0e6533f855202ac139533d8d961a4a99dc2a904f14cb63bb932ca67320d438f5337890200aa99ac44b0b261172995c2c901424caa999c1ff0cfe1a1c117801b069d4cc60ff8019004208bc340834ea65f07c43538204a65b1bdc38f532b83e209fc13253298bca174a993c79d0de54ace0f8869d041508b6038822c9027014c959480b901616f44095325918e25064b38940a647070c0e0802aa64301ac11748e78d921bf43ce876c9167190c41f48619166218447383e4a63f1a1c3b6531d85aa0c6298dc6b70e914c660f280f8a62f1e0c37053158e16189a989c967129923364af896d127d11d622684f708e9223622586a50b26117a27ac4f509d2189a435c96b1199219e435888c8f9f1f3c0a9886712c920f641e861110894c462268474a61f01c42e9530d8d921db2985c6c90de54c2647c896392ae258a431c86311d20faa983c71f0632252c982c96d1189254e1138229003219fc13d486990d2254a981c96b114d22ae43188aaa603113c03685210da6121a97fc6ff0e02189a97ec31925f7229c4b588c28ff31a4c01582250d2600ac3fc818707294be621d8318a5ef25b445a450583f24bd410886750cee141297ac00f002208ac33f8276a5e71c0c13b52f1828a0cea972c1f925c94bbe0dc83d6a5db027c14683e504ca4bae97088e6a5d307e410852e7809a0842949c1f90e064a4a972c01104214b8e22680550d7a11c2440c44d00aa1af4239486790ce2202970c96b1165233e4b688ce898307dc12083710982002419f45058456006413b44ff8a0a183c27f52df897e120496ed2af03a121ce4958872a5b7179496cc6410b4121be43792d792ce23da96ac1f900aa1af410852d3929a4b464b3889ea59f01ac11552cd8e1a02dc13c52cb8e1209da3a8c6350bc6197a3a6c74d0cee1d42964c1f500be0b6c10f4ff990f204064b9888e81ff03fc00c81009fdf4b247fc8fef0a8a14bc5ad52c9a5923fbc5a4853316894b269648de50a6a37b2964c54d0a823782804d017087240227fcc5530a8e14ec6fd4fef969e2d4c29c8b429f43016c361821e9f3702dc3134f999f363e647f782c91f413e6616982c71f313e6e7fc8f9b05be3fa2963c0b10e0609ea962c6d50dfa1dca961c0ef25494b0611e82311f9d4afe32992bd8bda1982952c1b303cd3cae32a92a4893b12ac24e85d29e533cac79485d29cdb39b473785d2a5771c2c13b52b987b64ade41288230d254ad60de802a89831b0c11044bb898216ec25d52b3889a166c35c8474a5631c1c3828626a55f06d40db802aa55b17cc0d452ab925e1b9e4b789188dcb1b9c33386e4a55306f405c52a78caa11f426385590a494a9623e8528a547131c27d52a19fae3fd41208ffe8ee31c2413d476f8ee219fc3b7529f8c8e074a94ec1972537223c4b98882a5330eb494bc5f503510f5644b893712f506ae139827703721c2c3868626834306ac2df81a087a70f5431283d2a52b1be438f52938422004413b52918d821bec3b0528f8cfe19d4946c0d301a21d2a945c72d0e7e1a4a944c72f0e821a4a943c1bf03d14a0e1fc9282a50b06cc0f4528382ea076a054c0a9015a189a940c1f1040d) (ReplayFast.packedGroup 6 0x137c286890b120d25b637493e892d7193467141f583ea4bb20d5c1fd035525a63f7941892bf177c9d6495b8d824d8a181c3031619192e32593e492b30c0ca0b42078d52081a04cc6570131255e0fd935492a707f44a949558d2e4cb24a5c1fd26a9251e0fe933a83e707cc9a8493b84764b020fbc1f725e124de1218fa088b707f497a427583f609d20eec65103b9086e0f9821a867f07dc19f433d83ee0cf21a0c1f706810cee0fb833a843f07cc10f422383e6088a10ec1f3043909a60fa826884cb07d4132426b83ea09aa133c1f504cd112e225845a88bb112c22e445f8896117a102c1f10409143e326850e8b33161c2cc45958b0e16520f0c65103c1076632881d883bf19440ef484b8c9e212a28ac64d0a29144e32685128a1b193428645118c9a1442104c1f10411080e0f88202923f24dc48f492b92da257a47ac96d11e922764b6889c925325b44a5487b92b621ea458c95b116124864b48920924725bc491490992de2422304c9730c1122fe4b988be91df23bc4ac492791de251a47ec8ef11f911ee495847a90ef24ac43b486d925621b2471c95711c521fe4ab887e924b25ac4aa4673927619ca304c9270c11248e49486088b6b24942da4921924216d248fc9230b6923fe48f85b488f723fc23d54578d8608860f98220a8ab05d40edc65103b5514e2ef865b8c96196aa27c1b302f207a2941c6512505197e329865ea84f17d4a1353718cae4dc29d4c3ad27514dbe2c4936e911b00fc446532183f64c82453c1f5114d4d360fe934ca59f07ec96752cb83fa4b2a961c65725854a9632b92a4a58f07f496352bb83fa4aea3b8c1fd0ee111b6226846c88e7113423947c78b1a1f1a0a5c58f029508be0fd822e84e707f413946638ca6198a330c6530cc11976329865c845707ec115422983f608a2113c1fb044d16962c485a48b3f16242cf45a38b12168a268c45109a111be226846e88e3113423845258caa1492332c6530cc9121e227848684f707f413d544183fa09d213cc1fd04f109de0fe82768a4f195429345238caa148a294c6550a5114ae32a852a869f07fc1a7529982fa4a620f6c65703d9079e32b81e6a50f195c94341e98cae07a20f5c65703d54d7e0fe935e913f07ec44f52cd83fa4b32282c2a70a094fbe015815702ee068a443d2bd110d313631d8c4c99db012427e4ceb8092023a674c5f10de2203a509c14d0395284606981ce910f221c50841238176048a508cce7289e33a45088a1319da213c67593d98c8e1f7c9f7880aa50b195c94245a18bce1682377c6470be21f7c406880b107e1fcc37794308b4319042c4816b0b41221e673888726e751046754ce588fe174a671c1d90c0a143a2d0c7e50b4133860b98ccd8bbe192c0cb93d926e5221e44394509723131c2804887972227b4a298ce100fa179c4028ce50c520e5c2ef864b074e333441e8173032e33b4443885312d233a4498873926e6150c67154538be251465088a13108a33a4a27c85319d951362f886f11011512e9d3802a908b191c3ef9413107e2114a1854498086023a0aec641039a073c0b4815d2889502e320858902d6502a422c7330fce2112a23d341039e056c0b39445818e00aaa21c65508fa174aa20c84f19d950fe4728890a87b085487e53a78cae4e9a252c4a50ba550ee1cd817327054c4e39088f7a62623daa1cc6b10de503be07580ef005550de328817103b550d63ef880ca86705340c75431903e2074349542f8c2650b63128842920b25a448248f191e2202a9bcc73326f150763ef941ca6f31c9c34949678ca64de2468c96711a150ae39c883ca8531fd43ef83a71019509e3fa83ad102150963ef83b31015165e2c38596a84711e424c54218d6e20f2a0fc7f5075a2032a0ec3b3122121960fc836684230d9c1088368801b003449588649fcf1aac34948f18f3a20f2108c051042121f6478887c9fa740c47e982371fcd242e4b9890aa8372084979c7df107d2c36188830f161906660fe92f2831f06642d5818ea83310449e85417861e0bdc58454158b7e174440654138fe61ba44044911907a24444065411a3a2136c83152a1a36e095c95049118e661c9c9ea48d98c9e237446c893712d224444bb85110c06212a9e8c21506f925e62b08f2a918325e44ad88c082db05b49e852e781b207421c7d2e706d21aec1b2438d871a17441c7540f82c605f42f481a4a81b184430983d6a8171fa42d053918cae4e42a04c17d074a05840d253fd8ca64ff2a03c51d01fd31363298c4ca80b022c043802aa8070ca422352db8b124b6a472c96f11c950062c384550b294ffe02180dc91ab25cc46a53fd8bde19829c9c64127254fee32381b9270a4fe61b081cca7ef06e49a0491d92e624742da52d98b124b629fac16126814fce4bc890f92b6243a9f8c079032d4d263f49348a70f0ebc0d04c4f875e111a626c5790cc5312e0338092989306cc9d54c478b1a189a4f7c6cf0de527b695e8c49270e311c4058c4f13da27bc4278853189a312c32393ef8dd24fa49f6c81d107d4fae3fa880ca7d31bb441d8692a7cf11548aa483b8e4e207c41d53df8cae4f7a9f2c5dd0aa2196a9f1c06101254f862e485d127bf1064943489991e2226232fc6370ade197a9eec625107d311e1d88c46a7b725a446c53d992624f5e4b48886a7ab1fcc9e9c7f10d25)) (q (ReplayFast.packedGroup 6 0x5684905828d2115568614782a520d1567e92891ff052241f2a74cacb13c62b044e08a7729d22912acec4f30b01566e8f5917d050e4872accc6b725d1565e0fd822f003e4a22a59c5d7296554962eb9524ab2b40f41439038ab270a8c8b74ae784be2b9aac8c7092881563e121915c978b085487d4ae785e245aa571cae30a9615545e24ae395ce1524571558d8a2217de2fb865aab1703dc07a802aab1315f4ac3c7b90a3a1ecaac2c1b903a151be2b5946eaa7f54fc49755838c82555a2fec895121e224c32880e308f224842fe850eab0306e40e7557fa5122102abec6110c260f62abdc4cf005555e62f284bea8d709dc38487030f694ad616482d7222919ce16791028a1b104428641698c8205a4a35450d8eba11e4261850d109513160d981ce81df05fc077415da55e0572077c0ef03a705fc0f681eb03064ad20e5c641250a05fc0d985bf030607ac0e5859f014e013c01541c98392184c0e9447b814e03f202ec5fd0986131448e867300ba11eaabbc6e32aeb249c4525573836619140e6557188321112ab7c1bf03d555b6068929eaad7223ca2954458e36451a9f2c0cd288923f647e844a837706ec9f255698c8e559a0bfc17f2509559e0d981ccaacb1b8c03f956390da2512ab0c51d0b01557e39d8840a8cf060ca33456f8c6e15baaaec75d214154be16192c70575199631b952e8aeb17ac2ba86648adf15bc331555b8d0e1d2aaacc89711b9543ea8781e0aaaf06e40e65551aaa25564aab91e9053e4192aacc27f052a0a4c8335557850e0a248385551aaa245ec82a828d22d55546aa89053053245baaaac27f052e0a4c9035553850e0a2c912555185060a0482b4d19aaa2346420a840b181134665fc840d1a315546aa7840708262feaaa7c40f0806104460d554d81b60b0aaa5c0532621552646f85b4aa8f18bc2cc44af895e12842e955458d9a1b2c2e955438c521662aa0c545123154fe48484e2aa2f1ab4a8b48638d4e218c102553d8e721cec06e553b8a5a148aa9cc6570851064e0b981928b2f11542cb553787ae4aec1e955358aca198aa99c2b1033154c61378692aa5f15b433152f7a5ee2312a96d0331f2e044c84b536f88fa158425f446788ce05a49b754f98de20ec49d1880b0b9a1f8c25f94f9096d1f9e3f3883caa571ce49515529882e0d0ca064cbd8826105465e53a587564e92a93c6e910154f4ea26941327a5549644794f0aa47190c39c84faaa4317c437884b6aa3f0ec440553eb87564faaa8ec0770241546e058802aaa33105c22055178d5620f2a8ac54f19ed544e1808120aa231c2413b531b8e064c6aa87d4930a255436307865caa171f7c2209509a9fe20f2a83c3b127b154160558276aa072354441550180ca5122a7fc7ab101553f6323941aa9f7008400980dca9f3012498854f788a2189a5cccb99109e2e6aa7ac07b0241539620a94e4a9e71f8c40554f18c52196aa77c30101c20482a76c45524ad53ae08094ae871f105c1a1940d075606e41a1838ea9d318a44af54e7881e539607081dea73b16fc2de84172739538e20481dca9c31acc37e8692a5bb004432280cb25b952b607194ad0a21537e071811ca9bb038c0ec54a583625292a6dd4db1726177c68254db8bb6175c5ca4ce780ee338247ec8fd1149221e67388870bdf17bc9c454d98d6a11c20dec1bd01ea079a243c4870ba552c6a5881d8a9af1ae423654d582f6024aa69d4a303a1534623e8522a8a3130c30453738fe21f1a673cce728a24dcaa67c7390ae21ee2a66c04f08dd532e2e881a4a8a3221c2fa9450a993188c28054c781c607729aac47926a903c6078802aa98b11cc35a8500a983191ca6054c380d608baa60d42d26814a8e2ad92a2a97f223c32d53a782f24e9c9618156869b0d343e354bd8d7a4c42a5dc54b0cb552e62e881a89267243c49954b782f206a2a59d4b30b3152d62cb94b38dce24bc32d54b18b62143aa57c405036251529f7c17b27dd52b630281d8a95711f42c054a98dfa1d2a960c5e32581529e41088409233115431789190b2d52962069436a947013c2384a138176284aa50c0a701b9527e31d81cea6c74d8c2cc549d920a125a330c5eb0cc1526e2d88196a9331884281548f83722084a4754978fbe202aa4ac0610121524e4878894a92350c4313548f908220fc31386b30e021d2aa46c6b91079522e2648692a9131fdc1a387c6a90f02a406e54858d26520e26687670a455206494893ea8ff161c25f84bb08ee114c47f86e70b29518624d8903920616520c0c18128c151f606584caa8171794a05451fa562147c268547b88fa1492a3cd41328ef50c441f44cb899613f29b9d37319cd51d63598748a8e713243134973830e25caa38c97b112e077aa37c7390f7151b60c8929b03b114369f9850ca8d34b0c09480c7019a51a2a35c0cd03a551a6952946782fe00aaa32c1e7037e1082a31c5bf254951861a2814aa8bf1ae4238545d898e148aa2dc6390cc5516631d8662a8334a049828320a82f130c28753e98c0a143a9f2c17f029500360068672a75b1abc2385363a70206429aac4c30a194d461a1838ca6771734408532d80a611c297ac4c70a494bc6357846ca5db11f425b52c18c6a1982670c39b19c13e8602280490b3d338e03385d288d311a42ce4b0d8d661ad440485cd096d25ce0c0802a92df) (q (ReplayFast.packedGroup 6 0x394e2538f150f12046418d400b89121644134800b000e01fc08c816b1d5a129c75546958caa195c78982cb114e09a4748809b000e585caf08efc8cd7013c27b847508e216440a982cb0015054e71d84ad1e2d002e134800b02a519a6353869d0d5219ac3348695005a000c0028033007a39c41658269116e23447298f571d523df41ad8f3d077a0d02729c4f708e238cc4098f892b72394a719ce33095a3ab273dc1f104fa231c46192d125c2081c1018205000600cc01e86950cd21a7435386a31cc20ac473882cb04d139c67898e9d1e3a13dc2cd954a9cc33abc7c24e5798a6583c13e8e6b1e52395c101889d118a1e1c21d8e609caf1a9c73d869d1cea1aa47388033007a38bcb118e569cc3195432b8e609e5339ac32a8657040a227446287870876398618c832105ae0414b014c53ac1e09f42e385c90b9616e46298f292c3a226c452930310d2398415582a91cd639dc73686a328ae397cb0696311cf1515e15486550cae58dc72a805f2c7239e4b05876f1cea0c94a2b836f084d58e602f82e92c2d58de15486550cae02c407f810306460c9c02b84270ede0dbc73c86c704413986b078f292c3a2294434889b25c2314c13e86550cae39847378f111ea60adc7b986a32c6a3dd4453961b1d1d58d632a876f0eea20c494a4e61ac1e5874452886911364b8432a86572c260c8c19280ff1cc21dbc7674e6184fa398437d88a71caa3a3415b8e970d4658b2730c27d1cc23c3c15b8f192c671a8cb18c6f72c5958a677788a71d01584e32b9613084d3ca6b07869f04fa195432b8e652c520af47858f291136229498192e1124e58c479a88a71d0a029c081806b00ae3bc416e9616ac63195432b96150dfa1dbc96287731e5e1dd43cf8ef10d7e1a743718f2d0cce124c7428e3d2c5f049407f562998a63994b07869f04fa0ac479986a3040a226c4358f271e4a195cb17842b084e10941b79628ac5f3ccc3518205114223840558f252c4e3ccc3518205114a21a479295bb0ee21bd479a962d8ef258ae418871eac530edc1e48f1f03ee0cf474f87bd1e6e0d8421c8f20ac4f0edc9a74c538c32185c1f68bdd07ae0d0c62996272c5210546385629ac4e195c5ed56278cae10442078be898a7195c628cc5117b2104c6324bddac4e31e45ee841518a52f76b13865717b9589eb13840b18a5589eb13865717d1589e206840918c958962028d309e5307c42e385c90b9616e41038203265e3ca401e8f3709ee204c74f4c538cae314c632840d17b158760f8827d040e080c1028033007a1a7435386a32c3a3abc15b8e711c5e395cb118e7a9ef7100463c4eaf9c9e3abc7c68f7b2c47166cae0562180be087ab0fc6550f421dbab0ecf85056e39d2b0dc12701fd58663298ddd1bb6213c6ea56178d8e087ab0ac6550f3a1dbab09d5f50849584632a8657180e35540718b249a33195c68c4b158caa195c5fd8d2901c62c52398c7310d25583e34f8eb2ac1b1954af8c7092be1582e32a87090d921dcab04c3a30729581e0588770ac0b0d8c0e8560381fe3952b00c6190c160742affc6550ca6328429a8c98a67319543298aff16024ce429e873d160557f649694f0abeb186430b95f4abf703fc74955f98b9216e4afbc811101a1ba49dc54f18bae53c2afac34307b557ce32a865717b2038c62d55f18daa1dcaaf7cb071602213c58255ed86b20e42af5c927115d579e03080faa67319543298b0115fe14c457e4ed19da23c2c1598e609da30a9c1568e648d3f09f472c82ad05720acc75c8ecd1d863aecaf38ebf086e1a7c7678ebb2bd63b0c75f84371d7b111c62a469f8df20b2c3be831911862314970892904ce0ef475e83591da21a7c99c55eb85920b1473e8eb52bd31b5496755e79d863b3475c86190c2e182c1a8835f1d7a0f6c7688843077a20d463b55e38caa195caf155e58caa195c16382d31e363a64af1c0b12bc301ac08155ddabba3d2c79082491db9577e2fa8810abbb5774797824d1db1577612282531dcd2fbe7938f0b05c23cd21bcc40b082a2fba1bbc3790b660ddaaedc5f10bea0252060c03b089621bc06055d980664a02aebc07100d61492aeac70305564d32ae9d2d30e41573e04f95ceaba300e494055cf8df60b2c18d92f704d14bee167831b25f6087aae6c0d10391572e23c85370a1d5726ae48de50a6e37ea6f0c5491bc114e629985391bc5378629e854f1bc1572629885431bd9571e37e8746ab8b179c31f87dd0b39570e3b484830a4552463219490ab8312b4357804908e5537e29a94de911f16a42d8865b111e076aadfc64501b60742aded07122f60a8c91255bba88209ec05582c2ab73012435784ad08e156de38186b7055e1d2aadac215082246f2ad9c3250ed956c61d78442ab5f058c2cf4fcfab5a46348b2823f1f9d56b6ad6823304963f8aad6d00b046a4702ac7c3290889523635a948c9faf3f5c124823d04aa3f0a7ebd58f049e08dc7eb558fab1e3f1a8f8d1f1240a466413f9222a3e347c4140829322e947c68c0828723e13eee7dd9101046a43caad5c0450129416e82d91970512420282dc28d050e416a835d20320d60a7c8b955a986da569e0a4834eab27569cac990670516415aac9c2912b25569e842919b0512481aad2d5a5051a0a7c8bb55a5a0da0a1c82f55a3824e04cc29255a1846e08f48bd559fab3e) (ReplayFast.packedGroup 6 0xc6c3ba866901aa04a425f8ec71bc214e46504669a67219a222ec6550cae1172334c6570caa029c07d80570dfa194c3b586bf043e3c04133c4f32ac1086e32a86530cae3d9c783805b0436087c1b7866d04ce0edc1dd8f75084610ac18b8319020a04643ba86688f07195432b8e710cae1e0c7b38e99021a4cac18b83b7077a0eec2158f411eea0e2421147838caa1bf436a876b0eea1e7c18d810d02323a4a335c6551e36585478b8937258a3bba005c6550cae19ac053810300d63ad41628eb88013000c62982ef2c1e1a7c32a865700120af415d800b0cd6029c32481031c7601ac1628e388cd7195433592c50ce23a0c1628e808ce30b241678eee8cd73c6c1648e98801709f40058ece8cd356747c146498caa195cb17400b8caa195cb0a800b1e2e3934324962f1d291926b0a86550cce4b14781400b8caa1a74102889d118a002c71d86491c62199c9628e388c93195432487750edd192632a86570636117608280fe8017195432b800b0c9258bc22e46498caa194c279879f0262160222ec69d040a2274462866906361e6478a8e930cce3c02005c655258900260018c532c1e09f400482b11cf238bcb0a8e750d3a081444d930300161174b068e5e88bb195432b86c3043e015c02f8e550162040a005c6550cae4b1472f82cf1caa02c422e40098006314c177960f0d3e09f432a8653058602ac335889b1142229444e930310d623844348927118a002c32480091ca23e2c34a8e99059e0b4c7838f750ce21e0c3ba878d0f263e1c7c184b30262160a3c1c6550cae0c84362c0e101ca2f8a338c657085610dc21383831e9d00260558e350ee20edc38486550ee61afc3b787752c1a582c34a80091d023c1416986a31df60f2477986c5067a19c4b1546c58cae0dbc213842b269d00261db82cf059a3a5c7478e950d460f243718e8709121b14110800906751b1632b836f06e2109c744842b075e0c8408280968d2b195432b845c8c93195432b8f671c8e583477c82cf1d1a11760308102801709f4005810506360874767400b84fa1954329800b06321dd410e8e511f161e343c98f871f0612cc2c1421d8eea029632a876e81473c0cb108e9481371dd432a8f631ece1e34384876b0d923d7a005c00b0cae195407f842b04fa19ac44d8ec526061094213826f06de3b3cb06876f0ee61dd435f831b043a1922005c42f1d85000e629960f04fa195432b8e571cf6000c158800b014a026c07f80a28137041404d831b0efa393a051c27d2c1e314c72b8e7b00060ac400580a508ba026c051866b11364c0cb1c8e7c8cd707c41038203040a4cbc01e869d0d463982334cec7022239f204dc1050262026c18d40a384fa314cb078e571cf6000c158800b014a028c22e4649abe63a0222ece311c9e1df4af9831a814709f4b078c531cae39ec00182b10016029422e831901460c6a22ec6550ca61dd43be87830136160c2598f84814709f4b078c531cae000c158800b014a57cc05143c1885e10cc7a240a39d1a10bc05140a585a20b5c0528e971d1a1a8c37b820502a72294434962c814b195432b80ff2bc6049471c400b856239ec13e86550cae002c16882d705aa028c05280ff020a04a404d8320814b00cc10188a510d23a5cb198e8c8147195c21580a31d1a3a047478437084e0e0c74440a3abc63ad2005c2b11cf609f432a86570016026c18d8105021a0464afd409b8f121df47c0400b84fa00cc10188a310da0ac473d800b0912036c04d810502520c6c03f877d00b23a5a04dc6550ca6195c2c0877506320c6c086843b01fe3a32005c27d01b61954329857d078215ea001d60f18a6395c73d82ef0d3e09f415e8e9102a6226c451930325c2249447d886d0006002c354804101460294324848f013613cc22e409b8caa195c78a86fb114e09a4749809b000e585caf08f008c933a4432a86570896134c22e8649020a043408c8e93014e03ec02b806b2c2e3c02324c31b00fe1e240038f150df609a222ec6550ca615ec32483c18eea041418d40a580ea19542e386530b72122425c84bd09e61ea42c08105025201fc02c8e7c814709f400580410d521c4473d80a509123aac05140a59d2209f41e0844b0cd21e2405284f301aa1172334c27d07823a4432a865306360414324845d0a761544709873d1bf1192632a865309e615f222ec6550cae11721e0ce910caa194c32b84d3014a0c6c082857d0782117678a8e4b0df6229c1348e930136579a1e0c6550ca6152c29a85471bd5029674886550ca6195c3ba87890af63c5472586fb114e09a4749809b024a579a051c00b0912117422585870c5e134c74886550c9219ac37d88a704ce09a404d80a5014619a43c484e3120e18241e08e8d1c8e049403080fc8cd3192418d866909c6241c485860910361d8c3af86c50a1d19ae71d8f1709663c543c4831b0cd3152caff400b8d2a1bec789400382a6013c27b86b508ea11c4244800b1d56000a0a9c2030cd20812001ce910d6a013c27b847102a61bec23a889b11424b8443f8269000619ac0b58e3280173a442448eab02a61bec019800b268e080a0a9cf171ca6054a755c69d0f061b04abb82048017122474880330406228445188a510fe21b4493800b0d3a3aa63c18e9d8d821b8a748c6550cae0b2c16882d71dde3a0c738c06b014e040a005c00b1e2e)))) (q (q (ReplayFast.packedGroup 6 0x94c74fd2f91df5233e0fa80df0006194c79b932b1d3608841d8878d119321744288d5e8f1b194c11141f78c32185c9d941f58006194c32b81f5084e1094b09836f076e0d0c3c683831e6e2324b058ea11f1a07dc7788f0708760b5c11141f78ca607dc167843b044734dc4278d3c83ef017c78f8f351e260ba4363836104463a7c45488cf03ed3e367708f2504623be2750c1f52c261e3430c860b05560aa4794836103a1232646482ab1d5a4ce411b8f8d1ebd1e360fa878d2c263cdc75055f3abe6095c1258ee6abe739341268e36abcf01140494ea1ac26000c99582ab0cae109c21283430b9617241c99339049a092c9a748d390b237623c6c65703ea109c2128343076e0dbcb09827d1e72579c1b28ea1055a0a9c0fb8e671e42234c04e8109006e1e32af3cf45000657cc99582af06c6579aaf9c2ab1e59579e7a888351e9957861c492f8abbb1b3c3c9534f9c6a3df4764532babba4cacaf38f210466092caf0532babba57cc76c41f5800607d49a7932b05de5774af395f39dba08e41288ed31efa38daaf3c231048a091c77a8f7d1c854cae9a781f500064cac75f8eb3000608cc12595e106463ad4acec5c907120d94ace8e34abc357747788f7d1c79567603280450456023caafc6cf2bbd3e267c48e46a8af0194115532b9d7e3acc126823304964caa9a3d339268e3cb67968f44a68f0934119824b268d4d3e0fa8003087e0e8c9978ebaa68f4be475653399dc220c4775532f9d6608c4124824726573ad497cc229044e1b3c0328e4c9e2b019411341f58c32185c32b8f3703ea3b1e1d1835110e30f6c21441f583ea3b0a338c2391df107d679b887108564be415a82b90ce23c547858f351cca0d641718f1f077a07d2338c82f1e6e19c47a78e671e1a3d4416b81f506b20ef479c46719e6e186406f861501720834001827d04720944129932f1d8e3c1c72f96290ce21e1c084932a9d8f0194763532f9c5e394471d810905ae1e1c453932ba5ee0c72763c1f90c32089c11586830d9e00ac763836303014be64188ecc9e6f000c15782a71e6e3ab4794835f1f023c74796825104a63e24032822b0d9e3e364188f849f1320c47274f819e4a3d1412882531c8e3d7c7bec0651e7b1b3c1154f299e523dac4168f629e6f3cdc7928f63047220b47a2835f1ed53cde78e82391e520d7c796c8311e993ca6418882f1f193c764188f3290e310ac00186550c32185c32b876f064a21c41d184291d360d441af83db055e582cb068ead1d8e08f4789cf151e493b1e7af882f1f113ab677c88311e093a6e74d82bd2c1658344644e9b8caa585496288c991923a6c76982491e053a6e11e82311dcd232676c8f2f046e3bc2438c0031d8e20c474d96152bba000c76388311d363ab415c88c91cca3cb408588709193000c76388311d360ae4464810910e13a6e7998f4d04a2094c11c8e4f1f0a3c1403286c9045523267898e670472397a438c0031d8e19543b7877504fa17242e580bb013a3c4c74d8037017e21c443988e111920f941db953907260d6478a831d059e20bc7844f15905e3cda74dcf151d363a7c41783631e6d3c56750882f06c63d4274dc25304723c0c74d8831105e1e741b18f8c9e271954b0692c5057d3b1e7928f450472094477c821b1c8d3abe30b860b2abd329e32a8eaf194e3192755ceab2be5329e32a8ca69d5f1d5c3aa8c5a9947195465c8c610eba328a756c6550f3e1dba653c759194d2f6e5ed8be9081e31c25edc41508222f6a755c6550cae1b12748ce911d060bac78d4e9185c20b7c74c4bef85b22fbc9628ef09d0f0ec4a1a43458b92172c1c88345068e1fe273dd3452c710f061e08f25085a3c82739c65707921092110ce7304420b5422e422184423c9a739ce991eea0b4c79a4e718c32182c0e74e619846213c60f46a78d4e1ef43e54c0988020fec1fa8c08994f1d5c6534e57913621ac19e4e558f1a228a729c43908763c82001c0030c16186405d81ce9c673b0c21d8eba98a70d5cb004be39d8610e475f493786ae07423ccc6190c2e17242e5865707ae0e4c21347938456007c349478d90e602fa3c4c6571a4e2ff42068d3c8f07194c659885119691a7e6438c89109e320a335caf91602215c583466980b6585a22ec2eb05ce3a14af18ef084430b5c1688e8f2bc63bea10ec4090816308a10dc06501471b54115409b8caa195c09580fe8017217c42a885b1c55002632b83ff07fa0fc460d4003ac1e1a7c13e865518a60bbc00180090066080c44d88a5113a4c0c9708927118a002c04d82c31cf21c0cb0a8e750d3a1dbc3b987750f3e1afc10e8e7281371a7cb078c530006002413e80330406226c98192e1113a231400588a111c2195432b82b10156026c051810505fa043407f8e971d323a34b138770814709f462980030012583c019820311364c0c44e88c50d3e4b8400582b10136195432b80a30e1258343b787730eea1afc190842b04360c5c213836f044210ec77c422180b6088218bc43b1ea5087624986e28437195c1ff83fd17d1028e0018ece8137028c18b831b0876026a051c6550cae041408680ff1d323a3410e92f880170bbc0f8827d057a0aec005866b0f06086cb0a845d0146043474a89371d01028e37e96150caa0c6c3ba876b0d7e028c49b8eb488bb585403a827d0caa171c32985b908ba) (ReplayFast.packedGroup 6 0x99418b8323064a392c7448e8f056a2ffc74bc2e31d712ffe32a86170c1658445ff87551082354a747ced51b323a3c7734e89800607d47258655064a1dbc19182011b32397c7448e97049a092c78b92f905c657d41e08b151ee20ef4af08f3e9d2f3c347a58e8f85c61dfc5ff4e8980061954192876f1cbe0c8c3678229045657d40328e8904963c3417183c1162a3d1c1de88eb1e713a261918e3b05c60f0458a8e49077a23ac71f4e5f9cbe3d3a725c655064a1dbc191827d054e0aac1548e4b1d073d3c7768e5f849a092c7c38f7d1ca1392e7598e318caa194c7188f4d1cce1bdc351803904162294434872509a6136c2c08f489c631954329824d049638c4032822b0d9e39d47c280390dee1a8c10588a510d21c9426984db0b023dfa718c6550ca638bc72780390dee1a8c10588a510d21c9426984db0b02392a6ccce891cfe09341258e951efa38c218bc265088e000c32a83250ede0c5c1918ecf1cfa19543298c03ac222ffc3aa88531a9d0c5e18b88711d323c1c16d8f1a90e321c417482dd1d0521c674082e31ddd0c5e13e82a705560aa418b88711da63c1472f81538d461bdc01c8153041521c61748e89046639fa18bcf071e9e08cc77642658caa195c07f83231d7507d61328ebb000609940fa8317180621c49954d359d6a08e475f4c0387620c5a34ac5c90b96582218bc1f5062e234a0fac26503ea000c7468f250ce2300c74b83a70d2919c67928f810ce23d12601c2651e4a07d4746800307461a547848f8d0f1301ac11346958006186430b8f530f1257b41eb83d904da0d44af186951a691e2616682c71df2578c787431784ca07d400186190c2e0c5c3c48c031b323a0411c82311d1239fc1d183511e123a3c1eb82cd2bd93c261a883a30c32185c32b84291e6e0f6a763c6170b92195ca4487c7069610a26ccc657062e099430c86171b32192434a80b10576111c76384449b33300c00181f504ca0c5c3c48d351b3221c600181f504ca1e2430c86170b92172c32b8f37088220bc7848359072621c2784cf5104723c226ccc3b1062d300e00181f504ca0c5c3c48ef11b3238f411a823f18063b626ccc26503ea3a14324869501620aec789835f088d300e790835f1e251e2675d878918063a54367822904560e8c0328e8904a238c2601c25304aa3a2471883a31e291e2603592cf044e1b3c1d18ec904a63afa22ed2c52766393218bc2650006300c3c48e9708ba3c7418b8d99259e1b3c36a87b7025a567421783fb05aa5792acece4904aa3dc218bd59d1e220c5c162878cab3b10bc16683faa58b09541288f4a9b33186430b83d91dde366477d4f1d88ba1e2400195e301621a5479b8d349d373c9c30c86171e160f646ccc3bb10c33664004c00910c1366632b83fb18262fbe20a8d9888bb09943c48e971e4e195478e84310f1a11745f78f0a88bb09940018f3708ba3a6c79a4e9784ca000c32b84252c2609b4af186951e6e355669a8ef11c7a08d476c4d359a6a08c411d8e369a6b38e41238ed28f1309940fa80030f12584c69a8f37265534d6b098657084e09940fa8e8500060e0c7408f37046239fa601c1f50caa195c6014d1d9682213c59d47899d0a3a3c2178d1d07f60b34110960d1d010fee32b8d3d0f1207dc1fd4d1d9d1e186430b8e8307b20b1c3c4426583ea099432b8655064e300e07f8e7c84cb07d400186550cae1dbc13288d3064603fc7468e9910623a5c15a82ab1cfe3a0c17082dd1d1e3a0421f8e89049a092cace92f891a720a43298c0311a6586442e8e2891a7194c42d88d2980720a442688512c31099668e865306460994467cb131ac5099632a876f0cae03fc74c865304ca1d5442c8d5e84cb19543298b131aa907d63298265119e07d41918325162658425ffc6550cae2c8460180e31aa12c4e42788b7909a356a0fac8cf03ea22dc7a982650c32185c58983d917fe0c9c68ec78d10b621446b14bff8caa195c58a83df17fa34d40718b16919f07d445b8f5304ca19545898f1105c60b6c7ba8efb258a233a589cb131ea52fe637b872096270aac467c8311ee522de13281f50caa22dc17582df07ee0c943b78f671e360aac4188f8a87ef195c1fb83ff081610542088c1303ee302a1fbc657119e308c00483f703ee3042467c65507fa039c6e548b784ca07d432b88cf03ee22dc1fd8c071a4a0fe469e43fb96262ff41fd8bf8962710042098d1a916f19541919611116e104c68e80e3162522de19196110ca6195c45b48cf8ca6195c430878906462c54b08840d116f213c60048618cae2184698840117f5218632b83f307ea301a1e0c6550cae0c8c1928b152c221dbc2068bff18061d547b383bb1e3509960fa827d0c32185c46783d92bf622dc7938f251e1657b41dd80a1074e09941e08860916f07d446795fb0c32185c1ec88b72bda0e9c1e084410f1157b632b8d19180e589469248b783ea000c7a988b71df608e41188f471dc60d7cb0148b783ea233c7888f53000609f4af68f75114e22dc46895ff2c0720bc7bb52918a124a42affd5ff26563b8c1b083550492091c7538f3b25f205141de836f067557fe2e485cb06be0d641c88ea0abdb3d4c00186550b92172c74d92c50daa3dcc11488351eee0d7caf655fbabf60b4c1648f10abf73c9c16f8f0aa767094c12a8e429d433c9c7a3823904a2)) (q (ReplayFast.packedGroup 6 0xee6367822e858f038c73e426584ca3c8476c82331de109961328ed3048a3bd2132c23904623b7210ec6cf03eb019411741438df209a204fc78d1a75000e00186190c2e182c0fa809f05de08740a1826505f20bec163835106be0ee41e08229044e1174367806b00ca5674a9c883f07b60ab415781370f662dba1dcc21d058e0d441328143013e000c32b83e70c32185c1eb83b91df608f416882c51ee23dd4b058f108773195c166954f1a323be477983b91add0b1e1328143013e0bbc00183f71d420b5416682c708ba3bd47838eef04a6582c781445d85aa0f04af243f78286195c213809f05de111a132c143043a07e404f81f50006186430b86530c1609941fb953908ba0d641ed82af04de21046b28d5d149257e4338c8531ac111760a1800303ea027c10e826506750fde00181f5013e08740a1826505de186430b860b1d4257b41a283d707b20d64157884284cb099430c86170c1616e41a8835f06ba4f241fb83d72bda3bec7bb8ea7047608f47248f712b823db42c9883f1ab10fde32b83e684cb195c11482270d9e019422e835104ca0f9e1d8842684cb186430b83d72bda56720a1c003013e050c1d182651d7e094c128934e867717242dc880c84cb000c04f8143074634d20a1c003013e050c17783f71ca619c20a1c3f704ca0dbc10e820f041a07e404f82ef03ea000c13e86570ce224dc21296131ce60edc136826f2c1a0f9c47488d1028608943c987bb1d8e0cf43ec88e11e81050e11586830d9e00ac0a1833b1e72094c79f49378b92172c0fb839100120d1c7a3825304a23dc472493692bb90fde132821d0c32185c1a8838307ae2ffa132c3a70b92172c1ca83931ce6584a10ec09f05de000c99583a700064cbc04f415384aa38da04fc27d0b92172c132821d07ee027cb098e730726583449b8f451e423d3c15382ab05523b747a681531ccd24de132809f2c260fdc2e585c9043a39cc1c9960d03fa195c212826f04da0edc0fa827d0c32182c49b820d041e0a9c15682af1e3e3cd47998c030f2658147634c0386de1a0c367822500563cbc0a18955067623444a64937926e099404f961307ee172c2e4821d1ce60e4cb0681fd0cae1094137826d076e0dbc0fa800304fa4cac1b283671db63bb41558eeb0fae300c34186cf044a57cc773804512aa00ac4a4814310d60cea601c22b0f26019435695f2926f0fdc2e585c9043a099404f96131ce60e4c0fe8657084a09bc13683b706de000c13e8201049a092c995836506ce0aac15489372be6393c71f8e2f0d9e1ab435180390f26082c3dd8e56926f0194022822b0d061b3c0158f851cea3cfc0a186a300720cec430d3670415027e1fb821d04ca000c2e485cb03ee027c1ca80091e8e3b8c126824b1ee23df472443f7843a09940fa800304fa186430b8657084e218404f893700120edc1ec82ab0552300c21883fb07ce0fdc47492d118323b747a68e670d4600e41054c19983239fc04d95e31c6e08fc7694c198466093412592f91d02026c71c4c039e8a3b84119824d04964be477c49379e8e3b8c119824d04963a7a04fc861043a09940fa827d0c32185c15382b3056a0f640048f531e8e3c4421c85c90b72171c2e58e6d013e3dcc37c8f5318a63cec1de83e725d609aa430c21d04ca000c30c86170c163c949958f271d360ab4004893707ad08761328ebb03ea000c32a86170cae182c10e876f0f421e94193884107d621840fb8bff80123b12430c6570caa03fc30c861707823b14004886107ae3a547408351046e39fa430c3f706890876767821d03ea3abc4708861129f3b0c2188ec491c3195469d88b99bbe1d746e443e99d6a3acc11a8e34843b087443081f504fa186430b85c70b92172c30585b91172210441f82ab056e0d541ec80091ea639b47888f3b013e1bec1de826b25d60fa245cc21d03ea195445c8d651ac21d546a948b98caa22e44708e2d0eba385a470c6550ca61d643ab885f1c2922e66ef87571bb5218632b83eb874e109a10ec003066207d430b86150cae182c10e84272c260e0c15382ab05523c1c7768f8b1cf2210411a8e51026a3e0c280878f09b6383210ec6190c2e182c7ba800907ae0f641a982a903a1002632b800910c208741fd43c18daa08a21a2c6571aca30142098d2284cb0ec4132431781a2073a132c1f5000619543298265062e3a347928323064a1dbc7b383451e1e0b8c60143458caa1dbc7b38f4504fa0a9c15582a91dc238c41198ef8862f099421581f5000609f418b83451d0a4cac79083c11e6a2ffc79782571c7a019411388b91e160abc7998955129e23841f54bff868a0f0479a8003265609947428317085607d413e86cf045208ac0328e3d11723b4404e802f020e0fac05f887311d922e645388b911c20f9c1dd83bd1e4e0e2478f43c1868a0994742831703ea195432b876f2c1a1b5478582292bea3abc22083891e3e0ef46d08d2f01ce30621a2c31703f609940fa80030caa186430a8323064a1dbc7258e8907823d3c776820d05660d1405c8f8704ae394403282270456023c341802b02b206021e0c265062e3a2400181f51c960c941918bff0d9e08a4afa83451daa366417183c1162a3b8c1de88eb1db50d16367822b003e006400782290caa1dbc0fd86170c2a083c15a870f27721e4c763834497ff099473e800303ea) (q (ReplayFast.packedGroup 6 0x186430b83ed07b22f7416f88710b8e019411586cf0fb20a1c1dd828d162a04bc72e47d99e8a3d7c1268ee08b8f34d42e382871c8e092c7a245c78caa3b84776828f07763bac6988d290f561d5469641f7813e186430b83fb07da0f645ee800300121e641d18695013617242e5839106f2182c3ec8cbf06b23a442e392e90d6e210c79481f68b8f013402385c716122c4c12b8f45051a399a589ce2f051a391a584ce75051a3d7a2e3ce3b1e2e095c786409b81362f742e392cf113e19d49748d348f33195c68c95ed1c7e553c2048d6e8b8f195432b800f0022040a04fc3fb1d72027c2e3879917c639f23ccc7991cb20a347614799800639f475f809b1c6a27b412b823f1d92227c75a45c796123b1204fc3fb0006186430b85c70b92172c2dc8799013e2c241ec8f111ea60a347278e6c96130fec21f9612813f1e641fd8003013e21c474b8f1b1ece0a34143828f1cf23bb47288f8a813f1e6430b860b013e4bcc58486531aba19c46b24b098ca62c4c6af86ad90b2358a04fc3fb10e20fa430b86150b92194c2dc880d10221ba435687df0fae1eac74c870f013e0ca4b088a472672213c0fc8a410d25291e5238a490d2521c632a85c90b721dbc3d288108f330fec1f480030caa194c32b88870f3210fc4388cc117d6332c66280e316120ca4468c853198d21c606f85c90b72234465e82e310e23c3440886cf197e08ac4f68ed500ca092c71d4cbd9e360b6c7838cbd197e3bb472f89ec997f1b3c35892e9001e08aa65ec5c90b722042468c6550ede587c3d387a513da32f446882db1e1a090478b4cbd9caa086c69a48d18c16185c42085c70b724b5425b87d91e0a3ab478088d11df91f6632a8cbc8f33000c1f4888707f619547888f530f323b8c3ec82e305b63dd477d8cbd8daa08ac3b9800f1c991f6632a865719822fac66580e316120ca43b787d88f33000c3cc8f730df202841f488870caa195c10086a3197a33045f58ccb04d2038c45e8b0910d20ca4b1a87d98fb2331a65ec00307d2221c32a82e305b63dd477d876f0daa1e943b989ed26d20f041d18d348f33587c3cc82e31ee91e66b0f8f750caa330466585090eaa3dbc3d68cc687f70fec3cc83458762110a0fbc657068a30146b281f7081a34ba5f6c70926990de6001865706f22fac6658cbd081a07dc65f43798006195c7388bf717da07dc1bc4e7180061054204840f19be07dc66a4e3f8cae57b4aa78d1918212fb632b8bf717d610445f643fb8f32000c71f92cb17c60fa47628ecf1cfa0bac1fd4e3f80060fa444387990c32185c73883d7069639dc3818277004a587c74187ab1c7e1c0c0fe85c70b92141435b86db0d253a0e001832c9cef000c1f488870b9216e460c835106b22032738c00307d2221c00494411cde3d4c38182a51ee523861399441002239323ccc8e10f32141400183e912961c0c13b80190156089c20b8eae91c31e6428283e90006185c305884111c24ce4738888713da10fc79693470496105c7c49369288139c63cc85051d4123863cc960d0a0a578c0fe83e9000639c460c80ab267e3a1420b838311c23a0c6434e7187d2000c32a8657110e27b46648bf51a0210fc0738d989867195432b80e101ca30ca3ccc7991ce1306660c8e6b1cba0a8473b47998f322f8e32a86572c351e6600180ab04ee19dc0fe933f079254cc30a85c90c1616e43cc843f042220443f28e4906ca012c5f1812f2b820cbc06e87af09f52f8e00185c70b962f8a3ccc657084e0e9c3cc4be380e62f8a757ce3f110d2f8e0fe80ab009609dc344815b00550fa61f48be29d4f02aca994ea19d863b341508eb29d3f07fc0fe83da9d333a64787828b1ec53a6614382a11e3138ce3878692929f3aec76182931d651e0e02f92fa87d31e0c4a78e331ce2000c74c812f07d13a6e7238ee1046a3be274cce330856000c19543e99d6a38d41f482431c923b224a7c7831ce238cc001842b065604bc4a78eb31c6a093c7648e958d9e0e9c1144e8f8686109a744c12f2a0123a6032808e87cf23a475d415382a60f9a742c2291d0319fc13b4e7f8c32185c32b8e3d07ad253e4a78e710006186430b804d06a24ba41ed86772a0939ceaba86e08f07253c305941b0f0539960fe82790d1200aa4a7c657085610944a74e579ec63c9414b8ee09cab395472b8ee704663c0a72bc241049a3b4a72acef51e9608dc76e4e538d764ba2727ce4f1ee64d7c78882871dc6394602695989c9f0a3c1508f111dc602ac13c804d1c9b19dc9744e4b815609ca724c6b11c8701349744e3f9cb23acc14f8ec29c7b0e0c2134e39870638de36782289c6338c47328e6b05263972718ce311db20a647704e31852a0a7c7924e2d9a1e215c68b47838f06215c42e8cba9c2f27ec4fc94049c2b06c4a1b4dfd8d62368602392e898333064151829f1ec534d6af98edd1c86093c7a54c538cfe1d2a60ccee1054a3baa601c2832b9d2ffe71688571c4d234e46986531bae377c4298dda926f391c1238ee082a7054c72682471dcd054e124815291d33acc11882491d6a087476448d18caa1854329860b0a5a135c27d8dfd1c1214dc6f347d98eaa3dd23ddc7bb0fb23b641258e3c8fb309441228e368f773c8476e82471c851e362598092867b23a4468833c88bb395410543f7952e2a4c4278a8a87cf3b6471e824f1e5d) (ReplayFast.packedGroup 6 0x2d22782c5e91e093d1e1b6956d0392530435b80cd25d13d169578f02878b097c1e24f4186220c545824f3fa99a3ccc2374c0987f20fcc6b743ef98120fbc60d4f3b801e004407c4f3986060c244f64ec98986038c0ec94930a1d0c2e188830b13d9178e31d85e31d913cde8c18eef23e53cd606b8f3382ce0722797c1b70192073a796c44f0b16174a793ce4f0bd2517c7824f218b7e4fba78fc34902ee052a78ec5bd2995133e0bd8072817306dc26780b89e3707fc0fd83929e33487c914859321b13c5e86d924b0b2649521f7c3f307dd3c4e25f84b90d5e4c42788c0610086024a786c1b503fe0d3c34692ae920715342a4853316b112562c3862f1245021648184948107020c0008084939f0db41b287c1069d27364e689cf00553c2e4f289e700553c260bd808903453c1e0dc93949e0b058c96c4f038c8e511a77ed34102b64d840e74efb8c8206e42cbc16b0399158e2b1947a830718bc2cb41478306051c01543ef87de0fd4608479383f61e4a77ac1fb2bb9329e2ec95408167183c05949198bb22462586c6ab1619328e6538ca29de73784ae445398a7a14e2778c62929653bbe13f95529ddb0ec4a854eeb82ea539a2cdc6b90b353b9e32395809dc702c41394edd87464e72103c64528f907c60f8820692af0aac4ab4edb83fa4cfa76cc2ab12953b562eb862929693b4e0bc93de9da314a429384852af5147e2c49328816702cc28f496f898625ba767c1bf0cae208432186269d9b01e4a894ec982d6167a763c4c32b9510be9e0842d085e446a762d24320f2137491e43178c8e0c5a761c0d1057d3ad62028409145539e63238e79039e1894762929f02d6131475a94031d66113422886890d1a1a44341867b0c1221043a584fd0a5a3b0a762d4030d1219ec304856f0e96210273cd4031cf23afa761cb1329d13afe3ef883c9d774834919828124c13ae62ef85db157d3ad6a0186472b02208473c88409d6705840e481a1025e111a508c64514213a16344867b1d0a1d24757c44d08a21914069857109f93ab60ce84469d4b191c9ee81ce9d43191c0e74e9781760722742c6451d2d393e3208e4e9443178c31a859c8acf1144344844f0d06159c7424a19943228a43aa8a209cdf39bc7e98243049e45a274cc8270c4d3a5e226845101a6140a748c65517d53a163b685229d071db42954e798d1219ec9464e7781a21cec0e78e758c4a2102738c75d14891d663ac8755149939be81891e5046a46a2694c577011924ee7eb8d29127645941238fe29cdb416c83546098646111a1e1c07719990efe46a860906fa0dec1df83c3046a45ba735c5711ca9399e312934a9cbf0804ac982a12b490f2e1e586269cbb56ec15e4beb8c8e11442c58bea9cb31034a634e578ab63952553c52d17ba395454cca990a62150c54d4a99954e14dc54c4e55889a1144a914e4f8bd256ba71fc1b30c4d38ee3158531098654fca78408d889a113c04685f3097138be22684510c861ce42814d998a5e53b26aac017003e025469ac577011d34a67eb8fff230208d48db4bdd889a113ca904b138d262c4c42c885f10a62b7454b869319b62f745634d198bea50a25eec3b10fbe202c32393af107e189468c8d2913d655a462495a7088e073c1b38bdd1c9134a63ef8647107e185c9d78a7d0c5253c44968101295e299c66389c712be293268cc44d0aaa152429e89a915664f1c55e4cdb889a5712663c5f50b16113c3fa817d0ba533061da93b083b754940ed4cbd8c8e2fae41081b90c4d2c4e3498b13151621545694be38fbe4d2a589c693162a2f8c1d887750052009400f844315a6213456787df17d6202c19195b311d627ec3798a410be21d5ca149435069e29749f0821513c203e458990a897d70ec43ba80290fbe20f4405874b0c86506c1a794290be21bca5f1c69307622c54569884d159e1f7c1088bdd8fbe0d9c15a883c962b0ec42234b1388a2113c06f80e70a562ada584ca8308aa2a1a4a7cab3154a11545634947852e0a2c151921323ee41e4055894691a74adc1eb47d981da133c29247bb8ac24bb22cdc59b08e50f9e3ee93ae84cb1b24382869282a7000c0a989ed0136253a0a9c09b02a6002413283a307ce35520a9c09b0fb2054c36780090f7621c61d18228908724dc79247d980ca00243ec83a3044d1f6604d932a8f33003c00c80dc8d2b395c34a829305423cca34aced905363baa23ac04f0d6a11d2004c09b00060fa444380091c621a547928ed9050e0a847858ea71e651a5604d800307d2221c0048e310d2a3b84140829b1daa3a9c77546958136000c1f48887001238c4149827f1cae3a9c78745cb967636fc2e3c5471b690de65478a9710a62a2a004c00300120de41ae85c725d219dc0018277015658022e3c60b06f20d7430c85c687f73a947b585931ead0de600183788013000c004837987f64ba435b83e90c2e182c420837911a50fee02680512c010de60fc86770cf657e2004c00307d2221c30c861706a20f6c1fd800906f1171e02681d087f7185c1a8861907b6195c1d384228777213c6e443799ea6186430b8f1107b2393c1468e6e83ef336c4298cde813f0a24735409b8006027c30c861707f60fb41ec80090f320e8c34a809b03f617242e58391068e0de45ee81f71b320eec7868ed504963a641268e3b1e2e4da435595dc8777))))) (q (q (q (ReplayFast.packedGroup 6 0x3df41c9470d8e1a09daa47c1b90196036ca9b53999afa214c6bc4f1b9cae4e62712c17d0fea0eb478d4df7876620426e9c56b0de21ce43d84dd19ba2215c42e8e249ba337444278dd28bf337dc427885d1b7516ae0ef81dd0b5617e2786c90b020252b23f0c8952b1a243c2d4851288d31f842f38468981306e478643ef98120fba059c62301652c362f88b0ca67f175caa153338bae58021a6c7f70699060e2ec81829e2304947884f098be63c22998c70d267d17ee1c483c926624ccc13d405d8bf60172a30c5f129f117f6323948e8a1b14ec2fe41698fde14320aec16902b94d8e2ec94609cb3176c9b145f7881a06c4071853f0bed223e37588088bef396444785f6ac871774b2156578b5e212ab21c55101c6590ab2ad4892695594e39c8ebe8993132438756518bce1f749f5533b8b764ceab27d64f10ae217c5b8564f9682214c59e564d8daa4daab25c53f2c9358fcafe5647884e0f5ab22c85f16dd590e23c85f6ac831cf4281563f8a7e5872b1ec1b92b7d58ceb198bd69bef36e442b8df692d714fc07185dd0c9611e449685f7121625aab1dc29d20ad58de3758810ac6b1144226850293df0e9c4f7561981ce58626eed6351bbe21646ee563590a6213c6ed4bbb909e2eeab19c853109e2f4a7c4cf8929e158be1cd8968ac5b2f4c4278bd49f0f131c7c3562580ee5892b15c55519cd4f2e2f393ca93df1fd41b3880b101a1ac42df85f113de0e4ab14c6f10975589e03e8ce0ac4b0e6c0cb5539904a1d9ca9c5621803e009422780f90a49587e376880aac3b242c08080e327d3077c0ee85b127d1586e0b881de88830ec422055398caa131c2ad953928b958661fe81deac2b10246b3561385f20482b08c7d90055583e3a282c0a9ef162ca7b560d8a7e36c2b04c1072105580e28184ff098e160a7a4c1ff1e9121fe43f88f8ac0318a42ca4d858aaa14fc6c255ff898e156c28055fb86120c3c4f6446b88d6167a275c4f309d6148a47ac8f5127d52b607194acabf3043485a4f7582b63dd2a56d4ad0b62144aa71c1b129c557d6263855929a157ce03c8120a733191c39c84c70ab64a8cae19399291a50c22fbc8950202243c49685f70a1d3e267c4892ca96314fc315865b125a040448594b0a97718aca5d4c478d264adc62345f98bf2196aa58c4c301c652c20ecc1d9295a17e448595ed925a514aac6c8950202243c496958ca9c70384a7155e58c8a16542cc8453029a52d6a5a84fca0631fa40b59349107a189481843d587aa0782a5cc5bd297157867578a8e9fa707fc0fc836506ce05347e955dd8d6a4c4274fc1b91d3d573e145910aab971a8c102459b80a6166aa2fc8ef115d3dee1f98f7aa793167ca2f93c8aabb039caae41c182b20702604c401181119a61f984011b3910ce11d8668885b10b4219911c9e8b3d14799c0cd1e655726217913eab5f07fc0fe83d2a7a31cf419382c2a5eb05d420793d08abb157497a55a9881234f2acec161039133b6322862319da4abaaccc623039d56163458748aaf70e8c223556d87c244c2aadc06100553c7e5b28b4b08aa2d520e0c1c11e3d5316a6284fcaaa7013405582ad1c9a09daa60d4c103b9552e3228f068b2f19042cb554781b6072279cc4c70aba1402185c69d10c10c0e1818f3906162c0a9bec3a526f955060d88e5889a302a4268553f80d603e29aac52f26a954e62e08626a93b5274498553383722842a92c6452a47036c0e755218e7a036c28055138aee1ee2a0bc531282d4d9e7278f270c82058c9b3549381c6130ca49550b855a03c2a80c27d290d53a635a846ca9cf191cac254dda66e12f2a65c71109c5524e0ef94932995534e92b84dd2101532e29a850ea98f484c15491f6a66f113c99b487990f204827a0cf41196d53067fc811e9d93194426180e30a6a3b240ec85ad124622427cdcf9b035552f62618494a9131844a444e8f87b63a3c1ec54b58c460742a59c0d125953b0e1938ec2a95752ac6cb84011b4d52ae1f9840d1bb1522631281d0a8fb4d3c30d852aa88f4db411752eb8cea4baa74cc68d0d12114474c4e838d06113c34484511d053ace1d78eb2a88710a4221540b8cea552a9f7c00f01b94f7605393b2a78305f41ca53b380c203e29d6c05529794e76a46846c9e0700640db8f02a72b56a41b35387814e03e29b3c04f03a140c632085a525b640c4a6953618cfa1a2c3a5534f844e08a4037936ca68f0714313533f816e09ea28fc4810a3d4ce633c955aa65f1c0c13c532983f207f415d52fb8b7a16fc1c952f9894e4eb2979c7030e8d4bae33f8746a58b0c9422347bf8f7e209a94fc061011d434e8699138a51b1aec1598e42a497491c8c7824f2019434e869818d1f7948ce15480f0a41b1ae40279310a35305c4a6e4f4b8c820d7c7a5506b856e1d3282dc5b90c4d40c635986b50b492eb61f08bac9fa71f24aa340f181560372076c0ed01e139de3238e769f173e2c20684151a553e2e6d384091abd3d2e96d8f4a9f1304047754f87890a14aa7c2c6410c4d3e0e307862303993e064b994429eff0c942204f778e561a4a7bac1b503013dce07082f5023d3dc60d9928503d6029c0a34f6f94be29840154f6d897a52ac25d4f6ba81611d425d4f5182c24e1a7a7c06501253aee38d8eba9e9b149c295847d0b093d2e97185a49e9307e41b24b498a86) (ReplayFast.packedGroup 6 0x1f048fc87c3173e357c62f839b116e10fc192956d198947e63ef8d5c8f870dbc1db87c1087e1f5c3e1968902ee0d3a808c0770bb64a7470a4ca7829a55a23e1c1612b3a4a341b2446788ce4abc9c947c1887e202c3e087c3064a0ad46ad883d23f11f0e3e0843f147e1f0a475c41908360d3a3e1c6b11c9208441ab81c88f8310fc80887c12d263314653880a8f8310fc4058ca7087e0d9c47590110f82317c947823323aa357c9238d5b0f5654243e191d0a51f329c21f836711d640443e0919f1abe491c6ad87ab2a121f0c8cd524798be5a5c51f8775109a0cbc6ae928f107a545c9235697849608fc8b0528fad2e08cc7ed928f23a55a5e7e5919d251f04d43c291fca48f1b2437e8b12a3fb47341199196994f10fc1b387c106da05341928c5f1ab6329c8fccd5f232321346ae5011887e44c4808843f06ce4644662882f1aba47f48fc883d0f56290451f928ea3fb1b7440551f9a31a0a1c15091f92d2e491a8c8c43f101610fc1b383251ab6317c80887c106da0534653882f1ab9329e36e8a41147e3afc94487450fe61bac6a393752cb635046ab8b9f00fa329a808c43f06ce1f045208a3f232247f4191832518be356c40588eb1abe471c42682351aba404475f92890fe61bacb2d8096a3fb331414382a123fa4924b4bc3c912955a4e21f880b04fa290451f96931aba3afca84928faa2e4d2c32386252862073c947832ead2710fc1f08d2b082e347cb4a9693173d5a56b2d96918ba25a223e1c82d1ab91f063e087c30d0219e421f880d2cb617c45cf83470696347cb4896938736317ab48cd2b1a822e7c21f880b18be1bcc03e83250652542466280971aba0f84803568fabaa20f29b1c54708aa4d8a3f3c7330fcd543e3b394d0aa0f11e429d80e32a1d4d460ce804502564a7a7b8c2d10ec13d169618f4483d30eac3fa8390828f06fc0f495bd02ce3dc40a381cf016255f25b3c26d0055234e20b83b126a21fd41a18edd27d620443f181b90d9e234a5b2c41908852d8e0e085f507620584ace8f512d12111c78e804300c6535401593a301920cba5b0c215239126664cc92bd16c126664cc8b66967313144cdc1671ee12666b478b3913362664427885316ca541c5b143c590320f841e2541d8bea5072b47d2bd16c2215c5b349339266196ab46c73b1d7d51cea398692a72f1fd49cb53a1ab3a5a2479a80c927415a2e0bc968982c25a1e1d993b0ad0b0e9c9ec52ad907e202c40686cb286102260bd8089255939d63238e74ad071d1475f55c9872e111aa4ec7350d254f262ee84790a6e527432d4fa19f424f22217c7e30d56202a216d5c9085e10b48984e338b16163430d861d1c654c2635293089bbb37746ea8dd9109a375ab40c6af08e559fe26b848f089559f6253846cacf709f43a553098b264cd498487d08f9b164c99a93090f9959e6038822a8f9f19dc3b645578ef614242ab41458f7a05143e756778b7e0e14b185675905a1f2a135c6f904d559ce39e84feac6308b4117806f0ba521c6367887084170a84b1892d3041539ee73d8208a8cb51942134673ace644a433990a0ace759cc16b82e921f159ce84b82d12125171e2e38b3aace300640088092ab4b06740e45593a23a08c487e50dd821640fa86ac0190022023a829d5932b4a0a94147905291771df45fc4877a43e465411891ca896b12d401e804121b912d686a803f2329067e0cf84b5012d0cfe3de833e81d3028445380e910ee22ea134c8af117a001e10f800704d14fee9fd940283270e640c9566f81ce05d40ef53f18bc24fc2b36c62b0a96514ab35c0db098959a6030847aaccf242437384e08b23134c2c884551e7e3edab32c16701ae0742a6ac1a529aa0682ac1c1632b05598e23f84bcacc3009400b80dcacbf008c00a80dc8d731ae4a51563b8be217b42c25601899a14aaa90d521061e0c4c69c552196420c4458b40218036008407e4a13ac0258ea270c4550306284c270546f836205d420281e0a0bf1914263855b2a410b3616682d523c5415682f9054a81f17842d8818b09314fd60bc959d1ea205849528125008655cca5045978366165a9dfc70b04f1374e3ef95089437191c3ef883f0c4a4fd250ac52d03b5283632b81b329ed0ea61d4940e941706cc26294a103cd28262de85cd0fea1fc43f98a150de21eec2b084bf10161134229948300921f2435c86931416289c4278a230fba4c4450d8dd327364a9ca3786290bae16543a98a0d01be0bbc48b8a09080627b445f8a17842a0bb250aca15142e33dc4278cf52c3e207c39394970ff64efab0fc7f30fe21a4c9bd961e890b148c293848501f1597600c822aacb717d44064037806e02fab2cc065012945e68bc918d047a457ab1dd0e721d2094c87955bd836607aa82fd05f2b7a0a4c14a9084ab7b417c83b829f2b79417e15082a3052e41c282ad05f2c76415415295bcac770a6cb1d505fa306417c14c919aac0358041248245226d5806892824d2235121e9b68486abe71fbc1be558d8e165102a28c647294d4fce0d98316a5db52244204ecd8ab24bb2303c64d0c565142302c5531d9916ce2a895f28a2b152ca5f8eea8a1716b4285892283bb077c0ee85b10b661814303851527e6212a2d5c92d0b55476e208821523b5550e248844aa9f30ed4aef54ad876a17d40be929927521fd4a1393eb06b6)) (q (ReplayFast.packedGroup 6 0x1f3447d87170cde251436f41f58126025c031968882ab0a3c142911d251a452c13e804d25d219d4724914506ba0d5c898912b02aa12242488fb3025e058404b41558f7a0a3c0aa8fb303ea1e2c372824128ae43f20fac7bd0d4224fc495967482ab1a8401a825702aa112c38d87190f962334372415591f223ec4b189450f961c5c37240059e421c4413e90e502aa12247d0910d000a44246bc910b053644143e8835d219d00163888f2121ca05542448fa1221a1a8481e911704fa35e4885804d1c920a6c41a92e92222441433a87d1219e0d5c88387bd0f9625744b2930310d623ec26090f71286112c0028035067e3eac1b781f492871c4479090e502aa12247d0910d0d4240f488b827d1af23924888910b106a013414d91050fa2433c1ab91070f7a1f2c4b1894309a6135c38c910f0dca04cc12b80dd1f56058486a47d1807e1f4281ec27d0d764ba40268d78a06300fc99a4fa19e424394446c27d25a9055679090e50e2209f40aa91111c9235e20aac1551f563c84872827d25aa44343888491111a0d8c88b835d2216442441a8257107a324a446c1551f563c84872827d25aa44342488035111a1c448678d790fa34b5488686a1251a445c2c9933511f2258c88588350fa105560aa888da20a0a6c88541559e42439413e80470e22368435d86bd222e44346bc812f2ce2025c06e818902c2134c867888d007e164c0aa419b80c6066c0474f05ab8212b478280969edf23dc38e4d799af2411481e828f20953cfe87290f5051e43aa793c04f08e24b6c9884f099e123c8615095ce9e13444c14391469dfb1eac9b24d918d86548a6c7c04929b136262e688089b0f361c872829f2215361e146828921d536161ae81c89b0707246bfc05125d135e66bc9113051a451a6bcc2a50522442a6b5c8f50dc921fe343874e82ab21fc0aa4d218526442a054c74d0e96191c40f80a899a3164c01f814498db4b0c9f245eb9e4e11ba2afc5eb0abe5434a684c0f921a22449f44ba9a1f2439c11a8fac9673519c2e947e988f214ec2894259842a09622d2c6470fd205ac2d29349206220f427b94889653190c3a294a694bf1f949e54a0b8eba212a2f4c5f50766069a233c7f30fe24a221e1d4e30a9652fa0e5c29d2035047e03c93f1087a048207ac0f51b12047c6bc88571b2103d607a937f1b1d058e0b592d8823f047c07a8d8e823f03bca7e83b1288504762d993f105de572207acd91109e4af46c440ef823a4a14ade92bd1b12058c5d48a5f14c2047c2218d87072e18a463680ef01ea3ccc59440f594c2297c08e811f088631b495e8d891b0e18a41cb8445250a05bc0b18ba9020a0f0c2a58d83280a0cba077c16f14be29840779467165203d46c283c2823f190459c81ca823b4af46c481631752119c6c185e9165259b449c887d0a9636442158a5f14c2213c6c786472ad2131405d804b141633440649467254a037c08e811f00ee0bbcb4e844694174af46c48d91109e363cab48647098a012c2f4846704fa282c2df85d11d0d17a66c892bd1b12297c530884f1e8a363a233c1b308ce284459444679a4210646b5940519a2097c32281b302c62ea452f8a6105ea131406c80cb28ce09cc9529105221610fc1f08d8f1dfa01843778fab00f235fa0b1d6a102c6361c9fe8d8308ce35fc22a8f210cb21614594854b1e7e4552233c467181e36440b09569109e363a233c16102c6361c9fe8d831e422ca42a594f1127221f42f98f090392119c06480d71ede05dc1da81a488cf072405d8f21165233447b98d2082c74ff46c18f211652297c53081630c8217a463696a10cb2152c7d08f0908cd3e865948d7f0b0a3e8403d8fb8a7fb19149fe8d891436363c4278d90a80b1914b354f2194be29841da959d010f17d406380cd1e42021ca02815702ee4ec2790cf2103515a862f78d88ad3f102c3ae881b10955a7663683ab190912fe2f884be8a3b14743b7430d8c8a0c32b4dc6452b32140a976c64725d95a660ff81fb07195a4e429884d1965550e173884918c934fe34d9542800f1b1c37d82dd000d14ce29985450a5e3542299cd430a6634fab43d205239e0b6c8605523843e57ac3704df78b9a16ec6fb55098a8653c250bc2f9142d05660bb81592d0d4d5eaa882bb110d4b36966870326b609e25f9c8870fbe0ec4223950917e6214c5fb528f82f24a92186c1b92a450c0e1818887251e32141868af8a51f0c141838b3c90df40fc0838fac818721bc06140c1892203024e9c1b313aa274c9574ce382f6338a268c4d10c4d491e117819b26d9117615186a308b9346e6938bfd080a346a662d2bd198918de31b92bea3f310d489f4933a6aa177431589329ddf1bcc3fa93569a3f049c0f34b9f973e555477791e8973f45ec8cd828522dd1f0e2f3863f25591f063e18d2b1abe1f04662832523f11f063e18d2b082e347c6af87c10f9210fc13e94fd1aba491c3f28d570c622e7c19488b6973f317c5208a3f163e2d8c5cf943b00ee05347d895570392435432293fea48f10fc3e18d2b082e53f46ae8c5f1a3e357c1cd8b9f02c25a247a8959d109a3c740bd812f0086356c9d18092a3f3356c42694fd1ab91f0e3e18d1f295a2e7c6af87c118be491c66291f90fbe35744268d5b06524e9458f809700ee3eca8fcc3e123f1491e6af87c1064a356c42691f88f87) (q (ReplayFast.packedGroup 6 0x82c1778cc9042a10443ae80e505d900b64f68cf500f615440828a23144a00b44af94f9071f1fcc3f8838e92bf27b467a807b0aa20fe4374820b92be082a24cc499242e46fc118918a893312648bf823922c5126611982452369082e4f68cc905f23ff490b917f28ae08cc8da402d93da17d466484990dd21fec3d587a512be3ee4a2b94ad19a608548f091e322c63bfc78086a319c6024c8e6802d0415257e6fe8fb8893333244f685f507f253e4a1385d10b861724669934f042a477c8df824d22c60d8c660408993da022c5118a25111620ec443811d0bea0fe424493a30de24e9450485cd0fe61fc44058cd31a0202241c784b706524b546648229161e085429f91df22c609348df408981160fe444593a309122824680883b110e4e9466986f110161fcc2e889ed1a2e0474660808906c608bc24c87a7199208543ae9169238a09348f2449987f2222c378880b023a4e8c2e8883b110e33041b18a1313d90e3e3dc94e10f6d022e427862d111620ec443811d0bea022c9d2942727d633dc36e87c9071e2e4c2a1853719fa340c9d4859b278d0e3e9d28cf70bba196c49889050bba1fd40be85f527524a640a680751de2508c24c8d0b1a0611dc2c486550ba5022e427811d19aa022c0b0883b110e0474427838f0c5a222c1fc8f1d274633dc2ee83f90cb624b40808447220e0ca4588408b9076221c08e884f144e28a444583f90a5a058478e895f2746340c5c98cc10342173c0bb817b011658424afc88b023a0fe429b8cf71e3a4e8a1c7d68b023b0474100838f1117222c42788591a29222e68b88531a250e3e08e8201173220ec443895f109e0e3c669884f07f233240b989ed2c5e237444590cf1737500c587438f909e288c2ef888707f21fd49d2937719ea34243148bc517e22fd40b88b9b029a0e3c223844319ba0ca41f681b1201e2c3a5f8c07d13d92f166248886973705c472c81910f92220c9f581011dba529466e495f9732221c68b862d172e4e941fc8c4917ee111c2218329082e332c5c9895f19bd2e5e66a888707f227b4223839b0652332c5cb8b10972b05ccb174201840227b2585cff51fb208c47e44201972a08045f88171023a343c688884d1a1a20ec44383f90b42536c22382ef0652331458580e129ca01dc449889527ae21ec0c8811b029a3a5a100c11d172a27b410085a129b5080641d88871a1e34444268d0d1892333c1cd81731a220fe45b28447198a0bbc194962f1616237446d8077111622c40ca8259029a08044e781c92ae653ea08ecbc5023a221c68888551a1a287c50e8b9a978b0474443885710be34545138a2917370fe49ec4b9780ee234610a8942823b0fe42238dd3023a234450e83f906de1f7c75f842f116608449d78013ab4e0d3c1b6801325d1234696c811d11a227b2459c81d11664ce2468c3f90fbe202c5cb836f073638dc5e288d11995250e7d88f1521f504761fc8943023a335442992c901e904764a1811d085631245f94b939622154467b4943823a250c667411d87f2047450e8a1f03ed18167fc860483ef111c9ec87df1d7e4d2c197842f0c4a207c508874a823b45540fb811d0b4a342a08ec1f717360fe4b2893a5172633bc94e817119ae5294449889527ae21eca018cc31332038408e4b9baca2342c4298d0683ef4b640fb8b979736214c5cb41f787f2110c1f68447253a07dc0d881711c2a076c448852d0dce3d1c3e493eb101620f42dd85f125b6214c67985430a6e33ec67f872d261a517296dd5151a293d1e99f814d07f21f7c7a3832ea5b30fe4964cdd3088d4a7620b8442a2ab53f40ea83f92885403e2a881da8a2b18ac28a4d3f806a34fa7ced00f1fd60b8c7ce512ba38209248d85117ad2e3f6a889c40f2cdd341632284fa99e305847a44cd9a36642b416d91e888cb0e0c1e043f9a57a0ec444383f908ca215c1d98b9a88cb0fe41d98b9487f30ec4443883b13da0e5c0c483f9143a287c68888550c8e343423283a7199e506c3ef85a1108a05cc66c8d050be220f4678873900fa33e49ce845522262fc47a28b0b012e57ec2a38ffb0f5a409a889d29d29490fe61d888871076217c42b8d1507f20e9c66a43f987f22fdc5138a2913da1f7c2d08f45107a342c58887390c52259467e43f98c8e289c514888702e20e9c66a941b0fbe168442283f919be20f468585f103621ce467b81db0a8633f2883cccb1dd62fda867c5df207b05ccb12463fab8a1f7431f948d28f140c61aa968e9f4305ccb17955929c93c8697a95591dd538b69fb9569085136661148789044e1a0c00781d29a731584a6849658a96339a4b1c62f26c525769c08194928b14b4a2c494398922fc241dce2d10ba214468845d58c56196a232cb950bc2536c67895c50c7e1f74232883b172a287450f85d50bc2536c67887dd27a524ae24494e91b3123e602c849100fe558c37248cd8dfa1e84a3a486b8dfa1e843a540af83c602bc242c48501fd1f4669c8d5b10ae358a3e6cc6318aa217462f47cb89de4be2337c5250ee5055635794a28103249c3724031831a00c4040400582aa00141478f210e2209f479f92d5228113062e98387288d0cfe36186e32bd64b220facf1d2bbd05563888f211e7e35e40268005051e0a1488e827d1c924a348a2815521a2452c19f848909223ecc09781f4867f00fc35090312612) (ReplayFast.packedGroup 6 0x2f7454f853b0a5e267c7578aac823f265c42d885d080e4af456593bd112a21ec487889327ae22440d88819004a007c2878aad1d5e03ec4cf80e3023e42742b58a9e8a1f19342618633124616b428780e71481265e4cb93bd020224b40d883f302e2101c4c0844d0d121a3434886830cf64af458989ad2b8a3ae456985d513731134ae289b9155e276c55549b98c8e1134ae28451137227c475780d31582285427e49f1889a57144d0899913b72a9c0ed49b9880e009400f81050a7e038c2d580fb29e2427454e856b158126b62038025003e2b3c56a85df0baa2ac475780fb134a038c4d645d58a6217524d6cacf0a7e52c42d58ab1154615ac84e4997880e27ac4c0c85710aa214440d864d13024ef40d88891257a2b3c4a38acb0fbe20f439c94bd1559047e0b880e3023d26064f3937f13c125fe2bb8bdc92bb113456395c515b9251e2268acf2b8a2afa48dc44d08a23412329c7f50ca5101e2038a85257a246c55b456d8ada395248dc8571579240632b81bf29ed194e32985ed1e592366341801f04551d9607e92a4880f236455a868d00521a441d892bd156e1d9455d87df0c8e53f455e8a71123629641a7939506d205844dc8173080e276c2628b150566288a203c4070362240248dc76515761f7c9a5861729fa29c41d88e79132e2af495e8ab711b22ad46248cc72852276c4dc85f1036210340b8900f153524267848f3e8ecb4af43b2490183b6214c5538ab891b31134ae28abb0fca28843b2c765156d22de3fa8657030a3cb2433c68d0d2219ec344868316251d964278abc8ec7187430b85d28d5b1bdc351871f25a65762338c703269919b63b1866d0ec918fe39b8f7688b323bc45e41f78c8a073a006c1f7257a003422c88b71abd11660fb800d0d5a213c0fbc00d08b235840068a45148607da2cbc1b31d41116622c8d65149a292c0fbcebf07622c540d98647039e0adc0fb445990a6289a0c1c5d912ba060a224c63b2a690efe0848f8e877b0d7c404400da57a003219ccfab1f5e0ef47d94337814e4fbc23d426384c62e0403c8c5684c701dc03d8b9c84333ef44168fc0801b289410c8263001a09846b24263843210641308d2e801b5a2c10c800d0832106c1f683b104c2111c5918d2318c62e8c19287ef02e6433c03b839b11063ec489888d521aa0dec13983bd221108660068219109e5a2c63284191a62106c692862d08562e944b2839b1a9a50145cb83b12ad9085e66d821684c30ec49644219909e2c92006c00d144d085e2f3863e801b0ec4006419586be5084974400d8c1200340ca421187621f7c75f8609280610bc4598013802607be4328210832b106c692885314be03d20a5c84f1491017639e87b4804f3f2c11d9160801b10641f681b3001a052c33e8015130227c45258a2d0c9e1fbc40d8a11146e4fd42cb89ad14764c441d8862f0bb6161c1cd817303fa07e40f7802706de3f4c4e789171236053446a886706f60df40ca8339043201f41df823500ba115c8c4400d86de4b0c113802d0cf6005c4f992e9083228bc9fa89af00521a3447581b30b2e28f400683e114920ec473c400d942228e41cd802504e628bc4bf844d089219c419b833911b245848b791950432085c131826108b2115c00648d994220e6c344867b0762251c73c874f248519c68fa9185247209fc21f921082974fd47998b0f17264b0c0d9841907da00b47a285971746318c6ac8a1102e60e6c6a5862f0296056c9f2802b039e03ac307863b25523574470894b20aa0ca4338414b836628446a587ef258607340e4863b0176031ca3493e51aba519c0a581e71202347c19a80df1aa60dec261853110a6235c46c8d6112121d4ca6587b497273d146b24b0f944e213c42c8d6314bf0ec4a014a27a57a28963e08b1494471f7c75f842f042128760df8821083207ac22183d707b240c4ab84a1384664862504c16514bd257e22a93ba920303cc95248d181761312302d29b27e107860b880e10c0a078245fc5870b6920ee2e687f12909121e9878486810b176422a852f08f20212016d2bd00590fe6a8b86f2823b152c0ed408b89661612016c11d143600b2044c6432a5500b60168d0f1a2221346868089143a0fe408e8a1f1076221c0458cc1275206846fe8177088e273c1948b629117338c049420b82fa0d6c1c9408b82c20472044c9ed011200b441d8887023a0fe4a7c942710163c74a5c8ccf06c601d46628215011606a6880824d21c5022e66789ed11a23312044c3f9023a17d40168d0f1a22213468682ed011205f4a2b81a8811302241fc811d0bea00b46878d11109a3434176895e81130fe408e85f5005a343c688884d1a1a0bb441d820b110d00b641d8887023a222c0458d17011200b2105d4f9284e17441178065035100b6016852d04160fe42fa82ed117e24024afc22f043a05ec0d4490187f217d417689ed045208aca2b817d0fea509c9f5800f00e2069c37687c925d205349958ef10ba6162468448bf8f5e509c114420b805a27b41fc820b06521ebc66494f9284e334c10a85d1161e3c74a5c95e700c222fc9528bf4917f038484945ab81c6590cb1f85aa805b0fe40168b9a85db1fcc374881084170fe4223402d99ea17744f68a23144a17d41fc855100f600b4b2d880b27d6504c2e687f10dba1bb4669869329063404a118901117e)))) (q (q (ReplayFast.packedGroup 6 0x2b4c29f83b70d121a342d08ac729e224b408086091032209c4688ab30c8a28344f581b12351234629f8629020a047c4f58c4914ce339c503460995a6168456381050c8e3afc3ef934b0e2220543048ab3023e38ec46889ea8c131a2434686910d0619ec39c876489bf14dc29e8aa512fe2b62108c2111352137c10883b10c1239e456e86890cf628a4742874f07c2511455945138762182226fc211010a2a5a108c16f257a02142038211151626d44c885df09be27542898a5302e61fbc5458407002e1a2434686910d0619ec00f89d314222a0c5898a8f12fe2a64326844d098618ac429884f151e2a4cae28647150e161c4bf8a8108f2599c47f491788424a12289ca8b0bbe1a2434686910d0619ec0c288b70be22a0423c8537254a037c519875d1626144caf0890b150615b649685d489bf05bc0428211136a4af44c18a8a8423137c48b821113963124515421189be245c4c38989257a1a2434686910d0619ec1088b131489084600b8029004a007c4d8856d076e0dbc10849b186520034222498789be4af452048bf8c6618bc4a3450b8fde05c420681b110361934a528891113225f4425850b0b423ae445f8abe922f245c26f92bd1482260e0b8840d0362075495e84070d121a3434886830cf6177c4279437020224b42ea8b131372269456a8eaf1561245e26f816f135d137e26f86830d121dcc0128407257a007c48b81030eba245c34483b7004a09ec88a90a104be039c95a89c9064644a248bc75d0816245c20d9152922f1d741db868d00521a0c00f834f045e0ec448b913b225e0dc4881491794ba39e448b44df89be261c4c244dfa57a267c0b78983081606c4429817109bd261e624898693171914506498782de260c203898b02e61fbcb4f897727b658bc4c34879a16642e41b890a88ecb2c4c56c45a79626268226fc9f106d3213c4d243598d121a3434886830cf62c4c4f1420b805a397c82941a782f2276a0b7c1a702de05841da83b700521a341b7834f03920d941b4928d088d069e0b784df257a02142038025003e26440d389d502f21d920d3ca8b0a7e11340d88175080a076c7278a8682df137c2fa8085080e009400f816f1322294c66388b713aa03ec163416f876a137c2fa8017003e0d640b785a7041605f43fa93a527d60e44049835b034d082e341801f13ea08bc10545a7804a007c0bc80fd03d9082e4c592bd14ba101c00b8029004a007c07d89cd1d6a038c29f90b7214e58fc11f823910f105be1ac83b509be4af420380170052009400f83ed041629744c5853f02de17440bc93a3139a16ac52a416f89be0d64105898b257a29741f683b50bea101c00b8029004a007c533881b1362024c5ee856b14ae169c4e681b302dd169e31584c30a7e19340d880e3181e52c42d3892293630ed494b420b876a17d400b8683003e05f43fa93a527d6024c115820b034d0d6695e83b50bea1a0c00f89b102fa331c3fa93eb04560e4c1ac815293631a2434686910d0619ec58980f489bf4af404284071d66137a48bc84f14c5194e22680170052009400f89dd2b8a3c2a303c0170052009400f856d909e3c2a26fc6890d1a1a44341867b09be194a270ca8b0a6e57f454344df951614dc226856d1526571454386290d121a3434886830cf6191c58995e115062c242618607120e245c26f933309c21c443e4942c8c0f1134ae28a870b0e242c76380df251e2a5c4ea881b0362181a329ca811a522c4c547456d951608064278a9682df009400f8179296e079c09680fc823f130c0d8864d0c5e125408f8891294a26a208fc1711d91023644c897d112a243c3aa840d2cae144a042c407089a047c50a8201010a287c516808d138a26c4ae28653137605bc9c58891146e15b44db4a378362193426184951036271a2b6c56d138221544e34a2d880e047c50a8201010a287c2f781b10c9a11344e295c51376271ca57881b112221544e08665297a26da50fc11f011a21444e3408d8bde021650a8201011a047c20389bd143e2b4c0428851128d021640d84c303621934344868d0d221a0c33d862f092a224458992832a822b2c52e899f075a1fd4a138d292cb61b7454f87c90109287e0468a15040206c41f98407155a219c5658eaf133e038c5698851159e38bc72a80bb01b614b4a608309143d289e5898aca942b023408f968b14292896b46802c9443214456748199036206456e4a15a57a26f24aed37f10aa216c56e4201811a278408f85ef13550236100808d10ae27aa046ca1510ba0fcc0d8885710be02344ae81db02ea299c68c8adc811b101c29685370a7e16b4550808d1341285608f89ad90ae271a100c857023e5a2c4e3411f889a1a2434686910d0619ec08f92bd162608042ef885710ba2b744ae8ad92b8a2a9ca78893127ae329c7788ed503261f2453387f5289a50ac4a749978b422afa100c68d0d2219ec3448683023e4af45898acb132e2b3c4d68a9f0312005c00f8201133e024403c899f15a6101c34480250d06007c520877301fa1d740728fa293b7009400f876484032b4c1db84070d12009434193f3040209e4520877304be1d7488a49ad8312113422785f10de22f746aa84bc932f4af44c0c85115a516b620385370a5a2a9c5ee8aa28a1f113456095c515a9047e203898113d6265c42d885d080e4af4565811f0a5a) (ReplayFast.packedGroup 6 0x29f40ec8a2e86b31774194856d0c561754496890b1d8e039c1ac8447076a26ba1acd58f082e27ccb138a2a84c325fc13083590882143c499856d9566213c9fd8ab08a1f25fc286caa503b228d2220c441154a215c540444192662acc42b8a8286b325fc4ec893313ad0b1e42b8aa484c329bc53681d78bba4d54485856c817b069c0428407058e09841ac80bd0a7e1a2434686830cf6075c4f38add03b2291a0ebc84f13d618b429f8a7d1566293410081d72c7e24b4b3694f1138e560c56341d7881e299c9d28aa50bba25ac0eb94b0817b0d6400f802501f60b1c32c8085080e113422784410afa17c437884bd00ea02f4071850c817b02f4286d4fd13a102f622695c529fa14fc5378a7329e224b449c8f0d10fa1d4ca6f8121017a0bbc40c8a0e88831134ae2853f17ba110407190cb1d262fac5378a7308aa29b2220c829089a27644e8865313ae11547bc8bea86b319642c0801f004a03ec20382c70d121a0c3b5844101c60d62220c53f0cb21a2434686910d0619ec8668b1313c6143456c42618a1e1104130450f84c2195c5f5820084c3143c0428a7b11d6181c1308a6a8c0f02144c345ab909e2b62287c8290a1e08022d3c5f10979143e2208085109e29f2220c025003e106407e956e859b0c9422042c7810a26344d482c70cae2fac1b442c7932a101c29889a9130a07644c441dd926a514a0ecc0e70eba10543f081dc834f1964344868d0d221a0c33d82cd034e076416389a52736169a163c2cd109e26a20ecc2c703b114363aa853f109e2124b24850e858f101c163850d003e0b3401280fb0d0639f4663822f2126069c344877321421d6430385ab109e29322d5c53f0eba0b9c4f58ad90b56260c55246078a1a39f43038beb15b9181e3ae875514924e6c522450d81c61432163c1a708a2162c7678ed3040107660ec81a7059a101c228858b004a007c3038ecf17d603ec16389aa8c0f142c4e341d9834e11442c581d91d9e08042d6c3b116c9076600f82cd004a03ec20381a7002e076404885ad01c60b1c7cb8beb00f22a8c4278aa48b5b27ac4eb80791c6a2fac30341d98d12069c4c1801f059a009407d8407002e19ec186837501c607641638a1917d61d2484f909b05424ba484843758cb20d620d3c659010a1a2434686910d0619ec2d682cd010a263400b86890b16009400f898314da19140b78a0f04f2261c53581a71366024403c83750cae06cc0028e990e723ef21bac085131a101c012801f01f627440718f96834f101c042898d0a7e1134012801f076a069c72780fb13a229cc16380e30b5618a4663909912d60dd4527498790ae29f24c1c56b17b923ae04286590d121a3434886830cf616b2166c2cd010a1a34348867b0cb21a243418eaf0b5b2c4c53b44df95b2215c54742cd859a009400f81030d1a1a4433d86590d121a0c58984070ee616b426f8a4d15b227ac0738571213916b6012801f02061a34348867b0cb21a243418b13080e213c2d68e6b148a55744f145ad804a007c08184070d121a34341867b13ce291c56a80e70eba15c42d690cc859b101c22886890b161a0c00f8ecf272208bc3b98201083223fc100868d0d2219ec32c86890d062c4c47584df149a2b642b88329229e0b3489148eb909e23ac52348ff94c6213c53348eb88221d748a942018402215c42e8adc8403080454941d982e2038c29f87e103b12346344868d0d221a0c33d8659162521e6849909505ba4282423c1712021206639d87b28c13480c8f7829322e517de484802c8a1b03944e544958ade4b044a742118e7600b20f7c57101aa59ca0b7c645089a114406d9640823f0394b09408d80f201dc4fb4085842205bc95e8085080e1a2434686910d0619ec304808d023e07bc1d884951626143401685f71d7e09843a28aae8bef4b1456a450d876e20644e285df0a1a16844f38ac30c5217da40cc27d076e1134ae2826113822b042ef86290bee278c1d8868d00521a44624834f14451436344868d104e262c5584495880e08440468085257a05bc427860883df101c108808d010a4af40b7860903de213c54941ef810a047c54192bd0fbe1a2434686910d0619ec589942b151d047e2038211011a021495e816f0c121134429811f151e213c54995c5150e1f7cb46883d110e1c4405e8e3a823f02342038085257a05bc10886090c56130c429853f1036193408f89c128a624bc4278ad50a1e3afc24a8711035a38ec05d8ea081df3124077411f8762101c108808d010a4af40b7860904c207bc40586dd0de2142c315853f0bbe514c4988905109e2a8c08f942283df02140b78211080e0234130862b257a18243f281ef109e2a8c08f8ac308aa4f22285c84f138907be0b78211020a113400b844f003e17c4378808f0979047e4e28079154502362038085257a05bc10886090d1a00a433d8a8b137a0ec42858947159e3afc3ef808d13c2219c5658eed2d1a23ac0f7408d90360414aa0811f011a2ab439c8aca8a174af440c868d076e021454583b102de26f420382110c1200a42d08eb90a1631241a78a5d088604142038689004a1a0c00f800d01ca1d743b980fd045e21e2285c16f257a26f40428a8b0422101c4f081b1081a05c4aa0850b14ba023456593a5153e541c423850c811b038c40d808c903318c44cb408d8a820232304ca97138e)) (q (ReplayFast.packedGroup 6 0x8dc36186e293834fac71b49bb8d561ea4379443385a210ca4dcc059021a01fa4dbc61f0c1a073a4d9c2bb13d926c6021858b0b1e029caad49af8b6e416a2abc10f09ae155a4d5c6c72c72517c3b049a1850242124cbc99713424194147907093430a9414891e8932f41dc8f9828d24491f3e33a87ce932b15442aa8de4932716247c2498d803e009407c498b8bae14524c4c5d92801261e32294c4930b26142a68549168d26165a185551bc522d63b6936b116924560f8850d24b50f2e1e683ca8aaf247424792d7122a155a4c1d087233a0a8c93649818fee4cf24b5c2fd062a356a333d0bf24064734333919683d707ac91a878b246d052e4c08a41010a25ac0a5855b147218ac2b489890ac228d42268451089e009400f89832b8a28f422a864b125e1b9c99987c9130a03e4295879f107926164c08a41029614b422689832b8a28f44b580850ac228d42ad8a3908aa329c76a4983949a260c524414b949a2604520814b130a25ac2268e55147257145ee8a3d27ce28d24c2c96b13022904344868d0d0619ec4c28a471caa28e42a18bdd1469261652689839302213c5204981810a11244b5d2bd10ce291217fc2ff151e28cc180899085ff0bfc52282fd13410bfe17f8315131125963d5906a92bb1a5c360895529021b8a4a2c5d12ced03a617180e888bb0fbc68d40398072117249ac3b32d2915b6020856c8d4b1a9466849338c56259248ec6a12cfd240621d91f8804700940114673804a19ca0a1c285028523fe157931a917f18ac45f43af875e33c247ec12527b923ae266950e91a3011cb2c465388a2194a443ce830109159e2b380848167186c0594819856639223fcc2b91ca11c3605b870c88d318f423447e19cae02123b5c2fd05ea221a3b2d2cf0cfe4d323acd6990ff11d562c58e988047008c781467380464b7232fc0d527a1194eb1080848c9b05ac7a546358fe6557a303c56b273d0d36411834c8c034154161802c8b3f10d498e42038d3a00f4abb82028b3b191432093108adb1aa447e81f08a63108400684288a1f013c23a84f72af25362286c6a32501050e16480a1028513868c6824322bd117e5d484e108be438a270c23b04722c2a235c63d08d5125665896931969118e231849522fe08f48d14495846e08c49184463a3be46d4124916288bf091487d44418882117c950825304a23f8a22fc4411fb246c412a91c08883110422f823b047a402a22fc4411fea090c90c44418472090411f8ffe880f11042039179047209048c04441888244ac122824d236d11068af915d04a64592203c231046e284a1f4c53116b50dd65718ae5179a15345e141d383fa004401280b103a50d6635195d884c31a847b7845e83d7449c3bb912483b314042c184630a05075e87e911d05a245220d3c02b266e01ca0b4c5cd097d03ee2ce83630b3d02f6226844f096e04b425e408d811a01f44c94085a57a02f4569868d0d2219ec3448683017a289c0ec80bd034e2a2c0428a7503ae205c0b489e1080e03ec1f684171482297407381750fde51c442540fb817a069c54581d902d227842038689004a1a0c00f958f01f6267c0718a410ee6105486441d9817a101c3ae8a4083af02f45678085037f53f453a41a7817a021453a8a2107d22faa0b4c169017a4af40428a750cae2fac4c08ace82d34af405e8a8b017a021453a8419037e05a4012801f01fa07aa0b4c0bd010a101c3448683003e069c0b48a75151606fc20c93ab15a629745208773045e1d748ed89fa82d317b432f816915664dfc33d86890bda197c6268747080e1134341876b15b22b742ba84950eb21c5493e41698bda197c9bf8c4d010a101c34486830ed605a4557884d156105a6626894526fe075c0ec816914ee213453d41d9948a21345244169a6fe19ec34485ed0cbe31343a388b70aea05a4530884d14c505a6226841103b205a440a881712022a4c31a84191586115493b41d995022a8455184190e2a49ea0d3d2bd034d075e3aa8e70834f021405e81a70cae29d45f58a20834f02f45698c4d12ba2b6205ec4070d121a0c0d380bd03b209840eb835906ea1dcc9c88683003e08bc315853112fe2a942ee8a4d0d120094499865b125a242c76380df05c60ba433990f7064e09da1bac6590d121a3434886830cf61d921acc08514f9075e20381a7017a0764130808506b21964344868d0d221a0c33d8b1314ee25fc53681d70eba28ba1acc1a7017a0764130840710ae0d641ba8441143a4e4447f4359909e215c3ae835888830dbc42788570d121a0c203801f0ee608bc1ac8375083228748ed8a0286eb1a34348867b0cb21a243418b13089a080454795c512fe2a049aa890b09c10d665198a1d14910986559808514de101c344868310ae2a0c3b98a390eba10649c891531472104452b41d9834e1964344868d0d221a0c33d826103b22c4c55741d984c2101c1ba88d115b214c40ec8a4484c302f40d38085080e25fc54c826106b227ac3ae89ca86b3101c04281a7017a25fc54c864d06b211042868a8115062a5c52984790bba05d420987ef0baa24b4080891d0c025152286c1a7017a25fc54c840710ae2acc5528a670c5617740ba850f0cb5110622085df02e2143442b8ab30baa143e49681012c322932220c4410a1b2a5c0ec8a328883215c1008d19138d0d664bf850d06b2) (q (ReplayFast.packedGroup 6 0x40f4a818b94958b2b1c562802a97eb1cf43034bf38226446a5f5d5e9254d2f16394949c901f1ac435d880e978314ac042438f871e202a555c3b5280525b64b6880a95532f1470292bd1bfe2fac5e08c2b03662aac5548ea11e8a0ec475f8b1527b20adc1974bc19c0a4af46ff8beb14364af46ff8bf31b3e38145e0884f1c06529444993d70bbe2aac5548bf51c020cfc4cc8c97207a5a146c04bf5a57a37fc4298e0497e7381495e8dff109e53f47014beb909e380a5e2cdbd257a37fc42b8e0482d315ac0b44bbb97762f148cc82a520b92f1615082a321052eee84691a7053e499a5cec2371fb103ee97180fa936755444d94b9ba3ee0b6c85a4b878096011409c4aa195421a7a587c85718e12a865508cbb10ae32ca550c85110ba32d254ccbbd17762eda542cdd11b99299642b8a64920f281442b89f8867f0ca4627833e8e232a14118823517c1182630983da89c7182427182871735138e5ce9196867f2a8419f873b1d85130e3c48f15026d0cfe5e2833f009a1f9c974433f89860cfc19490e68987130c550833f21c9130e016833f050243aa19fcaa1005a0cfc13f8d20867f2c3c1948aa115322f1401691f10d3a2e0439987110176533c3ba810517d60cfc5f0803317e614b42bc85770ad2528c2238445072e0fb4271849117e2130a271d21f050e47b2261cc8f191a2e1c6458c69098618ac0b984e3120e2354af98c9497e70ca45508a99161e2f14016833f17c200cc8f88beb0d3a2e0439994cf0eea04143db8bf317e20f045424bf38912124c24894a3245d2fc602d86c32ac90cfe54c8aa1065247c45f58b810e66533c3ba8131024a111c22287b708ca2a14882869d050e42b45cd833f09121234a51921e97d70ca411b824f150a3c545f0cff7050e3fa25e2caa106522f1450745bd8b7616f436d4bdda4120b5c8554bdb90420f6a47cc03511f1268622889a0978b1f9c5d2cf3325d12e66992831e961f0ca45878ba517312f0e7f69209086646ba5d4cf95210e10cc8314ba59bfa39240a04b9d8c120a048bf4b9ba40609fc9104b9986522a840168b99005a2e741948aa117352e761948aa117392e7e5cc8b9b173b0a1c14991049737439c14090e4973343ac885827f22392e5e22784510a460212587caa106521ea45878e49172700b45c0cb9f17022e4c140829b22ed2e4e8c1828f22d52e065cf955505423cda587c3290f522a84142c28500592c2e5858b0f20de0a6c83d4b0f854a0a6490d4b0ba42641e414e92429583113c22880850ad22b02571c0ab26be2ac69df8840954339dc32393fb15622a82561c0ab04f12b0655d8522957b16ec6c44abb97da1c342924ab9897e2ade4e484b6956b0ec4a4b4ab19cee1c9c7538aaf84ee02d475049898c5e2622553c94b154356344204a9d8d5239ea54dc7b50d921ee2542ca85235e09fc8d94a8585260a1c8d549a1889e2a1404249978fbe549a142c997050a2a6c14189a095370a14903829920d90a1614d829d050a419a54cc3292af50b3e16791ae950b15a429241e986b607a253ed3d51019259e31c89af12cd29ee1398ee314ef02d40f34a758dd24dea302c1710c0929ce22a85431da9273e1b8912c8353273c0d490fa939f273c89b823321e5273e11b824121d1250e7dd823704863e9a0d2c0770736250a0bbc1a502ee273a431d2bd10c5298603c8be090c70c8c1928863140f2c0c58388531601218e1d88325140e218c53996932d062982539c323064a32c44278a632d0632da431c3b1064a218c4fe89ff1962213c65b8ebf0fbe0ad421787450e5e0db43e18c9b27aa05346558e871daa17c422a8c9090c70ec4191832504fa10ac429884d2d2627e44fd8ebf0fbe0ad421787450e5e4f54743963b228643c44319158940f0c9465c8a05140e32d42aa885919763afc3ef82b5085e1d14397836d0f86327c9ea814d195e3a1c76a85f108aa3252530ca610a9a3262538c8592c6529be1b289cf039a006c6044a6d90a603d2340c681263d299e5818afd0e2a2c12531ca611606152457e4a618aaa152c64d48f7909e319224ac495196e213c65c472590b232ea22ecbdb18a10d2e1a587c687ab148c292875301be0f544254169a7461bc40b444038d42293c47b8724838709dc38694410386189a1f7c3ef08ba2984201840f18252986b0a8c0a94b34deca18934a94af170c95893d494ab17d41d99434892f178448293d72936125a527c6a10076112a526c0b101f929268918fb902264122071cb4d1bde038c6144a458d3a093c9404a4385120a3476f4a418cea314a51ecdf108aa386a51dc383102128e63e987c683c71a2c47e89b103c64ac251bc12708f528d6357849d0ba6179c2394a338bce174a517c069263128b632184fc945717c425c4a29850a0434164814325ee0c6a513d147105a452a511d01f105a406a510c85901e9287e12790ea943b0c9c0164a1980be1b0c1679522942b0b6c17191d294270aec507d5510059280e1878c6293ef0af45cf802c93eb3fdc121922293e73a4404249f18bea507a4f6c6af2cf9278e16b831a93b30abc01647218efa1bdc26e87208b1707f42c6858b13b1277676f82491eb9276e76f82451e8527663818fe693af0e0c3c449d3841e00b24e8c8f50dc5272e05d89ca939b187c30696049397187c30681d093930124aee49c58d3a) (ReplayFast.packedGroup 6 0x826019802d021a0a5c921926d24b610f416b86a9063e231c968820891c742b414b90c2874346cc14b91d0870f1dd43e5827d1c020e841c380d115fa238c8bd810d2145238e0198915114a21a4471810d243e489491386a917f1238e85e90ad218a430c35488ba874346cc8b091d123a642941ac930513c50e1e1c3917b233a428c08682d701a22bda1c3c27d0eea0e8471b83870d9e08ac037807104fa1dd44718dd110060eac41e80d1160f2c1c57c8851160937460868eab1e46201c2e948e3900622868618ddd105a431a1d0c6cf04561f2c6de8dff03e22274462806f00e238dc4fb8e0303e22284471836f137211543fa83a11ba226647928f2314650e8608680790742484a4dcc1f1114621b401989b92239380e367822b00de38dc7468e8b215a43148618ddd0b3e20b485d90c70bf60e2c40087429c03227c87e4dff820a426c6e8911c9bcb04346e84ddda18a1ab48614dbd8066496c91e921f217a1a8c21e8dbc9ba307c444e88c50d5200cc4f19419087a49126dec10d2831367e021812f03353666153832e895b12b427f4d898e1236024e8c9d11a7d1e4e36781fb0d561eac381895727861e4c71b937b0699360615495049ab30ed404b4b4980c22d222a7c4b30a9d35560ce95aa927f01943c6493d894e4b8a2a7c7a30a9d087e34e86c3138a24f449f9303113a087c000928081171ea40454d53870e174a697c7af09662d0a260c19b0126128c25884c08f1b010c098878c8adb135c2b645498a9226562a589949a53191ca288ae287d30fa45a94d25825256242c24d2383f201ac9908d219eea00aa67ec43328be33f24f1c10d13c51dde3bb8e9c893b1ffc24e4d1f8d6e0ad46d04d1b854e2fb2061c03b0186112a5a4c12d0125153e36494388a93153c2a48b489a1b569404b4b43826a1612060c69709ba03022a7cb530a9e2d0a67cc6b52945299e3ff9630862b33e453382fd062a318267cc42b19ef0bdca9046af8d5e055499681d0986f35dc69b82151905309e373898892d736fc6e684551b690c46188896b1baa0c4c641431196d20c4459d4c1584fa03725c1c07717051516021929e813317c404c45398a7237ac2a28df896f315145a84ae195c22ed403d8b8496eb29845bc807b16e92efe58c807d15ed2eae070826294c301dc5304b8380f2323a5bbcae500f62efa576cc2708aa30da334c66916ee2bb41fa8be915ea01dc67b4aed982a2e0c5764b779a262dda334cbab1ef619a4200807d19ed2eae6898bbd081a2eaa15ec2bd1cba4cc498a471996d62d4438a8b688e2f1c5c71387191c111c5e38b8d0d0e2a33e2002c005228d346614a90ea9a2f41e48c3828923ed33268a38cc921d51c5e38b871b1c0d21fe995826c8cf319e443f4d15a33a421c144920886030c0417c8cb09a27344457c807d1669344603c807718f5343e24992209a17452416e910a9a13515c09d4d07849243aa079c08501e626844434d059fee041c85646fb8df6016c36382dd043e517c3af430985e60c2458f4d0389ba4502662ccc5163e0bf417b8b009a030ffc1fa8bfa99ff0bf46304b8380f201ec5c1495d8eee25721e1c62b078533f63638f7090df2e5c7684557806a155a3c0c78110dd25162e28944949f002c6ee4a458066291251cc4dd149d0d2e411834a923b1fc451c48eb806a2472339c0190ce51f2e02787ca8c2b158447540b38c2a02ca495c4d3125502a606480a88f871f743e14147ab5e051a2c8c4890b2120ee3f9883a99f707ec6cc48b3916620f2437c2e3252102be31180ae877f54b4437810d077d33de5d983f316fd26ae28482e913550aee16182bb0e5609ea1a4c34903751fa63ae87e88e1f1d9c137870e9783113c2288bc0999f49148fb82e321692b6e42e8ada999702142b48b968fcb333c665416587661f940b24ccf90ae333a665cccb187d33ce406880b0fe61bca0b2d41502c933be6798cee94070bf45014a1780ee0e740cb4a098eba285a0b2c7e502c918f642e964482cb28240b28e4f076617a4adc880a88d31624234863d19eb4adca394cf390a2374470e4cf18a86589a677cdd11c3d216e42d885f10ba383242dce0710b6382266fc0f51ab608546584cdd8a4a021266dc7f5074e4dda66bc73d0059335621e923a99a74f54afb4cd18fe61fc431f4ccf90ba3112665c851187933261519044998b0c3c17e8c5e96232c4417e830919952c4658882f31649330e661885110ae3822661ce0b10ba3842041c6e52ac6020a0f7c1ef00591eee37887ba9983497c8cb8237239932be2df85d11011329e3788c978be21eea5ffc85117fd2f5e5eb885110ae362a5ffc857179d2f5e6c9885d1b191d8e5eb885d17a11cc642a87308e8709b41c9473190be357a230c64327890f6e39884ff0a021184a45426d8ba64db4b3c41c1a64605f41a181c1072600aca2b826d0db21d8c1ed400b80162ffc42e88511c511cc63a1873099174b9413b4c71a1a245042c9914a98d342b49e691e894ef1dc4b038a76942f039450b4943928643f2629cc5322612e4e15e8b9298a710f488e4487895e121a628d5bb13ed0c4618a8311160106f68e7878b23a103de0de80f700551fa607287e88fef08c48cb470f899a1c3a1c8c7f707211c6638c802c88ff11fc3b94c2b9e9a1602607c6210c460f5a604c52b17ef183c310883e958f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb5c7cf90bd211e0194254844d02da533217fc8a5124e318416b90c104131b0498b41eb8f9607ac87e82092186496cb1c934503e1082616886c70f961a8c31e81f1228107ae3e5893f202a3e7c0f882d7113a23142cf8319202610f471c900682ff380c018860113ee07f427881eb1ec6406c104832123a20b44030860101ae02ac0fe93b301fa052c28c802b02fe0bfc006863b0fa10c860308f6304fa27dc30080ab2a7e24fc07e92670a321a7417f863b038e16148708489095200f4754957512290826018901b00c218043c687b283d700c40f589f71c0607f430084f104121a8c06b827d0bfa18ec0e38585091212d419091cf0d323aa4aba81f0896b1a8c3e584b3096a3f6c48a86ad8d8e0b4431e45fd93ee380c0fe860109e2082406b85fd06421a668e58fdb095217aca4a45fd8d461bdc4fb81fd0c0213c413e80ab03e2226c452889d124a21a4462871f0bfa3be47ed93b30366097415e42098c0202acaf1953f00d603f428c82ff0c8e082217fc1b303fa0af40e6957107960bfc4cd44f19362391212ed57117f107ae70180310c021ecc0f5825d09e118f637b889b114a22744928869118a1d7a12ec7cb0d461bdc13e81c7096a245444d88a5113a249443488c50e3e17f412e44f18c021f2c06b89f7015607f4278901523964ecc259806105a252540a581572acd13c635186f704fa07c444d88a5113a249443488c50e3e13c42fec6c705a21c6a278c60104bb3f6c2598f1083d7227c3d94031806207ac27884d322f6489491392210ef61bdc12e827d1e463c944fb835986b21802299c0db005913c62998edf13ee180401880db09e200b2299c6010062036c01682971ec227dc278c69506b302ac18ac645035507ae300803109e207ac269917b244a489c37b877904ba09f47918f250629097635195d306b107ae01881eb04ba18042788edf0a6600b212ec60109e20972299c695062b27dc30080ab03550976016869513ee180405582971ec206aa0f5d54d006101fe35188ba806300c488e90eb005a00ce14b9146806300c43d9860104fa07ac701831504ba49b49319269233a1a8c1ac8119092600cc45188a528322fc44368927086a10f48e9807f0dc6494c92280570d7e0e0c117425d9c0609f4299919b2332465c34b84931d52257449388cb04b914ce701827d0a66498493384930d3a2914aba8ea88a6709f43568359113a231412ec27d01a209741c3c11922850c56018827d03d61ecc18a91491c060c861688c6083d718048bd9225244e488c0f586a30d5a0d6441688a52452249c3bb848909221ae490f431584fa00c430083152292380c190919b2186499c4f1930514890c8670183212332428c34b86c113c6231c4a086e08643380c3518359114a227449388c513c6430445087770912124435c90bc862b4524701827d00621ecc30090eb062a499c34e86c1148a22944938ea90d321224248926f0d72496a18ad0fd0c0209f43568829025227dc055806b041203e212ec829064218f495e871884130c541138c49190900c688e860104120e1c018802d00b61ed47018a9d086622b44368533052e1bdc45791971356141c12e90a28a6749848cd8119006601fc244848f02aa496a12ec4332606230c168802d0d2a18044fb82971dbe465c08c8e4b1a9214cc19b831f0bfa15d4005403180b618044fb825d04fa1d94910917b244a489c3bd83590d5a228c41688fb10da48a4475921f02aa204c24490d90062200ca63476580b6380c3b2926d24c6467408c803306b2228c47d886d11d601fc92e848902a91d9621982d111524c0c44e88c3063604648cb835924c10e1e300820900ea27dc1c3922122f6489491391b31b7a09f43b290ad1372155c90f4dbd806648841ac88a311f621b4475921f02aa122444f90ad00b2043c03f43878c0208244fb8387005a0e843b289291c061ed403a813f160526e6027813f01e10e1e701860104121ed41c3892901a22c0a494c119021a42fa1c3c387113e474a1c3c60104121ed44fb827d1c0603441c3916123a2473401986a30d5a0464a0c885116e10e1e5cb80ab03fa1b3c035932101f23124a2c8ddd149d082688e82090f960e1c49489b8953b49b414b919c9253380c3e5838713ee24a4694802d1936511465b492993ee04a405587751252141c19b49b99372430c936919b24b600cc54e49b9805a0a5c8754929805a27dc457926d19fa1bd413b48af852e46743c8c6f719f90e1e13e88af0f2209f41c388afa4da466c2198033268a24521c3c27d070e46548ce86a10dee1b1c21982d1115222bc981892911de230c3afc71f0e371d7c4288318870f09f4019891511364c0c2199148841327dc1c389b9005a082491292270ef2326c38d8d29196d082670189b9005a0e841c389f719360824694919b0e3632da1d0c3a122c126e61c38e0104fa1f2c6de917b244a489c4dc87790d5a20b440192289b7b380c13e80d11606043485188a1100636f24dcc7cb1b7a487c8569225244e1de46ff87cb243e26e424485852c764e226dece031b7a379484d4e038f221e1c9364dddaa2e3746a1893b497f320a4471d2bd149d0e1e4fb8387005a238c8bd919b233a45843b290a305ae316438d8d2918c5238e1c3802d0eea0e8488e8209805a27dc3b288e30f96082405592bb1c6e38e4725838125dd) (ReplayFast.packedGroup 6 0x111c12e431babde0c64649807917190c6617f8b8300f2213c64a42ff9712213c5c742bd9ed23d542c98ea2800f3fb480e8fdb058a0c6446388c311564b84003425d809a542c06e827d04ba380c6428c7d0f6a1f2c1348ebf190d09a637885a118f63224640884f08aa320c80a85ef1a262e1212ece03087a401c9229243237647dc37d86f705a21b1c219826910a233f498188690e3e230c39186a1063614d491e92f9247d050e21982d125f900f601e8001009a542c701825d0062050c1af883d057a1ecc17f8b210062380c0868a231ac10bfe7cf825521810af6000804d007a050c1af825d2a1607e436786b11c9238cc1ae8f270006193443882bd061e10d44cc82ff1e2d0af615e82ff870607aa16ac10d1f65050e026950b04ba00c470182531c920b5413e842b02864b8446182ff0639050e0a18251248a47dc45390b485ff0bfc7d942d598a6013412e950b00625484026950b04ba0af40fc804d1c92542c01886b10d9e38cc00182d485ff0944afc42d58d9e38dc115814b030e0e2c13693d90bda088e1118d3a857b1b3c0188e3704562c5c0c393b703da34f46938bfd081a42ec086901284bb380c12e835f13ae20f444f87b3057a111416a42bd861e10d415e8b6e85ab380c44f87b3167a0be4a90425d913e094e129901904a24902129c25504a6401a01ec001009a542c701803d0f6609740188c6084bb09741af89d7107a32dc15e8435088a321215ed255105a494212ecb03088e33fc642424792523e7c0888fb8807b3a5401e420983724ae20f5c6cf100e299a01ec04d2a16380c0f5889f007907ae026950b113e00c40f54203888e32120f5c43d1d79050e7f6901b02863e7a0c6c18d211d05fe5ec8af718be316cb258c5c80ff115480a403da00e42d49218a2923ed00c65ee82cb05924312000d11d000200c401e90eb046201fc7be83a080ff092414b9266807b00c400082ff048e43aa018c601005a036c016803121d6380c00089f70c0209241228231007a01fc85291cf23764744adc91cb02fe1ed48e6811109ae03445a9417f82621e342598067012e17bc0ce816d8afa3e0c295407f93ee18040008e03007a0914124804300ca3df43d99269218227747af924100fe497c284811101a2024c7958b5a80ff01940218131098100f61228249008602ac0928061011e564c44f87892a7e49041c1944e80630004018919d048e4072018c001004e00cc367889f126e380c3008031007a3b7c8cd91971f96428c1288557230e46544a2849d02a900f644f8247048a3e7c80b900705ae04442848e392026212421a866d03d60c72019c0331f9609548cc40338492091c80c40318002009c49b8e03006200cc76f8fcb21460954128810d05ae46648c386cf128a201c71c9193109210d418e88c3124a19b428387ff090d00ce0188001004e092412382452032401c71c8f9f05ae404c42484351c6e0e8c69e40318002009c4fb8601015604a4a9f878900d608ac0c2867f04f610749434027804e091c1188fda800344744fb8001006200f476f8032807b00c44fb8001052e3d84019c69504fa0d62018c6010a660006000803321d500068759149006205fc2fe802d0c02034403f8e03007a000493091d121861b1c08887828003146437b86a3040605b4adc83210c7a143400082bd0636231c46188ab124a585c3b08509214905b637b84b502da472c4d590bc84071a8c28c91cd217e1b1c02f863d03e2495cadc8208807b01fc30087b51c0627dc01e926121860b5c12e403d8d46080cadc803d05ae430410286c1114a249c98b403d83fa02ac5cb804304ba00f215ec111213509766a48b210a6a151c6a88f2b1a8500f6351806524be42fc36082d70c7a143401e90df043f055c04742039efa080c63082d72182112c85e42038d46497c92b90bf0d8207c416b863c80ff18044fb81fd09e245240308601008627dc0fe8b97255e04943da8e0300fe080cadc82bd04ba499c8e8821f091252549b394cc857b0b4487e425d8d4656e419081250c7a14340008209037706ec6a44209a4be36448e64203a28e12d40b691cb24ae0b440ddd4590b3d05b635181f109ae1ab48e6407f8c0204943da8b971c06227ca2c8c6105aa05b410486a903e201fc452926124ce249c2468ea882db18044fb80ab024a54fca2c804303fa018401581bb02da15b492641bb8c0227dc05581252a7e51640fe8043113e018401592af0c9200b422391450d82080c2fd81bb038e204c15e883d04ba002c6ed42038086513c4cd809121b6122410142098ada495a03fc6a303e22294434892700fe135c104925e8bfb00c47d9416d80d607f42fd8383037608bc0b6940a8b3f2c842a58d5a8adb298c581830118c1112e246856c82ff18040bf89f70156167c13e869508963b7c18a444b8d2a09f430089f701560a5c7b0831480831aa4020844b11ea27122cfc6010a6605fa25ac07f1292253498192d103e214348e5800105a2585a0bfd149006218040bf81311f6505fe01889f70c0205fc01680f100860bfe7e58297203505fe0bf90ea83d723bc465417f84fa380c018860102fe07ac3d982ff228e146419086a30c7a12d228cc2d105ae429225ac1f11f66450425494cd25821612190c6c10d8e473a17fc9f70c0209f40f59147015607f4351827d05fe07c4286803d18c2)) (q (ReplayFast.packedGroup 6 0x6e40a283cd079626bc2e18810828b27dc384834f0aca1da43d1880b03fa05141fb93b887472a6404b8d111f650d3e3b9857d0bda0bb2187c01904ed0b3e8a2823d21f90b2616490ab058a4292164c2c9059d0b567948c331d19046608c8113210109a6b038709266219ba130c1b927f1080e16a909a81d307c4ae5925a811b0f443e2834e8003000495e8ebf0741019e547805995b2215c565403f9c1e2f544998e288077011c474400792e60e4a000c0010f66001c01ac6f1007d001e3d980010f6a001c91292270dee1de449e921f00b2200c1ae803524524364838882d0075016690992bd088e1ed43d9893d243e489402c90710716137402dccc3061d01663d987b5244a01347248ebf04fa032406882ad23d21bc42be850703f21ac40338ff701f624f490f86a10dd2489c02d823f00b246ca02dc20300b60e8c64c40599e4a016485694c31a46331c04682011379016637b877905c6229c02c80e9117a01ec43488ef0bf21c7c33688511b69016e1018cef08aa17e464740358f96487c1ae803521b100fe130841c806b1a8401f835f06a248a402d9210800f001c0008269086a0ec401a80d31b0900d632292bf0606036c01a4519836607da21ac447086914367108e1b109e388a278cb7116de213c5b44435800e18dc21a44c18a06121e2d088808897191441e92ed1082166ca4c4435800e000413484350716293a21ac0d301b60c0a134c2690f6a001c2b587b300021076358969b00aa16842394269800e00043d9826181b6392212ec8cf1ac100d61ae8260800f00d43d9800700020fec1c588e283970d8c4054035800e000401a81cb07f6097475f95b90d6216840e4814d06c60d741348575149d09a67018cf30bda10d46e08dcf1b6e29cc6ea425d9d7e0974259826884bb37f400180470d621bcc04980970d96018c1d985f52cb655141b1841c8397000401a800707f61ed402384b30a5a01d435886dd03f23afc07d80670af207240a6835d18a60c3c5428919018b17e46da406796922f04049809700ce17bc2fa83b30afa580466940358002001c1fd80350396041400080071c0607241ae816b275a121c12e80c4806b000400383fb006910764e58e6887f7361422340358002072c3da857725c615e466581050d62001c0fc86e91ba200d46c280c48747217442b8e10818b41e45859007248a490c762923d005e0314350887510d21c8201ad2e3087a04dc44f80350d3d0c3e6e18dc5109e36fa07dc5e70c8203ea130d2ed149d072e00081cb06ba001c0e4403b89ba00ec2c982608397111c0e541eb913e38dc115841700e24cc429541cb8002001c20e808503d612242f886f1061e200c41e81cb02c64eb20e5c30304fa380c0e583a3160633dc59e43a39c060434089889f210e421483f908920c61bdc35083a304760b447a09306861f1bc424486b103f20fec9d6830f0a310fee70181cb0a1a044c83c825d887a094464241eb8002001c971844b1006201c1ae883d0b4609744cc853307f607ac260823b160d13068ea91cb0b26435a12ed2e306ba201c40185a3107a0972225c00125c6001c28692e3021a227c27884c0883b00040038507083a1bc42af844b100620f4527444b8d6207e4225844d275a14663e18a4e883b141c971844b1006201c1ae883d0b46146420e8533a02a288c78f441d9006201c2d1883d0caa141c70181eb083a2c1c11d91d1239620b478f42bd9a3a2cfa0f5c803100e168c4cc82bd074e07aa28cc50725c6112c1ae825c8897112c286c50d1f2a406c8039015087a137459b450d8a1a10f47628afd05ee2c6a225ce03021a227c22584c0861f4eb4253875083973e5480d901d0396405451c86f709ba1a84989425d89e23e5480d901504ba288c26e830f1b85143657c8b3704a23b12278c113208913067ca901b1fb6401c80a8239087a137463e44b59f2a406c26e9014893b3e5408b8fb8890f3e5480d9007202a10f426e8dc08897044c84390850f22418a086c10d1f2a04247cf4285857e0a1221ac43d1d8a216a0e5c1cb1f2910ce2dd852a821b04340899034883b49bc93886f7203e49c467e91d48747288c416811321090e2e41e836325d9051621a8cd4800f00040038145071604c43d9804d01a2516497486bb107a0e8658a8a4e8717051400380010f66380c1c5804d2a162c541d085ef149d0e8694f80312a423182190d37b27aa20442dd86da828b001c0008dfd01a2001c00081450f6a0c841c5ce75107a0d66323836303990c8658a8269a8b2293a0b6c093012e17d467141458f1a12cc0338061012e17bc0b0816c800f0004003804d01a24ba433b80d1005a031c13b8004807b095411d91ce800f000401e8007006a01fe2d093ac806b00d47ed90150472401c1af835d06a2288c80f8fa50d4a401201ac23b04a247448e591bb006a1a841af835d06a2475486b91b900b7164c4168144800f0134a858e0300b600c46308af718b21ed43d987cb1c9209f403f968d000d01fe2b985ef0bc6315c131807f18b9001e63087cd08563d4400386f104c5016e701805b04d21ecc1af883d144e32da18ec5bb101109a602d86b106be0d743268f27107a289c6388cac84bb3e94511901f202a164c656420398fa09a4643405b9c0609743d98b030406380c21e82fd200e490c8dd92410d2e016c6c8425d814e) (q (ReplayFast.packedGroup 6 0x46621aac001028a1ec409980ab055248cc021804f08e21c3472581b902661e642d6938709ae16ec2e68355102210fca9b44d78a56169c2be43558b76173440883551011080e101845519dd11c60a287b1026619ba0aac4d924b505160aa8145064e0b06664802c82ab051419487af0de205542ab805a828b051410587af08e20c9438680690a4e0b04861926d24c242140858509169e2d642a18b450b425182160c3250e1a1ebc0348527005a2e5c3ba82c109ae1a9431e852300da0a8c2f6d19d05d2428a291d06305464582160c1fd1c6e3cf400c88d304e501b684382e9206901a63868ee301621aa4034806d0a464f7c07f420b8582082a26bd19705464202238c1450f5e11c493090850dda1bc402d84d924b6168423644718f5e135c2fe86ad08e217b2356c77500b61a9622d84db2b72421c82b8f95206a418c37b86ac8bfb1ebc8a145ed816203e437881b300b61bb422d86af0c8211b226bcf3d08e3003c02d86ed0de211c422dd4d309b6135c83f4145a28e116c0a285e3864a0e1a0a2c32b08b6035c06487af00b61ba43788155028a178c1d085ed09ae465492e8f5724020b743e682350466405491e809701261ffc4038ce28bdb3d6c2fe87ff100e200c2f6888b012d178e5cb81fb259e38dca2b822b0fea25cc00d807110de178c26b925d2402405485e82e30a12043c58e45e39eb619b42e98223100e20042f1445b8f5e1dd405582a924661e64021804f0cde116c6c08e4b0e1a1bd435486f10d491afe8e68fdb021e4292352c5270d4a450c35f84d70c7a1b1c8ce90c5203a08d408795ee8d8f0ba484d46bfa32a497480a90bd0d5b08d44d546a9949a03e429185cf27bd1a968e68fdb23960e84247869f9bc6379c4278de88cdf0aa4195464d8c9a474c8d782e3214919b6931920305c60b7485f889f239919363268a1505ba43122fed263240648fc8e691fd0bf9193690482e9215518f66a28b1b0a7e351a31bd19505164802305d2030516465a2fec2dd0f9917b69319203202e465c93282dd046a20b463145e3a4c6402490190bf232e499491f82e3105a092c63145a3a4c60ba485f458da2c20a2c8d74265903a545c13240c3813a030a2bcc645090e580a2bac5f10779030604e8107018115ce2fc8df28adb08d47fb45659a0a41c2000c0012239157e08790ac8aaf451c8a084d7228514ce00c80110129127626e906286b31f549ba411982321272010c4810455000600083590041146e28d8231047a466228dd1610492473a1acc83d0c8e2104382945118a239d41ac4517932611ca267ce4925d20ec4a79443581a200b21d0d1cd09ae472a010c021257a0e821dec3bd10210086000843500410c16afd876b060a315221ac645086a180414295ff006a133a283c1f90c8a58d49dc44cf8e121dcc33a8c8b055a19ccb1e827a886b191406d80d9005a4b2c5c083bba5d24b541d1c6750cee4a8c3b94337964a2c8c4278b1e86130c2415e876b04450c260168b1110ae0c22167c1c9055b0d8c059c35d10150086010860107f602ca07dcaeb15d2213c57240b380420a14300800101661ee407d85610e121dcc134c5f1069d03ee00080210c024b8c07d8c4d04d2016a101c0c508aa2a1207dc60101f602cc95e860125c61ee402d857d2b0e080c662885d10ae280c5b94269a08a340c8a342618776372a101c0c5150a0af422a907f021242f2059c7a328b2055c36482850e1218040fc93b90c0207e437682850e121e8ca2c815727aa1b2434980b306ba52241a887c6816720342dd834b04d1008658a8001016600843dc86f128b2016c35894a301f639240688203198a450c2a185f884070af454280c50a8e53b20a2cf611eb2135c7aa4021800202cc0268145074609842b985610be2008419b80dd055a00641a782ce804315cc2f88561028a1e8c02680c9069e1dcc33b85a12622008420e83c1040510763fa83a72745008602681f9004259a4a6e434f869e0bb21fbc65716710e8e0a280d1070f00140164261a57a09821a7c35f2825098600087a31a4a15f43b4876704c10b3e11582c90f990ab60168959060a0af2130c157016605140fc93b91016098448082bd126a0e8a130c46504070b2416787cc83eb519c952419d874e202a0abc20115a62b3c42883f6828b0ab496540b393ee1c240fe95bb259606e406880d7028a51643dc8a9b00b6582c37686f10ee602cc307819d02ae312c292419da59e3c4401387cd160e0bf41c38c7b1906150c80b40b38166055c04b80930bea007c52b86930b1a338a0abc247160e0af40138c531c722402059c0b3259e3c44623802703e905164fb92cb01ae034438495bb0f4605140ab85610be21dcca0986750da21b4c130860b0c1a16742e9819b2cc5055e0a287a313ee4b2c06b80d10e1256ec0ab863b1a4a067410180970336509ca3242038066080c583419daade240415e83a3284e0f04167845d227d055e0a289f7259603440ab92bf0af9055e3d189f72596034438495bb015607f43ba86552b0e145c28d8565069e555c48083f7057a0e8ca13819d02ae0f04267434f88ca0f2c4ee8edf1ec23d747458ef70d4628620fac20113f505164fb8709028a4e8c2b086d10ee505163d189f725960344384834f0aca05140e38c5303ea2a6404b8d131f6505164fb8709069e145c32a87a32b76) (ReplayFast.packedGroup 6 0x124c80a40a3897602fc1c3849e813b0014040800100423afc3d287a70eea028c13e82a7064e027402382df24be498490191cd03e649941af923f04822a820f9c6c30df21a5c416929512922534970894103e61b7c85f848927c50b7e02d807f017f116c92d845b017d02ce16f860a813b015404e8aa080ab07e422686bd00aa4b8c9d6859d0bca05ac96f409d813a1ab2051c0050102000401087a508ca1c2464586bb0166072204ec4bb013a028c24fcdaf1bc621746f344659af200b2051c3870146497a1c3c48d091e4062172cb9b237500160408001056600b4002802081473ee412191cc810300040108081064a0e1c105870904ee00640518ebf070e0c94016820b0e1209dc3d28bbb0652148c2328325005a082c5f682a300be1e945dd837f2b220ca43d387752bde36441728777087e106499d8abb0d8911964a1802f2b4a43521c3c325070d00166c48004810300040108ebf0102082c24f8aa10daa086c38487a50f4e12741e0822b08ca0e0400c8771181e575c3b9449f8002008475f8aa101023afc3d287a71982016c24f9411074208dc26d919a893f499c26d90828743415c11b908286ff1a5c34e919a84d71a8c9334205a1d643f411b914481033afc3d28aa10102086c1e080a1874e1272040cebf154236243d287a70eea088c4a1812f00860cac13e80811016028447e968b253d0286b4385eb05be1a7411b860b235e474485291d5014220b494a8949129a4b844b0826b0d4e0edc8dc837f084102065508943008604bc3ba808111fa4a7c35781b327264832040c32b04fa088c02d96870bd61afc1d095ef0d3a081433388a50a8e02021d0c02f046e20143fe8d9f1df2474477b83a10ba6127c35c46bf8bd65a1c4a195ef0d7e1b0c38f8f9f05b63fb216fc2df214a0b6485542df85ca0b7c8d746e39f96406c1458fec8d5f3c4464b96688c1742ec8e482db23fd17ae8b7916105b6428a017c02f0c790e1e6c483868bc7182c930458985d60b7c9044575a03640744aa9018893b12748cc8fcb04ae461a24ec49d0496093480c44bd98aa319442b8c5e8953292c51f885714611276920824f200d0d56934920505c64302010cebf004100e68ff919305164942017c241046e461a010c001005e00e4010832506aa1ac46c1446d80a207221aac001005e00e401083251b0a4b5419487b106aa23843868b6508da11bc99d84d688df368433b959d21aa09da036c06d20c511b69a68f3b1c990d5600085e300410d3e843906705c640d218cd2cf1e7619d497442cf90160b061b181c884d308a41138675001e4ba20a2d08720c60b748334021807200bc00082c1054e0c9c02d822300fe00843d7845b028a496a010c07f04461ec435482cf04460c6436382692bde1b8c37b85f12cc6008425e4319808e515c03295db069d09a611186c704d2509c3fa85750e3109a61138229001e09a438d42cf80b61e24967942704d223449718318813b1ab404e849d23a10b0601c802f00024b5402d82cf0f5e055622d926102aa42120a2c7b108b619b405fc4d9210902b66778a84813b1ab425a824324ce13748414039805e000440c87b1009a0acc09980dd015a029c40c928d25aa202c1d990d509ae16ec2e683bc805f1dd400081450f620d5410582c104fa0c9c19284a908da00bc78a9427083a025a017c22300b600bcaf786e300724064b0490c0807317ac01c90a3020e3f2a01cc69d2ba2229449386e10dca1b0424486f7203900be0179267233240648609083020e027401c402f8bd61a64017824f049a391c72284b5200e0e0c1138229045a4d3c007806f0fe616242f8846e805f3b8476f919b233a428c7e5809d020e095c01780bf230e21d41c18869269e11c440286ae8d3317b4127901d1f3e0bac80945eda33a428c17591928bd7421c82b877b1f2911b602d878900d64b3ca138a4d0cea16842b0809708da0c6625a87192bde0c6437144a98446016c34c85ed239e474483191d322c21374360871f23963f6c25480490bd6025a2f6c7830bd91a6602d87b9239e474483191d322c21374360871f23963f6c02486988f73082c058815703fa072410f87b92289087e0308045043d1ee64a190450f2243aa3bdc6c10e3d17b603685ed0ef61e46361869d0dc255d4ae847838bda08dc3bdd26905d24302151d0c3206a0a8c8514777a32649443b2c2a320f91d86113822900323a023afc06d0bda0a8c93682e92185148e29191d08b1b16348e846a3a3320a2c902435586aa1a8c1c347519696213c5a342ff85fe2e32391c723218515ce2fc857310a237d2391d0a3051642aa38fc69d049e39cc52246a380020d54351871e8e433fb44538f9e8e3f0c94111910b21360b8c8a4471b8afa195438c94270bea17ac116934f0c36135a38cc71901f601f42fc8b468e3301ec03b85f916ed1bee3fa8a3a8def15f432a8319284e17d4116947c8dc732cc65d8857190d1b1e7f6901d05c63e7a111c2231192357442b8d648d4b0b747ed46a3828a1ec4099866f0192035c19281570d461aa435246af905a288c8cf824f24d516262c48a328d5b496480a824323951aa668590fc8d4b250c3e645fd8d4a17f48e982d924111a968ff925305ba4722351c1fb0f1201ac690466f9e221584b34463da39e458412691ba8bfb0b9c17091ae88e31bdc38f89550d46)))) (q (q (ReplayFast.packedGroup 6 0x4bc13586d5055109ae00281bb03a20b9404080d1005a09ac87583750ec224221bac0d1005a000409780050756125422184171c961b8c125828a84d706ec000800505ca020409388d9025e034401680cd0c8e20f442087dd0fb634a41dd86212622178c371826b0a4e12ec77984931be10b960108035113e11a2040c0050376074404086d504360aa617295e9078211a41d5849d0929020600080050376074419780c901ae0aa423880811d12019478a95db281102060008005065e09f40408375070f0974225849486eb3cf471b807104ba125427886c7070e19b403b85f11e260ea41ba4081972e20a4323883d10821f743ed83bb0c424c4429384bb1fde020492b44718f123124a9f444b83e210fc24e43bb83f61b3c6ee43878a523fbc901926305c642fa172c64708e1078e09780431e9d06ee002800103a2112c06883bb0376078c2c284b306fe0d120f1c0010762218c243878f23364744119924283770eec0e8800108960344002886303761614259805683770eec0e8800108960aa406b80c901a200140dd81e305ca0e1c05942e59a92127c66095b90aad078e05282a901ae0324068843f06fe121c364849f05ca4a7c51793b1038e078c3b642e585ca17ac11990fc893f167c6a441bb83a2000422582a901a2001424f85fd04ba06ec41e8cc11006121a24fc43f090e1aa40dd4487a3fa48fa238c8410e0a1db2234c6c90ede1db43e7870728f64c2a1ddc1d10002112c1dd886288970014000844b025e0cba225c02d0002112c0998469004236244844469805a00144848d2907761252225c005065e0002145d1f724860a2c8c343bba1fa3ecc11a90ea874750f407a438780c2023ca2793b286ff10fc017886283a300140e88000855b001452742a38aa626120e8c32d01a20cc2071c0e3222e46ea071c0e3046a5a5c8c340e39f9608cc803405f80a61de48cd91d1046a406a029d1d3233a08d480e4035806a49843c5925e806b1e3c3ca926680430084931877924c100863c2878f24d9001601a805f000a191401080010416014c1928761005a1c3460c85010a06038c3d7856b0b360eac40540e38c8a0744339861f0355014e0028645004257fc02f820b0002014c071857101ce15ac22587a71542088cb4d84e5054601247a742a3893a07c41c185fb1c7a254c11382291cfe06cc1e6800f0cea145a073c06b1499038eaff95f10f61017e02f80358042001401a856b00d1028e326851901fd01a6243969a806b00d432285010c460ab40e8405f800a191401095ff0eea0004105806906520c94262802d0e1a03fc291850105461e9c3d7856b00be039c5dd837f1b22250c6ac802e80d30084002864500d215ac05140698002001401080530896038c2b8806881cf1d7cac08ee280d301a455040e38c8a028eacc850080a719143d7850109fe188c0e886f100a611c2034c9431a1a00ba010c005004215ac06d80d90c8a01a472492d525d20e8c3d84069800a00842b580db019601a4a8886f10f61015e1d8802e8043127c00280d901b6133c0028001093e015c06d80e30042392c3b084170686523a010c0db019600b406c80d31e9e136c13580210f4e1b541e095e90bc608ac62487230926043c0518b19168a039c57740a3898e575a010c26b06fe134c3ba87b10ab613bc05180210e4634fc24888f311f624944a883bb093a093c21f919b233a17b48c983870e26256a1ddcc57191a039457d4387a33645bc37c871c81c7001406d80cb005a03640698001093e015c7a784db03f619143d787a50d9e227c79e8e3712363e1c6ee80e304ee1c34725868709f606e420b96812b0611a40608f671d1a0bac7a940e39892178c391810f2bde038c03e929901f5038e3a880e280af001406c80db0c8a015c1dd800100ae3624034c00501b617da02bc49f000a036406d84cf0002001424f80db005a032c06980d90c8a1dd403487b109de0e1c04980971e22015c2b98f071c9515ce2c6864d04d60dfc1da802f1b210e1e26984db070e15d418a8ef91dc23d5c2b98f5e8aeb3bdc76f8f551eba15ce248804080d3036c01680d301b219143ba87af00d2025c484870d1c9613ecac1968080d3036c01680cb01a60364322890904ee1c3472592bb00d21bd427d81b92d02264c77c8e9b1ece3d6c4d58e8c870f134c4a1857509b507ce1c381f2818b15cc062459d9fda1a9480e457584d61634010837f0d8612444e8402f8c7a00bc92082332331136e7238e45062a1b8a24fc0050002036c069832a88e31684b40446fa4ba472c17490bc88cb405c7ca810b1f3d0a4693691d105ce4942131c5a3239907c634c926921820bac92740c184c62efc56f4081818215d4040926d24ce466c90390c30922093c1718c5681031a8404040c19292253497092d1017e03048b79205049e07c2060c0c1148a467445390a2818349a445390c0817f1c8480e40a380d628da040c471252a4822010c63724b5001600080210f4e1e94040800506520c9401692d500aa028c92f92612102495c14892031a3611bc85f80c11f71028e19287a70f4a3afc02a8d8525aa02fc0518da105bf1aec40540a3a5aa12ec34f809d870e0b7a02ac04d099d0016040800100423afc3d287a7000a027410d95e900aa028c92f8fb924c2420485f80c124ad028e25d80bf0146127c16fd25903e7) (ReplayFast.packedGroup 6 0x2fe05f901685230a447d942ada136043c8a142a7a84e18d41174291943e451205fcf9f1fda406405f901d08b21e02086c10d0ac909d62af922084c712446b58d3e820f4114083909a844b08948408107217d089608a810f2069050e3be8142843f0b2466c416d8ff620040b6419b8ffe201c0cd816d894a05b2104c9f5047a08ec80c41d983b208ec11c900683b33fdc11f921283a308cc1189212837b009c2b6917a83772c4c4ff406980d243f20d3cfb3208a04548a140e98742418a061c8491ac502e687590fd046644c2059cd3d10a634da052ce0f1b82215c70340818c26532203fc6a9044501a68a282431f65015e0ec849480a702cc01fcc6518c2214c62f4035990a320c4298c888043317c47b8c62800b17c425f938d08fd000601a803f01020014000805304160ab401086d507820b9411580a507561fd4007807100de01a42f8943900ae202c1918e5280d30a444e685d280430204029820b006a07ec01f8005037600840e886b10d9e50e471984a11e7a38dc02fc06f1ddd014e01a80052c9a00040028035007e0ab417280810376074444f8f3d1c6e006403783ab0fea014c191929d04e5014e02984a7095e183430d85031855014e2c18f870b0900d60298081000200d4153821e806b082402982ad0102001400087cf006a0c8c6c14035800202040298005041236143b7803f07160764197827d00be00d40de80e900d2015c2ac8241091201fc93390832182496435084dd0185017e04082ad00a6001410487cf1b0a1dbc364930b0eda1a2402f80690a9e02e40e481f900a20d8ca0a815b034d017e364876d0d121dbc3e7930b0be2361423484431b0a07e40e4805106c650549f5805e8413014c156803f010200040dd8d8504121ac41918ba4841300fc0dd8021000a020402980570966129c37585f109120004197827d0716076435881f9055a0b04406941527d61fc458986f5041256c42fe82a9044a01dc25a8a23203640542018f94844b2c8c4268b2484131a240fc81c92d3601442c084cd1e9a017e0ad835701ee082421440578af21612029c0530102082c1568ebf007e00149b581d90d92015a029cebf007e076401f802103760ab404080050002017c69784b3026a0cbc02995b1012d0766b498725196905563228f3880d3558428c9406807f00fc040800100d2055415683231b0a32fc167415580d200fc04080050002082c75f8a4f06461d841d58443082e09d4139867f2cb901a60008005065e00fc0408069066214140aa85790be2361414881d917d61dba0ecc5792bea17c4322963503f60d8ca4495bf0ce6132430f86190c4606d4283934f03b208940154155800a0204034838b000200fc198807f04c60554b1d83b105820a464e0880a80d300fc000800506623afc24a829107561fd403482d5093a509c0f442d58fea020479e800f00e201bc0fb969b0c3e186451a4069800a000401f83311d7e0a441d5825d092a13c4034826285233c541e08e370f120e1a034c069093a515c36b81eb8c6a07a6408810b8be2025a034c0810416000400283311d7e0cbc367889f1e7a38dc45a800f00e201bc08581c900023cf40378e37000a0cc403481e882171fd416a93eb0b6e58ec51a815480d3000479e80191c6e1b3c0028331010207ac20b858104f6055433b8813265a12ac9f5403f8102000401f810b00d20c8c10fcd85039201441b192e901471ac44054069807e0204002800107160a442bc8645098a0cbc12e82a700d21dbc10f92a680d3028cafa80688523000401f80050522366403f80810716042c0fc826302aa1f3c12e876f0a3a58ec05c8887016610fc0e4805106c607d440593eb06ae10a43648208852300040028081007e0e2c19782a70d52097210fc0ff280e2e42085c005149e00fc040838a807f0204000803f055a087c32282910646042a148c20b2b02564210fc2ad0102082c01f8001000a3afc08583230e1a2fb43b7936b092a120c2b186c912862d0c292410b855a0204105803f0002001475f832f0e1256cc24a87f30d9200bc4a1837f29f243540e4835304f601b6a069580807f000415683750646020475f800504ba125401f940500a656c403683ab061a03d4aa78b6080db00bc0718097096612b2029c323087e0dfc07181c92d36588c782403f800a0204156837504163afc24a8001064613c412e81fd00da02c408595b108860eac0e480f526a2085401f805310924722085c323087e0dfc07181c91a5e2e5c10f406d800a020415683751d7e1254000832309e20974036810b05220e7c1d583a2873f125401780e31a5e56e422d82639c0e38344278e0e821710fc1bf80e31a5e098c085909a86eb0ab40408ebf000a00040168523130609743af82e7065e04ac3bb843f01c61252156cebf05590aa65388bcf109a2f42040c0010102034c06d8005065d09aeaab8a6e83770aa40dd41d19ec61de47b341bba4ce1de49344081800a000404082b3009a133c19640e9a4861e2c9204081800a06ec13586d50002086c04081330b0219542c281d108560cbc1e0822b04fa0dbc037963b07561fd4136851f10223b7c7228f4313da092c1cf80e885531dfc3c5926c84d700040408133000a160432a858503a206ec0fd832f0192035c2388c2b1782186cb1d934f0fea3e02040c1d10376001400082e50102)) (q (ReplayFast.packedGroup 6 0xcce03f811500020aac19743119d4e000208ac07f03fa000438187a9172e1aac0b187ab022a0c44374869327aa111c40182b18562111409e92c7079a0f243e34311804e00043d5831102c50a5664f8c9d109e32620e8d1b303a245ea08ac29500021ea403f87ab1d4e009c0fe8b970776045218fc41728810a5600087ab02c6009c03f8ea7052a3ab40e441158002058c01386ab00fe1c0c3a7833f022a0c0e3818aae82c7058c000830300fe0aac1ba80348607058c52780010d5601fc381874b063e0c0c38180d3155d0c0e181911c863f058c000807f149e1c0c0138333025e2aba0b1c027000201fc3d487ab172e0e7c1d0831f02c60ac439e95b900b621dc26c8230879704f40e480612b55058e18f80010e061aac3a786e90f522e5c38181fd0d561a4c1e585e70faa058a1e5c7a92b82081c0cc43bb827a28440308cec863f000438181fd0d561ea45cb83ba846341c4831823120ad0a5686a819883af191c7528ee7106e4b3208ac0ab27fd009e08a831f004e075c01f41199dbe3c8c14a8e68822b0c7c013800100fe1ea408c82b10e7604540a095ee823301fc18f802700021ea408c8ea70ce204ea08cc07f00021c0c0fe83cb0e720464af743cb8f522e5c35583bb0e9d0e7e37880010f521aac38181fd15421ce410b840318fa0e7ca748c8129da31ea18fc0010d5601fc38181fd0f560aacaea8efd0e922f04321847f0d261bac18f83fb09ce2a9c9c2880301c6110c01f844b07963bdc74582e91ec9112e6518f6687f7000403f870305561d243218d81154e1c340cc83e7145a0044239431f80fe00043d582ab06590b7641081c282331c0c753827701620432085cad50b562b2a05cc4ab095901fe05c80010232347c58a807e8117022c5cb93d51d0e29540854119896a0464354825c83b3127c429844a828b1fc40dd93d48233000408c80b900fe0ca41fd4119800202e403f87f9028a076401e8ab52bde008408c82dc83b3051400080b900fe1fe435b81f9056a1eb49748b97001e00441d884af10164cec0ec80fd1076520c36d93b883b319341128336828b000405c807f0ff21eac3d4811503b257bc1d8814483b31eac3fc87a9022a2e5c3ba842b03f21ce439382170e76082453a93ad133200b40288f19063e07641d88283094901fe25a807e8583011c16043bd808e1adc0fc92e92bb633441de44db807a2a82267c21f044502f602386b703f24ba4aed872f284a0ef494f8095017a4f52104c6b70e764ba201ec209007a46ca25ac001096a02e415c84cd8fbe3a92264d21f09b2488225ac00101721adc3fc92e90fbe0144b2a44af8d6e07e43938dd30fbe4f541a888090b761b6c9bc9431123912b6913877f244512ae3c3879724d100f6104803c894b46bc11c91f6807b00f47ed43fb8ff20fea18fd03720fe164c84441d9894a0c7c46388ab17520a0c5e1414583b23f6c8dd8251236504660a281130b39045608c8ff720e2045491044a585ba051414184a48953191ca4344a781a21d32252d1af05a24822250c4a10f0a1e6c91344a1a4421e1c931449f96e62164225425d84ba127c4299190893f357c42c8d64892b1e543c29268863b1cb439f928b27aa0c7436d44879d6e290c73442f398560bcc323862126b111fe3e988b285e71d2c3808c2a817302e458a82f288cb313c94f40b981720bcc23283290d5200fa232c0b905e61194431832e88e346648418289240911a68c991ff051241f2232c2f3064a00b400087ad01721aa462f8af708ca39b42a585510a7e316462b95f518b5119600087ad0d522e5c19287ab08ca10fc8a4913f2a8643f2232c02110161acc39c87272cbe0c8222dcd87208902e617983b10171112e5b68b69109a2daa1bad59321d50c4637882f7989e025a179c2f3006a0dd450982f30622009c2258125149e0bdc000444b80c20c4610f80b285ef06f401380430f1a0e840cd831106061e6cb27854b0e8a02920cdc1bd004e3e3479191b322f6066c0e842f385ee0bcc35487cc85e70dd417b89b305e6332c00087390e4e1cec399802d097a087c09487b709c60e7e20186f1190631f42a18c7a85e72a84000873b005a12f416e876b05e62be217bc375004e112c1cf8223043e0b7409282f726ad0e7e0008375037a1ea43558727073e087c5cb84a90777191c1dd444b86ea112c11182dd08b30bdc17c82bc85bb46cc8f482dd244d112e0008375037a009c39c873b005a554402187990de2024a201c647120e0eee3748a7528ed0e8691087f7239906f628d91b32b42488a013c1bd004e46ca1cfc7390e7600b4aa880a7073e04949ff439f837a1c448b0437586ea1aa4059437580020dd41cf83a115410e8e15b812706550e8639d832b024e12f42fe8ee71d4206cc212439f80021eac1ba894302560cac39d807e8717152c63e43878a9a382a1bac64d06ea02ce3e8873101650dd625e80010f56081201ac03506ea217c42a8cb486eb32c442b8cb8861f593c5b442ad855a3eca175d1d324d208dc8ce4031806231a2129c2532446484c12b8ff6806700cc8bd8ff7049e488a172c87f13b63c8a16acff7215a487c47c922284eb23e484d4247848e09d47fb4225844a119202fc6cf1e7a01c402f40c385d6030a0f8c49d070607c2167c6750cee0c3c11542c99b4219d4a2b42c1abb60ef20b6c16d13e1) (q (ReplayFast.packedGroup 6 0xeac26142eba4b209248ca41f383f61b3c35581f30e95019e509802d25d24b540078047077202e4129806685bb009c00086d505aa1e843cf8d0885af12543bf9262831b0b5c92e403d885e202c9ea8749107200f4408408389a61b1c68b8d1508e21dfc13182d709da13a47368527092637b440580830a12166c0c642d7a17a0b8c90042d5804e0004169c6fd26b90abe1758f9484ff3fb413f8fca81d34654074921e84cf10bc3a7406785aa00c40338267055e10f45cc869b0dca1b8424886c12039099e133907e855f491483c8c0323ed099e92e8c032401030e133922701864872133c2d705a6494a0f9d3d526f60bda0ecc1fb0dfa1b543e786810d2507469bd880a837b1ce4254415781a6129a0a2cef31be2381c2978e12817b0764278408b8da612da029d37b14f901064298a94807b20dc4d740278082000401386fd02ae0514473803d00c20b043f9876c807b0004013804100a602f4473803d0115051605e815700a60104013800111ce06f402b814514262fb4b03827d0e8a1dbc28e83e70a4207440f985f1157107ce64d8cab192253a422a82dc828b0514021812508c9051602b800104ce04a40e889fd228a05149808c910a1e07cc8a1426780ae000450382670002074465889fd028a4c04648850f0aa2087e92f90170922495a0a2c6fd0be22c3425f86d3028902f60ab80530082009c0008a4f006a087c157803d00c202f2157c8e70001087e01a88e70379055e020821f006a055c04541d183a21e6c3ca9222843f055c0298041000206f401e86b7008e4ba4157821f06062ad412e430380021fe452787df02c6202a17bd4310f8e4a220e8d2210f2e497a0ddcde10a7105160a288090fa606ec9bd40538082000401386fd02ae014caea82f70256049c18181d106460c3e22d802c860700d419682b512850bde013804100021bf4029876d0da21dbc241851d02ae0cc40e894f9040a250c0454205812e4a7c034c5f1009212da029c0410002009c37e806900a60c8c3b7876d0906157452040538002009c37e804102ae01a40e8820505ee0aac1bf805285ef010419742eb9fda0a247e541d18d6e0ad455a874880d3055c0208001006a074468f806882af000447380268083000401387a1162a0102053ca05109e27e2033d2050506420a020c001004e1e7403380410e76055c0538061077a000401380410e761e743d081bd15410b7683f91cb232a1e4492c40a78e761e743d084da8083019c00080270f3e1e743d08bed05ba010435b8da0808300b43ba8a1323e2138c0538125008654f406e830909a613dc8d9917b243e123402042dd804e00043ce87a1007a2a840138001005a019c5f682dd0ff211b410442dd8f421e7401e879f0dfa284c8f884e315421ce40028cf903e60ac663d8c9510ae323a118c6452969075e2649070833f405492c849324ad019e00080270f42019c0cf873b055e133a0cfc00100ce1adc01387a10dfa067c1118c8b043d067e0008067033e011c104419f8002019c013879f0f3a1e8401e87f9021a04ec3354195909e2a4209ac5e70faa2022074c27f240101fe227845119b9019e01380010f3a1e840de8aa10e76019c01681bd15423a9c09a40678002009c3ce87a1037a087c25e4027800201fc08a8026805f1c0c16e894a804f009c01781bd004e03a4033808b956a015a033c027005e02e4074800100fe1c0c0fe8a4f00ce022c5278001006a06f401e82af008e0652017c0e9004e01fc00095d5033e23fc5278057005e09720cfc07f000257545e080270e0607f40cf83b1011500be01782eb0f0610fc8e790a523921dfc061419f80fe000415580e9004e11fc0cf81d1840a00d20cfc1fd0e0657545e0808b2b6e0d7c18e408b885e022a0cdc30f2c9e2cec42a8b6c82c70d7c1ae965481d3000403f80e9022b0abc35b929281d3045400080e90e7a009c3db84f30ab602142b58571037a1ce439a807f0e0607f455095ef27aa53e404b86710219045600080e90e72009c03f95d5022a0ca455082230f0643f208ac07f000203a439c873d0e6a009c38181fd033604540b18198822b0004074873d065503a608a802701d206f458a8aa081d3000403f8703022a0aac3a786b52baa1eb40138b0d033e0ca402d8aa11b02088c66080e909b211ba0cfc00100fe0aac0cd96710331066e03f80012baa1eb40138703128657bc6c08224826b04647188703026a51020b1c02521aa4f54a7c411580021cec03f8ea7022904d6410864703723e6a08ac001060601fa05bc1d70001022e190880a804f000403f80270d5600041579292804f02dc0b18513000201fc0138163022a04d475380b701161d1402b8231033612cc17b419b80ae12841d084f1022e07440cd819f10060114024846b1e321432045c0b7000201fc0138163022a04d435587030e8e022c15884b30af604b44dd84470d9a200c60442b180021aac03f870303fa2e5c9ea8447076a200c18886eb05621a4a188c0011d4e0f2a045c02700021aac08a807f0e061d1c0b181fd011502de08a80010d5601fc381874b0e92190c09a802702c63a9c01681191c6207f418881990032004405b80b50c4e524441b95db0dd633cc1da853286231a0c04295f50de504d608a802700021aac03f870305563bf43a4864306220ccc09a8aa70e1a4e1427e87dd2b81) (ReplayFast.packedGroup 6 0x1c63d58325005a020c363835500e2093c3fc805e810704540f8876080e3020c0eb83ab04d101be01880b900a600f4000832f056e0aac12e80bd020e1b1a018c0b900a600f4013800100e201bc08682471d4e1ea401880c3004101be5e081fb2bde0cdc0188703022a210c01986cf0d563cf471b8ef50b16260400c806f04da09ec400834c80e302e4029803d0002097403880bc8173009c36a80010dfa04fc01383c100a600f400082d50f3a1e7c12380b90756094caf7413f8f421db209ac1b907b102e6000879f00fe1e7401386d50dfa014c01e8005018a02e41848ff71a1e488a05cc0c5004e07ec000873d19a218fc02d8135040653a40cf4053807a009c0fd800100a61ce439d8727042e00b405c8ea70ff21e6423a8f3d0456089c36a813f06561eb41d582ad03b104fe03380310066315c9d284bc81730004029873b005a009c0fd82170e4e1ce401e813f0f561e8419587ad017208940ec843f016a0eac23481eb19f611720ecc9991782127499d818d15fa2bec294892b15fd04fe0008053004e04340ec8f3d04561b5455a813e83b31cec0078019041206645094053807a009c00080530662221c059819b03b201c60868ea70061014e01e802700022ad436786ab1e7a38dc379800f003e01c4b2883ab0be2014c473872d0e5e0bcc78941eb844a11c473682af08d2345412784931092428c5a6850912f22d7a0e8c3851aa5070e4ee8f22831b10bc9ea93a281d307ec21781d127aa07aa01dd4250075019e03391f1092203a209fc7b7007a009c00087390e7619ac019825325aa0e9c3ef822d17ee135a061c10d0ff200ca05bc2030189027e1f48b6880cf09fc7fb403f89e6161201ec09f007e0ca400087a1004e00f4099812f00fe02dc75387f90186088c550806700bd030e04f803f00021e84013803d026604bc03f80b71d4e1fe40fd821708ea0a443ba8105027e0d543638275031900fe0008027007a027c099812f00fe02dc15b87f9065a0b4c01f80c302630eac24e805681870004013809f007a0adc1968133025e01fc05b8ab4807f3a9c3fc822d0452143c52084d3052200fc1aa86c7031a0b5c13140b7856e07ec36786ab1e7a38dc3d586f300e20cb451583ab08ea13dc3e1906a813f000401e87f9013e030c7538031016e1edc0988033027f12f419f8020816f009c04f80010f521b3c05b40c38002027c3cf80270daa02dea2b813e813f00f40008ea70ff2009c44381d9006202cc01f809f006655ec78a409f8d9e1aac79e8e370de601bc1d587f50be20b9201ec2dd007a027c05b8327018600b400087ab004e070c1118aa103ae1d840cc942703e2107429941d788e20d3c02f80830512093c85586c70b123c541c18468838700f405b83270002009c0e181d7016b255c3b0819910420e0c1c080b507ad075e16e803d013e02dc19380c3061d070e000803d0e4e0b7404f80b7064e030c01687ab1782009c0fd961f1016204441c88370b6e16e40e1845a8187000401382690a0a00b43d580c304462a841d380828187058c6e940b7807a0b74000802701861edc2b8809f016e00b40eb8a13023238c438182cf12961c3465e874e83af2f040138269074e091209dc67f0e9d02de05b809f007a0b745e0802700021cec550813b03ae4514683911c83af000401382dd178200f405b813b03f633440eb80650581075e0138001007a1cf416e8bc1013e1cec02d813b0f6e15dc971835d154207cc1af80c52826179c056820303ad07ce000873d25c60d7439d80c5004e07ec668805b154218fc09a80ad04060d7c0ebcf1924b2095480a413b83f6334436787a910061bc431f813b00ca08746aa838129121f1a05bc09f007a0b745e0800103ae07cc3db8571048a284c3818267048a284c0168e31023202da122c02703f6000435b92e9008e094c55089970e4e07420f9c03d00021ea409e41d7813e00f416e8bc1004e07ec000873b0e7a2a8402d8cd1274603140eb95df04a620444688d8f0bce080c175921e83af000401e873b013e0b745e0802703f633449d180c50e7a016c550872b0e6e1b3c3d4863f02760d64adc820303ae48f4122919511a217d4669409f807a0ca401382f7013d030e36787a91a11027ea01803c80cf0d5412786c6807b019c16e8bc1004e000401e809f149e00d419680b305560ad43a2872f01860d5402f824f0d8e0e9c78a40c39c6e0e040f9409f876200f603382dd1782009c000803d149e00d4217832d01660aac15a872f199e014c1aa824d00bf017c8ce405383f61b3c37985f100a5020e1aa8ccf04ae093436382c91a2a017e85182e322dd00f6033832305ba2f040138001085e00f4041805f04ba015c3a48ccf0cfe4da411586c7001e01c4037824b04ae4ba476f8ee11dde466201ec1fb0e061e4c0cc870d016a00f202fc02700ce0c8c05c8001085e00b40418487013e017c55a409f9dc2027c78740b9997e2ad2041c067064600b416e8105004e00041148e371e2a09a436b8a41093a204401f85f10105019e00082dd018602cc01881150e062f0401381fb149e00d403380b90d9e1aac71b8ef528620e0448e424980ca17d492340678186293c16e8105004e0004a4b842f178207ec36786f30be2014c39787032852019a061c44705ee009a05cc0b900663c541c185ed018642b412490c085ef))))) (q (q (q (ReplayFast.packedGroup 6 0x5674b4483af02b24b14064817b04ce00aa034c1d500d210a41668177051101a60ea83b1258a099c0c18288806f16840ea83b1133218a4101803716e62c8c05e8325059a10a418695ef134a268c0348b95045a237429681dc806f075442782e5006e10a416680bc806f16844cc884f134e26a40ba83b104fa10ac1db830d16ae000405e8831105e0f94192822111da2d34439822d049214b45af81db1de238ec0d780368407080c57489a3134a4e82101c84f04062bac4d393a08613214c7064305993e14546324303a58a02f217dc39b00fa085404b8fd912a60f043c48f9c85ef0bdc0d88bb08567177c81e827f110653ac6964177876217d4ace8161088e0acc0bb42f796fa2ba45d1840f02ea2f2c179964b03b62f242aa905f17a50bce5e58bc716fa2ba44c58ba285d7036c17595be859f385416781de85d71cf404042e5965a2bd42078b2482930db40a4836685c70be47fd4049809239049a742dd876254620f9c5f103e50b5e3f985f12c6d0b562988215033d0b4e4318b14859f34ac59780e1182d0b26067884d1b4d0b0607a884d1b190aee4268c3a856b18ac3148aa882bf1cbc94493d5111d035e06b815f039108360b885352c3a524c44185a9032d04ee09d8b70819f041c6d140118022083406782ba856347ac91682e3215d0aae1558b1f0626356a157c5db158d06ee0dd8bcc855b176c2cc42ab85f20bec5b442a990c61112153cd5d1b162dac7d08e2a80d32cac5aa806916950a8e6c98e1112662dca0a3cf3527be173c2e285bf27c21064ad7814707ee03240e442919a9a24cc592428990b258b213fc5df04eb3bac94d903c84db1fbc7904267931a221a129d65b08ce20f2124c5610459091e5368d92848b08946228853188108b69d186f1071d089642c884f18850886a8492ab1311087e22980751455087634186890eda2e5a072c53f01ca1d74a78892d121625c4288860303d5047e03d811e843714b425b416d82da23040f5420983fe2192101c369135107ce3f98ce483e31bc4a8941eb8fde104450541e9909e35f20cac1951529029632c80a510a637120f1c3470721076633b820f0e6e39720ddc7750551050e11d814280bb0c9c02e40b98a5e02e20a2c1bb0289041608282a283af09f418241d1904a1c3a0aac0d302a9070e27b8cf8834b0d4c0e4419f86de06920bbd37d02ed060e1d78b628153032c054416d8822282209fd551265e415209dc9331c1d04c62a181da825b150c59a40d58e7a03542b880808253596c40586ed1075043e36a87b681430fd4050410d8c8a4b9a02fd2a500be56f2083c859109e36aa02ec57100b9040e2c38631124503f62a8854b1b5d039e20281b101c2039c1e240e984be0bc457391e7046646aa073d43f28dd02e622a862f0171030ea6b92f1101502fe1cd807d172a540c0cb40b988f225ba05bc7f502fa0eb41c940338c6200ca05ac4011a010286206840b17f9027603e81828107447c82381131f6901be7d88bf32085019e61084131af5017e0c2842080a73eb48908491224900ce3198aa8806318eca31865c804f0ba40878af680030004013803100d600cc44f80530256515c78a86d900be009c018803300a604ac0244053804e00c4033878900de014c44f80a1154101be03380530062000401995d500de1cec01683a308b501be0338053004e00c444f82910069019e01880010066009c035806700de0ca43d087ad064a4b3c3c486750cfe1b643a7945d01fe03f40c2841b26e101be0338053004e00c444f81310f11019e0138031113e2ad2029c027006200cc0008053056a0cac35b8ba480a74b3c36c867f0d6e0ad497480112bd201ac02987490e9e0ca43d6945d01f9014e15a8269259e1adc97480110ff24b5403580530652312418c4053865e29042308c49020500ce013803100d657a401987891e7a014c0378067149e1edc096866f1426039ca138561012d019e0138031000200cc037806714263b9c963406fa59e1b5c0358f3d0581019e092854503f626c4021864900ce05f40b6942680cf04942a281fb13621924a6182490c6900ce0138031006601ac79e878900de2a841d382528067009c018806b1e7a01bcaf481fb0002020c3fc8ea7006600d439d82170f6e00b423a812900ce11ec2b082b08107009c01892cf0d0601ac79e806f0002020c50980330ce21cec01a408382c601bc0008253006a1cec122406f804e014c01840698c5633c2029c44713ae111201ec0b700b500ee04e821e8063009c000803d0062019401d94571e2a3cf436c805300bf0cc43d69427012e01a4047403b80a6009c01894570dae1b6436a80651e7a3c5401d803d284e0b0404b94490be2284c37d88111542088c11081c303a1014e0138031007a0126a2b86d700ca3cf478a83ab054e07a201dc0270062019401e80010076347ca2b8f151e7a1b6402487390e761eb41958053061e255c05a929c80a73a240f183a90be62ada024c027006200ec10d8bc100ca3cf478a9369000200f419883ab01d100ee013803100ca00f4000945726d23c5479e86830daa1b64074942700760e0c1c080972892435404785f1142609ec02481991652303c25b873b185500c605c8053007a009c000803100de1eb4156805e80e319d409d405f8f561eb4af7833700e20cac13e82ab056a02fc1aa824f00bd) (ReplayFast.packedGroup 6 0x1eb427e407f8006005c344802500fe03e406e8277050903e607c9571037503e603f8003005a005c01480250cf6007c73292e9170101fe1068003010a195434480250cf6007c3a7864500fe03e40d995710ea90836226808500061334b3080891d7e13cc10e4203887600020f0c689004a09dc10541dd94ba1fbc56940938bea0214226801708a2113c012801f07660584b45826701f2194c3dd852b0f46577c049935280ff0214443855b00fd06ee04282670ab6194a0d7c1af17f634c42008d26835f06bc1fe8bee835f306c1ff8c12835b0fcc1f88c0683131f8c407836c830f3ccc96181851eea512a0bdc6471cce20fc405883d1422207ca8b874a82ef1134a4687c281b7036cb07416f83fa54c20acc24320a1051e0a382a1053e412a0a3d039054a43d209dc13b05260a84893413ba1ce0a6c87a4121851a47aa08ed03f208a0a4c81c411b8e1a0f3c4d740d59b0e565422d40038a26000a068c0d101aa07da05fc173017d041e3079598820b11349e380848007000c3ef80691629040e067836c81af2eac5ba4021804215245a38b7916d1033e41e82b92ca9030e31c945b0cc215fa034c83d1cce0adc7504049a86255fa01bd3ed272900ce31a8228804326540344003a57a000c62483b1004200cc4f28af313ce4e846028b7d0b4200dc19293a5009230bc0618be7012e298457682e2806f000c01080331892091461e40338042000c62483b100660c9401b89df13c22bc49d293a1184a2dec03c8c01009230b42d08c3501862f9404b845505c500de001803300423124000884f105e4e940248c29186208842d08c38806700840018c49006630ec4268c3e8067000c0108c49044900861d892c5006e00845b58acf159a357471380e127422f3c0198da503621024a7181e1112a37cc43d80cf00ae382403b854d29dd008601b80d70bbe00cc05e825d01c200842ef817107625494aa3844710c606b40a6807728d90086010830910a60f0c6d440d7806e00cc0bb9632806f0ec496280368193387c70589891be9012619282dd274a191406d873d050a0b0c99884c0806f03240b88037000220ac0018651189202f412e80e10b4200cc7c582c9059e06c4448889510f6012402b830100ee048408d80d7109a381c70d84d50205035e1c38e288093000c6248033006e032405e81711f160b3c44a887b11221b9c16481b10b4209740708001105e20cc06d80cf01ae213470d85db2bca14b402440d79c5207846fa40cf81b619141d8800304ba312413380bd031217c416b93eb00ae0c043eb8077024214b41ed801d03fe00540fe808f067103261d892c5006e000c6248267037638949d0403787624b140648171109e216405e85a10066035c6b180cf081200da06bc0c9017a16840b8884f10b2000441788330762551c22388631c46053403b8e5881930ec4962884f10b200cc0bb8bd480d304146f885471c0d0126180951d196100ce00183b1082e5a640018f7518920ec420b81b91efe4e5ca9493b704ce061cb328b66804338446b283c31b59000e95e83b1258a000c01082471b150086001802107624b14160402180060ec49628a2080070ec401080031c561fbc01992c51aba389c208875700922f3c2d68da51036212c4be88df172a0b4a024d68b006700840018c3d159e2b349d08bcf054e32ca001c021076201a40018657280a4b142d08f3501920d1400680d705a61fbc327803302e606241cd82ab12d2085403b8001106220bc42688d711b6237c70d8e070dce22c42c385db0b2a096c2da8453147a1b7423b85f10436012206bc3b1060503260018f3507624b14a02865700d200845698e291c16051c38a82d316da38a4705854d1abe06241cd8077042a012417d8df4809317c402491bf23863f642c084a3085e1d1cae3929f2c01000e0348021020e0ec47bf83ed064a1684214800301ae032408e8c01186a0abc5f2411d823a355c7d08ca8823b205c08e8c9918be27e44fd8eeb11222264000882f0dce25f44c481eb191e0924650411d8bb60e6c03b8fa1207a000451f814b1a8e221410686e71a9e20bc4c482491a81032657889991602176c58f899d133e05cc5ca80bf11ba2d1c44b82490191000e0dc83b11efe0c942d080030c8a036c39e816f2c7a4ca430382c3057e22041b1820f06ae09bc1e6850310164f543e3861b0dd233d2083c0690042041c15d802100d2041c05e825d1f42015a083c5a101af30fc5b68d5f1c3e3bac2ed889327ae40f465a40c9963e444c5ac406980420ec403492c52d1606ea034c3b1258a008406481ba80430ec403480d70042501496285a1056a047405e8107001a3584b1582a8823b0084a0280d700d20a8c16941078bbe2b1c16940d780d20ec401092c52d1658ca010c02107624b141224069909e0ec40349405258a035c42c813b05a5035e1d88069258a5a2c1444069804201a41228429059901a657a89e913d64e845bf862d00d20c9406b966d0c9630c45fa8c2881af2dfc57a893127ae433c5f4406987622d94112403790b2213c0838e231c1e06c408e402183aa0ec4a2180d700d200dc18681591a9624cc01041598bbe09fc28a829481af01a401b81d501ae10a416688590566015a06bc069006e0c3442780d70522008206bc5df04fe0c12034c1d50192168403482f7061a0bca064c3b101ae)) (q (ReplayFast.packedGroup 6 0xade0e39346827704ec8a390eb052e447215ac7090375061e40b881b1b49005e00b81868567005c6364049802e01220b7c01702dd057e00b815e8557005cac54253802e094a094c0170251099600b8264831b005c0c64007802e001a0fac01703e90aa600b8cd28383005c0e040f7802e03da153c0172bed0a8e00b8bc4852b005c4b64291802e2962144c01727a909fe00b863e84ef005c9bc40ed802e03b2133c01728cd021e00b808684c7005ca0e425d802e5a120c1c0170305092600b8f44848f005c9564245802e234a11ac01712e5057600b815c8467005c9d3422d802e50c2112c0171221087600b88448437005c377420f802e4ee2106c01726f5080600b875883bb005c95741bf802e4ae20ddc0170d2500ae00b802a833f0f8400041758cfa56120abcfc522b608fc8b6414b8542052c80682331fc9052e12582352385051e4078d7e8217093c87441059f92401c143829f05423fac7c98ea7249503e607c91a7050e483a07cc2a1051e45d2079c2811f89039633a867704f2006411740a1814256a461140dd802e519c94240c38b862032006c4471ba6111c0798429088e500c079800d0186042cb45810481875a2c0068003005a097c22392bd01e600041f080dd18de030c0a38e4b221208cc87240dd802e000c016844728064af400083e101f2003412f814b14022c1465d85a1195a030c0728e4b194a242406e842f0f5a20ea0a5c003005a003412f8215028f111c0798003005a030c72590f701ba1b5c114410b98ee35b459882152d16067c5d84105888e500c41492bd01e603e44278b3318f235bc16a8bb281f303cc00084290f8203cc21f8003005a03e437893a326761744082856b02d208149524105800610fc9d185d114f617c4378802d01aa1e64952944926de11ea07cc0f9175a2f3a07cc0f907c235a463a82fb1b3503e66c58cb305f637ca079c417295a10fc001802d0186000c0168e4b12121fd406e80f3065e1eb43d593a328b2025c0e18001050e43c487490ef1f4e43cc24680c104ae097c63940f3800600b472589090652055a061c0c301250376001802d1c962424872910901ba0ca4099812f28b23eac125805681bb4424001832f0eea1eb43d593a328b2443c8888097038609347d5910d2bde0bfc131854b1705030e76c80d4813f000c0168093828e3322048c0930122027c29a853f1c0d027e04f80939206024c29e854116a1024e4818b4f0aaa37e2048ce1307d2152c6fd4089a71210cc06140858fea1082018d3f30059007e00f8127026600c203fc1fd03f24ca4507405990423a7a014cf2f0059009600b81fd2a35007e0d9949e802f1a2434686910d0619ec00f8025002e2c4c02c4017802e00940144017962a19ec344801f00fe0414001874b010a005c228844f2b4603e2014c01f06f1009600f856700fd007e0428449011200a4012801f00fe052c4d080df01e604140488a8b13aa2a0c20a88bf0a8655acb0d409194be01fa044c025003e021403f85690d1219ec5698a97000600b4194833f15822b740828ab30e9e150c75d4029803e01fc01489c715562a5a014c01f00fe00a44de8aab151500a6012801f010a01fc0a580f30ad2195422681050052331c7278aab084e294c5418b090a8649cc20789d4805301fc00f89b5067e142a012c01f00fe25fc5408a9f154a0cfc4278aa2803f01fc4bf801f058e2a7a00fc42b010a01fc0a580f312fe19542268089003e271c4f58cc7020a393c1fe8427129e453200fc0890856052c1ff88570c9e021403f814b19961d4c07985690caa113401480250d06007c4de89e1198e393c082809114ba07741178427157e2ab40ba884b0b0e11542ec897b23ae49cc48f82150916385c810408980fe052c4d080df19961d4c079808907fe215c4f0961b020a224444c8aad0dce25f4048884b03ba2144567894713121f241d388f08123205c40d81bf159d022603f814b1342037c0798ad313d604141fe961b1566040445f85432bd901fe0428017003e024c03f81bb041a086c04880890402083c54f8a8b00f203742ad891b172e052c3d0821c81bb022410780dd044a2b4a06ec1bb043602241078a9f04022ab42a3820d00f2024c00b801f01221134012867b159e251c4f98455204e5a34974802d01ba042a112c20f011201fc4288a8a843b0bf47d6420f837611240424201811206ec0428449133d022603f808910520802044c20f15ba06ec10780890436113400b8029004a007cae28ac5154a2acc539814d2d1a03740e44089810a11340448adc841f215c107421b810a1134653420f841e08342ef81bb00fe024c2268689004a26444ea8a932b8a1f840a58a871506191c4f9854b29762834535827b125a24c440a840b12e2241410d8753109616bc3f78a53116e17c44af8a80843726442ef94bb127221f4042844d002e114400f8bc11a72037c0488a8100f211542d98ff1059640b2107c20d0bbe06ec03f885713222a4c3f08a83297624b408094a513e629aa106c1bb00fe024c04289b5089226b44de41bba57a06ea0f0c48d204906ee4338acb00fe137a085c025027e1eb40f040f9a5d2078203fc07f0006083407c96610c8a06ec341867b0d124af434686911626042a0ddc085089a113c95187a109d503e6001844d002e1144344867b25d207843a787490c8a) (q (ReplayFast.packedGroup 6 0x44c201cc37b0071038e08b80e302960e3c0ab823f051e459a1c7cfc5051e3f421c3c90900050e1675b82871d610e0e35b805105910e060c9870117ee1accb3d43138f9e0c4a181c2fd06064d6c0d542ed8bea0bb21bfc29322e10dee1bd828f050e46821bdd1710542482a1bcc043009606821bacfab050e3e9a13bc83f04ee20f21b5c5f126dd0c7e0d98a1085b715dc9c742b58872000214ac3352891084e10982da80232874008414786ba051a0bbc1772b89046e1e8811a823f14ec08f40bf8bc202fa119c20905290896104822480ab015400141d183fa0ad20d1c31f000505e60cf81d0819f1f7c41e89970412033a092c23302f24a940d181252b3907061d281c0837b06f410841839d66060a1b4d4e9275a5334300435f8d6e1ac43d84277903a09da1acc6110c110b9e5f08fc685c339bc1708fcd204a08dc7ee42e185ce0b847ea429ba0463f84173902e852f01cc01541ef83de220417d410f8d9e043a145cd1315c1045e145811722da0a848fd4117850e0a3c8c7411182223b5c774829b1dbd0446088829305423cc2088cf61052e3c8a012c0610049042608481112066045c84b4111822243721aac16702b600aa08ec355023a0a6468c4355823a447414f90e6869f056c0b38024856b1b2415a42e986860e941b24101820224b444a890f0baa16a4a0b42db90f20b6c17491148693266459a8455166d07a66bd81e91aed0cce05081ae85b3195c71f42c7808a34d4ad5428392762a82084d1232092042484e412d8b8e152c09640b9a6aa02e4486882d184d06062e88085250905ee91591b505b247ba077c34903021082074c7090ee5039e35b82c919ad027690e907d050647fa009cbd500262ee442b800b00262ee4428937f17a5004e04e8bd301ce03bc5d78003137e0ccc75f87df156a0ec4396873f019e505436582bb1716004c3678395063e2e84074817b04a503be4df80ee81cf0274a7e8bd2813b213c04e402d81ce00b213ec27d058d0b0613e82c0869b09f456142b984fa0ae2072c27d01c9004e13e801282f709f40bd434784fa19e20bac27d02e9051e13e814680d301a401640d181a200b209fc27d027d046e13e811a8207040c016416f82de00b2175c2eb00590046008802c868b54bc0164003800600b2038c27d00e10ce613e94a083b30764016405d80ba00b219ac27d0f3106f613e81bc805f09f4017431f84fa0c7a199c27d08fd0cc613e8e4284d309f4134432f84fa1d82196c27d155d0c5613e831480ab09f402a41d183a200b20e0c1c100590caeb41802c833309f40cc432784fa2b8a192c27d154d0c8e13e8a40864309f4966431d84fa392a13fc27f00590c6613e8670862f09f477e431384fa52a2188c27d10d50c3e13e8da0861b09f44664309861a00b2182c27d277d0c0e13e958c8603417c01642ff84fa3b8a17ec27d0e190bee32f802c85ef3b0c01642f5ab9a00b2179c27d12950b9613e936081e309f407842e3862e00b216ec27d1bf90b5613e8e4885a709f447042cfab2e00b2166d5bf00590b2e13e946a84df09bc01642c984fa4ba213cc27d065509ce13e832c84a709f419741ab84fa09ca0cfc72b0059064e13e874c82bf09f43a740f784fa09e207ac27d0355039e40e883702bd0126024802c817707fc0fc816107660d9204ed2bd001702ec07a809d1c4e002c001802d159200041f082451b4502ee07b809d1c4e002c001802d017630ec073819f1b45039e0018419065e111205dcd5b081e03dc5b480e103262f340b981df113225f444a887b11221b9c04e8e270016000c01680e71b46194477d8e291c36205c3f781eb0b0e18c42ed85b5109600044178e130b3211dc3a9814d0392555c05d860f2a763dca0c9c00b000600b407b8b691ab60bd404e8e271ea256749fa88fd1876039c0708da32a961d3438b832f216103de07b800b00060274713802d00020f846d195330e2e1d347998eb3179a0dbc1d887e31962337c974839b2386463c3b0828723f503de0058001000600b404e8e2707c2368ca99874d0e2e20bc7598bcd076249241cd8cb0813b2b24005809d01df000c75f8ab50762086c52083f8819f10bc3ef822d269502760058b150016000c04e8eb3065d027604e93410fbe399a04ec00b000602741b0832f1cce284204ec09d019e1f7c1b7800b000622cc15d9394819f2f3400580f51c5202746d180ef1876529444888e5081a206c0d88003005a356c12f83c7066a1f7c4f7409d8c86506a005ce29149e002c5e68dd50596368c07b8c3b277a168470d85db11264f6c9eb817108020b2401687df013a03d43f7839906f6064c19a814d019d02761d38dd501ee30ec0058bcd0fbe168470d8171059200b456496830206086c6588e07029a37c41ce809c82bf1d040af40cf819e0daa07bc25303660b240168ac91e6a549416681cd1e5e056c13381f501ee384c3b785810122356c3ae9156859b191c5274253859200b49f98a4e80170b240168dd51592002c3ef83b304a50b2e6ea885129fa389a164cdd50592389c1f18000859353f46ea8da307ba0002043d59d0766021a06dc0db00590b1e02581c52686521a161c34306cd0afe81f829b20950aee00182bf06c60aea160d32f15610afe001883d0d6e4ba402887f92ca90aee32381c9039a1fe472186bb285d0ae605583150f31) (ReplayFast.packedGroup 6 0x1fd440685b7038e0b0c1818908850f024c3588390816f02dc7e78287173a3f22143c24f09c1042e89b810b1f6104b609690e884d304bc13c426595322ffc3b141e997ae07a20a2c2f30289098e93182a1234902f605e828483c30d2c0dd41dd94d20f84548417782ee3ee4939849124f105de0bb9021092649d20bbc48f03c1044634a8111062904860909147224e0a64825412182420a9415f4121a23a0a7482240cb83ba032c1aa409d813a04840bb425f8156132a126c0ed0af502de7e7824d016d091e39c804e848702ac07a402d907a00b441f42418dfe209a0a2c14508d108f689f9151054243b206bc0d720e9032e06581f681ef19dc07b42378c8e210441e8363251a5222115c821060908a61c782a1050e3fca109c431000106961d981a480cf019c6ef4209841e202a0f5c3dd07c629e20e2c24f046e3f920e0c5f1097e173499d8361101106d62fa86f11bee12da0d5c39903560a94150905883571d948c941a98f5e202a0d2c16106d906263239451058104b67d3825721e5046607e85ca820b1544b0640fb8716320a079c00d168102de12082571f8502a68b391a704863f42039c13328b1019680088311fed011e079811905320a7c76b403f801a2dca015c5f5075a1fd40c4817d0bd238941a182e9016e011c18780650381003600692bd033600ac42b885116d60004a7e8b2f006f0f74512402b801a263c95e82bd0336098c3ef87e7042e20f45fb8af90e721c9c59b8289289a04b404b828b06924e74813857d0f521eb43cf8809101640a47fd902d0b7608f4424852b1fbe275c810400d8762003432392bd034a0aec75f87df29fa2ad40678153009e1cfc104934b17ee091c0a4836d006e068c132872d04360a4430e8167189200fc05480970d9e01cc01540bd8e121eca006d2bd034a03ec05e800d0ea24e940da95ef073600043788003066e08541d8844727460b5c405809b0b8608a43f1839122be0a5c14381a928920ae48d6400d87624af40d280fb2bde01f4244809700060cdc00681b5073608547ec82691c6e0412006c1ab0b5e16c423b844307da4af400081a501f657bc03e8489012e00340e280bd0006312420b85a1133216440f5884f07c22cba0f5caf316622d540d8881b0ab6131c1ea41aba57a111c19b84430002069407d95ef00fa122404b85e1000607ac1098b3104be16844cc85911f562d5476d81aa84274af40d280fb082e02fc0da41eba57a069407d80030c9e213c1f08b2f1df62d9420b899915e206d42c381710fde55245ca41c596ba213c5ac400d88f24af40d280fb0bc202f4001800d07221bb435d951e801b4af405e95ef034a03ec19b81c5036a0eac22184170019071632787ef02e62e5446e93db123e25dc2ff81ea834b17bc50d83b5017a0694b4893a2834b05840d241b5964e213c59541a5876a17d4a6a83792b3905fe6e18c9d073a05845e3414582fe05120d1c00305e603520a2d171053e0512060ce6703ed013e0da8703009e000c0e281a3034a0cb41a3815f0d6603020d2c443034706d400182f30426013c21f81a500d903ce07981188183068c0604213809e000c08e81c5836a1c0c00186b70576057a0dac003072a013c1cf417f88d20a340a24121874604820bbc09d074641ca0aec68b02bd05162349069050e4162079ce630526396a06bd221053e45fa060c36707924e52048c4bb08ea143c240815c809f0ec4027408985ce0a4c0798fc6809f111c753804f000602440c98647064608241c0883f045a1adc35586b5011204bc0998127257a0c4c25d852702fd022600180910326191c0278e67039a012c19c8209064620fc11686b707023a9c18980888123013ca7f8446809f111c35980030622035c41b864708863a9c04d81452ad2073430f8091062e59ec19f87ad066a540415d938728b638b41bc8043009e000425d837501820d94109838921ee0a1c871409181ae191c0a281cd0c46187cab4809b1d4e1acc0018311106e1c9c0bb83352a024e1c0268089811230ac048837282ef035c3938647028a07340da81b70c463d2475386b300060c440978133024e033495e82bb0a4e05fc2f8933702ee3c4a0a2c09b01ae3a9c3598003062220dc323804b038a0d8c409822b0e021c9c97f8967135e17040008eb7050e0e1409781332b4612e40a28ee4870b0ce40488c2b1dc908ae00183630096026c06b8ea7106e191c359967b067e1eb4a80945b070a00020bfc14506e5035e35980030326057c38187010dfe035c02581c5038e4afca0189af074a540422385c912ca204206bc6b30006057c37e87030006064c03892bd0b42111c221940312ca1eb41f683350ff24cec1159461290628dc01385d11e3a4a9404b800101ae0a1c0d4817f042643da013d2bd00062044a7c85bf012e4a9400080d7050e06a41b98375212a445401390f6835356b4126824f0209035e04b800303520dd484880d72bdd0e962db85c300023adc4088281050e1eac3fc8ed687470a64140906887433b2c75882a11d810e7e06a800287334684845829f24a101ce242807283a74a1c0e98266835719140fb9581036e06aa048c52d01223cac01043958d6e0e4602682c886e7443c8a1828721e10a5e8af829f20c10136028804d03910a3e1b989ce82af17142e0858f052d01ce2dd85bf00e5052e87491390542)))) (q (q (ReplayFast.packedGroup 6 0x23604680891b3502360018db5000600040058037018902260018073a9fa0312034c069257a37aa034c0031b62215c6f740678c02185c30e861100ce208c18140678e721844ac0824080af000c550404b8c8e09da024c19f01790106001802d257a07a201ac00303d1005696180148063006c484402d806200b49bf80350492299452d4035981a215c6084031800600b45288249181500b6001802d00624dfc6bb4031a9fa00b49bf8001001600dc6b4402d805a00c442b94fd1add00c6001802d29fa359a016c02d00060edc0ea83ef0362196400588570006294410b8d75010e594c10e8ba71ae617c40b881311ae100b60018d7d0cb200a600080370015009e00192bd18d62c3c63340138026031c0c489088027031c013812f0342004a013c9090006071c00483a101e9004e0018073024e3d241b280cd018e07d4484814b00020c741e482b5068608f4033800300e604bc41890d304c9003e0398003001e3a9c3d5812f0026000200dc67d02b9004e05b8aa0801f002c0c984f90266198a005c003149e002c195800b1d7e1f7ca7e873f001e0e0c17980c0801f399c321810d2caa0b2419380c080170004009801b0016215400783dd0136369a007c0130036002c42a800f004e191c2f88ad100d1006e00d801310ae217c0078027000218444108ad71b5617c41ee806880372f8c01340138006006c0138647001e02342f8862b005200b450d8ebf0fbe50a410d8323269600d49cc8057045a2af4a468b0d0b4e14b403a803110a633840094031800618ac6708bbc805b006c014800f0be2009c32380688053000c0208a8c8037000c00d800f0be22a2401386470b2e00a450d8ebf0b4a092410d8475052a015c7b640298366191c0e685970096195c2f8802d006200a43ed87dd0fa6483413381f5009207cc4d886eb1ed9006e00780270c8e0224001801b176e307c00785f100162a24013809b1b2e52ac75f87df0b4a50a410d83232696399c6e68035072a108c1cb86ff045a3a841838847161a0d34acd813301e5022600185f1151201a63ef802c8037286c013400f804e53f400780271d7e006c03480210b0a02249e786cf000600d43ef8ebf1436027c1d39429020612641ab92fa813f000c0cd8035012e4c9c059842105f20a6c91582130515022600180690b0a00840cd801b004e1f7c9a5881d1d7e286c007819d195e00d404480b308420be40bd80030842025c16786d50f123e640f6866905610226adb895308c501a6013800f0fbe399c171401b804e003c3ef8068801f000c01380010136286c75f87df05ca0c8c9a5822d279e00d435b819d195e003c0018272801f08b404f800f127603948f8400f80063f5c11780e5001e006400d8a1301123054159824f04aa108c1f7917c813f000c29989170456108c1f780ba813753f4013408d8006029202bd51710061bac116883e80ab000c20f404f8c2218940e740278006293a00ac0eb06a9000e95e8027162a000c00a843f1b0a0d44aa983d2802b04d4001c015162a000c95e80270762110c20b80552a66013ca2880570002026c09780e3065e0f241e682fd03fa02341b2409ba57a00540139533009e027a046cb150136005479980c7025e049c0ab82b680ab297c00ac3b1257a005200ec16329cd005622380db088e009c0c180ab009e1ca43d687ab003a05a4001808d004e0054122842f05521e843eb81bb0b7a0cbc000824700aa029c05bc12d06ea092c08540a780aa000c18d8374802b02ac02787290f5a1eac00e824700aa07ec0fe8015016e029a00ed33b012e17c40c684b7003a33aa055c00300aa02ac48440e3822e038c1148e3704ae03e2055c1a3004e060c02a815303722d9400181fd05fa360405582450e160cbc22183c906ca059c0e382b701e2170ca9c93a301fe025c0ab40db84a6000a06cc80b10221fcc107405580aa000c0268391015f072435d80a2811b202c3d5808c804f080401383950005009e0018027173e000c1798200804f080400182f30402013c013827d0005009e100804f01b6009c1d8842f02a6000c12980d50e5253fc1d287bf0349009e1d88443009e191400181c906da0d940e684f301b2034c186826b0fea0e2412980af27461eac01340158006007433e868503f60054345868f075e05d44e18a010f420ca43d5808f1346291c05b8077087e0b82100c1a300aa0a041c341e383c60802140c1a3063a000a0d1c1a30006361404941abab3e0b4c0d541a3800607240468363012504d600183910d620b7a06dc2bb0183068c09a80d30182036c22382810e72094a0d1c3b1018104d6060820b03464ebc41081b9026903063ef80c101b6034c13c8b9e8503242406d4135826a2f6c20b835b1c5909f606980d484c70cf41f2416386c6058c5098e31107206f6023802e834b012c0de827d09f2057a0b1c3631d4e2e7a0a4c163019d046e10983328177566c140837e81470b241ae80a2810f02ec043408d811a202a088cb9301560442061c08d05aa030c3d286f10f5e046c0978329024e2424055945912120bf429381fd107a03145508223029206946e48dd7117214dc131927e834b084c79981f507d608f20a4c83d043201f40d2826482370ec413c40c385aa04ea046c28705aa0db419d8149051a0d9c48482fd063a02340e382b70236030a146c33b06da) (q (ReplayFast.packedGroup 6 0x56c1ae8a13004a002400c80630c021c0c1a9827b00da0e9c0884009800e0724022815b06ba284c01295a5257a023c04a813d0aee002a003c00700120134027803f257a01fc0e4835d02ce0d4c1b0860114264b1c18c81d3018a4dcc005809b0dd209fa003c009000e013403f81c900de00540064009804e06e4004804f03920d4c0104027801201340e4835d0c024b1c5094021874e0432004c007009a00fc0e4804100de05ac0068027018e54cc06280210c020d8c9d691391f6244f4898904321f6446c89a88350476137464e4007800e00241cb802781b60102003c009000e07241cb816702c2056c0b58041009a00fc95e807f076e560406383c90c8a0d3c03580210c020d8c9d68121004e03b43008363009a00dc7de82191f6e3e3c26e8168806f0fb41cb80df04a200dc21b8c52806f042c072810301fe03d40c5810103bd009e006802702264114820903b209e10dc1b887bd04c5009e7d482190472280c0784021809a0c644ec805e8013001c0e48397009a009c063834f2586003409a800900be1802004c027072e031c02681c902ce056c03f8007069e4b0c006813504de05840278041079200240d981f7055626dc95e836313a64dcc144816f013200842be86e9034e110421b80fb0111009e1cb8009009a01040f281c9000e014c0418027069e29dc96392c3001a044c822904b209a40ec21b8142804f01340e4839700a64af40424009836607dc02681c9008200fc03592cf018a0d3c33f8053050a284c01d8036800f3eb41cb81c902ce26dc0048041009a01fc00380c521f208fc06380b1079244641b8802725f602ca063c1c914260d5c06e40c5839201ac113834f07120372003c1c9072e059c026803f00fe014c003806b259e0d3c065828500764baa003c1c9009a014c1a2835722320e5c7d6816700824af403f90f906e208fc0138007010b0a1401d800a800f02c406d8153000d020e0268fad1f663ea406282d1058a3efcb038faa80a70bfc1428383142500860e4816702b6013403f8021049a1612010c1c902ce05ac0838141130e00340108a488077072402f835713b203741b1816702c205ac020804f257a01fc66b95dd010a4dcc04180c719d209fc0a0802d0dd2003401d806f086e014a06ec3592b01017e0e48041009a00fc95e8a13069e01ac96383091426013496383c906ce1acc0bd870300fe083c374809a8083017c21692bd039205ac0b0816700820a1450980e7275a031e04181412c52003408c808982ba3ee2020c1c902ce013401f92bd00fe02c41a780dd00d601041ab845f00ad020e1428a130f52072a02fd2bd00150106026806b00da0e34020800d022e020a020c04d00d60e340368041022e44cc14790fe807f4af4750803f0111013609b83bf001900fe0dc81b7039204fc0268383059203dc142403b897600ec0164031818e0334961803101ba00fc159403181a610d40fc81fd006206cc0fe81f903fe10d45ed8b9f024e017a01fc1b306aa03ba006c00d29fa00fa014ca131c6206f2006c00d257a2ccc0798029007f00fc079417b8c024bcc509404382ce010c0e4403f807e214442e92bd16d905d60238300818b10dc11c80c48007000c1344119800604620b4c00302fd03ee00180fa81e7000c0794163800609820aec003051505660018e6081df000c0774157800611620a9c0030301021600180848143000c050414b800606ba09dc0030329017e001805e807b000c01e41358006075a098c003186d04b6001896a815b000c056411b8006099208bc00307dd04460019464821b000cb23400980060022085c003190504160018a888207000c63e40ff800631fa07ec0031b8d03e60018dd681eb000c5ef40f18006321a072c0031709038e0018d9681b7000c21240cf80061082062c00318a9030e0018c208183000c21340bd80063762055c0031d1d029e3b485bc81031bc40e04047808e184c30f86190c4a020405384f7111a284c0dc8320814f0204446813a8103223404080a7008e199405540b79006030a055c0030c4a188c30c861f0c260b6412181b9084a046c01c40818006029c02380810ae209e2053c0470cca13dc4468003036606e408d84250289019e00181eb03b9011e053888d00ce02ac02340a99776250c05482a1038902a64a18bbb01520a940ac8f9081671fd41a183a7046a1d0a023ce310c02011c27a40ab800602aa033c00300ce02ae508827880cf223405380671425029e069888d09ee0444052c00304f1027e001822280b7000c02d409b80060a0a046c4bb0059022600582111ce901ce106883e806f1adc3a3402d805a4af401b406982f2083a016d2bd0016000c53f802d1b6601cc10b8db8805b000c0398db9005a4af40468a7f0c52175c0058089166a026c32d968b126209745da93d700d235c2044c00300e636e4044802c8137000c0828f1b01f901ce0018dbb257a213c046402d80064af406294fd000600b46ca4069a07a31ea016c003257a002c60e81b1005a2cd40468a7f1b7617e420682171b66592c0348f1b01fa076c0b88a1b176900b60018c1d000634cc0168d9500064af4039402d80064af40468dbb010e2ed44298db702e229fca5288930bf24f6c067825d072e31ec4b4802c8113000c53f82488057058401540378006023442b800b000202242fc80371b39) (ReplayFast.packedGroup 6 0x27c000882f01f2015c15a826d187a5a2c004c2af0235001e002809f0002002c00180070406004c01a8009105e38ac02b800f042a0f0487c4009800e021c08d8013006a05cc2d080ad00160094004805b0c5e0ad4000800500224e0c715814d07c60bd2009c00b004a001c00482b504061684001841d074e0da401e92148023193c2d080ad00160094003800900b618bc043811b0bb60ad410180010862000c00280230fde05cc00787530022212c0c3801306d200f48904013800617c437881f1161a51fc37e8013006e504a008c62f0bb6161c4ba89770dce4f5c49089890b2a065c23b821f0059003e043811b0016000c04f82db005a02fc02b4007804a002c00180050046027c00080f9017a20ac4178011006a1fbc2088007002a212c3a987b7001e1ed200ac011006a021c08d8005017a027c4bb93db172a015a007c6e9003e38dc098820f019e4772003c00b000619dc3438007086a067c024800f05ed001e005800300020f8407181b9104a00540558031000d005613882ca8023002c012800900b6001407c85a1015a000c0118001083a005c7ba802d002a00441f080e303720d0c01386770ece00843da4011800600443b3819f0f6900461d387f500060a9c2dd85bf0fb2009c06d81d90022078a013c7f5074e0a9c1a192fb021e08243768012804b002c2bb802d0ae2016c2b480030b4202b41b4803d002a080c8904015800a027c07c80bd01fa1d7405c40058016009400a802d0be21bc4013800303e20b6c2bb8b0d0dfa00140048289101200de37e85f10b42083c4e4808a804f0054016800b0076016c2b58027023606d40b0804705d5009e00a802d001600dc2d080ad0c52107401a885d10ae003401380391c3100ee2d080ad0bae0054016800b083a00d4006809f0a2a52ec00d89312d164f5c08d90cf00ad00de006800b002a00b42d0841d015a00d4314803700365a2c08d802702c600e629f8ce700ad009e00a802d0016107401a800d004a158401392a700ae24cc02d40378b4202b42eb8015005a002c20e80350de217c404f8f890a2a14fc02d816302ea3b32013c6f10be218549c6847d01b20ecc10240158016009c29685430aa2016c00680098006034c00480151426180417d82070331009e013811b02ca009c08d85f5004a027c05694f1127221f402b803700364a3c09280df001a055ca7a4037804e046c056805729e224e443e8087013e00340ab80e129e9006e3f2801a804f015c244807d004e00d401c9453126224e448293d710fa336c020803b056a50cc01b403b80fa009c01a84890072514c49889050082336c056893910fa4f5c49786e70bba00fc01b814d0322166401d940e8083336c05685dd0912016c01e8221093600ee3e486dd033900de04f800b0076000c0f780d30ae2002401b403b8076027a01fc027006a122403e803928a624c466d893910fa4f5c04f8ccd092e063c0b8803d029a006c18f803b801a055c09181c8807318a466d80ac806f0bc406b4027ac4e18a42d080ac804b04ec42b8ada80472b34082885115a1007e35586e90025006e0ac80c28027083c14481e0801f07443da400380362874626800f01b600640008013000604cc18e801f06f6223416a8026803f2874007801b01b6006400981330006007c626800100ce1eac048802d038605da009c1ab0f421eac3d6814506be00da007c01b0026003c0dc804f0155003e50e8c4d0026000400781b9003e006c0668003026602ac30895571e0e015c08d8081005a01f4114928d0145004e0078a1d004604ccaa994b3002602dc3d84023801e287401183911e6602ba011c0931439003e50e87ad001e06640118ea7022a007cace802480471914023825e801f06e400d8a1d001e0e0c3fc94890155003e00d8023018206e400f8a1d015618440e783a7001d008e50e81b9003e55f41e981cf2aae0d4c007401f8036007c41081b90156007ca288a1d0046066200fc6470036287406d83250032007c11b8038803f006c00c8a1d01b61eac3d68733006e051400185a51ed611d400f4037911a0c3c013c1770119007e0bb802c80330064050814a80374b0c01881c9003e03ac00d81f906a9006e00d801f00620724961834f0415006e00f80eb006207240d98ea1063e4b0c00d8354803f009c96192a5030a089c2e885bf251e00c40e481b31d42007c50e80370f5e0b1c0a380a900ad00de50e8031254a04e494792c303922e1c04a80930b9e16fc44682dd096d009e01887ad02721eb43d5812f02561314961831f03924a9494786412b5616fc2e78ab6804b1eb450e80d50e060c640cc815f02722c34299401b8cfa1a2c03f801b143a1d1a010c0710036057c38181be803302d40d6814a802b011c17d40098ade00242b8800a8013034c004823109fe01440738014801315bc00c800902aa15bc00582f7143a017454d80e8801315bc004856f0033011c00540158ade002a004ccd70015001e003801500c24af400580090392011403f8161069e02541428a130706067c0c64015a57a002c00481c9000e011401f8015003204f4068857702d60584b2c80210f52015c0e58406804300b42968075029a18041b1880b0dba02b448c805a8033003400a92bd001600240e4800700fe058404b8109096612c402480d8802b072408e83830241002600381c9008a))) (q (ReplayFast.packedGroup 5 0x5a2c0b085e928ae036c9e04005800200140078009006a002c20e802d074e0ad42188007001a046c03c8011030a06cc7d881e700865252008c0db2265003e00480350016001420e802d056a00042188007001a027c01593910236006c07086052c3500160048035000e00340028023013e000400580f9105e005400886dd0de21ba4016805702ae01ec66d80ad12c6016c00780a5200601943eb82a2801f001c006800b00221bc4016805700f6000400280f9105e1b740048035001e336c05689630602016a008c015001e000400280f91062002401a87f5000e003404f800b284e046c1b5802d002201e440588110bce005c08c812d29ae40ac81387ad00263fea00bc0112676003c00280230016156c26394832b86082200ac009006a0e9c00480350fea001c00593a3012e05f4176945727820e4c1a1968b01b5004600483a70069003e0048035074e027c003800d000a03f405e8009006a1fd400593a3005a1fa4489887d00ae027c003811f0019002600882ef000e0034002809f0002015c0528215001e0e5c00480bd1c5610c4419882f07be16841d98da7015a046c0dc85db02e601dca1d8a17029a05440a78883110a222416688d50dce22c402d837d06ee165412c87ed0682115c4304009801e015c003800d000a027c00a88510b420ecc0048e1c802b015c00a800501f2003c0038011014a002c180805b002e0ecc08d4017800220bc4158833013e10443f7800f072e015c10a800700220294177800d00161dd403b8b9511ae236c9ed85a10dce22c44bb80ad055a096412d884b13120544959869d0eb655d436f400f800e015c006809f0b4202b4007811b0bb62b1c02b8007001a003c08d809f0b4202b42ed827500360e6c0b98215002202940028001001602f47158431142e20cc417943b0366220c442814d11aa1b9c166837d01921fac9d1400f813e015c10a836f000a0004019800f017a10c415a968b018246f2007c057000e0034002809f001e005415a885104da5a2c61e4015800e0034002809f000203e407e882b02d9003e007809f08220dbc019800b05da015c10a80070022029400280230002005415a80f91062005c3eb820f04fe05e406791d8802f06a40944015842a0dbcada91c700d2033a008c007001a027c008801385f2015a008c057000a004405e80011c560f7c417883307c60ad421885a1015a001c006809f042a004c1d9811b0bb605cc03b9383142e05440a7888311122354458837d06ee096412d87ed06160d02009c2b52235004604f841106de0044060911e8023027c2d080ad000e0034b45811b0bb62b1c02b400f8b4202b4003800d000a) (q (ReplayFast.packedGroup 3 0x143ef800900160014112800d26be1ccc1088007000600041d383310062003a006c0090016001c001800500fe0034a09804a801b1f7c00240098016001c0018005000216dc2dc800904220034008801d275d00460018647098a0844017801901b60272006c6470e721ccc393821100060334018800d26be0b2410887df107e207400783a70465003e02a81170175003632385b90b6e000c41093af0372016403984d11002029c2b4810e80133afc0024007800a002c3f38a251d7e0294393800700120d341988b9e8013002c0028a25014a3afc32381490051001ea7e80058016002401a87f5074e003c002817d05da) (ReplayFast.packedGroup 0 0x257a0014a7e80051d7e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35669 : (runProg 6 (evenMask 217) (s35669,get4 s35669 0) p35669).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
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
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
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
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3918 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3919 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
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
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6360 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 54] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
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
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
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
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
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
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  intro h16 h64 h78 h80 h84 h87 h90 h94 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s35669 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u124 Z3092 124),Z6825,(R u1 Z3 1)⟩,⟨Z883,(R Z4306 u84 84),(R Z7598 u94 94),Z883⟩,⟨Z1582,(R Z5230 u87 87),Z1582,Z1582⟩,⟨(R u45 Z2308 45),Z5824,(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨Z165,Z3418,(R Z7003 u94 94),Z165⟩,⟨Z1097,Z4556,Z1097,Z1097⟩,⟨(R u107 Z1819 107),(R Z5376 u84 84),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2512 113),Z6116,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z351 u87 87),Z3652,(R (R Z7315 u16 16) u80 80),(R Z351 u87 87)⟩,⟨Z1211,(R Z4794 u84 84),Z1211,Z1211⟩,⟨Z1993,Z5492,Z1993,Z1993⟩,⟨(R u113 Z2713 113),Z6380,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u107 Z554 107),(R Z3919 u87 87),Z7429,(R u107 Z554 107)⟩,⟨Z1388,(R (R Z4938 u84 84) u87 87),Z1388,Z1388⟩,⟨Z2099,Z5681,Z2099,Z2099⟩,⟨Z2846,Z6660,Z2846,Z2846⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u109 Z3141 109),Z6856,(R u65 Z28 65)⟩,⟨Z960,Z4356,(R Z7654 u94 94),Z960⟩,⟨(R (R Z1620 u87 87) u127 127),Z5275,(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,⟨(R u109 Z2325 109),Z5858,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R u1 Z206 1),Z3493,(R (R Z7065 u16 16) u80 80),(R u1 Z206 1)⟩,⟨Z1113,Z4608,Z1113,Z1113⟩,⟨Z1869,(R Z5398 u84 84),Z1869,Z1869⟩,⟨(R u49 Z2528 49),Z6196,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z378 u16 16),Z3719,(R (R Z7336 u16 16) u80 80),(R Z378 u16 16)⟩,⟨Z1227,(R Z4822 u87 87),Z1227,Z1227⟩,⟨Z2041,(R Z5528 u87 87),Z2041,Z2041⟩,⟨Z2757,Z6456,Z2757,Z2757⟩⟩,⟨⟨(R Z612 u80 80),Z4036,Z7464,(R Z612 u80 80)⟩,⟨(R (R Z1437 u26 26) u60 60),(R Z4975 u87 87),(R (R Z1437 u26 26) u60 60),(R (R Z1437 u26 26) u60 60)⟩,⟨Z2204,Z5736,Z2204,Z2204⟩,⟨Z2870,Z6740,Z2870,Z2870⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z3208 u94 94) u128 128),(R (R Z6921 u16 16) u80 80),(R u1 Z45 1)⟩,⟨Z998,(R Z4404 u87 87),(R Z7736 u94 94),Z998⟩,⟨(R (R Z1673 u94 94) u128 128),Z5308,(R (R Z1673 u94 94) u128 128),(R (R Z1673 u94 94) u128 128)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z5990,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩⟩,⟨⟨(R Z269 u14 14),Z3540,(R Z7140 u94 94),(R Z269 u14 14)⟩,⟨(R Z1146 u94 94),Z4680,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1889,(R Z5424 u87 87),Z1889,Z1889⟩,⟨(R u49 Z2576 49),(R (R (R Z6258 u16 16) u80 80) u94 94),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z405 u80 80),Z3795,(R (R (R Z7363 u16 16) u80 80) u94 94),(R Z405 u80 80)⟩,⟨(R Z1279 u26 26),(R Z4867 u127 127),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2059,(R Z5554 u87 87),Z2059,Z2059⟩,⟨Z2778,Z6524,Z2778,Z2778⟩⟩,⟨⟨(R u109 Z663 109),Z4108,Z7526,(R u109 Z663 109)⟩,⟨Z1475,Z5030,Z1475,Z1475⟩,⟨(R u107 Z2232 107),Z5764,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u113 Z2928 113),(R (R Z6777 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3318,Z6949,(R u65 Z115 65)⟩,⟨Z1050,Z4500,(R Z7783 u94 94),Z1050⟩,⟨Z1769,(R (R Z5336 u84 84) u87 87),Z1769,Z1769⟩,⟨(R (R Z2484 u80 80) u128 128),Z6052,(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩⟩,⟨⟨Z308,Z3582,(R Z7261 u94 94),Z308⟩,⟨Z1163,Z4741,Z1163,Z1163⟩,⟨Z1965,Z5464,Z1965,Z1965⟩,⟨(R Z2650 u60 60),(R Z6316 u94 94),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z3845,(R Z7402 u94 94),(R u90 (R u78 Z497 78) 90)⟩,⟨(R u90 Z1349 90),Z4889,(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z2081,(R Z5582 u87 87),Z2081,Z2081⟩,⟨Z2810,(R Z6586 u94 94),Z2810,Z2810⟩⟩,⟨⟨Z750,Z4236,Z7553,Z750⟩,⟨Z1528,(R Z5199 u84 84),Z1528,Z1528⟩,⟨(R u43 Z2251 43),Z5789,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u124 Z2986 124),Z6800,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R u124 Z3099 124) u128 128),Z6842,(R u1 Z9 1)⟩,⟨(R Z907 u26 26),(R Z4314 u87 87),(R Z7602 u94 94),(R Z907 u26 26)⟩,⟨Z1586,Z5247,Z1586,Z1586⟩,⟨(R u45 Z2312 45),Z5830,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z176,Z3436,(R Z7007 u94 94),Z176⟩,⟨Z1101,Z4570,Z1101,Z1101⟩,⟨Z1837,(R (R Z5381 u84 84) u127 127),Z1837,Z1837⟩,⟨(R u113 Z2516 113),Z6132,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z356,Z3672,(R (R Z7322 u16 16) u80 80),Z356⟩,⟨Z1215,(R Z4799 u87 87),Z1215,Z1215⟩,⟨Z2006,Z5497,Z2006,Z2006⟩,⟨(R u113 Z2720 113),Z6396,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z565,(R Z3996 u87 87),Z7446,Z565⟩,⟨Z1397,(R Z4947 u84 84),Z1397,Z1397⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5698,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2850,Z6684,Z2850,Z2850⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3158,Z6864,(R u65 Z32 65)⟩,⟨(R (R Z984 u84 84) u87 87),(R Z4368 u127 127),(R Z7658 u94 94),(R (R Z984 u84 84) u87 87)⟩,⟨(R (R Z1624 u87 87) u127 127),(R Z5284 u127 127),(R (R Z1624 u87 87) u127 127),(R (R Z1624 u87 87) u127 127)⟩,⟨(R u45 Z2330 45),(R Z5865 u127 127),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u65 Z225 65),Z3500,Z7092,(R u65 Z225 65)⟩,⟨Z1124,Z4626,Z1124,Z1124⟩,⟨Z1876,(R Z5403 u84 84),Z1876,Z1876⟩,⟨(R u49 Z2532 49),Z6208,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z383,Z3735,(R (R Z7340 u16 16) u80 80),Z383⟩,⟨Z1247,Z4845,Z1247,Z1247⟩,⟨Z2047,(R Z5535 u87 87),Z2047,Z2047⟩,⟨Z2763,Z6466,Z2763,Z2763⟩⟩,⟨⟨(R Z616 u80 80),(R Z4048 u127 127),Z7480,(R Z616 u80 80)⟩,⟨Z1445,Z4998,Z1445,Z1445⟩,⟨(R u43 Z2212 43),Z5748,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2878,(R (R Z6765 u16 16) u80 80),Z2878,Z2878⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u64 Z3220 64),(R (R Z6926 u16 16) u80 80),(R u65 Z65 65)⟩,⟨Z1002,(R Z4416 u87 87),Z7764,Z1002⟩,⟨Z1678,(R Z5322 u84 84),Z1678,Z1678⟩,⟨Z2382,Z6000,Z2382,Z2382⟩⟩,⟨⟨(R u78 Z281 78),Z3550,Z7149,(R u78 Z281 78)⟩,⟨Z1151,Z4694,Z1151,Z1151⟩,⟨(R u109 Z1924 109),(R Z5429 u87 87),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2602 113),(R (R Z6276 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3810,(R (R (R Z7367 u16 16) u80 80) u94 94),(R u65 Z440 65)⟩,⟨(R u90 Z1286 90),Z4872,(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2063,(R Z5562 u87 87),Z2063,Z2063⟩,⟨Z2782,Z6548,Z2782,Z2782⟩⟩,⟨⟨(R (R (R u78 Z718 78) u80 80) u94 94),Z4196,(R Z7531 u94 94),(R (R (R u78 Z718 78) u80 80) u94 94)⟩,⟨Z1503,Z5040,Z1503,Z1503⟩,⟨(R u107 Z2236 107),Z5772,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2946,Z6783,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3328,Z6963,(R u65 Z125 65)⟩,⟨Z1065,Z4514,(R Z7788 u94 94),Z1065⟩,⟨Z1774,(R Z5354 u84 84),Z1774,Z1774⟩,⟨(R u49 Z2491 49),(R Z6066 u94 94),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z323,Z3601,(R (R Z7297 u16 16) u80 80),Z323⟩,⟨Z1167,Z4749,Z1167,Z1167⟩,⟨Z1975,Z5469,Z1975,Z1975⟩,⟨(R u124 Z2659 124),Z6334,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R u78 Z503 78),Z3861,Z7408,(R u78 Z503 78)⟩,⟨(R (R u90 Z1356 90) u94 94),Z4894,(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨Z2085,Z5658,Z2085,Z2085⟩,⟨Z2819,(R Z6594 u94 94),Z2819,Z2819⟩⟩,⟨⟨(R Z773 u80 80),(R Z4250 u127 127),(R Z7569 u94 94),(R Z773 u80 80)⟩,⟨(R (R Z1544 u14 14) u26 26),(R (R Z5207 u84 84) u127 127),(R (R Z1544 u14 14) u26 26),(R (R Z1544 u14 14) u26 26)⟩,⟨(R u107 Z2272 107),(R Z5795 u127 127),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u90 Z2991 90),Z6806,(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R u124 Z3103 124) u128 128),Z6846,(R u65 Z20 65)⟩,⟨(R Z932 u84 84),Z4330,(R Z7634 u94 94),(R Z932 u84 84)⟩,⟨Z1590,(R Z5257 u127 127),Z1590,Z1590⟩,⟨(R u109 Z2316 109),(R Z5837 u127 127),(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z189,Z3462,(R (R Z7053 u16 16) u80 80),Z189⟩,⟨Z1105,Z4582,Z1105,Z1105⟩,⟨Z1853,(R Z5386 u84 84),Z1853,Z1853⟩,⟨(R u113 Z2520 113),Z6144,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z363,Z3686,(R (R Z7327 u16 16) u80 80),Z363⟩,⟨Z1219,(R Z4812 u127 127),Z1219,Z1219⟩,⟨Z2020,(R Z5502 u127 127),Z2020,Z2020⟩,⟨Z2734,Z6420,Z2734,Z2734⟩⟩,⟨⟨(R Z587 u16 16),Z4012,Z7451,(R Z587 u16 16)⟩,⟨Z1409,Z4956,Z1409,Z1409⟩,⟨Z2155,(R Z5704 u127 127),Z2155,Z2155⟩,⟨(R u64 Z2855 64),Z6716,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u64 Z3173 64),Z6875,(R u1 Z37 1)⟩,⟨Z990,(R Z4382 u87 87),Z7673,Z990⟩,⟨(R u64 Z1629 64),(R Z5291 u127 127),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R u45 Z2335 45),Z5960,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3512,Z7114,(R u65 Z232 65)⟩,⟨Z1131,Z4644,Z1131,Z1131⟩,⟨Z1881,(R Z5408 u84 84),Z1881,Z1881⟩,⟨(R u113 Z2552 113),(R (R Z6234 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z392,Z3760,(R (R (R Z7353 u16 16) u80 80) u94 94),Z392⟩,⟨(R (R Z1252 u84 84) u87 87),Z4857,(R (R Z1252 u84 84) u87 87),(R (R Z1252 u84 84) u87 87)⟩,⟨Z2051,(R (R Z5541 u87 87) u127 127),Z2051,Z2051⟩,⟨Z2770,Z6478,Z2770,Z2770⟩⟩,⟨⟨(R u45 Z634 45),Z4076,Z7502,(R u45 Z634 45)⟩,⟨(R u124 (R u90 Z1452 90) 124),Z5010,(R u124 (R u90 Z1452 90) 124),(R u124 (R u90 Z1452 90) 124)⟩,⟨(R u43 Z2223 43),Z5754,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R Z2887 u128 128),(R (R Z6769 u16 16) u80 80),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u64 Z3268 64),Z6932,(R u65 Z69 65)⟩,⟨Z1006,Z4474,(R Z7772 u94 94),Z1006⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5328 u84 84) u87 87),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6020,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R u78 Z287 78),Z3557,(R (R (R Z7179 u16 16) u80 80) u94 94),(R u78 Z287 78)⟩,⟨Z1155,(R Z4706 u127 127),Z1155,Z1155⟩,⟨Z1939,Z5450,Z1939,Z1939⟩,⟨(R u113 Z2612 113),(R (R Z6288 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z474,Z3816,(R (R Z7373 u16 16) u80 80),Z474⟩,⟨(R u90 Z1335 90),Z4878,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2067,(R Z5568 u87 87),Z2067,Z2067⟩,⟨Z2786,Z6564,Z2786,Z2786⟩⟩,⟨⟨(R (R u78 Z722 78) u94 94),Z4212,(R Z7535 u94 94),(R (R u78 Z722 78) u94 94)⟩,⟨Z1510,(R Z5050 u127 127),Z1510,Z1510⟩,⟨(R u107 Z2240 107),Z5777,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R (R Z2972 u26 26) u60 60),Z6789,(R (R Z2972 u26 26) u60 60),(R (R Z2972 u26 26) u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3376,(R Z6973 u94 94),(R u65 Z130 65)⟩,⟨Z1088,Z4528,(R Z7794 u94 94),Z1088⟩,⟨Z1780,(R (R Z5362 u84 84) u127 127),Z1780,Z1780⟩,⟨(R u49 Z2499 49),Z6076,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z333,Z3620,(R (R Z7301 u16 16) u80 80),Z333⟩,⟨Z1202,Z4779,Z1202,Z1202⟩,⟨Z1984,Z5476,Z1984,Z1984⟩,⟨(R u124 Z2671 124),Z6356,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R u43 Z519 43),Z3880,Z7415,(R u43 Z519 43)⟩,⟨Z1362,(R Z4900 u127 127),Z1362,Z1362⟩,⟨Z2091,Z5663,Z2091,Z2091⟩,⟨(R (R Z2838 u87 87) u127 127),Z6612,(R (R Z2838 u87 87) u127 127),(R (R Z2838 u87 87) u127 127)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4258 u84 84) u87 87),Z7573,(R u49 (R u1 Z840 1) 49)⟩,⟨Z1574,Z5217,Z1574,Z1574⟩,⟨(R u124 (R u107 Z2276 107) 124),Z5807,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨(R u124 (R u107 Z3028 107) 124),Z6811,(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u45 Z3115 45),(R Z6851 u94 94),(R u65 Z24 65)⟩,⟨Z945,Z4344,Z7647,Z945⟩,⟨Z1601,Z5266,Z1601,Z1601⟩,⟨(R u109 Z2321 109),(R Z5852 u127 127),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R Z193 u84 84),Z3467,(R (R Z7058 u16 16) u80 80),(R Z193 u84 84)⟩,⟨Z1109,Z4592,Z1109,Z1109⟩,⟨Z1862,(R Z5392 u84 84),Z1862,Z1862⟩,⟨(R u49 Z2524 49),Z6160,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z372,Z3708,(R (R Z7332 u16 16) u80 80),Z372⟩,⟨Z1223,(R Z4817 u87 87),Z1223,Z1223⟩,⟨Z2026,(R Z5521 u87 87),Z2026,Z2026⟩,⟨Z2750,Z6436,Z2750,Z2750⟩⟩,⟨⟨(R Z591 u16 16),Z4026,(R Z7456 u94 94),(R Z591 u16 16)⟩,⟨Z1419,Z4964,Z1419,Z1419⟩,⟨Z2178,(R Z5716 u127 127),Z2178,Z2178⟩,⟨Z2859,Z6735,Z2859,Z2859⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3201,(R (R Z6917 u16 16) u80 80),(R u1 Z41 1)⟩,⟨Z994,(R Z4392 u87 87),(R Z7688 u94 94),Z994⟩,⟨(R u64 Z1638 64),(R Z5302 u127 127),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨(R u109 Z2358 109),Z5976,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z244,Z3522,Z7134,Z244⟩,⟨Z1140,Z4660,Z1140,Z1140⟩,⟨Z1885,(R (R Z5414 u84 84) u127 127),Z1885,Z1885⟩,⟨(R u113 Z2556 113),(R (R Z6244 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z401 u80 80),Z3764,(R (R Z7358 u16 16) u80 80),(R Z401 u80 80)⟩,⟨Z1267,Z4862,Z1267,Z1267⟩,⟨Z2055,(R Z5547 u87 87),Z2055,Z2055⟩,⟨Z2774,Z6496,Z2774,Z2774⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4096,(R Z7513 u94 94),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1467,Z5017,Z1467,Z1467⟩,⟨(R u107 Z2227 107),Z5759,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R Z2892 u128 128),(R (R Z6773 u16 16) u80 80),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u64 Z3278 64),Z6938,(R u1 Z89 1)⟩,⟨Z1010,Z4488,(R Z7777 u94 94),Z1010⟩,⟨Z1749,(R (R Z5332 u84 84) u87 87),Z1749,Z1749⟩,⟨Z2435,(R (R Z6040 u16 16) u80 80),Z2435,Z2435⟩⟩,⟨⟨(R u78 Z291 78),Z3575,(R Z7229 u94 94),(R u78 Z291 78)⟩,⟨Z1159,(R Z4720 u127 127),Z1159,Z1159⟩,⟨Z1956,Z5459,Z1956,Z1956⟩,⟨(R u113 Z2617 113),Z6304,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u90 Z488 90),Z3825,(R (R Z7386 u16 16) u80 80),(R u90 Z488 90)⟩,⟨(R u90 Z1342 90),Z4884,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2076,(R Z5575 u87 87),Z2076,Z2076⟩,⟨Z2797,(R Z6578 u94 94),Z2797,Z2797⟩⟩,⟨⟨(R Z746 u16 16),Z4224,Z7542,(R Z746 u16 16)⟩,⟨(R Z1516 u94 94),(R (R Z5194 u84 84) u87 87),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u43 Z2244 43),(R Z5782 u127 127),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u90 Z2979 90),Z6796,(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩⟩,⟨⟨⟨Z159,Z3392,(R Z6992 u94 94),Z159⟩,⟨Z1093,Z4546,Z7803,Z1093⟩,⟨(R u43 Z1789 43),(R (R Z5372 u84 84) u127 127),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2508 113),Z6092,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z347 u87 87),Z3637,(R (R Z7308 u16 16) u80 80),(R Z347 u87 87)⟩,⟨Z1207,(R Z4789 u84 84),Z1207,Z1207⟩,⟨Z1989,Z5483,Z1989,Z1989⟩,⟨(R u49 Z2688 49),(R Z6368 u94 94),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u107 Z545 107),Z3884,Z7424,(R u107 Z545 107)⟩,⟨Z1382,Z4928,Z1382,Z1382⟩,⟨Z2095,Z5668,Z2095,Z2095⟩,⟨(R u64 Z2842 64),Z6632,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4294 u84 84),Z7592,(R u113 (R u65 Z866 65) 113)⟩,⟨Z1578,(R Z5223 u87 87),Z1578,Z1578⟩,⟨(R u45 Z2301 45),Z5818,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u107 Z3045 107),Z6821,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u124 Z3093 124),Z6827,(R u1 Z4 1)⟩,⟨(R Z904 u26 26),(R Z4308 u84 84),(R Z7599 u94 94),(R Z904 u26 26)⟩,⟨Z1583,(R Z5231 u87 87),Z1583,Z1583⟩,⟨(R u45 Z2309 45),Z5826,(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z166,Z3432,(R Z7004 u94 94),Z166⟩,⟨Z1098,Z4560,Z1098,Z1098⟩,⟨(R u107 Z1827 107),(R Z5377 u84 84),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2513 113),Z6120,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z352 u87 87),Z3653,(R (R Z7317 u16 16) u80 80),(R Z352 u87 87)⟩,⟨Z1212,(R Z4795 u84 84),Z1212,Z1212⟩,⟨Z1994,(R Z5493 u127 127),Z1994,Z1994⟩,⟨(R u113 Z2714 113),Z6384,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u107 Z556 107),Z3976,Z7430,(R u107 Z556 107)⟩,⟨Z1391,(R Z4941 u84 84),Z1391,Z1391⟩,⟨Z2100,Z5683,Z2100,Z2100⟩,⟨Z2847,Z6664,Z2847,Z2847⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u109 Z3150 109),Z6857,(R u65 Z29 65)⟩,⟨Z962,Z4362,(R Z7655 u94 94),Z962⟩,⟨(R Z1621 u127 127),(R Z5276 u127 127),(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨(R u109 Z2326 109),(R Z5859 u127 127),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u1 Z211 1),Z3495,(R Z7073 u94 94),(R u1 Z211 1)⟩,⟨Z1114,Z4616,Z1114,Z1114⟩,⟨Z1870,(R Z5399 u84 84),Z1870,Z1870⟩,⟨(R u49 Z2529 49),(R Z6198 u94 94),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z379 u16 16),Z3722,(R (R Z7337 u16 16) u80 80),(R Z379 u16 16)⟩,⟨Z1241,(R Z4824 u87 87),Z1241,Z1241⟩,⟨Z2043,(R Z5530 u87 87),Z2043,Z2043⟩,⟨Z2758,(R Z6458 u94 94),Z2758,Z2758⟩⟩,⟨⟨(R Z613 u80 80),Z4042,Z7474,(R Z613 u80 80)⟩,⟨(R u90 Z1440 90),(R Z4977 u87 87),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨Z2205,Z5743,Z2205,Z2205⟩,⟨Z2872,Z6745,Z2872,Z2872⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3209 u94 94),(R (R Z6922 u16 16) u80 80),(R u65 Z62 65)⟩,⟨Z999,(R Z4406 u87 87),(R Z7737 u94 94),Z999⟩,⟨(R (R (R Z1674 u80 80) u94 94) u128 128),(R Z5309 u127 127),(R (R (R Z1674 u80 80) u94 94) u128 128),(R (R (R Z1674 u80 80) u94 94) u128 128)⟩,⟨(R u109 Z2363 109),Z5992,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R Z272 u14 14),Z3545,(R Z7141 u94 94),(R Z272 u14 14)⟩,⟨(R Z1147 u94 94),Z4688,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u45 Z1892 45),(R Z5425 u87 87),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2579 49),(R (R (R Z6260 u16 16) u80 80) u94 94),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z406,Z3797,(R (R (R Z7364 u16 16) u80 80) u94 94),Z406⟩,⟨(R u90 Z1281 90),Z4868,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2060,(R Z5555 u87 87),Z2060,Z2060⟩,⟨Z2779,(R Z6534 u94 94),Z2779,Z2779⟩⟩,⟨⟨(R u109 Z664 109),Z4114,Z7527,(R u109 Z664 109)⟩,⟨Z1483,Z5031,Z1483,Z1483⟩,⟨(R u107 Z2233 107),Z5766,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u113 Z2934 113),Z6779,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3322,(R Z6950 u94 94),(R u65 Z116 65)⟩,⟨Z1051,Z4508,(R Z7784 u94 94),Z1051⟩,⟨Z1770,(R (R Z5338 u84 84) u87 87),Z1770,Z1770⟩,⟨(R (R Z2485 u80 80) u128 128),Z6054,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨Z309,Z3585,(R (R Z7293 u16 16) u80 80),Z309⟩,⟨Z1164,Z4743,Z1164,Z1164⟩,⟨Z1967,Z5465,Z1967,Z1967⟩,⟨Z2651,Z6320,Z2651,Z2651⟩⟩,⟨⟨(R u78 Z498 78),Z3847,Z7405,(R u78 Z498 78)⟩,⟨(R u90 Z1353 90),Z4890,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2082,(R (R Z5583 u87 87) u127 127),Z2082,Z2082⟩,⟨Z2811,(R Z6588 u94 94),Z2811,Z2811⟩⟩,⟨⟨Z764,Z4240,Z7554,Z764⟩,⟨Z1534,(R Z5201 u84 84),Z1534,Z1534⟩,⟨(R u107 Z2269 107),Z5791,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u124 (R u90 Z2987 90) 124),Z6801,(R u124 (R u90 Z2987 90) 124),(R u124 (R u90 Z2987 90) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R u124 Z3100 124) u128 128),Z6843,(R u1 Z12 1)⟩,⟨(R Z908 u26 26),Z4322,Z7608,(R Z908 u26 26)⟩,⟨Z1587,Z5248,Z1587,Z1587⟩,⟨(R u109 Z2313 109),(R Z5831 u127 127),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z178,Z3437,Z7012,Z178⟩,⟨Z1102,Z4572,Z1102,Z1102⟩,⟨Z1844,(R Z5382 u84 84),Z1844,Z1844⟩,⟨(R u113 Z2517 113),(R Z6134 u94 94),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z357,Z3680,(R (R (R Z7323 u16 16) u80 80) u94 94),Z357⟩,⟨Z1216,Z4808,Z1216,Z1216⟩,⟨Z2008,(R Z5498 u127 127),Z2008,Z2008⟩,⟨(R u113 Z2725 113),Z6404,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z573,Z4004,Z7447,Z573⟩,⟨Z1404,(R Z4948 u84 84),Z1404,Z1404⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5700,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u64 Z2851 64),Z6692,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u64 Z3162 64),Z6865,(R u65 Z34 65)⟩,⟨(R (R Z985 u84 84) u87 87),(R Z4376 u87 87),Z7661,(R (R Z985 u84 84) u87 87)⟩,⟨Z1625,Z5286,Z1625,Z1625⟩,⟨(R u45 Z2331 45),(R Z5868 u127 127),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3501,(R Z7098 u94 94),(R u65 Z226 65)⟩,⟨Z1125,Z4628,Z1125,Z1125⟩,⟨Z1877,(R Z5404 u84 84),Z1877,Z1877⟩,⟨(R u113 Z2549 113),Z6212,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z385,Z3756,(R (R (R Z7344 u16 16) u80 80) u94 94),Z385⟩,⟨(R (R Z1248 u84 84) u87 87),Z4847,(R (R Z1248 u84 84) u87 87),(R (R Z1248 u84 84) u87 87)⟩,⟨Z2048,(R Z5537 u87 87),Z2048,Z2048⟩,⟨Z2764,Z6468,Z2764,Z2764⟩⟩,⟨⟨(R Z617 u80 80),Z4056,Z7489,(R Z617 u80 80)⟩,⟨(R u124 Z1446 124),Z5002,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u43 Z2214 43),(R Z5749 u127 127),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2879,(R (R Z6766 u16 16) u80 80),Z2879,Z2879⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3237,(R (R Z6928 u16 16) u80 80),(R u65 Z66 65)⟩,⟨Z1003,(R (R Z4418 u87 87) u127 127),(R Z7769 u94 94),Z1003⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5323 u84 84),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6008,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨(R u78 Z282 78),Z3551,Z7152,(R u78 Z282 78)⟩,⟨Z1152,Z4696,Z1152,Z1152⟩,⟨(R u109 Z1925 109),(R (R Z5430 u87 87) u127 127),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2603 113),(R (R Z6278 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z455,Z3811,(R (R (R Z7368 u16 16) u80 80) u94 94),Z455⟩,⟨(R u90 Z1287 90),Z4874,(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2064,(R Z5564 u87 87),Z2064,Z2064⟩,⟨Z2783,Z6552,Z2783,Z2783⟩⟩,⟨⟨(R (R u78 Z719 78) u80 80),(R Z4200 u87 87),(R Z7532 u94 94),(R (R u78 Z719 78) u80 80)⟩,⟨Z1506,Z5045,Z1506,Z1506⟩,⟨(R u107 Z2237 107),(R Z5773 u127 127),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R (R Z2968 u26 26) u60 60),(R Z6784 u94 94),(R (R Z2968 u26 26) u60 60),(R (R Z2968 u26 26) u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3339,Z6965,(R u65 Z126 65)⟩,⟨Z1067,Z4516,(R Z7789 u94 94),Z1067⟩,⟨Z1775,(R Z5358 u84 84),Z1775,Z1775⟩,⟨(R u49 Z2492 49),(R Z6068 u94 94),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z328,Z3602,(R (R (R Z7298 u16 16) u80 80) u94 94),Z328⟩,⟨Z1168,(R Z4750 u127 127),Z1168,Z1168⟩,⟨Z1979,Z5471,Z1979,Z1979⟩,⟨(R u124 Z2662 124),Z6336,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z3866,Z7411,(R u90 (R u78 Z504 78) 90)⟩,⟨(R (R u90 Z1358 90) u94 94),Z4896,(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨Z2087,Z5659,Z2087,Z2087⟩,⟨(R Z2834 u127 127),(R Z6596 u94 94),(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨(R Z774 u80 80),(R Z4252 u127 127),Z7570,(R Z774 u80 80)⟩,⟨(R (R Z1545 u14 14) u26 26),(R Z5208 u87 87),(R (R Z1545 u14 14) u26 26),(R (R Z1545 u14 14) u26 26)⟩,⟨(R u107 Z2273 107),Z5797,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z2999,Z6808,Z2999,Z2999⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R u124 Z3104 124) u128 128),(R Z6848 u94 94),(R u65 Z21 65)⟩,⟨Z936,Z4332,(R Z7643 u94 94),Z936⟩,⟨Z1591,Z5258,Z1591,Z1591⟩,⟨(R u109 Z2317 109),Z5843,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R Z190 u84 84),Z3463,(R (R Z7054 u16 16) u80 80),(R Z190 u84 84)⟩,⟨Z1106,Z4584,Z1106,Z1106⟩,⟨Z1856,(R Z5388 u84 84),Z1856,Z1856⟩,⟨(R u113 Z2521 113),Z6148,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z365,Z3688,(R (R Z7328 u16 16) u80 80),Z365⟩,⟨Z1220,(R Z4814 u87 87),Z1220,Z1220⟩,⟨Z2021,Z5504,Z2021,Z2021⟩,⟨Z2743,Z6424,Z2743,Z2743⟩⟩,⟨⟨(R Z588 u16 16),Z4016,(R Z7453 u94 94),(R Z588 u16 16)⟩,⟨Z1410,Z4960,Z1410,Z1410⟩,⟨Z2175,(R Z5707 u127 127),Z2175,Z2175⟩,⟨Z2856,Z6721,Z2856,Z2856⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u64 Z3174 64),(R (R Z6885 u16 16) u80 80),(R u1 Z38 1)⟩,⟨Z991,(R Z4384 u87 87),Z7674,Z991⟩,⟨Z1630,Z5296,Z1630,Z1630⟩,⟨(R u45 Z2337 45),Z5964,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3517,Z7125,(R u65 Z233 65)⟩,⟨Z1133,(R Z4648 u127 127),Z1133,Z1133⟩,⟨Z1882,(R Z5410 u84 84),Z1882,Z1882⟩,⟨(R u113 Z2553 113),(R (R Z6236 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z395,Z3761,(R (R Z7354 u16 16) u80 80),Z395⟩,⟨(R Z1253 u84 84),(R Z4858 u127 127),(R Z1253 u84 84),(R Z1253 u84 84)⟩,⟨Z2052,(R Z5542 u87 87),Z2052,Z2052⟩,⟨Z2771,Z6480,Z2771,Z2771⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4080,(R Z7503 u94 94),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u124 (R u90 Z1455 90) 124),(R Z5011 u127 127),(R u124 (R u90 Z1455 90) 124),(R u124 (R u90 Z1455 90) 124)⟩,⟨(R u43 Z2224 43),Z5755,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R Z2888 u128 128),(R (R (R Z6770 u16 16) u80 80) u94 94),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u64 Z3272 64),Z6933,(R u65 Z70 65)⟩,⟨Z1007,Z4476,(R Z7773 u94 94),Z1007⟩,⟨Z1731,(R (R Z5329 u84 84) u87 87),Z1731,Z1731⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6024,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨(R u78 Z288 78),Z3560,(R (R Z7184 u16 16) u80 80),(R u78 Z288 78)⟩,⟨Z1156,(R Z4708 u127 127),Z1156,Z1156⟩,⟨Z1943,Z5452,Z1943,Z1943⟩,⟨(R u113 Z2613 113),Z6296,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z3817,(R (R Z7374 u16 16) u80 80),(R (R Z484 u14 14) u26 26)⟩,⟨(R u90 Z1336 90),Z4879,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2068,(R Z5570 u87 87),Z2068,Z2068⟩,⟨Z2787,(R Z6572 u94 94),Z2787,Z2787⟩⟩,⟨⟨(R (R (R u78 Z723 78) u80 80) u94 94),Z4214,(R Z7536 u94 94),(R (R (R u78 Z723 78) u80 80) u94 94)⟩,⟨(R Z1513 u94 94),Z5052,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u107 Z2241 107),(R Z5778 u127 127),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u124 Z2973 124),Z6790,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩⟩,⟨⟨⟨Z139,Z3378,Z6974,Z139⟩,⟨(R Z1089 u87 87),Z4532,Z7797,(R Z1089 u87 87)⟩,⟨Z1781,(R Z5364 u84 84),Z1781,Z1781⟩,⟨(R u49 Z2505 49),Z6080,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z335,Z3632,(R (R Z7302 u16 16) u80 80),Z335⟩,⟨Z1203,Z4782,Z1203,Z1203⟩,⟨Z1985,Z5477,Z1985,Z1985⟩,⟨(R Z2677 u84 84),Z6360,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R u43 Z522 43),Z3881,Z7417,(R u43 Z522 43)⟩,⟨Z1365,(R Z4903 u127 127),Z1365,Z1365⟩,⟨Z2092,Z5664,Z2092,Z2092⟩,⟨(R (R Z2839 u87 87) u127 127),Z6616,(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4260 u84 84) u87 87),Z7574,(R u49 (R u1 Z846 1) 49)⟩,⟨Z1575,Z5218,Z1575,Z1575⟩,⟨(R u107 Z2277 107),Z5809,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u124 (R u107 Z3033 107) 124),Z6814,(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u45 Z3121 45),(R Z6852 u94 94),(R u65 Z25 65)⟩,⟨Z957,Z4346,Z7648,Z957⟩,⟨Z1604,(R Z5267 u127 127),Z1604,Z1604⟩,⟨(R u109 Z2322 109),Z5853,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z194,Z3488,(R (R (R Z7059 u16 16) u80 80) u94 94),Z194⟩,⟨Z1110,Z4596,Z1110,Z1110⟩,⟨Z1863,(R Z5393 u84 84),Z1863,Z1863⟩,⟨(R u49 Z2525 49),Z6180,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z374 u16 16),Z3715,(R (R Z7333 u16 16) u80 80),(R Z374 u16 16)⟩,⟨Z1224,(R Z4818 u87 87),Z1224,Z1224⟩,⟨Z2028,(R Z5522 u87 87),Z2028,Z2028⟩,⟨Z2754,Z6440,Z2754,Z2754⟩⟩,⟨⟨Z599,Z4028,(R Z7457 u94 94),Z599⟩,⟨Z1421,(R Z4965 u127 127),Z1421,Z1421⟩,⟨Z2201,Z5720,Z2201,Z2201⟩,⟨(R u64 Z2860 64),Z6736,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3205 u128 128),(R (R Z6918 u16 16) u80 80),(R u1 Z42 1)⟩,⟨Z995,(R Z4398 u87 87),(R Z7733 u94 94),Z995⟩,⟨(R u64 Z1640 64),Z5303,(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R u109 (R u78 Z2359 78) 109),Z5980,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩⟩,⟨⟨Z247,Z3524,(R Z7137 u94 94),Z247⟩,⟨(R Z1142 u94 94),Z4668,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1886,(R (R Z5417 u84 84) u127 127),Z1886,Z1886⟩,⟨(R u113 Z2557 113),(R (R Z6248 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z402,Z3773,(R (R Z7359 u16 16) u80 80),Z402⟩,⟨(R Z1275 u26 26),Z4863,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2056,(R Z5549 u87 87),Z2056,Z2056⟩,⟨Z2775,Z6504,Z2775,Z2775⟩⟩,⟨⟨(R u109 Z657 109),Z4100,(R Z7522 u94 94),(R u109 Z657 109)⟩,⟨Z1468,Z5019,Z1468,Z1468⟩,⟨(R u107 Z2228 107),(R Z5760 u127 127),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2893,(R (R Z6774 u16 16) u80 80),Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u64 Z3279 64),Z6940,(R u1 Z91 1)⟩,⟨Z1014,Z4494,(R Z7778 u94 94),Z1014⟩,⟨Z1754,(R (R Z5333 u84 84) u87 87),Z1754,Z1754⟩,⟨(R Z2457 u16 16),Z6042,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u78 Z293 78),Z3577,(R Z7257 u94 94),(R u78 Z293 78)⟩,⟨Z1160,(R Z4730 u127 127),Z1160,Z1160⟩,⟨Z1959,Z5460,Z1959,Z1959⟩,⟨Z2626,Z6308,Z2626,Z2626⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z3830,Z7398,(R u90 (R u78 Z491 78) 90)⟩,⟨(R u90 Z1343 90),Z4885,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z2078,(R Z5577 u87 87),Z2078,Z2078⟩,⟨Z2805,(R Z6580 u94 94),Z2805,Z2805⟩⟩,⟨⟨(R Z747 u16 16),Z4228,Z7543,(R Z747 u16 16)⟩,⟨(R Z1517 u94 94),(R Z5196 u84 84),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u43 Z2246 43),Z5784,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u124 Z2983 124),(R Z6797 u94 94),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩⟩,⟨⟨⟨Z160,Z3395,Z6997,Z160⟩,⟨(R Z1094 u87 87),Z4548,Z7812,(R Z1094 u87 87)⟩,⟨Z1807,(R Z5373 u84 84),Z1807,Z1807⟩,⟨(R u113 Z2509 113),Z6096,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z348,Z3639,(R (R Z7310 u16 16) u80 80),Z348⟩,⟨Z1208,(R Z4790 u84 84),Z1208,Z1208⟩,⟨Z1990,Z5484,Z1990,Z1990⟩,⟨(R u49 Z2694 49),Z6372,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u107 Z547 107),Z3885,(R Z7425 u94 94),(R u107 Z547 107)⟩,⟨Z1383,Z4932,Z1383,Z1383⟩,⟨Z2096,Z5670,Z2096,Z2096⟩,⟨Z2843,Z6640,Z2843,Z2843⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4296 u84 84),Z7593,(R u113 (R u65 Z872 65) 113)⟩,⟨Z1579,(R Z5224 u87 87),Z1579,Z1579⟩,⟨(R u45 Z2303 45),Z5819,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u124 Z3080 124),Z6822,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u124 Z3094 124),(R Z6830 u94 94),(R u1 Z5 1)⟩,⟨(R Z905 u26 26),(R (R Z4310 u84 84) u127 127),(R Z7600 u94 94),(R Z905 u26 26)⟩,⟨Z1584,(R Z5233 u87 87),Z1584,Z1584⟩,⟨(R u45 Z2310 45),(R Z5827 u127 127),(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z167,Z3433,(R Z7005 u94 94),Z167⟩,⟨Z1099,Z4564,Z1099,Z1099⟩,⟨(R u107 Z1828 107),(R Z5378 u84 84),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2514 113),Z6124,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z353,Z3654,(R (R Z7320 u16 16) u80 80),Z353⟩,⟨Z1213,(R Z4797 u84 84),Z1213,Z1213⟩,⟨Z1995,Z5494,Z1995,Z1995⟩,⟨(R u113 Z2718 113),Z6388,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u107 Z557 107),Z3984,(R Z7435 u94 94),(R u107 Z557 107)⟩,⟨Z1394,(R Z4942 u84 84),Z1394,Z1394⟩,⟨Z2101,Z5689,Z2101,Z2101⟩,⟨(R u64 Z2848 64),Z6676,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u109 Z3151 109),Z6858,(R u65 Z30 65)⟩,⟨Z982,Z4364,(R Z7656 u94 94),Z982⟩,⟨(R (R Z1622 u87 87) u127 127),Z5280,(R (R Z1622 u87 87) u127 127),(R (R Z1622 u87 87) u127 127)⟩,⟨(R u109 Z2327 109),(R Z5862 u127 127),(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨(R u1 Z213 1),Z3496,(R Z7086 u94 94),(R u1 Z213 1)⟩,⟨Z1115,(R Z4620 u127 127),Z1115,Z1115⟩,⟨Z1873,(R Z5401 u84 84),Z1873,Z1873⟩,⟨(R u49 Z2530 49),(R Z6200 u94 94),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z380,Z3724,(R (R Z7338 u16 16) u80 80),Z380⟩,⟨Z1242,(R (R Z4825 u87 87) u127 127),Z1242,Z1242⟩,⟨Z2044,(R (R Z5531 u87 87) u127 127),Z2044,Z2044⟩,⟨Z2759,(R Z6460 u94 94),Z2759,Z2759⟩⟩,⟨⟨(R Z614 u80 80),Z4044,Z7476,(R Z614 u80 80)⟩,⟨(R u90 Z1442 90),(R (R Z4978 u87 87) u127 127),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨Z2206,Z5745,Z2206,Z2206⟩,⟨Z2873,(R Z6755 u94 94),Z2873,Z2873⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z3210 u94 94) u128 128),(R (R (R Z6923 u16 16) u80 80) u94 94),(R u65 Z63 65)⟩,⟨Z1000,(R Z4408 u87 87),(R Z7738 u94 94),Z1000⟩,⟨(R (R (R Z1675 u80 80) u94 94) u128 128),(R Z5312 u127 127),(R (R (R Z1675 u80 80) u94 94) u128 128),(R (R (R Z1675 u80 80) u94 94) u128 128)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z5994 u94 94),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩⟩,⟨⟨(R Z273 u14 14),Z3546,(R Z7142 u94 94),(R Z273 u14 14)⟩,⟨Z1149,(R Z4690 u127 127),Z1149,Z1149⟩,⟨(R u45 Z1898 45),(R Z5426 u87 87),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u49 Z2587 49),(R (R Z6264 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3799,(R (R (R Z7365 u16 16) u80 80) u94 94),(R u1 Z414 1)⟩,⟨(R u90 Z1283 90),Z4869,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2061,(R Z5559 u87 87),Z2061,Z2061⟩,⟨Z2780,(R Z6536 u94 94),Z2780,Z2780⟩⟩,⟨⟨(R u78 Z702 78),Z4116,Z7528,(R u78 Z702 78)⟩,⟨Z1490,Z5032,Z1490,Z1490⟩,⟨(R u107 Z2234 107),(R Z5767 u127 127),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u113 Z2937 113),Z6780,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3325,Z6959,(R u65 Z117 65)⟩,⟨Z1063,(R Z4510 u127 127),(R Z7785 u94 94),Z1063⟩,⟨Z1771,(R (R (R Z5339 u84 84) u87 87) u127 127),Z1771,Z1771⟩,⟨(R (R Z2486 u80 80) u128 128),Z6056,(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩⟩,⟨⟨Z310,Z3591,(R (R Z7294 u16 16) u80 80),Z310⟩,⟨Z1165,Z4746,Z1165,Z1165⟩,⟨Z1970,Z5467,Z1970,Z1970⟩,⟨(R Z2653 u60 60),Z6326,(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨(R u90 Z501 90),Z3848,Z7406,(R u90 Z501 90)⟩,⟨(R (R u90 Z1354 90) u94 94),Z4892,(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨Z2083,(R (R Z5586 u87 87) u127 127),Z2083,Z2083⟩,⟨Z2812,(R Z6590 u94 94),Z2812,Z2812⟩⟩,⟨⟨Z767,Z4246,Z7558,Z767⟩,⟨(R (R Z1540 u14 14) u26 26),(R Z5203 u84 84),(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨(R u107 Z2270 107),Z5792,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u124 (R u90 Z2988 90) 124),Z6802,(R u124 (R u90 Z2988 90) 124),(R u124 (R u90 Z2988 90) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R u124 Z3101 124) u128 128),Z6844,(R u1 Z18 1)⟩,⟨(R u90 Z926 90),Z4326,Z7619,(R u90 Z926 90)⟩,⟨Z1588,Z5253,Z1588,Z1588⟩,⟨(R u109 Z2314 109),Z5833,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z185,Z3439,Z7027,Z185⟩,⟨Z1103,Z4574,Z1103,Z1103⟩,⟨Z1849,(R Z5383 u84 84),Z1849,Z1849⟩,⟨(R u113 Z2518 113),(R Z6136 u94 94),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z359,Z3682,(R (R Z7325 u16 16) u80 80),Z359⟩,⟨Z1217,Z4809,Z1217,Z1217⟩,⟨Z2017,Z5499,Z2017,Z2017⟩,⟨(R u113 Z2726 113),Z6412,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z579,Z4008,Z7448,Z579⟩,⟨Z1407,(R Z4950 u84 84),Z1407,Z1407⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5701 u127 127),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2853,Z6696,Z2853,Z2853⟩⟩⟩,⟨⟨⟨Z35,(R u64 Z3169 64),Z6866,Z35⟩,⟨(R Z986 u84 84),(R Z4378 u87 87),Z7664,(R Z986 u84 84)⟩,⟨Z1626,Z5287,Z1626,Z1626⟩,⟨(R u45 Z2332 45),(R Z5871 u127 127),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3505,(R Z7109 u94 94),(R u65 Z227 65)⟩,⟨Z1127,Z4632,Z1127,Z1127⟩,⟨Z1879,(R Z5406 u84 84),Z1879,Z1879⟩,⟨(R u113 Z2550 113),Z6216,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z386,Z3758,(R (R Z7345 u16 16) u80 80),Z386⟩,⟨(R (R Z1249 u84 84) u87 87),(R Z4848 u127 127),(R (R Z1249 u84 84) u87 87),(R (R Z1249 u84 84) u87 87)⟩,⟨Z2049,(R Z5538 u87 87),Z2049,Z2049⟩,⟨Z2768,Z6472,Z2768,Z2768⟩⟩,⟨⟨Z618,(R Z4066 u87 87),Z7491,Z618⟩,⟨(R u124 Z1449 124),Z5007,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u43 Z2216 43),(R Z5752 u127 127),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2882,(R (R Z6767 u16 16) u80 80),Z2882,Z2882⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u64 Z3266 64),(R (R Z6929 u16 16) u80 80),(R u65 Z67 65)⟩,⟨Z1004,(R (R Z4420 u87 87) u127 127),(R Z7770 u94 94),Z1004⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5325 u84 84),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6012,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R u78 Z284 78),Z3553,Z7160,(R u78 Z284 78)⟩,⟨Z1153,Z4702,Z1153,Z1153⟩,⟨(R u109 Z1930 109),Z5444,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2604 113),(R (R Z6280 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z459,Z3813,(R (R Z7370 u16 16) u80 80),Z459⟩,⟨Z1293,(R Z4875 u127 127),Z1293,Z1293⟩,⟨Z2065,(R (R Z5565 u87 87) u127 127),Z2065,Z2065⟩,⟨Z2784,Z6556,Z2784,Z2784⟩⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u94 94),Z4206,(R Z7533 u94 94),(R (R (R u78 Z720 78) u80 80) u94 94)⟩,⟨Z1507,Z5047,Z1507,Z1507⟩,⟨(R u107 Z2238 107),Z5774,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R (R Z2970 u26 26) u60 60),Z6785,(R (R Z2970 u26 26) u60 60),(R (R Z2970 u26 26) u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3357,Z6967,(R u65 Z127 65)⟩,⟨Z1076,Z4520,(R Z7791 u94 94),Z1076⟩,⟨Z1778,(R Z5359 u84 84),Z1778,Z1778⟩,⟨(R u49 Z2495 49),Z6070,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z330,Z3603,(R (R Z7299 u16 16) u80 80),Z330⟩,⟨Z1173,Z4773,Z1173,Z1173⟩,⟨Z1981,(R Z5472 u127 127),Z1981,Z1981⟩,⟨(R u124 Z2665 124),Z6340,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R u90 Z505 90),Z3868,Z7413,(R u90 Z505 90)⟩,⟨(R (R u90 Z1359 90) u94 94),(R Z4897 u127 127),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨Z2089,Z5661,Z2089,Z2089⟩,⟨(R (R Z2835 u87 87) u127 127),Z6604,(R (R Z2835 u87 87) u127 127),(R (R Z2835 u87 87) u127 127)⟩⟩,⟨⟨(R Z775 u80 80),(R Z4254 u84 84),Z7571,(R Z775 u80 80)⟩,⟨Z1572,Z5210,Z1572,Z1572⟩,⟨(R u124 (R u107 Z2274 107) 124),Z5798,(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨(R u43 Z3015 43),(R Z6809 u94 94),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3105,(R Z6849 u94 94),(R u65 Z22 65)⟩,⟨Z941,Z4334,Z7645,Z941⟩,⟨Z1592,Z5259,Z1592,Z1592⟩,⟨(R u109 Z2319 109),(R Z5846 u127 127),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R Z191 u84 84),Z3464,(R (R Z7055 u16 16) u80 80),(R Z191 u84 84)⟩,⟨Z1107,(R Z4586 u127 127),Z1107,Z1107⟩,⟨Z1858,(R (R Z5389 u84 84) u127 127),Z1858,Z1858⟩,⟨Z2522,Z6152,Z2522,Z2522⟩⟩,⟨⟨Z366,Z3691,(R (R Z7329 u16 16) u80 80),Z366⟩,⟨Z1221,(R Z4815 u87 87),Z1221,Z1221⟩,⟨Z2022,(R Z5505 u127 127),Z2022,Z2022⟩,⟨Z2748,Z6428,Z2748,Z2748⟩⟩,⟨⟨Z589,Z4020,(R Z7454 u94 94),Z589⟩,⟨Z1411,Z4961,Z1411,Z1411⟩,⟨Z2176,Z5708,Z2176,Z2176⟩,⟨(R u64 Z2857 64),(R Z6722 u94 94),(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3176,(R Z6892 u94 94),(R u1 Z39 1)⟩,⟨Z992,(R Z4388 u87 87),Z7679,Z992⟩,⟨(R u64 Z1634 64),Z5298,(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u109 Z2356 109),(R (R Z5968 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u65 Z237 65),Z3519,(R Z7128 u94 94),(R u65 Z237 65)⟩,⟨Z1134,Z4652,Z1134,Z1134⟩,⟨Z1883,(R (R Z5411 u84 84) u127 127),Z1883,Z1883⟩,⟨(R u113 Z2554 113),(R (R Z6240 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z398,Z3762,(R (R Z7355 u16 16) u80 80),Z398⟩,⟨Z1254,Z4859,Z1254,Z1254⟩,⟨Z2053,(R Z5544 u87 87),Z2053,Z2053⟩,⟨Z2772,Z6484,Z2772,Z2772⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4084,Z7506,(R u109 (R u78 Z651 78) 109)⟩,⟨(R u124 Z1458 124),Z5012,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u43 Z2225 43),Z5756,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R Z2890 u128 128),(R (R Z6771 u16 16) u80 80),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u64 Z3273 64),Z6934,(R u65 Z71 65)⟩,⟨Z1008,Z4480,(R Z7774 u94 94),Z1008⟩,⟨Z1742,(R (R Z5330 u84 84) u87 87),Z1742,Z1742⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6032,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z289,Z3572,(R Z7193 u94 94),Z289⟩,⟨Z1157,Z4716,Z1157,Z1157⟩,⟨Z1947,(R Z5453 u127 127),Z1947,Z1947⟩,⟨(R u113 Z2614 113),Z6300,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z3818,(R (R Z7377 u16 16) u80 80),(R (R Z485 u14 14) u26 26)⟩,⟨(R u90 Z1337 90),Z4881,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2069,(R (R Z5571 u87 87) u127 127),Z2069,Z2069⟩,⟨Z2795,(R Z6574 u94 94),Z2795,Z2795⟩⟩,⟨⟨Z724,Z4216,(R Z7537 u94 94),Z724⟩,⟨(R Z1514 u94 94),(R Z5053 u127 127),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨Z2242,Z5779,Z2242,Z2242⟩,⟨(R u124 Z2975 124),Z6793,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩⟩,⟨⟨⟨Z141,Z3380,Z6976,Z141⟩,⟨(R Z1090 u87 87),Z4536,Z7798,(R Z1090 u87 87)⟩,⟨Z1782,(R Z5368 u84 84),Z1782,Z1782⟩,⟨(R u113 Z2506 113),Z6084,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z341,Z3633,(R (R Z7303 u16 16) u80 80),Z341⟩,⟨Z1204,(R Z4783 u127 127),Z1204,Z1204⟩,⟨Z1986,Z5479,Z1986,Z1986⟩,⟨Z2681,Z6364,Z2681,Z2681⟩⟩,⟨⟨(R u43 Z531 43),Z3882,Z7418,(R u43 Z531 43)⟩,⟨Z1366,(R Z4921 u84 84),Z1366,Z1366⟩,⟨Z2093,Z5666,Z2093,Z2093⟩,⟨Z2840,Z6620,Z2840,Z2840⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4268 u84 84),(R Z7579 u94 94),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1576,Z5220,Z1576,Z1576⟩,⟨(R u124 (R u107 Z2278 107) 124),(R Z5810 u127 127),(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨(R u124 (R u107 Z3035 107) 124),Z6819,(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u109 Z3137 109),(R Z6853 u94 94),(R u65 Z26 65)⟩,⟨Z958,Z4350,(R Z7652 u94 94),Z958⟩,⟨Z1610,Z5268,Z1610,Z1610⟩,⟨(R u109 Z2323 109),Z5855,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3489,(R (R Z7062 u16 16) u80 80),(R u1 Z195 1)⟩,⟨Z1111,Z4600,Z1111,Z1111⟩,⟨Z1866,(R Z5395 u84 84),Z1866,Z1866⟩,⟨(R u49 Z2526 49),Z6184,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z375 u16 16),Z3716,(R (R (R Z7334 u16 16) u80 80) u94 94),(R Z375 u16 16)⟩,⟨Z1225,(R Z4819 u87 87),Z1225,Z1225⟩,⟨Z2032,(R Z5525 u87 87),Z2032,Z2032⟩,⟨Z2755,Z6444,Z2755,Z2755⟩⟩,⟨⟨Z605,Z4030,(R Z7458 u94 94),Z605⟩,⟨Z1430,(R Z4970 u87 87),Z1430,Z1430⟩,⟨Z2202,(R Z5724 u127 127),Z2202,Z2202⟩,⟨Z2867,Z6738,Z2867,Z2867⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z3206 u94 94) u128 128),(R (R Z6919 u16 16) u80 80),(R u1 Z43 1)⟩,⟨Z996,(R Z4400 u87 87),(R Z7734 u94 94),Z996⟩,⟨(R u64 Z1643 64),Z5305,(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨(R u109 Z2360 109),Z5984,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z263,Z3525,(R Z7138 u94 94),Z263⟩,⟨(R Z1143 u94 94),(R Z4672 u127 127),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1887,(R Z5419 u87 87),Z1887,Z1887⟩,⟨(R u113 Z2558 113),(R (R Z6252 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z403 u80 80),Z3793,(R (R Z7360 u16 16) u80 80),(R Z403 u80 80)⟩,⟨(R Z1276 u26 26),Z4864,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2057,(R (R Z5550 u87 87) u127 127),Z2057,Z2057⟩,⟨Z2776,Z6508,Z2776,Z2776⟩⟩,⟨⟨(R u109 Z659 109),Z4104,Z7523,(R u109 Z659 109)⟩,⟨Z1471,(R Z5020 u127 127),Z1471,Z1471⟩,⟨(R u107 Z2229 107),Z5762,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u49 Z2902 49),(R (R Z6775 u16 16) u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u64 Z3280 64),Z6941,(R u1 Z92 1)⟩,⟨Z1042,Z4496,(R Z7779 u94 94),Z1042⟩,⟨Z1755,(R (R Z5334 u84 84) u87 87),Z1755,Z1755⟩,⟨(R Z2482 u128 128),Z6044,(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨Z296,Z3578,(R Z7258 u94 94),Z296⟩,⟨Z1161,(R Z4732 u127 127),Z1161,Z1161⟩,⟨Z1962,Z5462,Z1962,Z1962⟩,⟨Z2628,Z6312,Z2628,Z2628⟩⟩,⟨⟨(R u78 Z492 78),Z3842,Z7399,(R u78 Z492 78)⟩,⟨(R u90 Z1347 90),Z4887,(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z2079,(R Z5579 u87 87),Z2079,Z2079⟩,⟨Z2807,(R Z6582 u94 94),Z2807,Z2807⟩⟩,⟨⟨(R Z748 u16 16),Z4232,Z7544,(R Z748 u16 16)⟩,⟨Z1521,(R Z5197 u84 84),Z1521,Z1521⟩,⟨(R u43 Z2247 43),(R Z5785 u127 127),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u124 Z2984 124),Z6798,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩⟩,⟨⟨⟨Z161,Z3399,(R Z7001 u94 94),Z161⟩,⟨Z1095,(R Z4552 u127 127),Z7827,Z1095⟩,⟨(R u107 Z1815 107),(R Z5374 u84 84),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2510 113),(R (R Z6108 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z349 u87 87),Z3641,(R (R (R Z7311 u16 16) u80 80) u94 94),(R Z349 u87 87)⟩,⟨Z1209,(R Z4791 u84 84),Z1209,Z1209⟩,⟨Z1991,(R Z5487 u127 127),Z1991,Z1991⟩,⟨(R u113 Z2708 113),Z6376,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u107 Z548 107),Z3886,Z7426,(R u107 Z548 107)⟩,⟨Z1385,Z4935,Z1385,Z1385⟩,⟨Z2097,(R Z5671 u127 127),Z2097,Z2097⟩,⟨Z2844,Z6648,Z2844,Z2844⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4298 u84 84),Z7595,(R u113 (R u65 Z875 65) 113)⟩,⟨Z1580,(R Z5225 u87 87),Z1580,Z1580⟩,⟨(R u45 Z2306 45),Z5821,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u124 Z3082 124),Z6823,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u124 Z3098 124),(R Z6839 u94 94),(R u1 Z8 1)⟩,⟨Z906,(R (R Z4312 u84 84) u127 127),(R Z7601 u94 94),Z906⟩,⟨Z1585,(R (R Z5234 u87 87) u127 127),Z1585,Z1585⟩,⟨(R u45 Z2311 45),Z5828,(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨Z172,Z3434,(R Z7006 u94 94),Z172⟩,⟨Z1100,Z4568,Z1100,Z1100⟩,⟨Z1833,(R Z5380 u84 84),Z1833,Z1833⟩,⟨(R u113 Z2515 113),Z6128,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z354,Z3671,(R (R Z7321 u16 16) u80 80),Z354⟩,⟨Z1214,(R (R Z4798 u84 84) u127 127),Z1214,Z1214⟩,⟨Z1996,Z5495,Z1996,Z1996⟩,⟨(R u113 Z2719 113),Z6392,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u107 Z558 107),(R Z3988 u84 84),(R Z7444 u94 94),(R u107 Z558 107)⟩,⟨Z1395,(R Z4943 u84 84),Z1395,Z1395⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5694,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u64 Z2849 64),Z6680,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3153 u127 127),Z6863,(R u65 Z31 65)⟩,⟨(R (R Z983 u84 84) u87 87),(R Z4366 u127 127),(R Z7657 u94 94),(R (R Z983 u84 84) u87 87)⟩,⟨(R (R Z1623 u87 87) u127 127),Z5283,(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,⟨(R u109 Z2328 109),Z5864,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3498,Z7087,(R u65 Z221 65)⟩,⟨Z1122,Z4624,Z1122,Z1122⟩,⟨Z1875,(R (R Z5402 u84 84) u127 127),Z1875,Z1875⟩,⟨(R u49 Z2531 49),Z6204,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z382,Z3733,(R (R Z7339 u16 16) u80 80),Z382⟩,⟨Z1243,Z4844,Z1243,Z1243⟩,⟨Z2046,(R Z5532 u87 87),Z2046,Z2046⟩,⟨Z2762,Z6464,Z2762,Z2762⟩⟩,⟨⟨Z615,(R Z4046 u127 127),Z7479,Z615⟩,⟨(R u124 (R u90 Z1443 90) 124),Z4992,(R u124 (R u90 Z1443 90) 124),(R u124 (R u90 Z1443 90) 124)⟩,⟨(R u43 Z2210 43),(R Z5746 u127 127),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2876,(R (R Z6764 u16 16) u80 80),Z2876,Z2876⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u64 Z3216 64),(R (R Z6924 u16 16) u80 80),(R u65 Z64 65)⟩,⟨Z1001,(R Z4414 u87 87),Z7759,Z1001⟩,⟨(R (R (R Z1677 u80 80) u94 94) u128 128),(R Z5317 u84 84),(R (R (R Z1677 u80 80) u94 94) u128 128),(R (R (R Z1677 u80 80) u94 94) u128 128)⟩,⟨(R u109 (R u78 Z2365 78) 109),(R Z5996 u94 94),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩⟩,⟨⟨(R u78 Z275 78),Z3547,(R Z7143 u94 94),(R u78 Z275 78)⟩,⟨Z1150,(R Z4692 u127 127),Z1150,Z1150⟩,⟨(R u109 Z1918 109),(R Z5427 u87 87),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u49 Z2588 49),(R (R Z6272 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3800,(R (R (R Z7366 u16 16) u80 80) u94 94),(R u65 Z434 65)⟩,⟨(R u90 Z1284 90),Z4871,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2062,(R Z5561 u87 87),Z2062,Z2062⟩,⟨Z2781,Z6540,Z2781,Z2781⟩⟩,⟨⟨(R u78 Z715 78),(R Z4120 u127 127),Z7529,(R u78 Z715 78)⟩,⟨Z1492,Z5034,Z1492,Z1492⟩,⟨(R u107 Z2235 107),Z5769,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2942,Z6781,Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3326,(R Z6962 u94 94),(R u65 Z118 65)⟩,⟨Z1064,(R Z4512 u127 127),(R Z7787 u94 94),Z1064⟩,⟨Z1772,(R Z5353 u84 84),Z1772,Z1772⟩,⟨(R u49 Z2490 49),Z6064,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z320,Z3598,(R (R Z7295 u16 16) u80 80),Z320⟩,⟨Z1166,Z4747,Z1166,Z1166⟩,⟨Z1972,Z5468,Z1972,Z1972⟩,⟨(R Z2654 u60 60),Z6332,(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z3854,Z7407,(R u90 (R u78 Z502 78) 90)⟩,⟨(R (R u90 Z1355 90) u94 94),(R Z4893 u127 127),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨Z2084,Z5653,Z2084,Z2084⟩,⟨Z2816,(R Z6592 u94 94),Z2816,Z2816⟩⟩,⟨⟨(R Z772 u80 80),Z4248,Z7568,(R Z772 u80 80)⟩,⟨(R Z1541 u26 26),(R Z5206 u84 84),(R Z1541 u26 26),(R Z1541 u26 26)⟩,⟨(R u124 (R u107 Z2271 107) 124),Z5794,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R u90 Z2990 90),Z6803,(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u124 Z3102 124),Z6845,(R u65 Z19 65)⟩,⟨(R u90 Z927 90),Z4328,Z7623,(R u90 Z927 90)⟩,⟨Z1589,Z5254,Z1589,Z1589⟩,⟨(R u109 Z2315 109),(R Z5834 u127 127),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R Z188 u84 84),Z3460,(R Z7044 u94 94),(R Z188 u84 84)⟩,⟨Z1104,Z4576,Z1104,Z1104⟩,⟨Z1850,(R Z5385 u84 84),Z1850,Z1850⟩,⟨(R u113 Z2519 113),Z6140,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z360,Z3684,(R (R Z7326 u16 16) u80 80),Z360⟩,⟨Z1218,Z4811,Z1218,Z1218⟩,⟨Z2018,Z5501,Z2018,Z2018⟩,⟨Z2731,(R Z6416 u94 94),Z2731,Z2731⟩⟩,⟨⟨(R Z586 u16 16),Z4010,Z7449,(R Z586 u16 16)⟩,⟨Z1408,(R (R Z4951 u84 84) u127 127),Z1408,Z1408⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5703,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u64 Z2854 64),(R (R Z6715 u16 16) u80 80),(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u64 Z3171 64),Z6871,(R u1 Z36 1)⟩,⟨(R Z988 u87 87),(R Z4380 u87 87),Z7667,(R Z988 u87 87)⟩,⟨Z1627,Z5290,Z1627,Z1627⟩,⟨(R u45 Z2334 45),Z5956,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u65 Z231 65),Z3506,Z7110,(R u65 Z231 65)⟩,⟨Z1128,Z4636,Z1128,Z1128⟩,⟨Z1880,(R (R Z5407 u84 84) u127 127),Z1880,Z1880⟩,⟨(R u113 Z2551 113),Z6220,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z391,Z3759,(R (R Z7350 u16 16) u80 80),Z391⟩,⟨(R (R Z1250 u84 84) u87 87),Z4854,(R (R Z1250 u84 84) u87 87),(R (R Z1250 u84 84) u87 87)⟩,⟨Z2050,(R Z5540 u87 87),Z2050,Z2050⟩,⟨Z2769,Z6476,Z2769,Z2769⟩⟩,⟨⟨(R u45 Z633 45),(R Z4068 u87 87),(R Z7492 u94 94),(R u45 Z633 45)⟩,⟨(R u90 Z1451 90),Z5008,(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u43 Z2222 43),Z5753,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2885,(R (R Z6768 u16 16) u80 80),Z2885,Z2885⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u64 Z3267 64),(R (R Z6930 u16 16) u80 80),(R u65 Z68 65)⟩,⟨Z1005,Z4472,(R Z7771 u94 94),Z1005⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5326 u84 84) u127 127),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6016,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z285,Z3555,(R (R Z7175 u16 16) u80 80),Z285⟩,⟨Z1154,Z4704,Z1154,Z1154⟩,⟨(R u109 Z1931 109),Z5449,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2605 113),(R (R Z6284 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z463,Z3814,(R (R Z7371 u16 16) u80 80),Z463⟩,⟨Z1306,Z4876,Z1306,Z1306⟩,⟨Z2066,(R Z5567 u87 87),Z2066,Z2066⟩,⟨Z2785,Z6560,Z2785,Z2785⟩⟩,⟨⟨(R (R (R u78 Z721 78) u80 80) u94 94),Z4208,(R Z7534 u94 94),(R (R (R u78 Z721 78) u80 80) u94 94)⟩,⟨Z1509,Z5049,Z1509,Z1509⟩,⟨(R u107 Z2239 107),Z5775,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R Z2971 u26 26),Z6788,(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3375,Z6972,(R u65 Z128 65)⟩,⟨Z1077,Z4524,(R Z7792 u94 94),Z1077⟩,⟨Z1779,(R Z5361 u84 84),Z1779,Z1779⟩,⟨(R u49 Z2496 49),Z6072,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z331,Z3613,(R (R Z7300 u16 16) u80 80),Z331⟩,⟨Z1201,Z4775,Z1201,Z1201⟩,⟨Z1982,Z5475,Z1982,Z1982⟩,⟨(R u124 Z2668 124),Z6352,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z512,Z3875,(R Z7414 u94 94),Z512⟩,⟨Z1360,Z4899,Z1360,Z1360⟩,⟨Z2090,(R Z5662 u127 127),Z2090,Z2090⟩,⟨(R (R Z2837 u87 87) u127 127),Z6608,(R (R Z2837 u87 87) u127 127),(R (R Z2837 u87 87) u127 127)⟩⟩,⟨⟨Z830,(R Z4256 u84 84),Z7572,Z830⟩,⟨Z1573,Z5211,Z1573,Z1573⟩,⟨(R u107 Z2275 107),(R Z5801 u127 127),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u43 Z3018 43),Z6810,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u45 Z3108 45),(R Z6850 u94 94),(R u65 Z23 65)⟩,⟨Z944,Z4336,Z7646,Z944⟩,⟨Z1599,Z5263,Z1599,Z1599⟩,⟨(R u109 Z2320 109),Z5848,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨(R Z192 u84 84),Z3465,(R (R Z7056 u16 16) u80 80),(R Z192 u84 84)⟩,⟨Z1108,(R Z4588 u127 127),Z1108,Z1108⟩,⟨Z1859,(R Z5391 u84 84),Z1859,Z1859⟩,⟨(R u49 Z2523 49),Z6156,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z369,Z3707,(R (R Z7330 u16 16) u80 80),Z369⟩,⟨Z1222,(R Z4816 u87 87),Z1222,Z1222⟩,⟨Z2025,(R Z5508 u127 127),Z2025,Z2025⟩,⟨Z2749,Z6432,Z2749,Z2749⟩⟩,⟨⟨(R Z590 u16 16),Z4024,(R Z7455 u94 94),(R Z590 u16 16)⟩,⟨Z1413,Z4962,Z1413,Z1413⟩,⟨Z2177,Z5712,Z2177,Z2177⟩,⟨(R u64 Z2858 64),(R (R Z6732 u16 16) u80 80),(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3189,(R Z6908 u94 94),(R u1 Z40 1)⟩,⟨Z993,(R Z4390 u87 87),Z7682,Z993⟩,⟨Z1636,Z5301,Z1636,Z1636⟩,⟨(R u109 Z2357 109),Z5972,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u65 Z239 65),Z3521,Z7129,(R u65 Z239 65)⟩,⟨Z1137,Z4656,Z1137,Z1137⟩,⟨Z1884,(R Z5413 u84 84),Z1884,Z1884⟩,⟨(R u113 Z2555 113),(R (R Z6242 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z400 u80 80),Z3763,(R (R Z7357 u16 16) u80 80),(R Z400 u80 80)⟩,⟨Z1266,Z4860,Z1266,Z1266⟩,⟨Z2054,(R Z5546 u87 87),Z2054,Z2054⟩,⟨Z2773,Z6488,Z2773,Z2773⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4092,Z7507,(R u109 (R u78 Z653 78) 109)⟩,⟨Z1466,Z5016,Z1466,Z1466⟩,⟨(R u107 Z2226 107),Z5757,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z2891 u128 128),(R (R Z6772 u16 16) u80 80),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩⟩,⟨⟨⟨Z88,(R u64 Z3274 64),(R Z6937 u94 94),Z88⟩,⟨Z1009,Z4484,(R Z7776 u94 94),Z1009⟩,⟨Z1748,(R (R Z5331 u84 84) u87 87),Z1748,Z1748⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6036,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R u78 Z290 78),Z3574,(R Z7206 u94 94),(R u78 Z290 78)⟩,⟨Z1158,(R Z4718 u127 127),Z1158,Z1158⟩,⟨Z1955,Z5458,Z1955,Z1955⟩,⟨(R u113 Z2616 113),Z6302,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u78 Z486 78),Z3823,(R (R Z7385 u16 16) u80 80),(R u78 Z486 78)⟩,⟨(R u90 Z1341 90),(R Z4882 u127 127),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2072,(R Z5572 u87 87),Z2072,Z2072⟩,⟨Z2796,(R Z6576 u94 94),Z2796,Z2796⟩⟩,⟨⟨Z736,Z4220,Z7539,Z736⟩,⟨(R Z1515 u94 94),(R Z5056 u127 127),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u43 Z2243 43),Z5781,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u124 (R u90 Z2976 90) 124),Z6794,(R u124 (R u90 Z2976 90) 124),(R u124 (R u90 Z2976 90) 124)⟩⟩⟩,⟨⟨⟨Z158,Z3388,Z6978,Z158⟩,⟨(R Z1091 u87 87),Z4540,Z7800,(R Z1091 u87 87)⟩,⟨Z1784,(R Z5371 u84 84),Z1784,Z1784⟩,⟨(R u113 Z2507 113),Z6088,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z344,Z3635,(R (R Z7307 u16 16) u80 80),Z344⟩,⟨Z1206,(R (R Z4785 u84 84) u87 87),Z1206,Z1206⟩,⟨Z1988,(R Z5480 u127 127),Z1988,Z1988⟩,⟨(R u49 Z2682 49),(R Z6366 u94 94),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u107 Z542 107),Z3883,Z7419,(R u107 Z542 107)⟩,⟨Z1381,Z4927,Z1381,Z1381⟩,⟨Z2094,Z5667,Z2094,Z2094⟩,⟨Z2841,Z6624,Z2841,Z2841⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4280 u84 84),(R Z7588 u94 94),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1577,(R Z5221 u127 127),Z1577,Z1577⟩,⟨(R u45 Z2299 45),(R Z5816 u127 127),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u107 Z3041 107),(R Z6820 u94 94),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u109 Z3139 109),(R Z6854 u94 94),(R u65 Z27 65)⟩,⟨Z959,Z4352,(R Z7653 u94 94),Z959⟩,⟨(R Z1619 u87 87),Z5272,(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u109 Z2324 109),(R Z5856 u127 127),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u1 Z200 1),Z3491,(R (R Z7064 u16 16) u80 80),(R u1 Z200 1)⟩,⟨Z1112,Z4604,Z1112,Z1112⟩,⟨Z1867,(R (R Z5396 u84 84) u127 127),Z1867,Z1867⟩,⟨(R u49 Z2527 49),Z6188,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z377 u16 16),Z3718,(R (R Z7335 u16 16) u80 80),(R Z377 u16 16)⟩,⟨Z1226,(R Z4821 u87 87),Z1226,Z1226⟩,⟨Z2038,(R Z5527 u87 87),Z2038,Z2038⟩,⟨Z2756,Z6452,Z2756,Z2756⟩⟩,⟨⟨Z611,Z4032,(R Z7459 u94 94),Z611⟩,⟨(R (R Z1435 u26 26) u60 60),(R Z4974 u87 87),(R (R Z1435 u26 26) u60 60),(R (R Z1435 u26 26) u60 60)⟩,⟨Z2203,Z5726,Z2203,Z2203⟩,⟨Z2869,(R Z6739 u94 94),Z2869,Z2869⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z3207 u94 94) u128 128),(R (R Z6920 u16 16) u80 80),(R u1 Z44 1)⟩,⟨Z997,(R Z4402 u87 87),(R Z7735 u94 94),Z997⟩,⟨Z1656,(R Z5306 u127 127),Z1656,Z1656⟩,⟨(R u109 Z2361 109),Z5988,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R Z268 u14 14),Z3536,(R Z7139 u94 94),(R Z268 u14 14)⟩,⟨(R Z1145 u94 94),Z4676,(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z1888,(R Z5420 u87 87),Z1888,Z1888⟩,⟨Z2575,(R (R Z6256 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨(R Z404 u80 80),Z3794,(R (R (R Z7362 u16 16) u80 80) u94 94),(R Z404 u80 80)⟩,⟨(R Z1278 u26 26),Z4866,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2058,(R Z5552 u87 87),Z2058,Z2058⟩,⟨Z2777,Z6516,Z2777,Z2777⟩⟩,⟨⟨(R u109 Z660 109),Z4106,Z7525,(R u109 Z660 109)⟩,⟨Z1472,Z5024,Z1472,Z1472⟩,⟨(R u107 Z2230 107),Z5763,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u113 Z2924 113),(R (R Z6776 u16 16) u80 80),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u64 Z3284 64),Z6942,(R u1 Z100 1)⟩,⟨Z1044,Z4498,(R Z7782 u94 94),Z1044⟩,⟨Z1756,(R (R Z5335 u84 84) u87 87),Z1756,Z1756⟩,⟨(R Z2483 u80 80),Z6048,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z300,Z3579,(R Z7259 u94 94),Z300⟩,⟨Z1162,(R Z4737 u87 87),Z1162,Z1162⟩,⟨Z1964,(R Z5463 u127 127),Z1964,Z1964⟩,⟨(R Z2649 u60 60),(R Z6314 u94 94),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u78 Z496 78),Z3843,Z7401,(R u78 Z496 78)⟩,⟨(R u90 Z1348 90),(R Z4888 u127 127),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2080,(R (R Z5580 u87 87) u127 127),Z2080,Z2080⟩,⟨Z2809,(R Z6584 u94 94),Z2809,Z2809⟩⟩,⟨⟨(R Z749 u16 16),Z4234,Z7552,(R Z749 u16 16)⟩,⟨Z1523,(R Z5198 u84 84),Z1523,Z1523⟩,⟨(R u43 Z2249 43),(R Z5788 u127 127),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u124 (R u90 Z2985 90) 124),Z6799,(R u124 (R u90 Z2985 90) 124),(R u124 (R u90 Z2985 90) 124)⟩⟩⟩,⟨⟨⟨Z164,Z3417,(R Z7002 u94 94),Z164⟩,⟨Z1096,Z4554,Z7837,Z1096⟩,⟨(R u107 Z1818 107),(R Z5375 u84 84),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2511 113),Z6112,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z350 u87 87),Z3649,(R (R Z7312 u16 16) u80 80),(R Z350 u87 87)⟩,⟨Z1210,(R Z4792 u84 84),Z1210,Z1210⟩,⟨Z1992,Z5490,Z1992,Z1992⟩,⟨(R u113 Z2712 113),Z6378,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u107 Z551 107),(R Z3918 u87 87),Z7428,(R u107 Z551 107)⟩,⟨Z1387,(R Z4936 u127 127),Z1387,Z1387⟩,⟨Z2098,Z5676,Z2098,Z2098⟩,⟨(R u64 Z2845 64),Z6656,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4300 u84 84),(R Z7597 u94 94),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1581,(R Z5228 u87 87),Z1581,Z1581⟩,⟨(R u45 Z2307 45),Z5823,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u124 Z3087 124),Z6824,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35669 ok35669)
