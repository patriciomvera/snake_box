import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s28653 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375445) (lf 90117) (lf 90117)) (node (lf 10773348921001831055364) (lf 6715326495137909162008) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 97926681079912863791333380) (lf 9371873826633658515502) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990887) (lf 846754804398145544) (lf 1990887) (lf 1990887))) (node (node (lf 110512261243017) (lf 734173610880778264) (lf 110512261243017) (lf 110512261243017)) (node (lf 10994736874783047434250) (lf 1143997876692549656) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 100344827885064449117683724) (lf 1116992771468492854) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15906726059) (lf 846770197829599244) (lf 15906726059) (lf 15906726059))) (node (node (lf 10035389090457605750792) (lf 878304194132918326) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 1071953480082866342) (lf 8264925058224903012382) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 1728707) (lf 139652204838996) (lf 1728707) (lf 1728707)) (node (lf 16577880247) (lf 1098969579281874982) (lf 16577880247) (lf 16577880247))) (node (node (lf 10330573028832560988168) (lf 810727101253779472) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 93696104730989123407855654) (lf 9150395800859894513704) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 680011) (lf 14966816928) (lf 680011) (lf 680011)) (node (lf 3358995) (lf 1071947978161766438) (lf 3358995) (lf 3358995)))) (node (node (node (lf 1597587) (lf 3539291) (lf 1597587) (lf 1597587)) (node (lf 100617059377319) (lf 9371702677753190219800) (lf 100617059377319) (lf 100617059377319)) (node (lf 15503794375) (lf 819754096549871668) (lf 15503794375) (lf 15503794375)) (node (lf 7852564517) (lf 6494001586253917896712) (lf 7852564517) (lf 7852564517))) (node (node (lf 11476770955) (lf 107214866432028) (lf 11476770955) (lf 11476770955)) (node (lf 15906250917) (lf 927837185984806940) (lf 15906250917) (lf 15906250917)) (node (lf 61028331806795) (lf 136351925076026) (lf 61028331806795) (lf 61028331806795)) (node (lf 69826438094895) (lf 1098966279539032078) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 114910844559497) (lf 12483584058) (lf 114910844559497) (lf 114910844559497)) (node (lf 1466419) (lf 100066161770526) (lf 1466419) (lf 1466419)) (node (lf 729171) (lf 1004396184519131144) (lf 729171) (lf 729171)) (node (lf 136905708437736) (lf 1071984265401319528) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 3959660571) (lf 7527028265980833103888) (lf 3959660571) (lf 3959660571)) (node (lf 66524279136297) (lf 837761897989619752) (lf 66524279136297) (lf 66524279136297)) (node (lf 2056395) (lf 122608164356138) (lf 2056395) (lf 2056395)) (node (lf 3490079) (lf 103366038847538) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13221601413) (lf 3342703) (lf 13221601413) (lf 13221601413)) (node (lf 31339370061863) (lf 8264961083723387158552) (lf 31339370061863) (lf 31339370061863)) (node (lf 128107132035271) (lf 9371900851529957670964) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449927719) (lf 74770951897096) (lf 7449927719) (lf 7449927719))) (node (node (lf 43432789811215) (lf 10940039198) (lf 43432789811215) (lf 43432789811215)) (node (lf 34637904994347) (lf 102262903357468) (lf 34637904994347) (lf 34637904994347)) (node (lf 8781650092566125265038) (lf 13422788680) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16443662515) (lf 1062937482922655764) (lf 16443662515) (lf 16443662515))) (node (node (lf 117110136283283) (lf 14227767331) (lf 117110136283283) (lf 117110136283283)) (node (lf 31339638579237) (lf 113260301500446) (lf 31339638579237) (lf 31339638579237)) (node (lf 1728663) (lf 1004393985764278284) (lf 1728663) (lf 1728663)) (node (lf 8389566573) (lf 801730897383931940) (lf 8389566573) (lf 8389566573))) (node (node (lf 10551960982613777399830) (lf 100065222246416) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 846779546229620890) (lf 9371900844932887904296) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 15101305037) (lf 97862105415730) (lf 15101305037) (lf 15101305037)) (node (lf 3211569) (lf 130849266188344) (lf 3211569) (lf 3211569)))) (node (node (node (lf 13356032135) (lf 3441023) (lf 13356032135) (lf 13356032135)) (node (lf 97318121824421) (lf 113259898847256) (lf 97318121824421) (lf 97318121824421)) (node (lf 5302231115) (lf 112162400469046) (lf 5302231115) (lf 5302231115)) (node (lf 128108608430249) (lf 9002947931467330224136) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 7600842271574581174410) (lf 1008913530592428078) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 61027123585063) (lf 1015836) (lf 61027123585063) (lf 61027123585063)) (node (lf 123709085573321) (lf 9372062994310682837068) (lf 123709085573321) (lf 123709085573321)) (node (lf 136905641074869) (lf 103364025581588) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 10671562903) (lf 1335420) (lf 10671562903) (lf 10671562903)) (node (lf 134702322573477) (lf 1144001175227432990) (lf 134702322573477) (lf 134702322573477)) (node (lf 8120901705) (lf 116011094360078) (lf 8120901705) (lf 8120901705)) (node (lf 8389599329) (lf 8560226089090658467876) (lf 8389599329) (lf 8389599329))) (node (node (lf 10805780625) (lf 9150539902853831098384) (lf 10805780625) (lf 10805780625)) (node (lf 69823216672815) (lf 6863008546213539004462) (lf 69823216672815) (lf 69823216672815)) (node (lf 8302034753247350751392) (lf 130856849883198) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3547567) (lf 1099008064067895404) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1138821) (lf 3490133) (lf 1138821) (lf 1138821)) (node (lf 11342749829) (lf 86871619387416) (lf 11342749829) (lf 11342749829)) (node (lf 125908377215173) (lf 954858786836348974) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925315) (lf 87970057486344) (lf 1925315) (lf 1925315))) (node (node (lf 7379454317793297612932) (lf 878304192119652376) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 12550758539) (lf 10603446300) (lf 12550758539) (lf 12550758539)) (node (lf 130305886871749) (lf 112162668904506) (lf 130305886871749) (lf 130305886871749)) (node (lf 16846250155) (lf 882782497342423052) (lf 16846250155) (lf 16846250155))) (node (node (lf 97316511015053) (lf 1008906383028650038) (lf 97316511015053) (lf 97316511015053)) (node (lf 26941189333009) (lf 9371729702649489375262) (lf 26941189333009) (lf 26941189333009)) (node (lf 64327135043605) (lf 139653010145376) (lf 64327135043605) (lf 64327135043605)) (node (lf 9372063017957968363702) (lf 103366039699506) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 88520954912905) (lf 9663905808) (lf 88520954912905) (lf 88520954912905)) (node (lf 93696104730988573316399126) (lf 7527091329569755938856) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 104576584825608356753915930) (lf 122606552858660) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3424537) (lf 103365502025770) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2483101701) (lf 3440993) (lf 2483101701) (lf 2483101701)) (node (lf 127005875364007) (lf 95667712540696) (lf 127005875364007) (lf 127005875364007)) (node (lf 8486430125394151096454) (lf 109963242962996) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638241477) (lf 747672309095251976) (lf 15638241477) (lf 15638241477))) (node (node (lf 1155085) (lf 116561319460892) (lf 1155085) (lf 1155085)) (node (lf 12684927117) (lf 1144009971319816220) (lf 12684927117) (lf 12684927117)) (node (lf 100949364644900102929465414) (lf 9372062984415078187066) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 140203773485231) (lf 846773496498749454) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 3422724115) (lf 1144021520219095098) (lf 3422724115) (lf 3422724115)) (node (lf 102816619602099) (lf 7822257243650597011486) (lf 102816619602099) (lf 102816619602099)) (node (lf 729111) (lf 122604673761288) (lf 729111) (lf 729111)) (node (lf 136905574121688) (lf 6567788577942053109796) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 12550660251) (lf 92368640737296) (lf 12550660251) (lf 12550660251)) (node (lf 66524279119897) (lf 9150485872852442087464) (lf 66524279119897) (lf 66524279119897)) (node (lf 1810525) (lf 1044957720505810986) (lf 1810525) (lf 1810525)) (node (lf 3227941) (lf 103366038896690) (lf 3227941) (lf 3227941)))) (node (node (node (lf 7231862348606289805445) (lf 3408249) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 57728185999399) (lf 8264979098121896673304) (lf 57728185999399) (lf 57728185999399)) (node (lf 128107668906181) (lf 9371954894725486215220) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638257831) (lf 1098953083654176776) (lf 15638257831) (lf 15638257831))) (node (node (lf 113809185431691) (lf 1144021518340046878) (lf 113809185431691) (lf 113809185431691)) (node (lf 26941189316623) (lf 13690830876) (lf 26941189316623) (lf 26941189316623)) (node (lf 53331750412365) (lf 1144024264971616328) (lf 53331750412365) (lf 53331750412365)) (node (lf 2007157) (lf 738671706507608084) (lf 2007157) (lf 2007157))) (node (node (lf 810731505810817156) (lf 116561319788628) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 64324987412517) (lf 8265096195010743402526) (lf 64324987412517) (lf 64324987412517)) (node (lf 2023623) (lf 76971384487948) (lf 2023623) (lf 2023623)) (node (lf 8523800639) (lf 9002812838871671652388) (lf 8523800639) (lf 8523800639))) (node (node (lf 88521357582479) (lf 7527109330774125920272) (lf 88521357582479) (lf 88521357582479)) (node (lf 9224218816401005428890) (lf 9371954888128416448552) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 778319) (lf 122609505796152) (lf 778319) (lf 778319)) (node (lf 3424565) (lf 127555966140478) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13745036271621) (lf 878285499884830736) (lf 13745036271621) (lf 13745036271621)) (node (lf 128104984289447) (lf 116558433779736) (lf 128104984289447) (lf 128104984289447)) (node (lf 13893197963) (lf 8265096208204882935862) (lf 13893197963) (lf 13893197963)) (node (lf 136904835670185) (lf 7674512144379207122956) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 9346855575561) (lf 107214061666350) (lf 9346855575561) (lf 9346855575561)) (node (lf 91277957943850287122137102) (lf 6641584558137745408030) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 123709085556881) (lf 954876379022393422) (lf 123709085556881) (lf 123709085556881)) (node (lf 1117027414004367540) (lf 1098981673104474132) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 12282159251) (lf 136350381604984) (lf 12282159251) (lf 12282159251)) (node (lf 134702859460757) (lf 7600842277067709333544) (lf 134702859460757) (lf 134702859460757)) (node (lf 14564368585) (lf 1004417075643023374) (lf 14564368585) (lf 14564368585)) (node (lf 3293443) (lf 7674638259462424887334) (lf 3293443) (lf 3293443))) (node (node (lf 1008894837821472912) (lf 9664692240) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 12617908384) (lf 819750798014988334) (lf 12617908384) (lf 12617908384)) (node (lf 843877) (lf 1099005867393450088) (lf 843877) (lf 843877)) (lf 3342661)))) (node (node (node (node (lf 1138823) (lf 3424599) (lf 1138823) (lf 1138823)) (node (lf 15369281669) (lf 6641584554839210524696) (lf 15369281669) (lf 15369281669)) (node (lf 8412670172896167502018) (lf 9371954891426951331886) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1876069) (lf 6125057697579801018376) (lf 1876069) (lf 1876069))) (node (node (lf 1006739467) (lf 1008895936929988632) (lf 1006739467) (lf 1006739467)) (node (lf 12685025451) (lf 783718697226534940) (lf 12685025451) (lf 12685025451)) (node (lf 130305886822541) (lf 113262180548666) (lf 130305886822541) (lf 130305886822541)) (node (lf 1639370194860933196) (lf 936852085981970444) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 114908697059465) (lf 12214362166) (lf 114908697059465) (lf 114908697059465)) (node (lf 167129056083984) (lf 8264952079822667284510) (lf 167129056083984) (lf 167129056083984)) (node (lf 102762974726246480931749908) (lf 16644014200) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 8121131113) (lf 134151156957240) (lf 8121131113) (lf 8121131113))) (node (node (lf 972865490711134356) (lf 6715326490739862650896) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 135252212596886) (lf 9150404808059149271080) (lf 135252212596886) (lf 135252212596886)) (node (lf 2056413) (lf 122608164323366) (lf 2056413) (lf 2056413)) (node (lf 3440925) (lf 1071960076816597034) (lf 3440925) (lf 3440925)))) (node (node (node (lf 2483200005) (lf 3342697) (lf 2483200005) (lf 2483200005)) (node (lf 8486285992611741450374) (lf 7527082313574408159256) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 44535120437257) (lf 112162266251316) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906676901) (lf 7674611221371986198536) (lf 15906676901) (lf 15906676901))) (node (node (lf 9887797105876965343236) (lf 1597468) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 846773498378748044) (lf 1144013269854748700) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 131405666967755) (lf 8265069196502723313736) (lf 131405666967755) (lf 131405666967755)) (node (lf 1144045712696983758) (lf 936852086116188174) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 12013707411) (lf 954875282128011340) (lf 12013707411) (lf 12013707411)) (node (lf 133603213631667) (lf 837756400431480862) (lf 133603213631667) (lf 133603213631667)) (node (lf 974871) (lf 1004417075240370184) (lf 974871) (lf 974871)) (node (lf 8523833403) (lf 7674593222366639472676) (lf 8523833403) (lf 8523833403))) (node (node (lf 1279038238836817932) (lf 6715398548333900709904) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 34638576115755) (lf 9371864816135868874792) (lf 34638576115755) (lf 34638576115755)) (node (lf 6510321693) (lf 801737496265637936) (lf 6510321693) (lf 6510321693)) (node (lf 3211559) (lf 1098976173398409266) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2617368583) (lf 3375485) (lf 2617368583) (lf 2617368583)) (node (lf 57727649128485) (lf 9371783742546483036184) (lf 57727649128485) (lf 57727649128485)) (node (lf 128107132035209) (lf 1116991671956865076) (lf 128107132035209) (lf 128107132035209)) (node (lf 16577781927) (lf 1062952875280138248) (lf 16577781927) (lf 16577781927))) (node (node (lf 96217938911371) (lf 1008913530189774888) (lf 96217938911371) (lf 96217938911371)) (node (lf 61026184060943) (lf 13825064988) (lf 61026184060943) (lf 61026184060943)) (node (lf 53331750412305) (lf 9150539935839179931724) (lf 53331750412305) (lf 53331750412305)) (node (lf 68727329300533) (lf 9002776801278559600660) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 954862087250813060) (lf 1117015860944044067) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 64325255864341) (lf 123155906297886) (lf 64325255864341) (lf 64325255864341)) (node (lf 1777753) (lf 1044957718492545036) (lf 1777753) (lf 1777753)) (node (lf 1148555360443678942) (lf 1098968476816965668) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 999887088878010510) (lf 7822320286348798918672) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 1548469) (lf 1116985074887098408) (lf 1548469) (lf 1548469)) (node (lf 1827023) (lf 116011631607876) (lf 1827023) (lf 1827023)) (node (lf 3424567) (lf 936856487249707076) (lf 3424567) (lf 3424567)))) (node (node (node (lf 40134926082057) (lf 878304191582781456) (lf 40134926082057) (lf 40134926082057)) (node (lf 128104984289417) (lf 9150593950447406153752) (lf 128104984289417) (lf 128104984289417)) (node (lf 59928551710789) (lf 9371900852629469298742) (lf 59928551710789) (lf 59928551710789)) (node (lf 1117020816129196200) (lf 882793497290637324) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 44531361898505) (lf 954870335466537012) (lf 44531361898505) (lf 44531361898505)) (node (lf 97318524477583) (lf 7600815249972386922526) (lf 97318524477583) (lf 97318524477583)) (node (lf 941365585509941392) (lf 139651802185806) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 8523817079) (lf 9003056024455457079316) (lf 8523817079) (lf 8523817079))) (node (node (lf 6715326495144419672198) (lf 7526956208386795044880) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1098981675319574676) (lf 783718702461075496) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 16711950553) (lf 1004396185324437524) (lf 16711950553) (lf 16711950553)) (node (lf 3293449) (lf 91263626313766) (lf 3293449) (lf 3293449))) (node (node (lf 417827) (lf 1143993478646038544) (lf 417827) (lf 417827)) (node (lf 1441952) (lf 9150422825756193669166) (lf 1441952) (lf 1441952)) (node (lf 942183) (lf 6051162634893771505672) (lf 942183) (lf 942183)) (lf 3375437)))) (node (node (node (node (lf 1204363) (lf 3359067) (lf 1204363) (lf 1204363)) (node (lf 88858040197222780681601030) (lf 7822176175558769311768) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8412670172895966150788) (lf 1116988373421981742) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7852630117) (lf 846766899026231304) (lf 7852630117) (lf 7852630117))) (node (node (lf 2885902347) (lf 107212585271320) (lf 2885902347) (lf 2885902347)) (node (lf 11476967565) (lf 11274616860) (lf 11476967565) (lf 11476967565)) (node (lf 8707854109071898132620) (lf 123157785346106) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 130307833233612) (lf 9002947933666353479692) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 114908697043081) (lf 900827140340645946) (lf 114908697043081) (lf 114908697043081)) (node (lf 1450153) (lf 9371756724247253647390) (lf 1450153) (lf 1450153)) (node (lf 8117540287063797563540) (lf 1004379691844468744) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 113643491687329514818043960) (lf 130854501482606) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1269787) (lf 9371657637358869921808) (lf 1269787) (lf 1269787)) (node (lf 31339772813353) (lf 7822257249148155150376) (lf 31339772813353) (lf 31339772813353)) (node (lf 1826971) (lf 1044957720237375526) (lf 1826971) (lf 1826971)) (node (lf 3359007) (lf 936845484885475376) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11074084997) (lf 3342701) (lf 11074084997) (lf 11074084997)) (node (lf 26940786663461) (lf 9150395792063801491480) (lf 26940786663461) (lf 26940786663461)) (node (lf 99135754491495030974873608) (lf 113261777895476) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 1892455) (lf 8560081958509419560968) (lf 1892455) (lf 1892455))) (node (node (lf 13758505101) (lf 900827138461597726) (lf 13758505101) (lf 13758505101)) (node (lf 1062952877562298508) (lf 1116992771199516700) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 131405532684431) (lf 9150539933640156676168) (lf 131405532684431) (lf 131405532684431)) (node (lf 1144045712428351662) (lf 1071934784022233102) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 46731190542357) (lf 112163273277516) (lf 46731190542357) (lf 46731190542357)) (node (lf 8929043885775664726162) (lf 112160789856286) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 2023641) (lf 1004380791624548364) (lf 2023641) (lf 2023641)) (node (lf 16846315707) (lf 792723698129174564) (lf 16846315707) (lf 16846315707))) (node (node (lf 10478164980977407000588) (lf 9371729694952907980816) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 11585104749883086422042) (lf 9371873823335123632168) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 8389369933) (lf 122607358165040) (lf 8389369933) (lf 8389369933)) (node (lf 3244331) (lf 127555966140472) (lf 3244331) (lf 3244331)))) (node (node (node (lf 10134610055) (lf 3539325) (lf 10134610055) (lf 10134610055)) (node (lf 31339370061833) (lf 112160387203096) (lf 31339370061833) (lf 31339370061833)) (node (lf 8560262138234951729288) (lf 102266795671606) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 13282196222757368004648) (lf 7674728314962298044424) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 113811198828687) (lf 107213659013160) (lf 113811198828687) (lf 113811198828687)) (node (lf 34637770743823) (lf 1117009263874179100) (lf 34637770743823) (lf 34637770743823)) (node (lf 53331750363153) (lf 136353133035596) (lf 53331750363153) (lf 53331750363153)) (node (lf 136905641320629) (lf 801722101290909716) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1677910023) (lf 123156242071648) (lf 1677910023) (lf 1677910023)) (node (lf 103915996995749) (lf 136350046027806) (lf 103915996995749) (lf 103915996995749)) (node (lf 5973385241) (lf 1004393985898496014) (lf 5973385241) (lf 5973385241)) (node (lf 1148555360443678942) (lf 1062952877159186468) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 123705863954585) (lf 9371864802941729341456) (lf 123705863954585) (lf 123705863954585)) (node (lf 34638576082975) (lf 98967723868206) (lf 34638576082975) (lf 34638576082975)) (node (lf 12986944728738600517712) (lf 129757338894444) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3391803) (lf 1098992670905106512) (lf 3391803) (lf 3391803)))) (node (node (node (lf 84122371432581) (lf 13087408144) (lf 84122371432581) (lf 84122371432581)) (node (lf 1044931881915941000) (lf 10201563160) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 59928820162573) (lf 9371954895824997842998) (lf 59928820162573) (lf 59928820162573)) (node (lf 7315742763) (lf 1098966279404814348) (lf 7315742763) (lf 7315742763))) (node (node (lf 44533509398537) (lf 1116991674574110772) (lf 44533509398537) (lf 44533509398537)) (node (lf 131403384971431) (lf 9150341752166807830558) (lf 131403384971431) (lf 131403384971431)) (node (lf 696403) (lf 9150593983432754987092) (lf 696403) (lf 696403)) (node (lf 17114800375) (lf 91270202982438) (lf 17114800375) (lf 17114800375))) (node (node (lf 10330428896601853558792) (lf 684626316519211024) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 31339772796967) (lf 7527082322370501181480) (lf 31339772796967) (lf 31339772796967)) (node (lf 16711884953) (lf 122606956314666) (lf 16711884953) (lf 16711884953)) (node (lf 3375377) (lf 936852087726800934) (lf 3375377) (lf 3375377))) (node (node (lf 1466531) (lf 83571205439512) (lf 1466531) (lf 1466531)) (node (lf 1630403) (lf 918829989817319470) (lf 1630403) (lf 1630403)) (node (lf 1990885) (lf 630578718783406088) (lf 1990885) (lf 1990885)) (lf 3408207))))) (node (node (node (node (node (lf 90119) (lf 3391829) (lf 90119) (lf 90119)) (node (lf 88255274414891845003001860) (lf 7526983234382605828120) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 97926681115941660810297348) (lf 8265096203806836424750) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892547) (lf 7674485120582419595272) (lf 1892547) (lf 1892547))) (node (node (lf 6198790635083801870468) (lf 878288798956634136) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 10994736881380117200906) (lf 756691601501437980) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 100344827939109294114947084) (lf 1144014369366966326) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16846282987) (lf 846773496364531724) (lf 16846282987) (lf 16846282987))) (node (node (lf 10035389090457605734408) (lf 918841538581725238) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 1071953480082866318) (lf 95668115193886) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 1990867) (lf 1117009264142909524) (lf 1990867) (lf 1990867)) (node (lf 17114783975) (lf 93469226237994) (lf 17114783975) (lf 17114783975))) (node (node (lf 10330573028832560971784) (lf 819734300642738192) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 93696104730989123407855638) (lf 810740300225347624) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 679963) (lf 127558315409512) (lf 679963) (lf 679963)) (node (lf 3178773) (lf 8560226090190170095654) (lf 3178773) (lf 3178773)))) (node (node (node (lf 7158066364012550996100) (lf 3318163) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 96218610196615) (lf 6715398552731947221016) (lf 96218610196615) (lf 96218610196615)) (node (lf 13490512007) (lf 102266661453876) (lf 13490512007) (lf 13490512007)) (node (lf 6778560549) (lf 6567788562548890320904) (lf 6778560549) (lf 6778560549))) (node (node (lf 10403045515) (lf 112161125400604) (lf 10403045515) (lf 10403045515)) (node (lf 12685025421) (lf 11677319196) (lf 12685025421) (lf 12685025421)) (node (lf 44535523139599) (lf 12483264570) (lf 44535523139599) (lf 44535523139599)) (node (lf 13503584176538450182190) (lf 846766899428884494) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 6493974569610265067656) (lf 13087752250) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 32439284441139) (lf 9150404802561591132190) (lf 32439284441139) (lf 32439284441139)) (node (lf 778329) (lf 1004399483054063624) (lf 778329) (lf 778329)) (node (lf 136905708437720) (lf 1099008062188847212) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 3959676955) (lf 7600815242275805528080) (lf 3959676955) (lf 3959676955)) (node (lf 66524279136281) (lf 9371783751342576058408) (lf 66524279136281) (lf 66524279136281)) (node (lf 1663131) (lf 122606955511850) (lf 1663131) (lf 1663131)) (node (lf 3522847) (lf 97860696080434) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11074183301) (lf 3482023) (lf 11074183301) (lf 11074183301)) (node (lf 26940786663433) (lf 100065759117336) (lf 26940786663433) (lf 26940786663433)) (node (lf 128106595147913) (lf 123157382692916) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040927463) (lf 936823494652919816) (lf 16040927463) (lf 16040927463))) (node (node (lf 43433863553039) (lf 13087522846) (lf 43433863553039) (lf 43433863553039)) (node (lf 26941189349391) (lf 13422362652) (lf 26941189349391) (lf 26941189349391)) (node (lf 8781650092016033906830) (lf 139651399532616) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577880243) (lf 1098966279941685268) (lf 16577880243) (lf 16577880243))) (node (node (lf 117108257235077) (lf 14228414548) (lf 117108257235077) (lf 117108257235077)) (node (lf 31339638579221) (lf 9150512888952648220702) (lf 31339638579221) (lf 31339638579221)) (node (lf 1827015) (lf 122604942196748) (lf 1827015) (lf 1827015)) (node (lf 14020088513050675347548) (lf 846774597486788644) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10551960982613777399822) (lf 9150404794865009737744) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1126003273486450858) (lf 123156577386536) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 14832804045) (lf 122607492382770) (lf 14832804045) (lf 14832804045)) (node (lf 3244337) (lf 1044949469739221048) (lf 3244337) (lf 3244337)))) (node (node (node (lf 7305658333200028598407) (lf 3473791) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 92919941079177) (lf 9150512885654113337368) (lf 92919941079177) (lf 92919941079177)) (node (lf 5302214667) (lf 918834387863830582) (lf 5302214667) (lf 5302214667)) (node (lf 136904835899593) (lf 720654015100207116) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 7600842271574581174406) (lf 11678277678) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 61026049777679) (lf 17046683676) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912858284177) (lf 1144026463994871884) (lf 114912858284177) (lf 114912858284177)) (node (lf 134705544077493) (lf 936830091722686484) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10268893319) (lf 1597564) (lf 10268893319) (lf 10268893319)) (node (lf 134702322573461) (lf 6641611585233067819048) (lf 134702322573461) (lf 134702322573461)) (node (lf 5973286937) (lf 122608164126734) (lf 5973286937) (lf 5973286937)) (node (lf 3187075) (lf 846770199574429734) (lf 3187075) (lf 3187075))) (node (node (lf 123705863905425) (lf 123154966773776) (lf 123705863905425) (lf 123705863905425)) (node (lf 69823216672799) (lf 7600878309163263246382) (lf 69823216672799) (lf 69823216672799)) (node (lf 1013431976714764448) (lf 1062972120760156228) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3178821) (lf 1071964470836232254) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1204357) (lf 3539285) (lf 1204357) (lf 1204357)) (node (lf 15369314469) (lf 9150296712871999160344) (lf 15369314469) (lf 15369314469)) (node (lf 117111478853765) (lf 123156980039726) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990851) (lf 103364831543304) (lf 1990851) (lf 1990851))) (node (node (lf 7379454317793767399558) (lf 900827138058944536) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 15772115115) (lf 1116979577059786780) (lf 15772115115) (lf 15772115115)) (node (lf 114912724033677) (lf 9150503897146556252218) (lf 114912724033677) (lf 114912724033677)) (node (lf 9224444023324234301610) (lf 936825693676175372) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 114908697059469) (lf 1008913531129298998) (lf 114908697059469) (lf 114908697059469)) (node (lf 1369121227842846736) (lf 6715425577628246376478) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 102762974726248130400632900) (lf 1117015861212676192) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2039929) (lf 97867272798258) (lf 2039929) (lf 2039929))) (node (node (lf 119307817394313) (lf 1116971880478375952) (lf 119307817394313) (lf 119307817394313)) (node (lf 100617327796375) (lf 7600878305864728363048) (lf 100617327796375) (lf 100617327796375)) (node (lf 1827037) (lf 1004396186532397094) (lf 1827037) (lf 1827037)) (node (lf 3473689) (lf 936852087995236394) (lf 3473689) (lf 3473689)))) (node (node (node (lf 1409392645) (lf 3514795) (lf 1409392645) (lf 1409392645)) (node (lf 127005875298439) (lf 9150368770466037219352) (lf 127005875298439) (lf 127005875298439)) (node (lf 1646665) (lf 9150485879449511854132) (lf 1646665) (lf 1646665)) (node (lf 15638241445) (lf 7674593206973476683784) (lf 15638241445) (lf 15638241445))) (node (node (lf 15944059559947) (lf 123156241842204) (lf 15944059559947) (lf 15944059559947)) (node (lf 15906349221) (lf 12080021532) (lf 15906349221) (lf 15906349221)) (node (lf 100948774286038799349235726) (lf 1144016568390221882) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 140203773452495) (lf 792711603903922190) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 82814444134824463330082835) (lf 954873085252239432) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 100617462112403) (lf 8264979101420431556638) (lf 100617462112403) (lf 100617462112403)) (node (lf 680007) (lf 116011094310920) (lf 680007) (lf 680007)) (node (lf 2056315) (lf 747687701855387684) (lf 2056315) (lf 2056315))) (node (node (lf 12550627475) (lf 9150341744470226436112) (lf 12550627475) (lf 12550627475)) (node (lf 66524279021593) (lf 112161460944936) (lf 66524279021593) (lf 66524279021593)) (node (lf 6510321749) (lf 1062972119015325738) (lf 6510321749) (lf 6510321749)) (node (lf 3309861) (lf 1062952878098710578) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1105927) (lf 3449251) (lf 1105927) (lf 1105927)) (node (lf 57727112241161) (lf 102264782405656) (lf 57727112241161) (lf 57727112241161)) (node (lf 128106595131529) (lf 136351522422836) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577847527) (lf 103363220324360) (lf 16577847527) (lf 16577847527))) (node (node (lf 96217938927759) (lf 783718705078321192) (lf 96217938927759) (lf 96217938927759)) (node (lf 61026184060967) (lf 1117004865827602460) (lf 61026184060967) (lf 61026184060967)) (node (lf 44535523155985) (lf 113263388508236) (lf 44535523155985) (lf 44535523155985)) (node (lf 68727597867093) (lf 846766899831537684) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 954846693886673028) (lf 1144030866671910996) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 64324987412501) (lf 116558836432926) (lf 64324987412501) (lf 64324987412501)) (node (lf 1630359) (lf 116007872479244) (lf 1630359) (lf 1630359)) (node (lf 8523735103) (lf 103365099323428) (lf 8523735103) (lf 8523735103))) (node (node (lf 8191075032088930599054) (lf 102264245534736) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12685107381) (lf 136350717116456) (lf 12685107381) (lf 12685107381)) (node (lf 1040479) (lf 127558314950712) (lf 1040479) (lf 1040479)) (node (lf 3506485) (lf 129754989428798) (lf 3506485) (lf 3506485)))) (node (node (node (lf 22541666230281) (lf 107212047613968) (lf 22541666230281) (lf 22541666230281)) (node (lf 128104447402121) (lf 9150539907251877609496) (lf 128104447402121) (lf 128104447402121)) (node (lf 8634004080183119200394) (lf 116560447045686) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1117020816129425608) (lf 8707529812508821061644) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 26939175854093) (lf 878304193998700596) (lf 26939175854093) (lf 26939175854093)) (node (lf 97318524510375) (lf 6715371534432717832222) (lf 97318524510375) (lf 97318524510375)) (node (lf 123709085524113) (lf 123159127523406) (lf 123709085524113) (lf 123709085524113)) (node (lf 1103514964915290292) (lf 1098959680723992596) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 10671546503) (lf 136352529088632) (lf 10671546503) (lf 10671546503)) (node (lf 134702322458773) (lf 7822203205952626606120) (lf 134702322458773) (lf 134702322458773)) (node (lf 16711885013) (lf 1044957718626762766) (lf 16711885013) (lf 16711885013)) (node (lf 3318163) (lf 8560081975002093977638) (lf 3318163) (lf 3318163))) (node (node (lf 303139) (lf 139647641436176) (lf 303139) (lf 303139)) (node (lf 1540272) (lf 7600896323561772761134) (lf 1540272) (lf 1540272)) (node (lf 876645) (lf 1099008066416705644) (lf 876645) (lf 876645)) (lf 3375433)))) (node (node (node (node (lf 1204359) (lf 3473751) (lf 1204359) (lf 1204359)) (node (lf 8412526037914533249156) (lf 6715371531134182948888) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7822338331541218279556) (lf 136351119769646) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7315726437) (lf 6493992579054663139336) (lf 7315726437) (lf 7315726437))) (node (node (lf 2885787659) (lf 1008913529116033048) (lf 2885787659) (lf 2885787659)) (node (lf 11879669901) (lf 810740295393411100) (lf 11879669901) (lf 11879669901)) (node (lf 8707854109071898132676) (lf 927843786141843514) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13429788191944845590604) (lf 1044938477039058956) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 114909770817679) (lf 13087719478) (lf 114909770817679) (lf 114909770817679)) (node (lf 1450159) (lf 98966650126366) (lf 1450159) (lf 1450159)) (node (lf 119311307415701) (lf 139654620758136) (lf 119311307415701) (lf 119311307415701)) (node (lf 8121131065) (lf 12617777214) (lf 8121131065) (lf 8121131065))) (node (node (lf 972861642219094152) (lf 86871082516496) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1107986125593821334) (lf 819747499480105000) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1810587) (lf 122606687076390) (lf 1810587) (lf 1810587)) (node (lf 3473693) (lf 1098981674580869162) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4630814725) (lf 3178861) (lf 4630814725) (lf 4630814725)) (node (lf 8486322021408760414342) (lf 7600869289869380583448) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 57729259970569) (lf 9150503893848021368884) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443547845) (lf 792708304966385672) (lf 16443547845) (lf 16443547845))) (node (node (lf 9887797112474035109892) (lf 13087244316) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1062952877965000868) (lf 837769590141796380) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 131405666967751) (lf 113263120072776) (lf 131405666967751) (lf 131405666967751)) (node (lf 1144045712696983726) (lf 1044938477173276686) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 7748434236364146507923) (lf 954875284275494988) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 133603213598867) (lf 9371783745845017919518) (lf 133603213598867) (lf 133603213598867)) (node (lf 103367511432038938879508502) (lf 1044957718224109576) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 17114816755) (lf 8560036937906308562980) (lf 17114816755) (lf 17114816755))) (node (node (lf 10478164980977407000588) (lf 6862972500923845558288) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 11584834533905444192282) (lf 8265069178910537269288) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 6241820749) (lf 122607358115888) (lf 6241820749) (lf 6241820749)) (node (lf 3227943) (lf 12616974392) (lf 3227943) (lf 3227943)))) (node (node (node (lf 9597689991) (lf 3391869) (lf 9597689991) (lf 9597689991)) (node (lf 31338833158153) (lf 7822320290746845429784) (lf 31338833158153) (lf 31338833158153)) (node (lf 8560262142083443769540) (lf 9372062981116543303732) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15503777959) (lf 1071960074534895624) (lf 15503777959) (lf 15503777959))) (node (node (lf 113810124955787) (lf 11275624488) (lf 113810124955787) (lf 113810124955787)) (node (lf 34637770743847) (lf 113258019799068) (lf 34637770743847) (lf 34637770743847)) (node (lf 53331750395977) (lf 954875279510765644) (lf 53331750395977) (lf 53331750395977)) (node (lf 68727329169461) (lf 6567833605142233874452) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1237015) (lf 1117015863829921888) (lf 1237015) (lf 1237015)) (node (lf 64324987297813) (lf 9150593953745941037086) (lf 64324987297813) (lf 64324987297813)) (node (lf 6510288981) (lf 1071979316256817164) (lf 6510288981) (lf 6510288981)) (node (lf 140204511772894) (lf 103365099372580) (lf 140204511772894) (lf 140204511772894))) (node (node (lf 999886538786652302) (lf 109960827043856) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 34638576148527) (lf 9372062974519473537064) (lf 34638576148527) (lf 34638576148527)) (node (lf 2089183) (lf 122608701374532) (lf 2089183) (lf 2089183)) (node (lf 3506487) (lf 1062957276816310340) (lf 3506487) (lf 3506487)))) (node (node (node (lf 79791760605864921497911300) (lf 900827137522073616) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 792726454291169416) (lf 1008889887736987672) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 59928551710733) (lf 123157516910646) (lf 59928551710733) (lf 59928551710733)) (node (lf 1117020815994978472) (lf 936836692819181580) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 44533509398543) (lf 1008913530995081268) (lf 44533509398543) (lf 44533509398543)) (node (lf 131403519221927) (lf 7822176178857304195102) (lf 131403519221927) (lf 131403519221927)) (node (lf 1008921229322190992) (lf 1117005965608026190) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 8121147447) (lf 103365100175396) (lf 8121147447) (lf 8121147447))) (node (node (lf 1253401) (lf 7822104113566684741648) (lf 1253401) (lf 1253401)) (node (lf 1098981675319459988) (lf 9371729708147047514152) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 15101272217) (lf 1044957719029415956) (lf 15101272217) (lf 15101272217)) (node (lf 3178765) (lf 936839987327336486) (lf 3178765) (lf 3178765))) (node (node (lf 1351843) (lf 918817891967795224) (lf 1351843) (lf 1351843)) (node (lf 12617908384) (lf 837765196524503086) (lf 12617908384) (lf 12617908384)) (node (lf 106994141370981130044981282) (lf 6493884492663606050824) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3391821)))) (node (node (node (node (lf 1335435) (lf 3391835) (lf 1335435) (lf 1335435)) (node (lf 88859811120685952419553314) (lf 8264898033328603856920) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1630279) (lf 1144009971320455214) (lf 1630279) (lf 1630279)) (node (lf 7315693637) (lf 738665109840494600) (lf 7315693637) (lf 7315693637))) (node (node (lf 5033517067) (lf 107212987154460) (lf 5033517067) (lf 5033517067)) (node (lf 15906201741) (lf 1116985074618007580) (lf 15906201741) (lf 15906201741)) (node (lf 8707854107422429315212) (lf 9150593969139103825978) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1957999) (lf 846758103335731214) (lf 1957999) (lf 1957999))) (node (node (lf 97317584773261) (lf 918841538850160698) (lf 97317584773261) (lf 97317584773261)) (node (lf 11879653521) (lf 7527091324072197799966) (lf 11879653521) (lf 11879653521)) (node (lf 9003002018649834406036) (lf 1004380791356112904) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 136905775554793) (lf 130852622024766) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 2080612379) (lf 6420223621556246741008) (lf 2080612379) (lf 2080612379)) (node (lf 31339772813337) (lf 8264979106917989695528) (lf 31339772813337) (lf 31339772813337)) (node (lf 1728715) (lf 1062972118746890278) (lf 1728715) (lf 1728715)) (node (lf 3408159) (lf 1044931877552980016) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13221568645) (lf 3162479) (lf 13221568645) (lf 13221568645)) (node (lf 31338833174565) (lf 810731504132325400) (lf 31338833174565) (lf 31338833174565)) (node (lf 99135754527527676485877768) (lf 9150512901047276126260) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7449944167) (lf 846774595607740424) (lf 7449944167) (lf 7449944167))) (node (node (lf 918813498284261508) (lf 918841536971112478) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1062952877964951692) (lf 100063880069148) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 8781650092566125297862) (lf 954873080487510088) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 9372022478413690945710) (lf 801728704534691860) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 46732801155093) (lf 13826023502) (lf 46732801155093) (lf 46732801155093)) (node (lf 8929061900174174208146) (lf 9150503881753393463326) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1777815) (lf 1004384090159480844) (lf 1777815) (lf 1777815)) (node (lf 16846250171) (lf 846773497975144484) (lf 16846250171) (lf 16846250171))) (node (node (lf 1279072873654419468) (lf 98965710602256) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 103916399648939) (lf 8265096200508301541416) (lf 103916399648939) (lf 103916399648939)) (node (lf 6241755165) (lf 1044957720908464176) (lf 6241755165) (lf 6241755165)) (node (lf 3326251) (lf 129754989428792) (lf 3326251) (lf 3326251)))) (node (node (node (lf 11208351879) (lf 3359103) (lf 11208351879) (lf 11208351879)) (node (lf 57728186064937) (lf 9150503878454858579992) (lf 57728186064937) (lf 57728186064937)) (node (lf 8560262142083443769480) (lf 837769594571014198) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 13282128667113555558440) (lf 8560226073697495678984) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 6420178585566483398790) (lf 819750800632234030) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 61027123585067) (lf 15033171996) (lf 61027123585067) (lf 61027123585067)) (node (lf 114912858317001) (lf 13691224140) (lf 114912858317001) (lf 114912858317001)) (node (lf 134706483601589) (lf 801722101693562900) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 3691192343) (lf 123158389555296) (lf 3691192343) (lf 3691192343)) (node (lf 103915996995733) (lf 10604216350) (lf 103915996995733) (lf 103915996995733)) (node (lf 6510288969) (lf 1004396184921784334) (lf 6510288969) (lf 6510288969)) (node (lf 8523849849) (lf 1071960076413943844) (lf 8523849849) (lf 8523849849))) (node (node (lf 10805829777) (lf 113259361976336) (lf 10805829777) (lf 10805829777)) (node (lf 69823216705583) (lf 9150395804158429397038) (lf 69823216705583) (lf 69823216705583)) (node (lf 123709890896033) (lf 130856850522222) (lf 123709890896033) (lf 123709890896033)) (node (lf 3440955) (lf 1062977068025610344) (lf 3440955) (lf 3440955)))) (node (node (node (lf 110512261111941) (lf 89619862355984) (lf 110512261111941) (lf 110512261111941)) (node (lf 1400875) (lf 139648178307096) (lf 1400875) (lf 1400875)) (node (lf 59928551661581) (lf 136351656640566) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449960491) (lf 846766899294666764) (lf 7449960491) (lf 7449960491))) (node (node (lf 10035244958226898321416) (lf 1116999922052169780) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 131403384971407) (lf 756691607138664478) (lf 131403384971407) (lf 131403384971407)) (node (lf 942163) (lf 1008922873085821012) (lf 942163) (lf 942163)) (node (lf 16712130791) (lf 103365234393126) (lf 16712130791) (lf 16712130791))) (node (node (lf 10330573011789929414664) (lf 9371630615761105649680) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 34638441930791) (lf 7822230227550390878248) (lf 34638441930791) (lf 34638441930791)) (node (lf 761931) (lf 122607358967856) (lf 761931) (lf 761931)) (node (lf 3408145) (lf 1044938478783889446) (lf 3408145) (lf 3408145))) (node (node (lf 1351717) (lf 1143997876691763224) (lf 1351717) (lf 1351717)) (node (lf 1663171) (lf 113261375242286) (lf 1663171) (lf 1663171)) (node (lf 1876163) (lf 7674476113383164837896) (lf 1876163) (lf 1876163)) (lf 3440975))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3424597) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10773348927598900822020) (lf 7822131139562495524888) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 97926681115943859833552900) (lf 116559910174766) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892515) (lf 666607515399782408) (lf 1892515) (lf 1892515))) (node (node (lf 7379382255801213173892) (lf 819744752580083736) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 90068884532267569981440010) (lf 954849988058529820) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 100344827939109294114897932) (lf 109963645616186) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040943819) (lf 7231925394598193938444) (lf 16040943819) (lf 16040943819))) (node (node (lf 79724190736521) (lf 954863187500105782) (lf 79724190736521) (lf 79724190736521)) (node (lf 1071953480082833550) (lf 9150368773764572102686) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1728659) (lf 136354475212896) (lf 1728659) (lf 1728659)) (node (lf 17114783927) (lf 103365502828586) (lf 17114783927) (lf 17114783927))) (node (node (lf 88520954929301) (lf 837748699420655632) (lf 88520954929301) (lf 88520954929301)) (node (lf 93696104703966975552176150) (lf 9371756729744811786280) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 614427) (lf 134151156957279) (lf 614427) (lf 614427)) (node (lf 3375385) (lf 792726997066711082) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1089541) (lf 3375457) (lf 1089541) (lf 1089541)) (node (lf 100616656707719) (lf 6862972505321892069400) (lf 100616656707719) (lf 100616656707719)) (node (lf 15503843527) (lf 9150422829054728552500) (lf 15503843527) (lf 15503843527)) (node (lf 15906709733) (lf 747672308692598792) (lf 15906709733) (lf 15906709733))) (node (node (lf 11476787339) (lf 112163272884252) (lf 11476787339) (lf 11476787339)) (node (lf 15906349233) (lf 1116988373152940060) (lf 15906349233) (lf 15906349233)) (node (lf 61028197556295) (lf 139650460008506) (lf 61028197556295) (lf 61028197556295)) (node (lf 13503584176538449985582) (lf 846767998940528654) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 7674638247921714299016) (lf 102265521143866) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 92487031319406406334308386) (lf 819742001921966110) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 729159) (lf 74772361183240) (lf 729159) (lf 729159)) (node (lf 1121531563521933528) (lf 1099009161700474990) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10671579283) (lf 7822176171160722800656) (lf 10671579283) (lf 10671579283)) (node (lf 31339638497305) (lf 7822320299542938452008) (lf 31339638497305) (lf 31339638497305)) (node (lf 2056347) (lf 1004410480452206634) (lf 2056347) (lf 2056347)) (node (lf 3178789) (lf 936846584397103154) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13221666949) (lf 3178869) (lf 13221666949) (lf 13221666949)) (node (lf 57727649128487) (lf 9150404799263056248856) (lf 57727649128487) (lf 57727649128487)) (node (lf 128107132035269) (lf 9150593965840568942644) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577798375) (lf 1044909887320424456) (lf 16577798375) (lf 16577798375))) (node (node (lf 43433863667727) (lf 89620801880094) (lf 43433863667727) (lf 43433863667727)) (node (lf 61026184060971) (lf 1117002666804314140) (lf 61026184060971) (lf 61026184060971)) (node (lf 1712209) (lf 1117002667073142856) (lf 1712209) (lf 1712209)) (node (lf 16846315699) (lf 6493992585651732906004) (lf 16846315699) (lf 16846315699))) (node (node (lf 117110136316053) (lf 14228676692) (lf 117110136316053) (lf 117110136316053)) (node (lf 64325255864371) (lf 927828392979054622) (lf 64325255864371) (lf 64325255864371)) (node (lf 2023647) (lf 116011094343692) (lf 2023647) (lf 2023647)) (node (lf 2089087) (lf 801730897786585124) (lf 2089087) (lf 2089087))) (node (node (lf 10551960982613777367054) (lf 819734305340571664) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1126003273486450842) (lf 9150593959243499175976) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1826911) (lf 14966816824) (lf 1826911) (lf 1826911)) (node (lf 3227955) (lf 1098992666072973368) (lf 3227955) (lf 3227955)))) (node (node (node (lf 1122313) (lf 3506559) (lf 1122313) (lf 1122313)) (node (lf 128104447402149) (lf 927825094444171288) (lf 128104447402149) (lf 128104447402149)) (node (lf 13893214411) (lf 113261912113206) (lf 13893214411) (lf 13893214411)) (node (lf 136904835899561) (lf 846754804666581004) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 7600842271574514024582) (lf 13087653934) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 61027123585039) (lf 136347764326428) (lf 61027123585039) (lf 61027123585039)) (node (lf 123709085573265) (lf 116562057658446) (lf 123709085573265) (lf 123709085573265)) (node (lf 1117027414004498644) (lf 1098959680723943444) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 12282175639) (lf 17046986878) (lf 12282175639) (lf 12282175639)) (node (lf 103915996881045) (lf 6715398561528040243240) (lf 103915996881045) (lf 103915996881045)) (node (lf 8120901657) (lf 116008006696974) (lf 8120901657) (lf 8120901657)) (node (lf 3219847) (lf 792724797640802342) (lf 3219847) (lf 3219847))) (node (node (lf 15100813465) (lf 9150593946049359642640) (lf 15100813465) (lf 15100813465)) (node (lf 69823216607263) (lf 8264961095818015064110) (lf 69823216607263) (lf 69823216607263)) (node (lf 1013431976714698912) (lf 1044957723055947856) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3227973)))) (node (node (node (node (lf 1335429) (lf 3359063) (lf 1335429) (lf 1335429)) (node (lf 12148056197) (lf 711652312329994264) (lf 12148056197) (lf 12148056197)) (node (lf 125908377247941) (lf 9150593962542034059310) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990819) (lf 87970057535496) (lf 1990819) (lf 1990819))) (node (node (lf 7379454317793767399556) (lf 918841536568459288) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 8633913991695749628042) (lf 86869740339228) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 130306155323533) (lf 918836586887086138) (lf 130306155323533) (lf 130306155323533)) (node (lf 1941613) (lf 103363488759820) (lf 1941613) (lf 1941613))) (node (node (lf 88520417992841) (lf 12214255651) (lf 88520417992841) (lf 88520417992841)) (node (lf 167129056133160) (lf 7527082316872943042590) (lf 167129056133160) (lf 167129056133160)) (node (lf 102762089264516544363790356) (lf 9372063005305799114848) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8121147497) (lf 12617777208) (lf 8121147497) (lf 8121147497))) (node (node (lf 720660063086346376) (lf 79173158928400) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 100617260679318) (lf 8264961092519480180776) (lf 100617260679318) (lf 100617260679318)) (node (lf 1810643) (lf 1004399485067329574) (lf 1810643) (lf 1810643)) (node (lf 3375389) (lf 1044938479052324906) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2483134469) (lf 3539297) (lf 2483134469) (lf 2483134469)) (node (lf 6715398561535624495238) (lf 783709906368053272) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 44535120453701) (lf 900818889842688052) (lf 44535120453701) (lf 44535120453701)) (node (lf 16443613413) (lf 8560036922513145774088) (lf 16443613413) (lf 16443613413))) (node (node (lf 15944059559941) (lf 123158389325852) (lf 15944059559941) (lf 15944059559941)) (node (lf 15906152589) (lf 1116991671687872540) (lf 15906152589) (lf 15906152589)) (node (lf 100949364644900102929465358) (lf 112163608428616) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 140203773452463) (lf 103363622928398) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10134659219) (lf 13423370312) (lf 10134659219) (lf 10134659219)) (node (lf 133602945179827) (lf 102265185058846) (lf 133602945179827) (lf 133602945179827)) (node (lf 679959) (lf 122608164077576) (lf 679959) (lf 679959)) (node (lf 8523849851) (lf 846768000416923684) (lf 8523849851) (lf 8523849851))) (node (node (lf 12550627467) (lf 756683910557270032) (lf 12550627467) (lf 12550627467)) (node (lf 11511308765289750364200) (lf 9150503887250951602216) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 6510321741) (lf 1071979318270083114) (lf 6510321741) (lf 6510321741)) (node (lf 3326245) (lf 1098981675117740082) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1006706695) (lf 3187075) (lf 1006706695) (lf 1006706695)) (node (lf 31339370061861) (lf 9150422813661565763608) (lf 31339370061861) (lf 31339370061861)) (node (lf 128107668971721) (lf 12080611380) (lf 128107668971721) (lf 128107668971721)) (node (lf 16040911047) (lf 936852085713534984) (lf 16040911047) (lf 16040911047))) (node (node (lf 113810124972175) (lf 878304193193394216) (lf 113810124972175) (lf 113810124972175)) (node (lf 34637904994319) (lf 112158508154908) (lf 34637904994319) (lf 34637904994319)) (node (lf 53331750412361) (lf 9371873843126332932172) (lf 53331750412361) (lf 53331750412361)) (node (lf 68727597867061) (lf 7674584206371291693076) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 954862087250813074) (lf 15033720928) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 31339638464533) (lf 9150539910550412492830) (lf 31339638464533) (lf 31339638464533)) (node (lf 2023575) (lf 122604942245900) (lf 2023575) (lf 2023575)) (node (lf 115457101795695841518534718) (lf 936838887815708708) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 999887088878043286) (lf 9150422809263519252496) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 1548475) (lf 11275305000) (lf 1548475) (lf 1548475)) (node (lf 778271) (lf 129757338239032) (lf 778271) (lf 778271)) (node (lf 3359031) (lf 130854501072958) (lf 3359031) (lf 3359031)))) (node (node (node (lf 40133852274697) (lf 878288798419763216) (lf 40133852274697) (lf 40133852274697)) (node (lf 128104984289445) (lf 954846692208443416) (lf 128104984289445) (lf 128104984289445)) (node (lf 1679437) (lf 9150539923744552026166) (lf 1679437) (lf 1679437)) (node (lf 1117020816129425576) (lf 103364831576076) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 44531361898509) (lf 900827139937992756) (lf 44531361898509) (lf 44531361898509)) (node (lf 97318524510351) (lf 6862945487022662680606) (lf 97318524510351) (lf 97318524510351)) (node (lf 1008921229322191048) (lf 136353267253326) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1117027413064843444) (lf 9002893894868871446548) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 12282224791) (lf 139651063988348) (lf 12282224791) (lf 12282224791)) (node (lf 846776247694688404) (lf 8264925063722461151272) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 14564368537) (lf 1062972117136277518) (lf 14564368537) (lf 14564368537)) (node (lf 3326211) (lf 801731996895559718) (lf 3326211) (lf 3326211))) (node (node (lf 319523) (lf 1116971880747565072) (lf 319523) (lf 319523)) (node (lf 1540256) (lf 8264979110216524578862) (lf 1540256) (lf 1540256)) (node (lf 942181) (lf 5239505895649074839560) (lf 942181) (lf 942181)) (lf 3408201)))) (node (node (node (node (lf 1335431) (lf 3490135) (lf 1335431) (lf 1335431)) (node (lf 1368103) (lf 6862945483724127797272) (lf 1368103) (lf 1368103)) (node (lf 8412634141899923931268) (lf 11677958190) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852597349) (lf 6567779555349635563528) (lf 7852597349) (lf 7852597349))) (node (node (lf 5033271307) (lf 10939990040) (lf 5033271307) (lf 5033271307)) (node (lf 15906250923) (lf 837761893560287260) (lf 15906250923) (lf 15906250923)) (node (lf 8117504253868195217548) (lf 116560715481146) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906726093) (lf 1062952875548573708) (lf 15906726093) (lf 15906726093))) (node (node (lf 114910844559503) (lf 100066497888310) (lf 114910844559503) (lf 114910844559503)) (node (lf 11879702697) (lf 9150395795362336374814) (lf 11879702697) (lf 11879702697)) (node (lf 134704470204565) (lf 17046683772) (lf 134704470204565) (lf 134704470204565)) (node (lf 66528306077753) (lf 114361827065936) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 972865490711134344) (lf 9150296708473952649232) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 135252212498582) (lf 9371765736944066543656) (lf 135252212498582) (lf 135252212498582)) (node (lf 1827019) (lf 1004417077253636134) (lf 1827019) (lf 1827019)) (node (lf 3490077) (lf 1071950177185021994) (lf 3490077) (lf 3490077)))) (node (node (node (lf 9463472261) (lf 3244397) (lf 9463472261) (lf 9463472261)) (node (lf 8486322024707295297670) (lf 8264952076524132401176) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 99135754527527676485877828) (lf 918833288352202804) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16443547813) (lf 846773496096096264) (lf 16443547813) (lf 16443547813))) (node (node (lf 13758472331) (lf 783715955963707422) (lf 13758472331) (lf 13758472331)) (node (lf 1062946280492531852) (lf 1008906378532012060) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 114912858267791) (lf 9150512912042392404040) (lf 114912858267791) (lf 114912858267791)) (node (lf 1076488969238724782) (lf 1062952875682791438) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1220629) (lf 13691543628) (lf 1220629) (lf 1220629)) (node (lf 6863008549520194945170) (lf 109961766567966) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1827033) (lf 1062972116733624328) (lf 1827033) (lf 1827033)) (node (lf 17114816747) (lf 846770199440212004) (lf 17114816747) (lf 17114816747))) (node (node (lf 1279072873654468628) (lf 95667175669776) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 11585104751532957909018) (lf 113260972589096) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 8389369941) (lf 122608164405296) (lf 8389369941) (lf 8389369941)) (node (lf 3162411) (lf 107764756545592) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11208302727) (lf 3416479) (lf 11208302727) (lf 11208302727)) (node (lf 57728185999397) (lf 8265042148516679974936) (lf 57728185999397) (lf 57728185999397)) (node (lf 7969930299079227113608) (lf 1144013269855338548) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1908841) (lf 1098981672299167752) (lf 1908841) (lf 1908841))) (node (node (lf 96217938911367) (lf 13087604776) (lf 96217938911367) (lf 96217938911367)) (node (lf 25841409253391) (lf 1008922871206674460) (lf 25841409253391) (lf 25841409253391)) (node (lf 44535388905489) (lf 123158993305676) (lf 44535388905489) (lf 44535388905489)) (node (lf 112434528969722038816768052) (lf 792714902036152340) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1677910035) (lf 1117015860944044099) (lf 1677910035) (lf 1677910035)) (node (lf 11363446580124630417428) (lf 1008893186271871006) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 5973385289) (lf 1099000914021089292) (lf 5973385289) (lf 5973385289)) (node (lf 140204511707358) (lf 936852087592583204) (lf 140204511707358) (lf 140204511707358))) (node (node (lf 88521357598865) (lf 112159850332176) (lf 88521357598865) (lf 88521357598865)) (node (lf 34638576148511) (lf 1144006672785571880) (lf 34638576148511) (lf 34638576148511)) (node (lf 1826975) (lf 122609506680912) (lf 1826975) (lf 1826975)) (node (lf 3211577) (lf 1098986073835339844) (lf 3211577) (lf 3211577)))) (node (node (node (lf 84122371432583) (lf 918841536031588368) (lf 84122371432583) (lf 84122371432583)) (node (lf 1044931881915957412) (lf 9371954879332323426328) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 59928820162629) (lf 9150593966940080570422) (lf 59928820162629) (lf 59928820162629)) (node (lf 1925227) (lf 1062937482385784844) (lf 1925227) (lf 1925227))) (node (node (lf 26939175837705) (lf 12080930868) (lf 26939175837705) (lf 26939175837705)) (node (lf 131403519221903) (lf 8264898036627138740254) (lf 131403519221903) (lf 131403519221903)) (node (lf 1008921229322158224) (lf 9372062995410194464846) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 8523800631) (lf 90170691403812) (lf 8523800631) (lf 8523800631))) (node (node (lf 31337759301641) (lf 83572547584016) (lf 31337759301641) (lf 31337759301641)) (node (lf 1499191) (lf 6715425583125804515368) (lf 1499191) (lf 1499191)) (node (lf 16711885001) (lf 1062972117538930708) (lf 16711885001) (lf 16711885001)) (node (lf 3244301) (lf 1044926379994841126) (lf 3244301) (lf 3244301))) (node (node (lf 1368227) (lf 10200776728) (lf 1368227) (lf 1368227)) (node (lf 565315) (lf 9371783754641110941742) (lf 565315) (lf 565315)) (node (lf 1892581) (lf 630578718380752904) (lf 1892581) (lf 1892581)) (lf 3457357)))) (node (node (node (node (lf 1597579) (lf 3440987) (lf 1597579) (lf 1597579)) (node (lf 88859811084653856798556166) (lf 92369177608216) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5302198343) (lf 100067638165556) (lf 5302198343) (lf 5302198343)) (node (lf 7315693605) (lf 7674584199774221926408) (lf 7315693605) (lf 7315693605))) (node (node (lf 9597722763) (lf 100066497314844) (lf 9597722763) (lf 9597722763)) (node (lf 12685025445) (lf 92367298560028) (lf 12685025445) (lf 12685025445)) (node (lf 8707854109071898083468) (lf 1008908579434659898) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 69826438324303) (lf 9002677718788222386190) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 114909770817677) (lf 954870335869190202) (lf 114909770817677) (lf 114909770817677)) (node (lf 1450129) (lf 7822239229252087496734) (lf 1450129) (lf 1450129)) (node (lf 9002984002601856041108) (lf 1004384089891045384) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 136905641238745) (lf 134151156957246) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1946378259) (lf 6641584550441164013584) (lf 1946378259) (lf 1946378259)) (node (lf 66524279136309) (lf 102265856147496) (lf 66524279136309) (lf 66524279136309)) (node (lf 2056403) (lf 1004399485335765034) (lf 2056403) (lf 2056403)) (node (lf 3440927) (lf 1044938479454978096) (lf 3440927) (lf 3440927)))) (node (node (node (lf 10000375941) (lf 3211631) (lf 10000375941) (lf 10000375941)) (node (lf 22542605918217) (lf 9371756720948718764056) (lf 22542605918217) (lf 22542605918217)) (node (lf 99135754527527676485861384) (lf 116560312827956) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7047274535) (lf 7674647250169005228040) (lf 7047274535) (lf 7047274535))) (node (node (lf 1171471) (lf 954870333990141982) (lf 1171471) (lf 1171471)) (node (lf 1433647) (lf 1144014369366392860) (lf 1433647) (lf 1433647)) (node (lf 8191291231262545068174) (lf 123158724870216) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7852679219) (lf 103364831641620) (lf 7852679219) (lf 7852679219))) (node (node (lf 46732801187861) (lf 113260637421646) (lf 46732801187861) (lf 46732801187861)) (node (lf 8929061901273685835922) (lf 918821193724297246) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1728711) (lf 87970326142988) (lf 1728711) (lf 1728711)) (node (lf 1144052310303654074) (lf 7674638258362913259556) (lf 1144052310303654074) (lf 1144052310303654074))) (node (node (lf 1302559) (lf 9150395787665754980368) (lf 1302559) (lf 1302559)) (node (lf 103916399648923) (lf 116559507521576) (lf 103916399648923) (lf 103916399648923)) (node (lf 8389369885) (lf 1071979318672736304) (lf 8389369885) (lf 8389369885)) (node (lf 3457327) (lf 130854501072952) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13355835527) (lf 3383707) (lf 13355835527) (lf 13355835527)) (node (lf 57727649128457) (lf 918817895189413912) (lf 57727649128457) (lf 57727649128457)) (node (lf 8560262142083443753096) (lf 109963377180726) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 136904835915977) (lf 8707800026287440527368) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 7600770206283894702214) (lf 954870335063883822) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 61026049810447) (lf 1117015860944044060) (lf 61026049810447) (lf 61026049810447)) (node (lf 123709085573325) (lf 139651667968076) (lf 123709085573325) (lf 123709085573325)) (node (lf 136905641205973) (lf 7674647256766074994708) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 3691241495) (lf 1144037463741677664) (lf 3691241495) (lf 3691241495)) (node (lf 134702859460787) (lf 139648580960286) (lf 134702859460787) (lf 134702859460787)) (node (lf 8120967257) (lf 1004399483456716814) (lf 8120967257) (lf 8120967257)) (node (lf 8523849825) (lf 1098981674178215972) (lf 8523849825) (lf 8523849825))) (node (node (lf 123705863954577) (lf 927820696397660176) (lf 123705863954577) (lf 123705863954577)) (node (lf 69823216705567) (lf 810743598760230958) (lf 69823216705567) (lf 69823216705567)) (node (lf 123709622460577) (lf 129749620514878) (lf 123709622460577) (lf 123709622460577)) (node (lf 3506491) (lf 1071984267280367720) (lf 3506491) (lf 3506491)))) (node (node (node (lf 92919001391241) (lf 107212048400400) (lf 92919001391241) (lf 92919001391241)) (node (lf 10994520702000933650442) (lf 1116976278794076184) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 100344827939109294114947140) (lf 12214829110) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040960235) (lf 846767998806310924) (lf 16040960235) (lf 16040960235))) (node (node (lf 10035389073414974177288) (lf 107214464319540) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 131403384938639) (lf 9371702681051725103134) (lf 131403384938639) (lf 131403384938639)) (node (lf 679955) (lf 136353669906516) (lf 679955) (lf 679955)) (node (lf 16712130743) (lf 91270203031590) (lf 16712130743) (lf 16712130743))) (node (node (lf 10330573028832560988180) (lf 711647907975233552) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 34638307680295) (lf 8264952085320225423400) (lf 34638307680295) (lf 34638307680295)) (node (lf 1007709) (lf 10738098232) (lf 1007709) (lf 1007709)) (node (lf 3457297) (lf 1062952877293404198) (lf 3457297) (lf 3457297))) (node (node (lf 10773132748219717271556) (lf 6198817661073102192664) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1613893) (lf 9150512897748741242926) (lf 1613893) (lf 1613893)) (node (lf 1876131) (lf 8781280757807751200776) (lf 1876131) (lf 1876131)) (lf 3457359))))) (node (node (node (node (node (lf 1106053) (lf 3473749) (lf 1106053) (lf 1106053)) (node (lf 12148088997) (lf 8264852997332330070040) (lf 12148088997) (lf 12148088997)) (node (lf 117111747322053) (lf 9150539919346505515054) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990891) (lf 7674512142180183867400) (lf 1990891) (lf 1990891))) (node (node (lf 7379454313395251101828) (lf 878301993096364056) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 12550791339) (lf 1008893184392282140) (lf 12550791339) (lf 12550791339)) (node (lf 114912724082829) (lf 900822188377571386) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040943787) (lf 103363488710668) (lf 16040943787) (lf 16040943787))) (node (node (lf 88520417992845) (lf 954870335600754742) (lf 88520417992845) (lf 88520417992845)) (node (lf 1450033) (lf 783713204902936606) (lf 1450033) (lf 1450033)) (node (lf 1744981) (lf 15033401440) (lf 1744981) (lf 1744981)) (node (lf 16577781943) (lf 97867272749106) (lf 16577781943) (lf 16577781943))) (node (node (lf 88520954929289) (lf 927820693310242832) (lf 88520954929289) (lf 88520954929289)) (node (lf 93696104730989123407757334) (lf 6863008542915004121128) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1007643) (lf 122608164306980) (lf 1007643) (lf 1007643)) (node (lf 3408153) (lf 103365501976618) (lf 3408153) (lf 3408153)))) (node (node (node (lf 872488965) (lf 3408225) (lf 872488965) (lf 872488965)) (node (lf 100617059360903) (lf 8264925054926368129048) (lf 100617059360903) (lf 100617059360903)) (node (lf 13893165191) (lf 837768495059386420) (lf 13893165191) (lf 13893165191)) (node (lf 16443580645) (lf 846767998537875464) (lf 16443580645) (lf 16443580645))) (node (node (lf 7453250302387237781643) (lf 116559171977244) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 15906250893) (lf 95665833492508) (lf 15906250893) (lf 15906250893)) (node (lf 61028197556239) (lf 1116994970491748410) (lf 61028197556239) (lf 61028197556239)) (node (lf 140203773485263) (lf 846770197963816974) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 7674638256168252833928) (lf 107214866972730) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 92487031301390908245950482) (lf 7527109338470707314718) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 974937) (lf 116007603994632) (lf 974937) (lf 974937)) (node (lf 136905708339416) (lf 6494001601647080685604) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 10671579275) (lf 8264898028930557345808) (lf 10671579275) (lf 10671579275)) (node (lf 66524279119913) (lf 109962437656616) (lf 66524279119913) (lf 66524279119913)) (node (lf 9224371956932425629850) (lf 1004417077522071594) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3195173) (lf 1098976173398360114) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13221798021) (lf 3252619) (lf 13221798021) (lf 13221798021)) (node (lf 31338833174537) (lf 819738703387082776) (lf 31338833174537) (lf 31338833174537)) (node (lf 114912455598217) (lf 1008905280899776564) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638257863) (lf 1071931485487300616) (lf 15638257863) (lf 15638257863))) (node (node (lf 87420906365067) (lf 107212987924510) (lf 87420906365067) (lf 87420906365067)) (node (lf 34637904994343) (lf 109959484866588) (lf 34637904994343) (lf 34637904994343)) (node (lf 44535523156041) (lf 9372062992111659581512) (lf 44535523156041) (lf 44535523156041)) (node (lf 9224480056519836713138) (lf 6567779561946705330196) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 117110136283269) (lf 116559172304980) (lf 117110136283269) (lf 117110136283269)) (node (lf 29140480991253) (lf 9371873817837565493278) (lf 29140480991253) (lf 29140480991253)) (node (lf 1826967) (lf 122608164110348) (lf 1826967) (lf 1826967)) (node (lf 8523800687) (lf 7674647265562168016932) (lf 8523800687) (lf 8523800687))) (node (node (lf 86441664369572064459407374) (lf 9371765723749927010320) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1126003273486385306) (lf 1008898683830009896) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 794719) (lf 14965784632) (lf 794719) (lf 794719)) (node (lf 3391797) (lf 114361826410558) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13745036271623) (lf 3539327) (lf 13745036271623) (lf 13745036271623)) (node (lf 97318121824393) (lf 8265096191712208519192) (lf 97318121824393) (lf 97318121824393)) (node (lf 15772262603) (lf 927841587118587958) (lf 15772262603) (lf 15772262603)) (node (lf 128108474212521) (lf 720657313635139596) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1187857) (lf 95668451377198) (lf 1187857) (lf 1187857)) (node (lf 91277957943850287122169870) (lf 6420223629252828135454) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 123709085556937) (lf 9150539936938691559502) (lf 123709085556937) (lf 123709085556937)) (node (lf 1117027414004498612) (lf 1062952876085444628) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 10671546515) (lf 17047249022) (lf 10671546515) (lf 10671546515)) (node (lf 134702859460773) (lf 6862972514117985091624) (lf 134702859460773) (lf 134702859460773)) (node (lf 15101272277) (lf 122605076463630) (lf 15101272277) (lf 15101272277)) (node (lf 3252619) (lf 792724798043455526) (lf 3252619) (lf 3252619))) (node (node (lf 15100813457) (lf 136349106503696) (lf 15100813457) (lf 15100813457)) (node (lf 12685025441) (lf 100067235512366) (lf 12685025441) (lf 12685025441)) (node (lf 1013431976446263456) (lf 1062977070374420584) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3293509)))) (node (node (node (node (lf 1597573) (lf 3408215) (lf 1597573) (lf 1597573)) (node (lf 15369412773) (lf 6420223625954293252120) (lf 15369412773) (lf 15369412773)) (node (lf 125908377182341) (lf 1008901982364893230) (lf 125908377182341) (lf 125908377182341)) (node (lf 8929278100447367282850) (lf 1044923083607834632) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1138699) (lf 954870333587488792) (lf 1138699) (lf 1138699)) (node (lf 11879669925) (lf 1144001175226662940) (lf 11879669925) (lf 11879669925)) (node (lf 130306960629957) (lf 9371864826031473524794) (lf 130306960629957) (lf 130306960629957)) (node (lf 68726792429645) (lf 882808890453426188) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 97316511015049) (lf 12215148598) (lf 97316511015049) (lf 97316511015049)) (node (lf 1369121227842846736) (lf 7822230222052832739358) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 102762974726248130400632852) (lf 1144037459111149664) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 66528440295481) (lf 10737926200) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 7969714099905612644488) (lf 6198817656675055681552) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 135252212596902) (lf 100066832859176) (lf 135252212596902) (lf 135252212596902)) (node (lf 1810635) (lf 116011094556710) (lf 1810635) (lf 1810635)) (node (lf 3391773) (lf 1062952877561839658) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4630618117) (lf 3342691) (lf 4630618117) (lf 4630618117)) (node (lf 8486322024707362447522) (lf 6715425574329711493144) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 40136939708425) (lf 9371846808334429126708) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906676933) (lf 846770197561163784) (lf 15906676933) (lf 15906676933))) (node (node (lf 42333143965709) (lf 1335324) (lf 42333143965709) (lf 42333143965709)) (node (lf 15906349197) (lf 98964368424988) (lf 15906349197) (lf 15906349197)) (node (lf 100949364644900102929432590) (lf 9371864833728054919240) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 140203773255855) (lf 103363622977550) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 10403094675) (lf 109964250021960) (lf 10403094675) (lf 10403094675)) (node (lf 102816619585683) (lf 9150422816960100646942) (lf 102816619585683) (lf 102816619585683)) (node (lf 581655) (lf 950373879711924232) (lf 581655) (lf 581655)) (node (lf 8389615675) (lf 747687702258040868) (lf 8389615675) (lf 8389615675))) (node (node (lf 837756402512576650) (lf 9371702673355143708688) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1531963) (lf 918826691282436136) (lf 1531963) (lf 1531963)) (node (lf 8389402717) (lf 1099000916034355242) (lf 8389402717) (lf 8389402717)) (node (lf 3162407) (lf 1071954575231533106) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2617319431) (lf 3219847) (lf 2617319431) (lf 2617319431)) (node (lf 26940786647049) (lf 837753101896597528) (lf 26940786647049) (lf 26940786647049)) (node (lf 119311039013001) (lf 139650057355316) (lf 119311039013001) (lf 119311039013001)) (node (lf 16040911015) (lf 1044938476770623496) (lf 16040911015) (lf 16040911015))) (node (node (lf 113811198713999) (lf 1008898686447255592) (lf 113811198713999) (lf 113811198713999)) (node (lf 61027123601455) (lf 1144026463994478620) (lf 61027123601455) (lf 61027123601455)) (node (lf 44535523123217) (lf 116561923440716) (lf 44535523123217) (lf 44535523123217)) (node (lf 66528305913909) (lf 9002749779680795328532) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 954862087049461892) (lf 15033983072) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 64325255864357) (lf 954849990743326750) (lf 64325255864357) (lf 64325255864357)) (node (lf 9076798002143725928598) (lf 1004410478438940684) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 140204578889967) (lf 1044925280483213348) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 999887088878043278) (lf 837748703850086416) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 12685107381) (lf 139649252048936) (lf 12685107381) (lf 12685107381)) (node (lf 1843423) (lf 14966816830) (lf 1843423) (lf 1843423)) (node (lf 3408183) (lf 134153036005438) (lf 3408183) (lf 3408183)))) (node (node (node (lf 40134926016521) (lf 819744752043212816) (lf 40134926016521) (lf 40134926016521)) (node (lf 128104447385737) (lf 123155503644696) (lf 128104447385737) (lf 128104447385737)) (node (lf 44535388921869) (lf 954863184882860086) (lf 44535388921869) (lf 44535388921869)) (node (lf 1049465172316979368) (lf 87970325970956) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 26939175854089) (lf 918841538447507508) (lf 26939175854089) (lf 26939175854089)) (node (lf 131403519221931) (lf 7527028273677414498334) (lf 131403519221931) (lf 131403519221931)) (node (lf 8265082710607389065360) (lf 13825441870) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2023543) (lf 9002947938064399990804) (lf 2023543) (lf 2023543))) (node (node (lf 12282159239) (lf 6641512492847125954576) (lf 12282159239) (lf 12282159239)) (node (lf 1098981675319574692) (lf 95668786282536) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 15101272265) (lf 1071979316391034894) (lf 15101272265) (lf 15101272265)) (node (lf 3350935) (lf 103365233541158) (lf 3350935) (lf 3350935))) (node (node (lf 352291) (lf 9372062961325334003728) (lf 352291) (lf 352291)) (node (lf 12617908384) (lf 102266258800686) (lf 12617908384) (lf 12617908384)) (node (lf 876647) (lf 5460866824533992112136) (lf 876647) (lf 876647)) (lf 3424585)))) (node (node (node (node (lf 1597575) (lf 3539287) (lf 1597575) (lf 1597575)) (node (lf 30239724216359) (lf 7527028270378879615000) (lf 30239724216359) (lf 30239724216359)) (node (lf 8412670170696942895236) (lf 139649654702126) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047258149) (lf 738665109437841416) (lf 7047258149) (lf 7047258149))) (node (node (lf 2885804043) (lf 13087473688) (lf 2885804043) (lf 2885804043)) (node (lf 12684976293) (lf 1008898681950502940) (lf 12684976293) (lf 12684976293)) (node (lf 8707800064226900869260) (lf 9150539925943575281722) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906676941) (lf 1098981672567603212) (lf 15906676941) (lf 15906676941))) (node (node (lf 97316510998665) (lf 107214598537270) (lf 97316510998665) (lf 97316510998665)) (node (lf 11879702673) (lf 810734802667208734) (lf 11879702673) (lf 11879702673)) (node (lf 9003002018649834406084) (lf 1144050653250683000) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8121032761) (lf 129754989854828) (lf 8121032761) (lf 8121032761))) (node (node (lf 972865490711117960) (lf 711647914283483152) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 1107986125593821334) (lf 7600896320263237877800) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 2056415) (lf 1044926379995062310) (lf 2056415) (lf 2056415)) (node (lf 3522845) (lf 801737494453698608) (lf 3522845) (lf 3522845)))) (node (node (node (lf 10000343173) (lf 3309933) (lf 10000343173) (lf 10000343173)) (node (lf 1384489) (lf 98966247473176) (lf 1384489) (lf 1384489)) (node (lf 99135164195684672269221896) (lf 9371864822732938641460) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15369543845) (lf 7674638242969750470664) (lf 15369543845) (lf 15369543845))) (node (node (lf 9731940485) (lf 819744752982736926) (lf 9731940485) (lf 9731940485)) (node (lf 1062952877965000844) (lf 12214255644) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 131405666967695) (lf 116561655005256) (lf 131405666967695) (lf 131405666967695)) (node (lf 1144045712696787118) (lf 1098981672701820942) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 29139004497941) (lf 13691805772) (lf 29139004497941) (lf 29139004497941)) (node (lf 8929061901273753084066) (lf 9150485867354883948574) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1777863) (lf 1099000913752653832) (lf 1777863) (lf 1777863)) (node (lf 17114816699) (lf 6567833613938326896676) (lf 17114816699) (lf 17114816699))) (node (node (lf 1279072873654468620) (lf 783705508321542160) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 11585104751532957843482) (lf 927833890537193512) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 6241820701) (lf 116010288398384) (lf 6241820701) (lf 6241820701)) (node (lf 3195179) (lf 114361826410552) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13355786375) (lf 3441021) (lf 13355786375) (lf 13355786375)) (node (lf 57727112224777) (lf 109961363914776) (lf 57727112224777) (lf 57727112224777)) (node (lf 8560226109437932765320) (lf 7527109351664846848054) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 66527500509225) (lf 936823494652968968) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 113810124955783) (lf 92369916493864) (lf 113810124955783) (lf 113810124955783)) (node (lf 61026049810471) (lf 14227767324) (lf 61026049810471) (lf 61026049810471)) (node (lf 53331750395921) (lf 1008918475039309900) (lf 53331750395921) (lf 53331750395921)) (node (lf 136905641320661) (lf 9002803822876323872788) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 2080579607) (lf 1117015865977405536) (lf 2080579607) (lf 2080579607)) (node (lf 11363716797751741530132) (lf 9371954882630858309662) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 8120901717) (lf 122606285078542) (lf 8120901717) (lf 8120901717)) (node (lf 140204243271902) (lf 1044938478649671716) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 10805829785) (lf 918813497142902800) (lf 10805829785) (lf 10805829785)) (node (lf 69823216705591) (lf 6715425586424339398702) (lf 69823216705591) (lf 69823216705591)) (node (lf 1843297) (lf 129756533588076) (lf 1843297) (lf 1843297)) (node (lf 3359035) (lf 1062963873886077008) (lf 3359035) (lf 3359035)))) (node (node (node (lf 92919001325703) (lf 1008913528579162128) (lf 92919001325703) (lf 92919001325703)) (node (lf 1044931881915957384) (lf 136349643374616) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 44535388872717) (lf 1008906380411404342) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449976939) (lf 1071944681640542220) (lf 7449976939) (lf 7449976939))) (node (node (lf 44531361882121) (lf 13087703092) (lf 44531361882121) (lf 44531361882121)) (node (lf 96218744414351) (lf 92369580261406) (lf 96218744414351) (lf 96218744414351)) (node (lf 1008921229187940496) (lf 123159530176596) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16712130803) (lf 1044925284241702948) (lf 16712130803) (lf 16712130803))) (node (node (lf 31337759285257) (lf 9150269686876188377104) (lf 31337759285257) (lf 31337759285257)) (node (lf 34638441930803) (lf 7379508369780556333096) (lf 34638441930803) (lf 34638441930803)) (node (lf 14564270233) (lf 122606687879206) (lf 14564270233) (lf 14564270233)) (node (lf 3293453) (lf 103365233590310) (lf 3293453) (lf 3293453))) (node (node (lf 1400995) (lf 1116976278524887064) (lf 1400995) (lf 1400995)) (node (lf 1614019) (lf 900815591307804718) (lf 1614019) (lf 1614019)) (node (lf 1925349) (lf 846753704886501384) (lf 1925349) (lf 1925349)) (lf 3359055)))) (node (node (node (node (lf 1335443) (lf 3490139) (lf 1335443) (lf 1335443)) (node (lf 88859811120685952352403462) (lf 9150341748868272947224) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13893181639) (lf 9150404814656219037748) (lf 13893181639) (lf 13893181639)) (node (lf 7852564549) (lf 8560027915313891016712) (lf 7852564549) (lf 7852564549))) (node (node (lf 10403029131) (lf 107214597963804) (lf 10403029131) (lf 10403029131)) (node (lf 11879620749) (lf 837765192095219740) (lf 11879620749) (lf 11879620749)) (node (lf 1695823) (lf 9371954898024021098554) (lf 1695823) (lf 1695823)) (node (lf 69826438291535) (lf 87970460188686) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 114910844559501) (lf 1008913531397734458) (lf 114910844559501) (lf 114910844559501)) (node (lf 11879653521) (lf 8264961087021922041886) (lf 11879653521) (lf 11879653521)) (node (lf 9003002017000365523092) (lf 1004393985495842824) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1121531563521933528) (lf 1098986071956291652) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1946378251) (lf 6715371526736136437776) (lf 1946378251) (lf 1946378251)) (node (lf 31339772715033) (lf 9150422822457658785832) (lf 31339772715033) (lf 31339772715033)) (node (lf 1728667) (lf 122606955462698) (lf 1728667) (lf 1728667)) (node (lf 3473695) (lf 1071953475719905328) (lf 3473695) (lf 3473695)))) (node (node (node (lf 11074117765) (lf 3244399) (lf 11074117765) (lf 11074117765)) (node (lf 57727112241189) (lf 7822239225953552613400) (lf 57727112241189) (lf 57727112241189)) (node (lf 128106595147973) (lf 954862085371232308) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449927751) (lf 103363220275208) (lf 7449927751) (lf 7449927751))) (node (node (lf 25840603766799) (lf 1008913529518686238) (lf 25840603766799) (lf 25840603766799)) (node (lf 26941189349415) (lf 12482723868) (lf 26941189349415) (lf 26941189349415)) (node (lf 8781650092566125297806) (lf 136352864600136) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16577896691) (lf 87970862841876) (lf 16577896691) (lf 16577896691))) (node (node (lf 83418980840614172431630340) (lf 1008922877850550356) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1482805) (lf 9371864810638310735902) (lf 1482805) (lf 1482805)) (node (lf 2023635) (lf 122606285062156) (lf 2023635) (lf 2023635)) (node (lf 8389615725) (lf 8560081973902582349860) (lf 8389615725) (lf 8389615725))) (node (node (lf 10551960965571011592206) (lf 810727106085814288) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 138001394393267) (lf 954855488301465640) (lf 138001394393267) (lf 138001394393267)) (node (lf 15101305045) (lf 122608164421682) (lf 15101305045) (lf 15101305045)) (node (lf 3178801) (lf 134153036005432) (lf 3178801) (lf 3178801)))) (node (node (node (lf 11208417415) (lf 3408255) (lf 11208417415) (lf 11208417415)) (node (lf 57728185999369) (lf 9371864807339775852568) (lf 57728185999369) (lf 57728185999369)) (node (lf 1663051) (lf 900819989354315830) (lf 1663051) (lf 1663051)) (node (lf 136904835915945) (lf 8781587002582412951560) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 7600842263877932630150) (lf 1008901984982138926) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 34637770711055) (lf 16643981340) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912858316945) (lf 1117004866096398412) (lf 114912858316945) (lf 114912858316945)) (node (lf 136905641205941) (lf 9002812830075578630164) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10268893331) (lf 16644595832) (lf 10268893331) (lf 10268893331)) (node (lf 99517816152213) (lf 1116979577328959518) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510288921) (lf 122605076414478) (lf 6510288921) (lf 6510288921)) (node (lf 8523817057) (lf 1071946878650138660) (lf 8523817057) (lf 8523817057))) (node (node (lf 15100813471) (lf 116557896908816) (lf 15100813471) (lf 15100813471)) (node (lf 34638307647519) (lf 9371756733043346669614) (lf 34638307647519) (lf 34638307647519)) (node (lf 1013431976714764496) (lf 129757338239038) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3350935) (lf 1071986466303623276) (lf 3350935) (lf 3350935)))) (node (node (node (lf 110512261177481) (lf 107212584484888) (lf 110512261177481) (lf 110512261177481)) (node (lf 10994736881380318601250) (lf 9372062965723380514840) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 100344237589254090412032012) (lf 139650191573046) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16846266603) (lf 7231871351402665394188) (lf 16846266603) (lf 16846266603))) (node (node (lf 10035389090457605750796) (lf 1144021519816441908) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 792729753094504590) (lf 6862972508620426952734) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 1745107) (lf 14228095060) (lf 1745107) (lf 1745107)) (node (lf 17114783987) (lf 1044926383753330726) (lf 17114783987) (lf 17114783987))) (node (node (lf 84628054252196339615170568) (lf 783705503086903312) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 93694038668630720082395158) (lf 98967321215016) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 761883) (lf 14966587448) (lf 761883) (lf 761883)) (node (lf 3522833) (lf 1071960076548161574) (lf 3522833) (lf 3522833))) (node (node (lf 10773348927599102173218) (lf 6641539518842936737816) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 46734412161093) (lf 927837189072076846) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925351) (lf 639585917635510280) (lf 1925351) (lf 1925351)) (lf 3539279))))))
set_option maxRecDepth 524288 in
private def p28653 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ebe3b28e311c061ebc16c8e568f5f393410dc765043638c2394c765206238c22f4c05105aa07ac3d7821d0bd217bc0ff87290fc91ebe0f587af0f62213442787a50f6e07fc2f587e4a063395c1698e4d043700ac70e81eb054a0a8c72e821b1bf5211632186b2907304c41b190328fcf07ac30b871703fe0eb43d3884f0fa91f9604b82d505011f8e38a83ac8eef16fc28d47678dfa15d433487248ecb0a447264729893a1e92390c8230fcd086e33c80930436127414046d58f4e1f9418644198056387401280330062396470385150262053a10dc0930056387401681eb0f4a086c14085eb0cf23f9472e8e4d054a211210dc7b90ece1f1420c8e2b0f6e1d943d887a5005638740168e57005638740f586d51fca17a410d837b1c851b560158e1d0bdb08ec721443f8ad2153a20cc7e30f4a00ac70e802d1cae106472d86490bda38f421f833f0daa3f943908e590eee39743948e59046e1b0441c48459c6e093472148398c4a0fd4337842b0806141c375477787ea00ac70e87a5005a3f9411b88330fc619e423d87770802398421587838c4e19ba390c33f005638743908e611c860d3470381310ec7011428a814e8e4300ac3908e1c8e533984390c34f1c851b5619f802b1c3a184431086231cc2396436086eb0a2a390c1a68e06887f19240fa802b1c3a07ac6978d31040a07f430886210c4608dc7308e590cda19bc38d843f0716017c11945ed8f4a00ac70e802d03d60ec424782050bda0c9435ec3771c85123e0158e1d09130d0472144198f4a00ac70e802d0c2e3f9412a8e4286cf018411942ab808a4072015ce4d06ce00ac8208e3103de08dc81c8e3705560aa472e8dfb0cf2024c41c4367a08238c481c904886b31c8429c8728835b06b40d58022864f19ec72f41f1891e12242d3402b8056393209fc3f7083104a6030854e8167190c337403f8c8619b2015c2a91bf640c41b28e0700560d6471e812906ce398435e81f11c8600fc14b82ab041a083c71880b31cba19e4049861905021ed43dc87630ece1e0c41988450f8a0c9c821846d08f639641fb84190a0e1b541d1813ea0871a4472e503186ce398441b8e590c3e40c43188e5d055237ec14b8e31016619ce33c81ef012611ec339503186ce398441b8e590c3e0fd40f98213052e0aa41558025008638c40598dfb1cba381c0f780930cf211ec2848281080a1ed442687e286cf41041b3483580b608c23f2c84f0f811dce72f8e03014a1ae22ffc22d045e00442ff828c8ed7192472d43679c9a38c48298e5d0cf202cc0f78367055220dc6fd8e59012611ec30d8673a0620a02059ce31207238dc33982c30166016c70140b39c6240e471b81f3057a19cc16282310c9e397a01fd047007e398482980b2807f0cfc82381f30fca084c0218e07007e37ec01288371cb20fd482190390c3e393414b82ab209638c472e876b012611ec140849d0ee51f9682890470c62410471890391cba18d4730876b042218442fa833f106e39641fa904303e600bc049847b0d2220cc41a87630ece1ed43f28281080a0af433985070a1208c47038013029d411e82390531cb9411e8208e31208640e433c8e4d055237ec049904b05021ed43b187bf208d20e682682808edf1dbc41c5055909a1eba821c1ef2085414e1558e4ca0a337ec1548e4c906f07cc023863704251dde30c83f5005e11ec20286d30d251dae3b58e5c8167397419f81f30c6a084c012803f008e010c6fd8e591c0e02cc3b5c679208502ce72e861b08f60fd43488835106e1d9c3b587e50eee101409e80b30126410a417c7670f6517ce3dd85f30ede20ba02ec3f900ba12e4326842887770eec718504f8cf209fa826c7b50ec61efc186504b9c62412671b82c11cad411e11b9039061a38da115c60f004608ac30780230e0e41160b78394a08738c4820c2971c9940fe049827ca07b213c3db503b87ee011c31b8416893b21343da4497893a163c24b5039853a393281bc775206b211c3f250338d820cea3d4c8470f510eee1dd8e4c8ee71dcc3f180b3027a1012818c6910f6a2134419502f8ef240b642e879881c714cc3ce884b10210386070801101c540ae816902b13aa131c4ed502d93a632b42658cb293c326f44f086d313d940ae26a84cf199540a64de8a3900da30aa388c7112051013e027863d043940a63a08d10a04f09dc139862b0cd54096327867d0d7519ce7158e37057e38c2338c6730bea19c270fc2450472387a811c5cf0ae2178a224c5cf09ba119425e443f889210fc2a750218d0e1ad26a5cd4b1a9a153a80fc3c908bb1cec39c860e88af117429b8456a03b0fdc28a86330831406e34286830b4d406642a8802814f069c05350178b6e143480ac1b3202720144258790a02316c40d985d9201f1e3c42a8826a01b118423f500b8ade173c27090050b1e177a804c1450325401e2e8841f08ca136c25e5005883e400e2e784e10979400639b87549fff173c27385c10bbd1b1639b86c506753ff67108e33049238e235cc68705191ade35c85ff0d6d3fee0c08ff98f3221743c248658af206521e1c7a1105621920cbc1a1076906360cb853b03190f061e185a507813fde0b381a503a53fd617e82349fe7189c3354ff1835207327f7c32307053fb619183569fd705740e04fe98b5a135c23f4fe782620ce27f2c1eb0401) (q (ReplayFast.packedGroup 6 0x17340ab81c08fc3212c3f747978fc21e5a85ac6fd0e4d42ce39883d720c139ce0578e728437175410d450d89f21432858c0af036d42be09b85b70d9e2d8a856c5b7215704e45b150a9883a10ea841c5bb21051f562db87d4a14f15e439150a5827a1f52851c6f90e45428609e81b4a13f1e743e883868ed300144118768a13b055c0be509b80d606027f5c5cd07c63faa192c5d30649426627c81350a1d20262e683df1fd51fde41588088eff1f843bf418390ba1fda0bcc1830a5205e284bc3e1211d161e2c3857d036942562948527070d424e27c8557027a1b3c2db850e8a2f13fc28b441989fe1062848c53b0a9a1c8a831c55920c53df67be84791cf93ff67b5825f1ff9423e10b83868f7b210c3de508d827206d2845c5bd026e416c844d03f02f941ee27c813920f5421e0a38141004542160d0905aa10702bc0d95081827a16dc36787d4871f173c192438d871a15341c7507f82ca15b40c8507d8b22164c1e2507b8d96143a715c5d51c5541e62de85650d96397a836c5cf20d938f625b80e09093164c2c58e3c80f34064424407580f201d40114489832a064401b8488a0ef068c83ac38320e70ed4838c7cf0fb321543ec506f89f20ffc28547cd90ba1f32836c5730bc541ae20e880d90ba203429950698dfe1c0c307486390c61ff642187fca0cf04e43658b62a0cb01b40c05063827205f27f7c6f3073a3fba830c323032d417e324866ea0bb1bf4391505b826e06d282cc52f02f5415e036817a9fe317547f844898baa122402981d0891317547218489034a008a829c55b09b21762828c32107211dde27f87768f471f843d1504f8b8213a42f047d190961f42826c8290f13212c3c447538ba607342d287529caf056c1ea904c8f33395c3cc504d8abe171c0d1808d0381412e39a87330c1d1d662e987370eb1146e27f85c30a35412627f851a8a2f101c28b504789fe145a821c1a1036941060da903f8f1e1e1a81cc19b02ae1dcc0e0408d9ff205f2045c08b000e0232818c6430c4a19ba354c6a90d5a183a80ec06d086d406e36c86df0c1d397e09c87d589f21f5272ec3290781396619483c49caf21744124e438baa38f60b681cc8f6b15e43da4e1d8b9e3872063c1a7018e072a5b1c55909f22d8a42dc85d10b538de07481b29c630ca41c84e2b82da3fc270ec56b0b7e178a703c1a30e5e17340ae832307aa0ed43ec88550f360702429c85510a5380e18b83f09bf710f4401c80310aa1fb2697c32307691ede2bc87b6900b212c4024b638a1e05f4423c80310aa1e1a41fc737107b1be441cc5d30ea520be40188550f351f5628787c5900a212c3c881b48f6f075c0b081908f6b05940c847b389fe1b7480d860e8f4320ac3d0478f90aa1e3a3d8c1650f5f1c141c84773836a1b563cc885d0f191af637c85f18dc217be2b587228bdb107421b448f8abe1762244c1a70399080601982008833170c2038518877b11a480243678ca619442a743278d0e1aca192c73704371c143a9420383ea194c1b3402b850a086c71b82bd00563874721824d0daa080a142c1f1091e38f213ec6330a2a1bb210fc6250cd9086e10d8e57057a07c471e802b1c3a07ac2f782851c560df41928e5f05de0bd47188e030762014404b821f0f62213c3db827c864b19ec33b8e31052a3972142c2eb05e60c9c718421b9cae07c471e821b0d7a395c15e81f11c7a00ac70e81eb064a397c17782f305ea38c47158e030762014404b82850f72211c3d985ed04310c962f88e57057a07c471e802b1c3a07ac3208e2b05d60bc47188e030762025c14287b9108e1f1424483248437106472e83bd0436397a1dece57057a07c471e802b1c3a07ac17782f305ea38c47158e030ee60df402887b9105e087a10dc4191cba395c15e81f11c7a00ac70e81eb077a213c3db87731c620bb41758e031c5601441be821b043d1dce0f583b1209d0ef672b82bd077910661528e4c877b20f41ddc74b0d45086e3d9874b108e20fc3514203805638740f581fd03fe00940198031005a18743108e591c0e37ec72e8e61092240720f8ce5703e20af41de41f19c86086c71b81f10f5e00ac70e824d077638c41608202877f0f445b143bb87760ef60f887af1c8600ac70e821b1c6e0934101c6d504050eee0f8821b1c6e07e416782cd0ee507c61dd8e4d1cae086c71b82c1005638741d781eb077e0ef40f887b5040507c610d8e3700563874721824d03d60cfc1a6834f1c0e398420c81f104021ed63d2884d0f6a40fc8278dfb055e39720f8c02b1c3a34bc69881f084073934721802b1c3a086c71b824d04061f523f2c5750a9d1f8e2bc819283e3188c30e8e591cba01140f8901c8fab00ac70e81eb03fe07f431084191cc1080e0158e1d03d60d741ad8e611c0e188401882028f5f390c0158e1d069a0d3c7038e610ed707e441c47298c661b9a1d6c67d05710a0e33d82dd012e0a0210dce4d04361ca471587af00b60bc41d682831c991d96178864904d220d21d6ce4303f200ac70e823704aa1dac11842838eca38c41518dfb012600ac70e802d054a397433c861d0e5238ac3d782f11c8607e40f582010f4a1e9c426884f0f6a1f5414183af1cae0f4c16d8e5f0c9e20d41348e5b0fca0eb48198e61069e1f8a1d6ce43067e0d741d687151cc11f96721802b1c3a04c4703834d0fcd) (ReplayFast.packedGroup 6 0x467e88484aea33b0e6c5b1519b8b1e177a8ccc78902f5465e1cd817ca1370eac84d51958f9a1e12866c0552199464e1fd85a6a3232074002518f80de04028c0c3e5230146362d585d8a3171abc3ab5189a05a44b28c3c6fd21461c9c41c87570dbe190c8254225844208941c6832f0045461641c875721461c9c39a87330c86189c307518387be460605f81c4a2ff14ec29c8e30a2fb0f640e14315862a088413a46678cc2199c307517b8e0a1aac8b8512b818244ac25651798cd21c9a8bbc585090545d606080fca2e703040df5171a09620e2891c1a3224545be3f487aca2db01ac2d7848ea2d71aac353860ea2d30ffc09e883a8e3304f438c4feb83363faa8b3c19b03814596214854ea1d716cc80690eb0a1539c61ff8e70a2c71cbc40a51618da604f4774515f8f1a40b40c1912fa25e06fa8aec6271fe6456e30086e6a2b3155c85c5157883e12ea8aac19b0369454e2308814a2a30104209514f8a9a06428a6c5a30931452e20e90d8a293074c06880d500450a0602d8280a28f1e642ec514580fa06328a1c6f90ea1450603e81948ccb1994307513f82a606fa89ec637027d44ee26b85d8a27315340ca513782c20652899d1330a1d44d62869133a03244c641385d8a25f14bc255512d87aa068c86b512b8b0a06fa72fc5671cbd44a602a8274a24f170481151258a92130a883c0af220d37ee1ff85b31bf61432891c3dd0fdd44860ab80c102f6447e3c4884ca23b15340e6511b883a030488d884ca1bb4374287511b8fc210ea82cc13b21ba445a284c43d0876142482c51198ade178a88bc5b502761b4c28747af82da1eba87ec5630d92147c1fe843d21fa10da88ac7050ea1444e24187f50f2544460298084a21f0214886c0130291442e39b8838a2131ff43cf50998d924262829d05308b1441e2dd878f0fe606cc2c2847e908f211c0bc446788ce183a363c701065a1b1a03dc07b08161152882c1a903a5440e01b8084a20300640a450ff887a200e401850a909b1e743fd884ca1fb14bc38a8180a1f7107c25e50f982b60e8c0c050f78076104a87ace1f010943ce3168724a1e3119c2d3484f82de213a877c5710bbd43b60ab819b037d413636a81be90c701fc2ba8669209912a643184a8a1d71fd440347198b660ffc38c850ca1d3059c01150e78c661052376c6c90d1a1d0a374c6ed0bf21ba2872c5710bcd438e2c284aaa1c31c1441c50df8aca04e483d90dd908e05ea822c221072908961129044a1b716fc2b385dea1b3118425450d18b624352852c3290719425e8239049028e105282dc66906b1414e2a48726a07308841c650178aea19a422c85490e4940462e085de88af19a422b4ff5883e114a72fc5bf0bc5123e1cf848e9c3f00dc01d851890bb05bc02bc0570a9d21562069046909f05a401147b38dae1eca426c5c921a1212e2db90a49087173481c48418b6e397a3f3c2550fcd20ee27c90169063171c808482b8dea425a411c5bd20b50eee31d83ba9043171c82942018c4608022ffc1f70bfd207e1218e1e809f092c02742198ada40220e1c5cd038507b60f68218850307d47fa421d83da08720f7c1ef050109fe0f7827e88030fd4200440387ea100a202c3f5080907fe0f581fe840b07ac10244ab8b9212aa287c4f90a1d142e27c850a8a2313e428841c78b9a071a0dfc5cd037d07162e681c48e9b172c3a644af8b9212ba254c5c9095112b62e484ac83fb07ac0fe48179056205a3c0c82b0f011e5641587948f4f213c3d347f590861fd23bec8430ef9203e425880e8f93212c3e4481390aa204a3f9c8550fe51f1e42a87c6902b217440a412b90ba04aa3ebc85d0fad1f7e3ef8840903b1f7c41847e98fbe1fa23b8c8230ee1206e426883a8b1320842c44819903a162240bc81f0b11205640c85889027206c2c44533902614ca408c8170a65203e40885328f032054299476d901e14ca095c781025500163b68004a1af05740e0c5cd038143562af85d98b8e176228bc5690b86145a869c1610399413e2e7904ea16b15e485a428383de0a0a41ac1f5106940ce0fc9032a003174c80046c583f21b1235cc1f70d71084e0f9821288230fdc208441787ee105a363c5030d8d04ce2828132846707d4119423583ea08d22f2c5cf0bc9178e2e785e28bc3173c2f045df8b9e177a118c1f5046108be0fa822e845b07d4116451f89fe147a28cc4ff0a31147627f851c88d70fec235441387ee104a20ac3f7082912f62e884bc8bcf173c2f3442987f210a2146c1f7051912fe2e884be8977174425d44c18ba21302261c5d109851d462e987508eab174c3aa433b83f20cea19ec1f906790ce60fc8338866b07e419a433783f20cda7f3c1f91fcd21960b2886483a317540e841cb8baa072a0e6c5d50399073e2ea81ce8eaf174c3ab50c18ade43023b2c1f50ec93ffe2b78ffe9fef17547fb41d38baa074a210c4210a9d43460df85850955413620f84e308b5123e0ad855f0b8e0604826848ea19f119424c50cd806a020a1c3c15b070d432e2e8841f0a9d43261a883531e95431e3ec879a818f175406350c58886153a861c16d072143062e785c109ce178285fc5bd208542e636990b8a17b05940c94719900610d203cc0790e3141ee2b285bd20f542ee22b84550c4e191c33650b98b7a429285bd04102f141fe0a2907e8fdf))) (q (q (ReplayFast.packedGroup 6 0x1df441280fd00ca0cac5e088cd0abe402451048cd8ba6173c5e485d1177213441e4c5d90b5e2f52195c553231902d615482070b32165c2e980b5078e2e8a05ac2a9040e16642cb85450b9e14d405a8b9b07920d845e3875b0e462f1205ac0e70552081c10681f30ba216642cb85450b9e151c5db82c107c60f1c5b38b97119a2e1c2688391072a0cac1138023013a02d42798d68976f2edc3ae8ba0976f17442cc85970b1614d41e4832906be0d84824875d176e2e4c5df84d102ba154c8c6879903892ece103928a86174a24103830b17664a2e2ea85cf15ea174c9458afc976717442e985cf01822ecc5dc4b698ba2175457380c116d14a2e3ae8afa97672ecc3ae8bb686170aa4156809705860c2c33c8dd8935b1d744d652898552368281ec05301b9269e2e885cf134e268c26489a09b03150c2a285470a6a352a185d03d061534fe69f82a91b014a1e3278834a50b17442ea80a500b60392941c5d10ba617545e78af7176a0f943508de0a50315e439351e7869a3d726decdb91b3a0b6c6de4381827a479a1bfc3810a620dfa93fc06100b612f281ed03d03dd49f61cd91bea4f715cc0f1904ea4f3107426684aa926324cc4988022a4ef15cc0f28190a40f076c9034fa58d820ce27a3cf471dc63d341a38fa4a4eb07241f85245806a04149225273a4e632b42668cca9e6f0d341a18f369e8f49d476e834d1e8d49d61a083431d9949ce26484d3196549c633e8698a4df10342494417889618a401d8416a4d715e40a2851b24d614728bac4cb22e949b62879013210543ce31290f2814704bc0518022a4d71bf40b287250326494601d86290896105250fd25107320e6c50f525194720e7c5c04eff842e0f847b84ef7874e0e741d48a129c430c4c1f54e139226225c1d189451226225c85588b09c23384c128824504ba3842709ce1304ae08fc7104e13a4a2384a707ce0f1dfe08f477b5269897a1ad2933c37302620cf2932c1890105498e18c83eaa4c3241c48e912d117944ce2a9913287df0c741f7525f8efe20b292ec1d70399496e17c822e82a3154c0a84103815e040a92cc31d07d5495e26e85dea4ab30941ea8b14a4a7403c0db50898aba0ea40ab9088a2631e3c898525184963c9a927c3d3042e3bf290fc399042e3be27f7cf0f06823bd27d3c5b1231245527a4cb15243e2c8a7a0cc4519360c8c63a428183463fbc1ea82809d8f056c3e7c55f21110d4e1a987cf1e920d4476347cf869e0d3476f43539f4e3b641a98f408aff155c84043b38d9e01e2140c7cf0fb20eca0ddc64f050106c60d8857f037549364ba84d714b1492e256857b0bb149263aa87570e06412a923c041248b027405d5243814202ea920c043008e146291fc6030c121ad2306c5fd001a18340a486e7209148f611a87030c9e1d4291dc4cd21a116063cf87fd0f3a1734060841d101e160425552398aca05f291bc62d0dcd48d68239049008a0522919c5910b260f1a624c75b189148c627a84f3083315a420c522f87c212a2916c03d00821462254c6a1083a1184254874ca45741a43ab481d813a037a32dc65b103a1eb2914c1db07dd489e0d481cea44b14ec2a58458a44720a48685221a18e0ed20b3c1a502ce073290fc323165d48768b78400a437068c39792008fa70f540ae8fef03461f4c3d081c6a433154c2d8879b205a1e3c80c88250366143423b85d8a42f424c09e91e2a11304dc2d890892109485625b84f2a42700d405d52119fde47a48964b6382762d8a907c287078148362d08754a41706ac19c520982b6055c58551c782b6471a874c16b21d1481e06581ce89d317042745205815e399a901cc810da6307a046c1390ab2066c046520186460f548398feea3ff13942f2506b82ba41aa8fed11d0bc647ee29c853b0ea547e6661875b198147de8fb89eaa23b164c2c8911d107147de3ad89e8a3eb1a6c3a851f38ade13ac2f340798aae01e428750ab8b6e056c85551f183361fba274c4e90bc947be2b2806d21f147b606c81cea3d72c5c3ad8b18985f30b43ad8c2e9fdf05747f747818fa610743c0519d827646728f4c7a10fa5467e8cf81c6a3cf1b4c7754fef87aa3fba5b1c5b516c502360ae808d21ad448620e91208f971f2c1ab51e58b2220e28f1c7cb1fd9478629d85e2a3bf477c655875f1939477e3ad8761193d47768ed83d707c62bfa8edc3df07a60f8459951d987aa3c2a8e9c55d23a5475e0ab808d0fdd4756022813ea24301b489051d38aae15945334441889a11042a746458c8e19142a751d18b56143a52ad1cf19f215742b2856114a9473e2a985590aaa295267cca6b0abe33e28e6c75f189d472e1ff850ca3931b3c4df51c782ae2c8a8cec5b52339471614383c6a3870c6415d47f78516183a3e5c7f70f95470636786cd14d946fe0ad907186460f5c37a90b320e20e0a81ed03d0f8146f60d091bb8b7a06da8dcc39b2115465e09b9196a36f0f2c194907ca36b41040bd51b38f2a1f720a8c799231905360a8800b02993f9626b80af10611da63b487ab1fc946760ad86d3233946c63cb90bea35f192411a51ad8ae2417271bc1570336156409c85b721ba143c400880b205a1e5c71b81bea35720543c6504d81824132417c1c1105e143a8d4c6c92145469e3c781b4a34b3fe47f55189a3121e328d1c7e900094686324816f0461) (ReplayFast.packedGroup 6 0x356204cc2c30592362a047cdad058635ba012c0251bb501ce2e885d5011d00962e885d5135e00946d48d3300e6023c6b54073935e17a40288d98804b34b42e885d500e60094047c09d021101ce2e885cf091a046427940258c2e07fc3d387c1004a0c3a028c67d0ba2174c32786b0809b000400188cd067e013414d8d531a3226bc6a8861703fe1e9482a807300a2350417c830a80a317442ea863d043a012c0288d39014a0bec07240738ba2174c2ea82bd204a35041648d39014a01ca026c00100060c1c46680b5067e0aec050804d0f4e1f0418682bd0ba217546ed8d2d061636441648d6300e7014c072404d83fe18746ec40259ac603cc6ea4001919a000c6a3802500020af416582d11ac617442ea80e1020e4a146bb4001867e00041864031817213d2012c33f119a000c6a38001060e02d415980250f4a1eac82a849d10361c843b880311ba6188c019808f009a02642188dd5091a01ca04cc1ed0ba21754200846d00e60c3c07380ef01f235a404e80dd0096016c3208d9480e717442e784ec809b01942e885430b9e14d42158455091a13cc073811d021601cc0268d56811f374c01986230d1a000404c827f080207b42e885cf061e039c155808f099e136467542ab8ba2173c24684ee811f17442ea808e84ff07b42e885cf0baa11b418780e709de09fc047cda71a6219ec14181ef1ad2023c81e427f8ba2173c26b84cb09aa32c2084c105207902666e9842b0806100427c85b303da368433d828304fe07bc04d80990b8a0c3c08484830fe2060c40a87310d4a1a8c31f84aa821317442e784d7099633aa018c025067e0104248862f082a10ac1558030804b0cfc0fe802503fd00c60f6862f0082124420a80310cf61e9424e81ef011e02ec073830e806336a408480308557185c31d865b03fd07b62e885d5057a0b1416582d11b16356c02d809d01c904262228da701f20c3a018cd21089636a2012c6210c2e188c3088025005200c46e98491082a04241558de924a234da084cd1d089635ca000c1eb0f861efc3d4849d040207f40ff8001005200c430885eb0c2e188430e8109053607b416281ee83db36946b88daf092214548ea41098f72379a001c5430a8a151c29a810903da000c1498d4a85c70144171864080070cfc46681ed0cea1e9424e81090636000c6d183c90bd2359c17a8de087930af41e4809703de19e46c082a71bbd000e15e86750f4a127482a8da10cf60a0c0f780030c820f266b382f11b250c6e19f88cd03da19d43d2849d021217442ea8d4d1b46269c6f082831366359a0f6cdb9021302d42cc859702120f1c1e28287065236d42e98295052607b418d83c907ca470c5ca43c9863617548e18aea8637174c2ea83e107be2c220f6c5d30baa07b418d91c315cd0c6e1f183c883db470c5b24109919a02d419f81091b6a0a5414986750f4a415418d8aff057a0bac1768d411a7201440f64aff8ba62bfc5c591c317452e2e5cb83e517152e5e57f85d523862bb257fcaff07b62e2e8e18aee95ff174c57f85d51613470c57e4aff87ba0f641e4d1c316e50c6e2e985d523b60c6c8ee8b0907aa2fd218dc29305d635041bd8d42821336d4466833f0ba2175408483c90cea1e9424e8da105b60a0c5778d6306360382577c5d30baa2d9c5b983dd15cd19d60f5820103fa07fc01480310c2e188430e8b8b0f720a9c6a78d191a7619d46aa43c99b420f243d281ff0c3a2bfa3dccd351aea37ac6f186758a2a105a1e4c67b057a415424e828303de358c00182f10c823642084c8cd016a0cfc2e885d30cea376c0848da90c2e07fc3d290550d6e0bd46ad82bd05e60f246c54109821202f42f482d9134e0bcc3dc82a71a811ee63dc86791b3504262e885d515de2e5c15c8d6d02120bd40704b978ba2174c1538d3905ea1ada5c5cde7054e354257fcdd9054e351a577c68d0cf2269c15e82f305ea1ee24d9c10901c119d64668ddb067e17442e98643135e1adc35882bd05e60bd433a87b91b56362c6ad861d00a207fc3d2905503da0dec6cf47b99ac6025c2f481ef1b361ee430e87a903fd26be32185d10ba619f435849ad85ba2da44cd46418c8208724d3c5d10ba61ada4d0c5d10ba617545848c01018226e24cfc5d10baa2bfc5f580c11365233605a88cc8d2b1a5430748cd87a2361a1e4c0510c7a08721afc75f1a0d0c2e2e885d30d0e193c35d4299814a1ae205ac0b505320a5c6a340b587a2351c154829f1b6a34fc18580b506be081c4cf88cd079226844d685d10b9e26bc4d384f30ba215142a385d51ad2027407080dd044e0e524d0c5d11769267e1e4899f0ba205741f181c50f3e40b43fe8825135a26845da49ad817226b24d0c9af1342269c2d684610bb2149425549af823a041c6b484c917550f262e885d3177226bc08e80b9020e0f245d8499f8ba21754578898f023a02e408383c915dd23362e8899f1716047405c810717120f262648d6886bf081c2e78bc2816b0c2c94482a9040e2ecc05a81a306be0f740e1879b0f1e0f242e78bc723762a5a1e4c75d17990d7e0d185d10ba6173c2a3853517922ee426888cd172a0f24412882d205a1dfc0e181bf01fa0ec40ab80651b7e28841af81928793174c2e78bc906562f041e4855d0abe2f4c51086e124d523362e985cf179217445dc84d10a8e14d4896879f205a)) (q (ReplayFast.packedGroup 6 0x30f25f5c3e518292f8e0f9836c97ab1b3c2874bd397a60e8c1d48c1c97a728dc1ce8a429793001c00480da97731bbc8fa4bb788c203040df910909552ece103827297633f2c7c783b11f552e5e1fc85010a9d2e2e29c914e80c7058c0314b6983f207d41c9413f88b61154314813e96c713e42d98812914f229c45480229007200c21a4b098346458a57fc16522812bc6382816520892bbe46288c7004526ce0e781d10b2647822f0c0cf0d5e13022d1c4e50bc214dc29d84bd0b46072a4d7c5b3239501460fa8050935b1b4c5b1428186460a024d1c1a3240126862dd90b0933f156482c499b82b6465a4c7c565213523c62aa8dfa91d300dc93248cd87a2498a420c5ab226520be1a891e6903f474c67c481b82ba460a3f7c3cd238901ee2b4807a8f87159487c44fd8b624552095c4fd02551a8e2e986a2822f099c08b421f8c86087a3e0c64f24b51ee62e092568f5b058492e47ab8ae2428a100c559222d07ae0f582008f53154c2d59134887f058421f430d8ace0c323d3c1df23f91e962de90668ee3059493b472183ca397a21fc1d71fe1086627f843e818f0594040821880eb07540b08195018e01d2352c46124f11a8e28083f90af21be42a746938abe156449f468b863e0fca33ac67511e21b2c47e46778c0617ec33646758d9e1b344a446738ace16fc823407f87ee0fe430185fb0ade13ac229845500fe19b2332c31d0cb70f441f946418b82178a31fc6f9250118f61fb860b0bf615b428c9047028a1b9a31cc73d0b4d1886398872d124d185e1a98ee506823b3a308c6b3098517ae4b385e98d4223922a3ce110a8e207c799824f1c5912362db848c8b8b174c28083f909db1c1427645479c2238e479f823d1ed515160d082d08a6b15ac28c44ef8af214041fc86fd09db05942a74491a1a2403c842415182a20702246c13d033620ba241c16d072911a6103831904f110562ba9178879315e485143c39f823d7c1a08fae86370c6410940c9819211a425e430fa4e21a6433f8750861b16fc28c430b8cbe1992168c55910810b3e32186830c1d0b2e2b886f923090b2647388e90c1d0b1e3a58c16857f3414155cd110eba344a14dc68b0c1d045e08b90cc84ff0154041421d8c9208ba102c1a30fdd0006039800083ff193c11941ed88a202ca046c39f011904660d090788217186c339400187a2000418383ea81f308dc6e38d890476095412980f8805b193c117400387c62fa2000c00300020cfc2e885d30216358c6da831d0d6e376c01681191b4100b62e885d30d6e376c6e2828f052a0a4c6c3802d0476364208cc2dd03d900b62e885cf023237346a186770c3a00b410287ad0ede1a4c236847909e6372208cc2370ba2173c12a82530232015411886491aa2379c01686770c3a08143d6876f0d2611b423c84f31bc904662e885cf1a3234d401686770c3a08143d6876f0d2611b423c84f31a61042e00085d10baa02f4070831d021636346d98247023107f602d822c8007000c1f5410b846e17442ea810b1aba038441a86491b7636cc12f81199a4604346bd410b846e042c08c8d6b0c9208c402a8d5f04b2346a08cc25b1abd042e11b85d10baa038441a8649021604346c1825b1afd042e08c810b1a65046612e82591b95000e08c85d10baa0c7400141ed8ba217544da8b0301822fea08cc1191b9d047633b8690823317442e9811905ca1adc6ed411987d6047408485d1063a268408c83e317c603044d84119863a26842e785d5023104762e785d5063a267c4d083dd02331d74580410b84b6097469440f981f2364a084c5990b2e3962083c055046103e6117822d0c92015469940f380aa08b205ac05501431924118408f8d422ed2000c3d124c601cc1e885990b2e00041e28329011e373a04bd25903d1023e2ea8097011e2b9c1f18b64812f174c2ea8afd012e2dca04cc08f15fa025e1ef8b94811f0f941f08aea809f1d845ea404b87861d32000c073009e0f442e885d50002012c92c80e113362da46b3404b809e17442e985d50096359c04b808f15e22bf44c786a1063a37846dc830b0592364a04bc5d1017e031492c89a2809717442ea80e1014a0c7435c804b1bc1023e2e885d5018602fc578400180e617442e985d500020c7407086b7011e2bbc04b8d5b05ca36b204bc2db05b235ba047c5d50ba203846d18d67135a3782000c07307a2000405482b7011e373c2e885d315de0b0416382cf1b1640946d6408f8ba2174c6dc8d9d15de0b4c6de90251b1901ce189804d87a20faa025c04b059e0132025c04b1b71014611880170c1d013e2e885d30d6e4a0c577404d857a0b941708d5d250a3632025c2bd05a20b2c6b392851b2500a6327823080030f44000402585b2025c0f7400381c2358a000c0030002009419f88cd005207f43d290550f4e1f0405a804b009a0af42e885d30d6e00046ed404d861e17442ea80e701de358c07082fb1bb5012e18381eb05660ac402680511bb626bc025830f01de35ac0278d5880970c3c07380f90baa174404e80dd009619f42e985cf0d6218e410e8d95091a4852028c0511bb501362e885d5057a023c04e80e501c2016c0838d77057e35e2012c00100060c1c46680b5067e17442ea804d05660ac401282bd011e027403980e51a42016c15f8d1e811f0af42e885d3011e409404c8d5b057e) (ReplayFast.packedGroup 6 0x58437c875291f3058447d81d7039a23e4051c7530a72028a47dc6a311f549762bc80a3832a06440298037014537960f98de50425496e01c92578c56084a925d24b1885493e0eb83f0a4971d84626522f96fe195c6145215a49e2e02900c6c1066d47f60d1815d07aa071a89dc5b9015e44c48de4d6386d6358a7d6d093027a10ee4058797036105d62b1852f02ea10ea024c56900913d767d68f5d06823efa18dc1f322760c6a822c6fd20894616382856b23090ba610b82e89e9f1bac29a86e68113015413180889d933ce47a782451e550d2e764834b1ea147d61b39164a3cf04dc42151e1862647761e683e89feb136c7fa51d189fe47428ead0cb0ba2474628186eaa1f3136487c4fd18de60e847e844a58a5612944094689864a1c1414686890ea1168e06685a303ba163c2c984bd0a96072a8e5c16103b207427c0c3e1042e3e0205ac57902ca21943da86fd216a41743b58271016a0e4a8e2c1a11095470e09c91d6a37706541f4805504ce08c28dcc6c51071108e1c686010e02108a8cbc16f0721464e09c8842a22f059437e8b689bab412c6ea46638cc6197482550b1830640b488b45258f3e42c43fe8525095d463600a801b01b5215636e856b10a9168e0ee85a2a307154c8e8512b8aa644aa4d7c555135d14262b18508a2fb16dc936460d803e18322c0c4cf0b0112a626384a8a2d31bd4917516382b646e238cc5550e3143fe2aa90fea2bf15548b4515b8e0a45c286ec55921b9455626c8cbea24b44943ab514f8442351a7afc6c10dd5325e3698c9697fb030405f8bfc895b03047af84aca26b44d454050f58056109c87a428589b201b4142514b8832331289ec419199144ee007860e974b0c2c13c49a5934a01b45d24ba98cba1c9a1fdc3fb07ee126a4d5c9ab00da2ea2067c6af019d44e6627875d189944d63ae8a7890570e7c415513394f21d7453d512fa00e0bd488450e399e21d746774d3388ca34ca2f0c06b0bc1146e2b5851a97c70ca41e0838d05d60faa247c071091d17861cf8180838b060c81680c1038a070c29790e28b5715742d544e389c61782064c4e301912f56280919289bf07e45f140cf819e137c23284be824b019405e81248b5716ac5ea512b8b56142a894c4d118c9277606289dca22f0304895852f095d444e036802a9ec3068c7b0510988ca136c8ab50f980da0402173c1c305ce1ef43cf45ad8b5a44ea873cd3f18b5436623080c1225d433606081bf21631e7c81687fd104a492a7c1c9cf09a2324a7b0c0bf22f9396e72d8f61047a3e0a857c3df0336435a84fc5392271426e09c850ea0cf055c833508f81524072833c3a9215d4166006801f029140f609a81b2a05f04d45c55025899a054280ec123024e02f426284aa844f05bc113500f817a401a2f0c41f0bc140260fc81f707813fee09a90be9fe7107426384369fa305741ef908e9f5f18bc31690469f5705741ef8809042e427a7afc7ff0f4606fa767d0bf1cb340fc84e4e1182ba20326fdccb7099a33926f5c1571ff606fa296c52d038d1b1e36d86c69bd3055c0ae8a469bcf40bc0804bff97fe03044db4de58bf6008a6f1c8170fb937862708c649bbf48b405d40498816387c91692410091376e263914a9bab1aa488a4dd38442373e38283949b9b486c55a4dcb995a195c5d54dc9881a19ca113c705044d371e52b8a61099e25d2394c5190e5241226e2c157037d36fe1fe8da09b7b0304230915f036d36ee0579113134136ce1ff8db29b6b11846d34db38aae16cc285421982c60862210c7070841104631784109b5f15bc6c94dad899640326d5cfd108f63a426d4c0651b49369e26584aa9b0314fc3a847778ace1dda5facd8117ea31326d2c56f083e138422a4da389aa40726d0c1350619367e2b3922d0ccd3676317862508a5366e402850a9b3345ac3a84bb78b9a118406084cb176e06fc2958d9590261e6a6c9c4e10bbd36462308b629b1b11840c188150a5643626c5c127096e048a6c4c5f522b5361e7a58fa1068e3b826c1c5fb0c161b9a6c0cbf50d9e33fa6bfc36704651c26301860b0e122e5a31cc60b0c120fec31c4d7b8bf6180c3354d798c8a19aa6bbc6030461184630183f90c120fec3084d758bfa18143364d73813a35c602980da9adf0e541c68701067525ce50c806f12e535b618c83f29ad7011c89e4d69901e20626b3c3a9074630826b1c0430425357e22886709abb081c1b94d5ba4ce0dba6acc1310675355e213854e845b08b4117805f06cd199e2b3877721ce0c32211c23100be0e4210cc4230431121613c86671aa91206240857b0909355613c82730c923fca68dcd1b0bc5354e10391c2844f089c1cb46818d021a626a8c31307d1353e29c8d4d8a760e426a5c053010534d669a8a35074e286a6a3c38d072a05a419d4d4382ae45ca6a0c72f0e5a329269fc7050ead147e316862f0a3d181e2fc86070d312c262e68b089a77486c5cd4d3985120f1a69bc63504252fb669b83dd07ca2fb269bcc9f07b2304269ac3a907562df2699c427098517462e8841f0431347e68f82789a630f641024d2998be01b44e24d238dd23b92690d1c11475347e89480849a3b243c48980229a3714e488540c9883e032268ccc292436321267cc6350dcd32c625f84c3083e13da600c9a900da2e9a5fdc3ab07522dfa5fac6cb0d9a)))) (q (q (ReplayFast.packedGroup 6 0x31ac0ef81cb204631ec3658c7c8397077c3648593039631f4365909118f51ea64e08c7322b240f463592d518b22adc0378a4302721ea41fe85b10abe176441487890d9244140a9906302f60194036806b18ba2e3c80b871318f54b5655b806f148604e42d8855f0bb24b5c413515998e6270481e8ab700de290c2d8855f0bb220a43c487e1104e1e3c364915918b24bbc9798c610a2e317403690fd18f6146c09a92d4a1fb43f409a817902f61c540ba52f3956e01bc521855f227631f2977c06f1486157c55b85c318fa44ec630515998e644142a69158a597054c29d8ab700de290c823904907fa04d40bd910700da49b6630851718b94566885926ca07b4bcc26c8c5ca05f078c9574d9b8eb631fa037d15918fe31f4037875b18f501be6cd89c122b231fc96e8c7318fa1cb455b85bd03ca15cc97785cb1c3a31ac94d85e709f2170463080af00de31742708c6508c216243cb903d1adb06345c58451250101be6cd89c1156e4b74639929b0b82318405781e50ae6179c2628e1d18d631f4977855507fe4bdc87f86c907a235b45c7806f205d43fe1ac90a70caa4b2a817c3ff0aaa02bc2de850b21fe202c32a8797250240bc0dc52f7956e16f460e86d3027a40542854d9ba2b231fc96e8c7318fa1cb455b85bd03ca15cc97785cb24f6318439085e723e631ac2728c5d09f231942aa83ff0cca118460e88190da6366a97ad1bd18f94bc605f92f0a5e7135c894900718c14bc61f281c2a5af4b5c55b52ef956e066c0d08b21087e3162976c13521054b768ac926da5ba31fa8acd1590f4e23ec93652eb8c4e1914337506d82c207648368593039936f60cd80af099636f2971d0d90f194a167ff8c60a2b34a146398ab71642066c0f28c7d0e4241b49578c6b0b22170463092ed183a04f49718c59107e456463d52e389f2131455b85bd25d627048f984e518ba319497189aea5db4a1463981e520da170463092af098a164463e8b2125ce3164975866513814bae55b80af237a4b943c68be721b23194974c6af0ea94b9e1e583eca5cb3d8436a91bca50b2c84972928517ce2adc0cd85d3121e244c97387510b221cac2d087370e661cd463e8c590ec20f6463d863f07920c2c33186c918ba156c97492bd0cde459c0a9859d0af21912974cab70b621e6c816878f10a620940db87430bb202a43468479098a126463052e78bae4b9c936d26d18f54b9e48789130c7e4af48b8c64322e14a162eb890f122631f494292b78af24ada972c6f925b74b6c63d446b8d0a11aa913c0cb244d4b8e2308b0910014b862ba8726a5bf1d7463f52dd8eba31f296dc76118f94b6662c883f18fd4b5e3c792d5a17e31f2969cff118b1116e2ba845aa5a312dc35b4afda5a20f641ed8afca5a32bb41f28ba29ac718d46b183c124660d8436088371e9d479631a8d628a871be48f290228a7b07e40fa838c8887150c29b854b0a7a191413884430cdd396e9688f310496396a968c1fb04ae396a967c19b018237aa966c5c3080e124a8bbc3eb05e634fa418c0af22ee20c27afc6fd0af242d439186271ebd0ba618482e8a5972e2c84f813500ca23c2964c32907820dbc14783e8a58f03a40bd52c589e6145c27a409f813e02ea64bcc25192e329a587cb4d161d140e281833a838f16040e34cd18da633428e4cb4d16292c3e5878b16969b47245af86d31699472636686cf169d36668258d98961f1b2c58744ed8ba613b202bc16300ad27864f091c913bd2fd65fa8d1118961b4c67e52c387620b4c1be8be0a3931b2c8e452c18dfa17c257fc57303c62bfa3f2c66f0cda1bf43f2523d84a6091c79650c99ef208ec7aa4ee19dc243247df4f43a47a0d141a78f42a47b3d2c1a48fa09a7309b433741ad80aa48f2011c023035a34e28dcc70523721ec295fc5d30e0a153c2ce8838a1ff13541ff90fea33f107426780c1233d4af69408627079142862db90a0860b077c0e742238dfa0e42031c0770446018c182864d204d4aee3da8865006e053a392c5f50c921bac39240a383ae05843d680a303a1497692e81d0a57315e40b286fd0b9e46b40f2877125364abc94088650ed6163422086270c8a0e4c135866ea56f1d5c85188390e4e1ab4313904aa56b1bac3608422832f1cbc0cb50f1a1e2183a718c6fd1c614ace0308230a563056c1d1817c8e3f15c437c871e94a716fc70f866693a318941ac49a58df21d5a14dc5010a06166c2ce829a92e725cc4d2807100d627424b9c97314a54abe2b985e69e2711043384f059e260ec4782442182ca15dc2104203840608cc02f854ea55b066c7d552ab8022002404352a98eb629c2953c0110012020a952d247248a1152951c5a503a54a860ee91f2a53f078c83650658ac6419294ed1b3037101d60b0819500ea04440d281caa53707948364847908e26ba86cc183205a066c86c45a389ca168a94cc5750ae213da94bc6270e361b9a94ac0130032037a0ddc2fd0376193c070923f0d6e1ad410d85f720954a4e9448bc2a52304bc0d7528f83c24a3618e83f0a51701fc4a740798de601e2944cbcb0ec22f32942d26b18f5335e2dd85bd19ad4a0e3b08ae0814b0294146526d98fa49ae3b08c72a4cf2d645ad876116a1013e5e58bc30ebe013a932d25f01fd492e3b0875b1a1123e63d388fb249623e2781cf0f1e060ec478348fb83ae) (q (ReplayFast.packedGroup 6 0x1b8421e871718f506ce4e0806f148601b40d941cb80de290c2b181b39ffe31720bbc0d3156e27040378a43000a38dc63585bf0ace066c0ab9173037e319405e80bf09ba401c22490f517cd012655b89c100de290c00280ed164238dc635819b02ae034c630804918ba158c0368177015e16fc2b389a10f221e240bd813514a6367c6fb4177956e01bc52183cb134230743c88137233101261e680ed164227046308ab700de290c0028e3718d6034c2df85670092027c6c98c64813f02bc86c877922e901260768b2102aa012403dc06f148627040358b8f00ca318455b80051c6e31ac06981b3015e066c841878d21b2319427083bd1b4a107c03d80bb0a2a39a2024c06f148627040358b8f00ca31840768b21156e001471b8c6b01a606cc05785bf121e244c09a813702ee0c340248c1d0dc21b6c103831908d21214222873b05163a2c04f83c682ab270455b8c61015e16ec0378a43000a38dc635819b02ae034c05e81bf0f361e7c3c787f30efa420c07e813502ee0c341fe9247201a378474540ed81a6001455b806f148627040ef8ff102a631f42de80ed18d604e42ac850f21ba202c036879718ba430463080af036103b696b80d3956e01bc5218c730b62034c60e849118b231f43b0815481a71014002806f14862adc63985b10abe43444139019213631ac0768c610b8620a43c4878f1382243c489843718b20f2c21381cb25963f6488292c501a61ea2213cc7300de290c55b90d1104e00142d8855f2032426c63580ed084e318221bcab70b6206840da8135084f4b6c20dc6e10a3510160768c6100de290c55b8c7321a220a43c48825205a157c4e08b2103d2055c0cd9173037e319405e80bf200e2f9c62e806d02f604dc60e83d11aa103b655b806f148627040578c7321a2209c3c781b101da00140378a43156e31cc2d8855f21a2209c80c909b18d604dc60e81cb8dc24b6a076c9c1156e02bc2368c73000a01bc52180ed18ba13dc0368e991cc200d4042819f802202ea076c00500de290c55b85b10abe43444139019213631ac2b489c1015e1fcc3c780ed0b0a3fa41fe851d026a06c2076c9a1156d001655b806f148627040028b2102ae066c076819f039631cc2d890d1104a209c816878f037e03a40db41cb938201bc521819f00da317403280ed000a2c843649285156e066c0378a43015e06cc63581390ab220ec0ce83fd0f1a369486c8c6483672adc05785bb033601bc52181570ce61ddc1fe8135220e420c3cd87930bda06fc3fa8c65017a11fc22f9004833f03b455b80051642066c0378a4302ae1b244e0819f18d606cc63085bb015e072c339877707fa04d488390830f361fb43c387930bda06fc0bd87f518ca02f42b1847f1b46317422f90028397270455b81b318c202bc2dd80ed000a2c840cd806f148631cc92990d0836727040028b2101da067c635806f1486055c3648ab70a2e31742b181b302f604d43bb92ef18e61f8491141b39382001459080ed033e31ac3648517156e066c0378a4302ae1e143c4902d105245cc0df90d118ca02f405f8c73089213745f38777084e440c015419f956e066c0378a4302ae16dc09c855902f61e143c38789205a1e3c80c882922e60674841850d21a231940548c6107fa31cc23285c109ba1252076cab7000a2c840cd806f1486055c36489c1033e06cc63581390ab205ec3c28787205a1e3c0df80ed033906ce4e086c9098a02ac86d8c72833f2adc0cd806f1486055c03680f701e231740df879b0f1e067463580ab0a2e31cc63092ed0eed06762db813903650566334845a800b05640028c6b138231f426286c90d9631ec0ba8c7309b21d7462e8c7f0aea428a0bac57103be179a0acc9c103960014635815918e605d405e81df033a317463e8ab700de290c09c86c90d9631ec81183590b8219544788c60833b077c55b806f148604e436490c118c231f405786cb01fa31ec3bd878f212242fc9694175800a31ac36489c100de290c036806b18ba2e3c63e86cb20b631ea0acc00518d64b5462c8c7d0d96055663d80ad907e4b7a002c1cb017a1b244e092d718e6106c06c8be7000a02ae26c84d724d900160378a430abe141c3648ab7122224348688827105220b43f087890efe001463080af25e603fc07e8c59061201a40368067171e0f340558135026e357460e40ab8fe61e3c2d88831220e420c30c8403033a067c8d140058a0e1b2455b806f14862444486846d0a2e4bbc62e813500da03f40bc817b015a02ac297815502b205d400284370c2a1fa4202441b80de290c639855f0d922adc4e08911121a319489492c521a22094414882d03061f843c4877f25ee04d420d8c610a2e170c62e806d24f2107485490f901fa05e40bd90fd08c612bc12d86150c761964056815502b2464220dc06f14862adc868882d0efe209c3f98825030602bc2308dad1b4e1a9407e83fd08363174032856908a94bde0378a43156e44a486888290f121f8441387f3104a060c632855f0d924bbc6308dad0d4a0ff462e85690a394bbe364806f1486145c2e1851b18ba31ec03690fc8f53035c84341cb8f52072c96bc1df1cbd4566350874ca02f06a41824da380de290c20d841f18ba158c6d145ed8f261fd43c887e100de290c55b8dad18c2145c62e856300da133c2f64dad8b7602bc6d641cb8f52) (ReplayFast.packedGroup 6 0x1472197d2bb065e088a5f1c3cb17c5106e0a2841a9ee73fbc7854f6d87964b22739c4d51ce51c5e036856102ae446c38b8ef89ed33fcc03280d289531bd41f084a8909b05b482240cf8182033a2c1c06d0182446c42686550e4e1bbc2c0880f0b0645ca7a6c19b25c6420a79ec56320ad3cc640688011b653be606084cf083a055c88f90649d8f16e46de4e998f361e3c4d04d95834636548fe4e8b8b824a6a731c0af1cc53986272902e9c131b2471b4de18ac601b488d4ddb8b6e42326d3c4f9102104a609491f4900715541ff84c7083a200a6d1c1e50a85366e0cd82d09b27003482c866690bf436c3398629088a19ba3edc19b09fa1b540e04389a16604f43ed8805135d0b8e39883d70dea41843ec885f0e9a1f743d087db0fa20c8c0ae91fd20e20e241cc82e287271dac1c9447f82ba11fa287c5b50a1d35766ae8f991ee608e47a64d5d9aba3cf41208f309abb08ec1268f689aa340fc0bd482b82b620aa68ec39b1d8d31fe70480f31df131f6300870718f70cec1c84c6b83b60fc2632c037221d31861ee91e698bb1b3c1ce92168f97424c09e87ca98b316c40cd9147101130760f0914097cf14645c7c6e102912c8600b802102e22e5a55bc6d3027608041cd91e294871be42ba86630e4d27067ba82511ec9143e2aa850e922348f4713409d86ea085c1cc8323013a3db2487c1bf104a14a42ec490d8c7e1be495e88f18df245c44d248638df24ada42bc3d90f5102762e9802d013a08b2209c0450825211e09d884690770f8c3d44831833615648e1482d8abe266a2f0c15b0bc11fa60ad882b23d246023d4c5bd23cd17ce2f9828286ff41cc1bf477f845e00b432887568ef71e84896477983a2073c2a685a510711dde37a92ac8e77007401081af17a91bb60cd90b887671bcc1d946dba16606843ee879521410ece09e83b28d4b01ac85b43b38b6e0eca32cc1e723fd186603586188c77077c7154619834637aa30ac1db1c8517b62db91928b0f16ec6de447f864641da234c19b02ae422a231c19b23ad11262939074886f34fc38282f31a8d109e1798028880f09a482f44058ade13848cd91568807079497343bd8aea414a0e5c5750dfa45e20e3c623080645bc0f5415582aa26ba0d9c6fd0af242d43c1872281a71074230908f2019033e0ae86f507c6071a056c41d099e12ba04ec59d228501be09c850c809331f404e8c6b01a61b2455b806f148604e40678c730ec231ec3ae80ad18fe316437c90a3217e15d43c687910f1e31748168805104e26bc8688c61099a012463240d398fa02746358ab700de290c09c8559019e31cc3b08c7b0b7a143c056880b23623162067c00503ce033c63d80d318fa02746358ab700de290c83d880b0f2e04e43d38b2120ce42fc60e92e718b1034e6cd8c7c819f033c2e08c610b26164455b806f14860274635813909f231f42de800501a606cc63f85cb0e5a47cc8728c5d09ca26bc632880108c2060c40a8ddb03421a8462c87ef17cd06ce55b806f148604e4002914323e6439434d8c5d09ca26bc63281559002060c6ed40d383ce0012067cab700de290c04e8c6b027231f400280cf18f641ec3ad880b18fe1e5c0f38d1b217e3162067c005019b15c40f385e2813b001404e80ab83ce397a04ecc7d013a1644639926b019902760378a43156e31cc27f8c7d0b7a001404e8c6124d61d740558c7b18fe30742b580ad0df2316424884d309923174632886321962e3c0a983a50f9d02766398c7d013a16843b080cd8eba31ec41e8c7e813b31f404e80ab98e649ac3ae8c7b0d7a31fa04fc1350835027663e806f14862adc60e813718e613fc2de809d098a4344248882718b21e3c41184fd03322c842ea85a70e6e4b7a04ecc1d00de290c55b8c730b7a49ac3ae8c7b18fe20fc37c8c5909224214397878d0f2e40b442c804918ca133462e85170dda4b32024c00500de290c0678be71a622c840ed8839019a16940e74005921e244c4e08049098a001486d8c73207a136426b9129015631746308465083e442420385690832170c9668ff508aa1254316867d0c86387c029809d0c1e347484386bf025a4752002c005156e01bc5218c6b0b6e04e42ac850f10161e5c04f8c7318fa1d843ae90bf25b231ea04fcc7d00de290c2ac8005156e16dc09c850f100a215c4058797009213144e0858703621d0c05480af0d1a31842e08fff0932317423284cf18c901ee2db909a8093034c55b806f148627040248c59034201ec2e081cb02aa31947ff809f18ba01b40d981df0bba2c840ab91730b02446c96786ef0caa1c3c3938c7a83672adc0d0800500de290c72f82d118d505562e084dd013f00144e0806f14862adc86d85e518d6077c71b8b2080f72adc0248c590342034c002806f1486270463080af01da31ac03d81550f1a1e4c816877d01fa4b5c05e8b21013e34c48918c6517ce31fc3578177a41a44920aacab7015e4bd203dcab700de290c4e08005009231640d08c6101da31ac05780d300da317403d8135061a0ff463e91bd0f261fd46d68de121b501ee06989c100de290c0368c5d156e00140248c59034231840768c6b25ae2c840aa807a81db04e42ac917c809301240698ab7138201bc521800501da2c8471b8c6b02ae072c0d981770f3a1f843c4817b030204d409b8777061a106460e83fd18ba))) (q (q (ReplayFast.packedGroup 6 0xd2c18b804c869706bc1a480cb247e34fa1a4c00f0042044c35e81488197068449d8639035e21e44a78349111e0d2c0ed80ca8697221c37c85d31642220c2ba815d07aa409444540cb8c12180c06543498c7206bc49d8879129e0ebc3048603069204e41a581db01971de44d280cb0d690d2e37c85d3164249842ba902d1256209491d43498c7206bc435893b10f2003c010814b129e1a4c1d7860b067a06841a58ebb03b606d43c6902d069249821a5c639035e21e4007802102961a4c1d7834b06a642fc4a44353920e056c3c68791205a1e24930817d03b60ddc75f434b8c7221ac49d894f0d2606841a4c7d5036a1b243c790a3104e15d486884cd12590c0e37c860b0bf641941c842c387360c8c76c41138df20fdc2b587a0821b185c1a9834506920d2a072c875021a039431c8877117e23840ed8e02821b0b0c31c893b021a012443a886b12b61bd40ab83dd03461cc42e491231c0e1e6c3d188f30f1e219c3a684a502261a4c6d3893e82270fdc2b586e1115a3fec28e410d81ca043443c8e0311c9043616180e511ca06f431c81af03d20c5c891879b0fb21bf41ee81a30e621d141fb83f90c0617ec1db83b504f60c841c8838d0a760884393873d0606043408984550cdd1cf630486030d610b0e0d7863911261d7444c40e58e7a1d143018609057a1aec00e893b0d420f6c00b887d01ca3ae430483af003a0af41468f9505860c747cf487d8d420f6c0ed8f1a8e7b18e439e8876835f06bc31c894f11f61e520d7c1af103318e44a7879590ea259a39ec75d10f906be30181af1c421be430486b50ead06be0d786a30df21e542bc83f70c1617ec1e886eb0e7a06143d0c8390b22146239ec1af0c12180c4d283f106261ad20d7c7950c7221ac453893b0c160ebc304873d12da22cc00e8021035e20641ba833d0b9217ec1e886eb117a0c8c6e183b51b822f543ee88170b861e84230912d11751e561e4896d114e22cc40c863910d60ebc010860b06ea0cf41e888bd06460ed47d18fb10fba0d443ca87a1036a44b444d48bd91fe23f43ae88f291733d0c7ae48b387aa0f5c46448a78c72253c1d792dd0c1600840b284ef0dfa0e44000833a914b451c8b3487f87aa1f6a43ac75d12c521b631c894e90d721ac45685bd12b521ae2d785b1116520660d181a1113518e62e7863909de24ec00e801703ca4a6c2c985c10f5a206448188bb07aa423c43a80dd01823a7a40cc6392536164c3d685cf09de24ec2e484611032368c4b688b103422d8c3cd88c3225a0122434c0c11cc5206639089448c7315c449d800f0042007400b8639171e21a440c88bd114e05d43d381df20be0684262896d1296408c48385931a7a277c9509207125645a446e4819927618e4434889708c211b40078b8f0042052c2e783af0b92007427c85b31032077c0f3889b017621b40d08139099602bc8418e690f1a176c40a872b0e75206643485b309f224ec31c889708c217240078021003a005c872886b11362bbc0d081390e5e162440c8797100a26844d7886d09d622e2435c93b10d2225c0078b8f0042052c45887a712da16cc27c846108da172430485fb0342162440c8797100a1a644b181390b66156403781a1040206e423d8ee707a223da434c639171e21fc434888d10d6220a43fc8bd126621ae0ef912690d318e45c7800f0042052c1d788690b82408c0ef8b0890d315642b888bb114a077c82f81a1027224e4481916311de0f4475e4639927624c45c7909b0c72223c434889910fe16d46de4639a13611842e7886b0c7143d6263850a90d7055c5c781a3037a15c42e786f921822c842c891ad1a7e177c364869b098a12b44ef82d110d518e600e8021037a0ebc0d781a30a0225b431c85a9176e21e284dcb8f037a03342c890c121ea25b484d8898a1eb1cbc44b909ba136259a860c5710b9e1be48708b20a13711840d185c922461e6c5b18944976f055c5db4931837a0ebc49d8931161317042b885cf0c161404010801d0c0617ec7ff81af171e18e437c8b21235a1c9c37588cd0cdd24c658481a3001e008400e8017111a24e40ab9173171e22943cd89310b7a04e48d34b09801e1824010801d0bf6005c84d888d12722c2472f814b114a1a6449881391b361d04760509b8b8206f42b885cf075e1404010801d2046079c0d78b8f10d621a44ef86392352366a584c1e710e9142e2dc84f907fe155458487f1100211f43a0850aa11f49ec49b4d3d81ce172423684610b76268405780bb0f1a34f440a496d8e621cbc4b64be787ee003c010856b0b862f9c82350879ffe24b25c7c3f7001e00841868b8f0ce541de0cd904121393d463708f509edb17540d48bd48ee3079400780210ee23db40a74f998b7e18f27a8c56d1f31185e1a9861706860d1c7a850758b9e15c45cb507382da088a137c26f24b541963759090a0bf1bf42ea816d172d416e2aa90b88b2f16742cb854ea0af1b2c6cd5053a4ca1762822d25f21f112462d88490a07b15941d484689cb339640d84f69a482495a6f0c1571bc11f7e178883487770eec3ef87ba8ffb40f460547f38d9243fa299c5c90a651db63ad8c168a67131c20e84f90b660ffc3b6880d0a661fcc3f587fd1ed140f660a875d182d403613991af04f1400e3c48f3c9fdf217470f80829fd308ec7cd4fd98e0a290c41c4f99828a) (ReplayFast.packedGroup 6 0x2a4c5bb899d1ce62de2121c4f10c8213d2120c24104863ff412d82591c59090e1208e251eca09747ba42418482093412182451c8909361208e3304963e6a120c2410492091c71c4239849a08e4764824104923cfa126c3771382093412a8f6a86ef3cac793825b1e6508e611c823f1fd100161bb823b04a6388c0028e2886ef100c7948f2f000b0ddc0024403848e38541bc804887f3493453743ef8d9a334217dcb7d17061d745c2429985f60a621f4c16d1add0d8e024821717990bbe35780d902ed06a62bc81d7226d033619183d5034605741cd91e708c615f422440cb981e02745e3407f80fe0334252894e80ff0334385860b0bf601fc37280ab0c1617ec066870b00fe1b9c1fb86e5061a0d8c09a80cb07963e642df856705de177c0d480cd12760fa427391f7112e24b42b082ec87d3131445881a9019a24ec8fb8f4d126d01fe4b1893b019a06a41f783e9002e06f400e870b00fe03741fb86730d960fe443c80c11d42079470943f9819a06a406588b107de0fa4385807f07ee19cc3b886cb0f290fbe1fb8673035222c406580cd001e00841f781e507f225243ad894b0806442c0a78b8a87f30fdc33988b1019624ec06681a907de1dc42e484f90aae0fe420e84eb122e1bcc0ae880d1002424c20188fc89d703340d480cb11620fbc1fb83f90aae07940cd86cb21723c7c1ff84eb1d1623ba275c40301950fe62ab819b125e42e420188ec87df0fdc339800f0042052c1f7888b09d624ac09c8e371d86079c43943ef87ee19cc30c83e912c6003c1fb86730042052c3858d7b112e055c09c90df1dda10cc77843e987ee19cc4a243058aae13e42e4841d1e610bb626791208197032c49141a98352032c06688c307f2247c3d389290eb6249a0d4c3f9129e230c31d80cd11860fbc28c81df02a614ec0d4870b003a005c1f4830501be0bb402486191162251444b83a321590bb61fb867305da14921f4c93b019a230c1f7851903be1534385807f244e48fc3ac85eb0e16182c2fd83e90dca15dc33a8f248aef1c2c6bd83cb0d1618e479045199186077c7f843ef918610fc46183f9019641b448f436ba08e0dac28c43e99fe214ec29283cb07dd0bb61e583f707d214641b182ed07810fa691982ed85da0fa2292c3f7001e00840a48d830a3913ae30b892a87f3129406642ef8c12180c80083c107d60bbc35a41dd8e422e3a066c1dd11860334310852512bd033631084eb12be003c00e86030bf603342c885930b7e17041fc85770176176c0f285e9079a1aec39e866f06b21b2445889450f2b21e471b88968e7b17ec30486991aa51aee305802106720f122f4c5bf0c1617ec8d691b70dd5176e27580cd0b8215dc1fc895f09e243922bbc4eb019a164c2c887450c4224ec304860303ce1ac42bb83cd1e3115de3f785e887f313ac1fc845583ce47ca1fcc4eb019a17044af81dd1276003c00e801701ba02ec1fc88b1126e21a443c43f98ae20fdc00783f9002e07942ed84530aee1152066c95f09d64a6c5c78945116213ac4af80cd10f2066c275895f253615c42ef84c512761aec39e90d9015e1e340ce8ec711311cf62db819b111a055c09c877322e51aee49d84eb112e156409c9121210d18864af84eb0ae2173c0ee80cb127622840cd86bb12521cf44448b8f123a15642db81390c42033439d85df10e21cac2628bb72242246c7ff89188c43228439e8b8f123a16dc4448559033617044938621123642e45db88eb10e21de60f386648e7b22840cd85cf0b9213bc94d87210c4224042e0891d123611845b1879b1fd51aee275895f019607746d186f920ea2284010801702e222248608b8f235a164448e86c9019a38dc43841c38336070a025c3e30dea012c7f54525907e259a0eec1dd12be13ac43c800f003a077c81185c1017638740658021124624dc4588945087e02bc44b814b0272399a275c525129d0776292895f019624ec3048603002e077448f81a9087e20fc0ed8e43240e224c4ae890b11c21aec11a86a107c23e04468831f1f820fa41cd83cb11e507760ee87a712cd07762b881dd209e032c49d86090c061d14358893703ba13ac913892289d71cf42f488e509d6248a39ec4c502e913ae2b8905f0e7a13ac0ba473d92260fdc1f0892d22d21cac3968f6d0b7e25241ff8fe28e131fb47f945778cd2020a292c95f0196248c41f879486a716c40cd84d101821494858890e8197032c4af84a506a5142e2d8908c875f15dc1fb83f908a61154040867686a7032c49d83f7129e0d4c45888970342258c3ad89670f4e230c83c8945061a397c09a81e7217e21e43c6902d01c90d4e0f285730e424a6c95785c106a613144588963128a24dc46184611d8e142c1d7892c8d2707841f843538b26162c88e8e4306a518e6496865711a918664a286cb12c5185e365892e894b1d844b143afa51621e21a9c1610e110d2e2dd8dba860714041fc856d09d9086e2b283ab0c3106be10d816d2545032e31c81af0196206443683030df21d5c44b80e7001e005c042893b09a2039c304860309ea24b488986b48607206437c875710321be42e98575172e032c0d78415127621b434d889702a60c0c461855f09a2068c866430389a2039c82f896311aa45b400240e58346350a065c0e512ce22c40d78349075e182c01080cb06960cec181434b90f2)) (q (ReplayFast.packedGroup 6 0x1ccc39a873711060fc419b831306320b2433784fd0a96198c493809d11b1152e39b8925013a235a27ec915122e198a13ec5a50f5a02b462687370e5609f425784fd164a21b464044fd8e6e328c39b8c4d015a16943d6827d095e1ccc19b832323b22d6a259cc9d16aa342c4d18c76895f18648dc87b107e204c4256c427031909f668381e10b4a1eb413e84ad027a33fa256c4af095a13f45a744ad8e6e12bc25684b30a5f471465144b389fa2d32257c791100a33fc2d58d10895b15742a98d0284fb1d3c39987370e56164443e8135110e061413e89cf132e27b44d189c484fb1d3c34d87370e5609f424f86af0ba22d6c27e878d0f1e40b441388a7190e3d845fb449f992633cc63389a3168909f62d884d106a62cc45af81a10aba44c40da40ad8b224a6c00dca790e6e006c651408987360c8c1e98fa28037006c0568d06803705cc3a78c4d0e6616442e980890ace436c00d888903e217d47d7827d0156127c3dc840d0a6d127e09b874f19b616ec84287910f12127c6798565075242743d38b44893f1384259859702a614bc4f68f3d198909f62c880890ace05cc00d8733111207c47d785f51cbe12bc3a7869b189a1cac2e9849f0a1209f429285370f4e079c25645378ace16842ce85911ffe126c9168149002604b48b244ad967a12b44eb4525834216ec2ed878d210912b60ab81a1216212b43c6857b210914262fa859d0b2248d48238013025a10248b241f18b221834292874f0e661b9c82592350c9a04b42cb401b8112436c62681730e66164443a87ab0dba1e9c17f801b03e10bfe270916b09ba364a00dc49f003507c609b8b45127a03348c28c668037022472f8173189a079c3d385910f561b7443a81370e6607c428486a9002a07d400d81f720b2231443d80dd01820bfc1f38e9a8a1304dc4738b07230a03345f441f18e6a0af435a8605059505f606689c4811322fc2578c4d0e9e1ccc39b8591011207c481185e323f605f20f8c5910e6e1ccc626874f095e02242ee81a10e9e1e9c0be81f11292251c16541f18f4e05cc2e9855921420b443c886c90fc21e248d6871f13362c8448a86550cc6317c694850882fb07c40be855913bd07c60d081370d361cac0f885371ffe13842a58ce9169e3d34669454b8b6e156484090a119e6337c2ed878c8a6f068465d8cc50ab242020f8c1a10ac607c45a7908116bd07c60d0813702ae0bb479e87850f0e40b43c78d31214233a43578c08811305cc0a681370bbe15442b7857102fa1ba47718eef07520e6c1a2834f198a320476e8ecd00da351c04481f0895f31340568591098a12bc29b8d0721b6177c2b885510ade079c0be84cf198114de26280ad0b22179468344af815a12bc683452f875248e2266c55903424202257c4c5189a16442f290db0bbe15c429b8551098a068409b85a10f4e079c0be8cef097a02f45ad8157037e1e6c3ce878f0f1206c407b817a82fb06844f6908113bd02b662680ad02fa1cdc2578ca300fe12443e783a919de258468884cd14863302257c5a502a6055c0e98b5a82fb1abc2d885a50b4221ac84284910f1a131481684bd0a96074c5ad8d31182902b60568153017a1cdc6518d1d02fa05b4024417d8b6242140d0878d205a06fc5ad40ad815a27a405e85b10e6e16946519085034234743c68049205a18546e28b5a815b02f42af874f0e6e02b425c859702fa1244651417d89b2328c66081a10ba215d467f90811a2102b634d80ad09a233ba056c07f0abe04dc39b90d10922209441489251926060c3c480ad095e20b4643852f18b63f640be83a9194d232682288a6917f079c94648bd8016021a45dc31307e122ce2b48728914f16c441048a58df215c43d588a18c4e1c9a44ccb8d06462e6a449cadd026e29c2447d0bf2366065a446c4ef10d114162828f7a9117282c3b08a069113159c394488782ca35641c848838e661cdc3da8d590f6121f62b6872890ef1b343698c6c838f38fc7df827d0dce33e43138fb51e963ee42198257038d21d6010800f07ee052429a48739f420df47b74871906e18d47a7486d8092268c651486b8e6e328a3bdc77b0fb921a639987350b3a174c0b28579216a290c18586450365141612b8f2c8a07141428148558af24172417c1e3228920668d983b490070c8c7d047d596e60f8c57345418b3613fc2c68d6b2076111424c426384c6041a29fc53f0a820e423d0c59d1b011e6662a83dd184d1e56555813918791dc633e86b48bef17d42fb86b281b7005c00e80da8e7b155483747118f323d82372cfc30e223f1235fcee1105e3b2c1a78ee8875b1acc19383ac8d771704938442784ce109a345c131029519d65ff80bf13b919063658db28c7316dc8f341bb83ea06ea0f5c4d7227500ce01981ea8c47159495846218b66200a176c56305d9071e01981c68c3305946e7406f8ab201ba30bc56714a5184637c92bc820b04146b9407b8ab201ea044c0390111182635f92968bf716c466b45eb8c2201fa2f4c5c310a912165d28484845714f411545db8b9236322bed17b1a7d15de2df8d9e8a330d94021814889d71bec324928089cf16c445244a584520e52224c15d0fb507ae311921d03d5109e02a842688070bf49434377984a2f6c90a8c1e84b71ba45fa80491e023c441bd8f1c84b330545ec8c05145209368ce8048848b) (ReplayFast.packedGroup 6 0xf4c10b837e89fb1c44453434983421dcc7b0419182a6307204ec285003612cc420819109fa164494d85a50f5a0274257882c813b164494d894d129e1ccc39a863f0af21ecc1858863069201245e1809d1815064642085a50f5a12cc142801b0e661cd40c888c111861d845ac863f0af21ecc18588630692012457b809d1605064670384fd00920644441856d10d121062c8929b1886006c3b088f511ee032c62548038ec2312a27ec5910b4a1eb439988410792184437584fd0196445c40188f49083164494d85a50f5a0684399886b1a0a310c420887d0afe33da435c5a50f5a1ccc39b859110d221f46ac87b10ec201246258e0716b121a60d0876118961e1c67e48418e661cdc6ac87b1105b3414024921b16a1200e0248e0711811f3e3b08c428f8f479443847b38ba62232282c5051c4d1e1e2a990b88ef7068409b839b10461e443e487ab0d923fb2301c009220112ce142801b0e6e16942e984b3124624843018c990ef62cb43d68a4b026e1d8465086f9134a290c0568c85192a1b4c8ce88410092136430a89ca8ef71cdc49089230ec232843bd80cb14951dee39b876119421be40cd89211246174c2af90b9192a1c7e05689a48c071cdc490892309660a1400d85910f4e4a6c5968a4b207a0b2c65045ab8da6366a259c73718450a1639b8abf0966006c39987370b4a2aac14283370b561eb43bd860315b622bc38f477b913e381c44d471f8af218fc399873510c60c2c5518a99013a4b72301c6030e3e1d847038a8a8c072b746e68a86850b0a144fa8603095f12bc69f41918e661cdc0b287b11ab20642301c60315551c7e55c87611569180e2d5801b0c06381c38f84b315be1d8456d471f8e6616441e4863f0c4e1bac27e80cb222e2272301c5a50b561eb454445ab850a27d2259c2850b224a6c4fa43498e661cdc434833685ff0e6c40142858966269438f8aab050a0d2437c801b0ba60bfc301860505961dea17fc4b3134a1c7c2598aab0b560a141a486f902e6006c39987350b22174c3bd87a70ae21eac45285df16421bac17f86b48ef722b44558ab5015a2adc56a471f89660a1456d81dd8a7a1ccc8d682cb114a077437543498e6e2afa142c737157e16ac2598aab0df205cc00d87330e6e16942d0871f1a7e14f46a3864f15460d2454486150f5e05b426686c503a612dc93f88b11312002c5218ac3010a0a121a4c1a30a7a1be40b9872b07b234c43cd87d920320ed410083210692088c0be904a8e3f2aac2d587370e660cdc024839b06463e8c1e98aa286930d2445446a387363fb22d7ce07009116ae457817309661be48c589a50a9616ac2d286a3240e2aac00d8ad70b5e080480c882715a2262426890d48b5716ac351c737157e12cc4d286f923162aac0b9801b0e661cdc54488af1c0e055c2a5804915ae351c4d682210bf70e9454c454b8ad61ab403f86f90e6616942c885d30d521ecc284904889672aac259854b0b571e9c56d454b8a9612cc56d454b8a961ba40b9814d00362b7c2d582cf150916ae1d48157135a2b5a2a5cadf0a962a222bdc205157d152e2c88733111204d41d48565213a1e1481681570e6e152c0df81a3157d152e2c88733111204d41d48565213a1e1481680ab0e6e02f455f8d311312039456881770d5e2a8a266c7050b4a18540b690c303a64a5436244bb8b4a16440e681670a7648d2259c01b0ec22b7a167c3a902761b3c77242c9914241720bec53b11424242065c733134a18fc30882ce80372b842d2817d0f5a0b24626801b02fa1ccc39a87370e56164469f929b066e12cc63b8c9d12b6256431f857910c60c2c06542c985922d6a24fc6290c4e411a164c17d0036313469f92dd0e6e1cac13e8ca282fb05f425d82c9003631342d881370e661cdc4d2849f07520e6c1d28ca716be32045e888430e0a351c1ec82211831127e39b8d3f093e055c3e78ca2893f2cc468e8b2482fb12ec62682c9026e006c39b817d193a2d540668d3f18ed05f6266801b0976313416489a503ce34fc09b87370e56152c2b283a90eae15ec0cd8157213a1e1481681bf017a05dc24f917302fa273a2bdc3a90aca04dc39a8737118a231c5988b25132e41a40d08323133631743c38b4f0f1e1f1c4d08357167a1b246e4454b826e329c5af80cd1901133600d85910af6178a25dc2c90f4e313400d84bb0e6e32744d28d0b099a33ec4ac895b026e1cd42d085911a7e1d5c9158c770a723ebc31187870f1e42140d885fb0152103424d44bb8e6e16c42a5878f210a12ec4148789105a439a25dc7370b4a168486884c50eae15342a481cd0976076c7c1454b8f0e209c41690d1098a16942d08d3f0eae15342a481cd0976076c63384d113890b2600d8c4d059228343d38a730b62152c52385ab104e1e9c53989a514fa15742d285a10bb213143ab854d0a92073425d81db14ca13444bc45ab8e6e293c1648a0d134a29f462e8a6d0f4e29cc2d881a10e6616443c781b5026a1ca42bdc5390ead152e00d8d3e85931cdc527872b1a7e291c13ec3d50ef64182056c5a50b2215ac2f787270c861eca00dc01b015a313439987370b4a16442e987ad04fa0f2431f86110c861bac16484fd0f6624944ac88c503e6152c88b89148a970dd419b832307aa05747d187db069a3d1227ec3f70d46061429a42c98c7e190c3088579189a))))) (q (q (q (ReplayFast.packedGroup 6 0xe02002c09d000a29bc3d38a08800b02b404e8089029a011400282850e6a1cdc09b82450f4e07745a686e91dd63b5c58182cd05823a740528ed0848b0a140228089003612cc0d0888719ed02b604e8089029a01140028285003612cc05682450e6e1ccc19b809d029a0a1400d84b303421e9c435877b1119091609b87370e660cdc0d0872b048a0c8c4438c68848b3b6c769824518d22f9410082c110021f5c1dc424587a62adc60140ad8e6e1ccc19b80ad144e2904533832307a604f476d40ad8e6e1ccc19b87a7022621aa044c09d011202b45048291015a0274142801b096616f42c882a3048a1ccc2c88a2914de02ac4448975026a0d22151c045096616bc00d4291815a0224022809d050a12cc3958291141209f40244291815a027400d8591048a1d8453b40ad8112011404e84b3050a006c2c880ad0ec20a341228b5910ae304a122c875230902b60568089008a12cc142801b048a1ea481e83d911ca461460942458e0a0a1400d84b303422d440ee8b590752159484581530e2102b61428045026e0224259801b00920c8c06688ab160502260228285003612cc39987370f4e02b41228337051a302c0448048851b34740244245826e1e9c2de85a50e0a1ebc30a816d06421b142668021210a17448c287910f92071c682849122aa279a0e3c6cd07520d5a056c7a7013a29bc04e801b0ba61d8453b8897038d011602287a70036174c3e78245137623dc6218c4b0df2269405682598966027451b855f00360a140f58c3111ee06842de8c3d0f2a142c3c8878f100a209c28690d1114e0ff42688c29187215d43318ff4848b01140f8c1db2519011604e8285003612cc0d085bd0e6616442e98a3717b22c4c47b83d9108601143ca81c78df21c7a022c5bd18961f3c02d8a37111204d44214005813a12cc3998737008a00141f38291063a0c6414e812d066e071c589887b1e1e3c2c08589a5005a01241bc8efc838f1cdc3998337013a0a1400d84b30b7a3c0c7b981f1038e2b9c7038b64838f0e641d28a22800b011404e8285003612cc2de87330e6e0c6418e800505420fb40f48113025a0cdc0e381f11ea63ecc7d48341021507c60d083d907a62bac4c88a010d4a2c2a0e3c733013a1cd42c888e5038e05342b38faf03e248aa0e3c88904b104b639987370e0a351c69f864f0462004c0b78c7a8217312c5fd8a36800b0fb418e8319008a0274399873703d2042c149829f0226091400286bf1ab222e2002c09d0e661cdc2c886c90dd236242838567111248b46ac8603029202ec009812d1ffe1ee44748231072e071c0028ef7143e2e42122c09d03d2044c25987330e6e164412282a3176235644444245813a07a408982850966006c05491bd0f1a40b40d087330e6e164402d85070ace436c444922d1ab2180c0a480bb002604b47ff87b909161d044748673038e36241188397000a22745ba83a31701044e2b8824482170c74022809d03d20c64142801b0966068439987350e6e164408985dd048a0a34085805a85471ba47dd8fe11f961c4c8e483d917b5042e374814d02163eec7f083511dcd0a364448603051a0ae43e388370ce509162e986f905960774590410b829a044c37491610d7e0a3c41b824509c203843a08fcf1f263adc74b8fd505b2042a122c08b12e61d0472a41138bbe436c2a885710ade1ba4045805b217225cc72a87411ca1016e5fa831a808b003c02d80450e0a1ebc69f816d0d8a13341ca80130d560912022c09d029a1e9c259828500361ccc39b833705460a94089875706321c0c1178044854b076c39b8733066e1e9c39a85a50b4216444d282ff214642441ac857503a6190c05e82a5060e22e44dd8a371886232461442ff866e068436488ad0dd618cc0e985f50c5a18d435a84b709260bfc18dca3705a230f217fcd871e8e0fe41cd804885471cdc399833709661cd42d282a2854b18ac18d405b813a16442e9805b0df2269443a80ac8547073c052825b9e0a3c2202dc00f0f4e0274259801b0e661cdc2d2805b0a9a1c1438181d3066e0c643ef804480b71d5c04e800f003612cc39987370b4a044c266816d1a8e1aac0e9805b048b0c6411841138f4e1ccc39b8337063200b4022c045189601241918a1f10e63ea2022c7cf0ec222a417f926a801f027425987330e6e16942d085910ba60f9c15282a305220c7418c829d23f607340b38e43039e07f42a6816b06761d5c089814d0c06052491a80df001e011401b86ab096e412c056849b2176189c1228f031dee287c024424586ee09149178e0e822716940e6854d0eae1ccc72181cf03fa47ec08988ad2146096a089c7330b22174c3948113015922b62a686e902fa1baa455c3d3111d22a65208a2706460f4c1ce8fa291430f4c830489fa39e42e244ec9ff225a28ba445c88b1c0e29143b08a409137068409b82c3111b2c74443c6d305a10dfe1cc832306fd220e13e8a3e90f70f541ec8bd690ef16048b94871834204dc81e80cd18da21dc168486d90da29145358323027a1b4c76f486d8342486c2bf8a3e90d71ba45a6886b1416281462e8a0090d704dc76f8ee507523d221d8ceeb1da20ec476f4841800e44323d9ca6b0ec2299a10dc0bf04350e5e382859d0ba64afc0948429072e004c36247118d9a04dc1d488230f221f2482883568d4b04dc1d286a486ff) (q (ReplayFast.packedGroup 6 0x356469f86a90a3e029c3cb885917ea1d0a053c0a50112016c04e84b3050a006c0d090a110461eca015c0050626001405387570a9a14e469f804500fe05c404e859101aa05347d7802a81ab1cdc3998337000a01140b880a500b616942c8872902661ba48a48211021900ae00285a5014e1d5c2a6801b050a12cc04e805b01120294903804500fe05c439b81d301aa14e469f81a10b7a1cac2ce85910ba604d40a681b5093e1e343eb8177246a4b14823800b01a218dc2049247222240ac68f82b5005635fc13d8e5b02f905de142801b0b7a00142d287570a9a12cc0d08135036a1e4c3be87910f92164402281710a7202740a6849f03a6035405e85490bea34fc90380a50112016c39987350d9233e431981cf04660bdc24282b500ca31940548453098a03f40bb8bd313cd05de1ab8fed06421ebc02440d18b42164493740a78e6e029c14c800505ea0bf40688733008a01fc35486ad0e9e169490380a50112016c04e84b3050a006c2d085910ba605dc0dd81c91a8e0cdc0ee87292462147c09985692292103c108849320563d1a0eec1a10b7a16843958591026a06d43c78797104e21640e78509258a15442b4851318ca409c338824103ba1a34249902b0dca176477b8a1f18e907763a192890d9a2f120e7ccf90c4e08e413a929283770294022809d0e6616942c881cd097647ec8748cf90c5a1ca401e82b482ef0fc405286e9013a053439b800501a2035402d87330b4a07246a38337021a04cc108820b1bc9029e3998045000a01fc35486ad0e9e169490380a50112016c04e84b3050a006c39a87370b421cac2ce85910ba6073c7fb81d3067605b40bb83e703760534374810d052e0aa410880a721d106ee29d807f034216f4394849f1f5e48d409a81490a3214540da8037007a1e34912848509360ad43eb84f52056080c13d8d5d02fb0ee4944889882ef388400240a58e6e1ccc2d280050df226948c580a5240e05dc19b804500fe05c404e854b029a022402d85a10b22290c0be84f502664524108810d1e8e18b43198493205505de0b68d470376074a052c005008a1be48c5807f02e202744d2854b029a022402d8285003612cc0d080a51fb20b240be85511ba6227c534811382262d245dd83a508d1044e6fd8490814b1ccc39b872b066e02940d085bd036a1e44402811302ee08041468c6882ef28fc3c38a40822716f40d081b50f1a40b4896889b140a1e1c50340a5826e04f44418a048113011404e87a702261e9c02d8005013a0a1400d84b3034216f42c880890cb21abc8c581771a7e101405e81dd026a06d43c68791205a1e240fc86cd014907e60fc91c7037e265479e8b3683f3282c7038a4483bb1ccc2c8888903b902960d085bd036a1e343c8902d0f920124351825881131e9c02d8045000a0274142801b096606842de87330e6e16442e9807f02e217d404481351ab205340558e5f0ace436c24f8faf036a1e343c8902d0f9202943648cf90a2a091412c822703f109667f6912d073a282a122c01b050a12cc2de8089026a068404e814d1cbe06d4002804500fe05c405590db014a1b2428a873319f21e443e485910ace127c39b8d5900b61a8c122822780921c14113831511d248941c84245803612cc02d82850b7a022409a81a1013a05340da87910f920014022807f02e202ac86d80a50d921a8c28a85910ace3ebc2fa85d303f313c429b8705009102963398dc9081213c2044c0890f4e016c04e828500361ccc2c8888914d22d2c81e8cfc8113016c022809d050a006c25981a1014a02220eec6e90e661cdc382833710d621c443640898da615fc1688a7680b7011404e805b011202963d3811281130114002805b0df2462c4d2809d0a9630f462180a50ab213e400d828509660274002805b0df2462c4d280450a9606842de85a50e56171c285825918721e343c789bb205a205441392070bb22c4c2518dc480b70a14259809d0112016a0b8c7330e6a02b6354922a80b7068402d4089800a0274259828500361ccc39b859101120294056856518861e9c4448b13026a35647678bd32072042a056c5bd0e661cdc2c88c450f4e22240558b15026a26f442190bf24aa1e3460f902d0e0a03948c58c3a814b027451b40899006006a022c8f5013a0a14259853d008a006c259809d0a7a029400d84b3013a4164142808903ee17f40fc87330b2204dc05686e711120ec43668952815b0a1409b84b3013a4164002853d011207e42c886f90ad614d48c58727015a0b0c48440ad803e181400a859d0b22174c3d385df02e211148b2408983e617f40fc873301590016002853d000a23d404e800520b207cc2fe81f9050a006c2598733008a022428380ad8dd60432044c5bd0112029644288910f4e381c440408983f204dc04482c3120a24243d380ab116e0d244374089826e236c46f80cd0f4e22d2022c28d1129001604e84b3050a006c395804501120014052828d14d20a34369813d2306200451480490fae2282052c0050112011404e8285003612cc0d08787014a29a40d085bd0b4a42143c3878f10d225145a588271fb2185465b882113bd02960d08787014a1ea41ec8c04814b06843c38a68800b0274044814d008a12cc142801b000a16bc2de80a50f5240f41ec90850f2220141008c0303ba301a052ca6f03ba1ba45148a6907b2) (ReplayFast.packedGroup 6 0x19bc042827281132b5c19d82f90112333a1abcb4b1ec230121a7c1650e0a0e543d88d3f07da0fc41ad84ac81130bec17b86f9079218fc47d8611062a0d3c36c8347205a20941a889df114e32dc039865d134a20e439a86b5200e463406d808886a30784332434f814a0bda18ac579222e171418a434d8fae41821a3c049225a2d2a1a0c15b131d0cee19d82f705f601cc052433b86760bdc38288390b4a0bec0528d3f068205b40e98395119a100a1a0c2fb0bae025e05283d1012e073219dc2f9009230141e98a691a3a30f41e888cd1f660e7c5de433592920f4437c883907da233452181db066a277a19bcc710eba31ba19accbb177e1364247432f9a3a31043ae8c3e8637059419743158af2461c052415981020562185cf5f07210bfe18b869285fb0bec41f82f785ee340217cc2f905f733fc3b08cfc85f30bdc680883f19290bde3ae8cfe85df068c1ec92211a610346327840320360342161c13705d90b062678716855346943e142a585760ac47d78680816b38ac05a41d982a630745e6418f8ae607640b0818e854707848a2414b8b661cf200fc00d003e052c26f4285850a2fb458083db16ad0a760d08b2a852f17246c840cd826e0332148c13d0b6e4054849428597da2caa136c16503d109661ee85ec848b1bf48488394848319f442242398e62068c1ee9221224508ce1f28a9e845315e4364905c831306241148ed5068e3e5a114c34d06823b4a0c4cf391e6e3b1201bc189006e0522113c165044508461d481370aca39620eec3cd07d9073609980a483771be497041a780d60e7c63f414f82ae157c273400f801e04ce1e883ec821b45fc0b290a5065246ec383839081c30e34327810c81bf014c07080df034e1eb4953410d845e08c43829196811f189c22c400f86260c641f683cd053a003c047810d025b2f3c0dd8bcc821b04b4870408f96fe4a4c72f86e90092023c0998bd1173e381c57c408f9cbe059c8368335029a0432007c3ed053a0f341898319014a003c0a7808f16dd053e0a78f0f1dea0bec1a7834d1ee63c743b58ebe829f1bf472f8571235a0b2495a408f86320c7418983ed079a003c052829d042214e42a686f7066e07341018e5f21ca023c7b98ae914222a4c2f68b7a811f077493b8195006e053c009808709c21adc5bf808f0785073605281cd0b26408c114421186320c4c1f683cd001e0a74108822684533dcc17d421182ce0cd4108422786320c4c1f683cd001e0a7410185710e464804108cf7316fd080e0a88bcc83bb3dcc5c2400f814a003c0ee86fd016a2bf40968838816b059c0b681d107d231f441a400f87da239446583bf16e22a445b385bd001e2d9405a8a0f210a1e44402820116d638748c28b6d03f31d745b9400f91960f5c1ea8b7315ce003c41e41dd83ba0f6c1e98b9483bb2e1c1f08ba2839f300450e417d978605f45e640a58df2029441c409981321f545b241c79d323faa0ddc75b1795057e0eb816124ba434a0a8caf717864a240248b9d153205440af8bc302fb1d745e7415f87aa1cbc0ae86f9178609f43ed813516fe0f4426f88d5019620e20a8c3d502fa057c1ea872f033616f40ae912d04fa1f6c3cd81350f1e1f6480c8853237a065c0548321037628441e886bd06e2286436481510e8644ac262868d08f20ff424b8a16837717b45de86bd16fd05f61ea872f02ba2f0c896827d0fb61d743cd82fb026a28843ec85ed032e2f0419086e102ef0f441b8415f94361ea42f68b7d0d7a2eea099c70b02ee04cc0af417796fe05dc0be8aed152a066c81e8a1503ca397c2bf8b9882fb0124366921b073a0c8c54187cb03422bcc72f81e513fa05c62b2916282bf057c5be4133826605c43b0817797422bec9088b9282e31d845c1415f971a2f1c69d8af482672be45c08b9f1722381c5e8407d866e480436190a680872bfc0f1807d0ae6307418f882f02c6057c80680431cbe053c1b283f2822715c43dc40d186160d62056d013135d029e1b08d36813b186c0178400811345ac05180e080b712dc278403d8b86433a018c62b1a7100ae315826d0cd9006e3719048800b006c142800500b6022401582ef00621d8401e801b013a00c43b0808914dd00c6002802b0d5e029402d809d050a12cc0188a771a7e0a32018c00500560bbc04e80a501121abc02d8285096629c44498b53019a34fc63a402b814a022402d809d09660a1400d802b0062222c146882c808b1d84537803da07a2d42018c733007a02942c8803111661644399809d011202940228737000a1c148a7805b09660a1400d86e9014e1b343b08d351dca04dc09e8a68814f068485c8cfc808b1544394881f23a6154c2ac8a708063011403f80050e0a1ccc39b8d470452412c01e80a700560294044805b013a12cc142801b229e16842c880ad0e5214ec2a883910642044c20680d10062126a089c1a10b7a044c09b90850f221f243c481c702e22f141d2813282e349cc248411394ee03563b08a6e815b068444f8a5502261eca01ec09d0c061cdc3998d59014e1c1403f8045000a351c1c8884f008600f43ab843705f20ad2053c07f008a00143998735015a029c39980a5246e1c1404e85d301aa05346a68508826742dc038909d166d03563188733014a48dc086805a814f1a3403f80a5008a0014142801b0b7a1ccc39b872b0b22))) (q (q (ReplayFast.packedGroup 6 0x310c8df8c9886e3102428e43658d7a029217bc5b705ed0d6e057915e86af17248a94317862e0dba028c3291cba0e346a7853f05160d9c028434f83360684597434b894e1d32056c0af01590d1e0748e86866b085c7b840ad815a06c2197c13d027228da18dc17b01ee067218bd09906d90c460b28e308617153c1b392b2845308a402442fb8e461e0c39342f78f8a26ba071c6f50b963fac0ae80e285c71bf40b2830a85971cfc23e42c58d2e1a5215bc5070da6348a159c7050905076e10b8e7c83a724dc49a916a833f1104094416b9f423dbc1be8fb282a3054457d4015802a2b5a072c0e5063503460f283ec8113490c1594015811200540ee81e501a1057e277815e802b022400a906d002a022467b82f711f60bea00ac015199e02240ed816b033e277c5a5874519fe1d740e38cf700924ae41ad419f811207840b5874503b600546678b4b19fe35043ae8cf723e6074c0cf90e52572139416541d3992a33fc3ae8cf70e8a35040f080e70b96333c2dd8317033e439495c83f309ca0124672815d08c20f4461e807d20e242cc171832307321f7482a88170f7e0c446d8419f8e8a0d6a0b5c16b002a067c4ef8c95199e02bc5a581d319fd067e0b58d01011207842e98b4b180a17340cf8cf70ae647cc6d1929b008632dc67e858d255e02145de86710ac208b427280490cae085c7e88ce502ba1bcc6cb8780833f25144a1890d05f505ae0b58089002a333c0cf89df169634042c3929b19ca1644974419f81120794701416b811233dc4a189451a02218c17d408981122b5a09fc007033d02261628089002a333c09f87a703be405c31d8ff102d60cbc4ef80af14d234040248335056e30141f08e6f248a491c7068da500da32da15bc2b70d6e207473b433583be4782197c2c5011204fc187c1df1fe214ec80b85e7022a0f3491442b79a020c3c672413f94d20b140448015199e0cd44ef832f19fe2d2c65b8ec70ade339420f84e11b5e10142c785910b2612f43f783cd254a2f2409f8d711a960a2418c82b71b3a49c219dc4e10bcd0cbe00a8ccf066a277c05784d5067601b45a58c05017e0cbc876433b858a0cde1e68e20866b22fc044432f8f3e1df407e40d983be03644d9430f8d423012162ccff01120c3c00a8ccf14d2325419a89df0e5e06840ef87a706b6408c2c98e4302ea13144d0878d0f261f5c42d877d065e339427091ed1a02012465b8c0507ae1bd403683b70e9a0b14081432f834226843c987f51b5a0fd46808941065d0cd639781df0f4e0d6c81185931c86168c8f9920705963402187ccff011200546678335061d0cbe4d0878d03061f5c39685cb0b761184265832f0d3a1a7c1a588150e961a3c29584fb076e17cc6da433583b616ec64a8a691696448c630879b187a1e3c4d08334861f0c3c64a43358ef2277a187c1db061e0cdc4ef8a690e5e005466789a10f1a40b419d83470dfa0cd4680433b8b762edc5a54337811234040f38542861f076c00a8ccf061e277c4d0878d205a0d1c00a8ccf03b60c3c4ef89a10f1a40b419d872f0b761c1469f869b065e0cd6672918b06ad0cbe26585da861f0cec5348089002a333c0f391f3061e32dc1978cfd03ce2d2c672804909ca196489685e70b221e6c3ce85390ea21e3c3c491bd0f8602a4032831d1b150cbe2dd84610b92158c20e8cfd0e5e2d2c024815707461bcc6be8d68861f079c17ec13302250b2e0248ce5196e12a460241eba1e60c3a0edc19b03422ca20e9d2e51809022604480d185fa33da04bccb109e5022656b8c9514d233dc044809701a2074c052832f066d034617b8015199e03442af8015199e16ec1e881cd003e076c4ef81eb066a31ba068c55f05ee05b4111832d0dfa2da469f88390ea6169439a81db01a2277c0f58948812f33dc04b808883a7044c17b4097812e0bda089c00521c1022617d8cf6802b00547458088810b0d3c2574015802a02242e09127010a346c1ad408594d202140448015224e044c5a787a706b5044e00a808909d2277c04285c10bca13748938fff059632ea042c0150112449c19d87a7010a325200ac01501123ffc65b401583a6005404481130f7214e4885835b867633fa0e9c08903be2d2c04485c103a643bc262857103ce277c672836514d1074e04481df169629a4044801503ce277c16581d306750b2e1ad8ce883a7079c4ef910b0a72074c56c819b05950d960ab85630b9a10742c1435b8582340a00ac08903ce277c0ef801519fe3ffc19d8113169632545348cb71a0233940ab856307ba448c2c087470346467a19dccfd0eb6340200accff0112077c00a8cfd169629a42e090ef098a044c7ff81e713be32dc37c85710e4e19546f08ce4802b02240f389df03be3ffc5348c95169632dc00a872f03a60cec02483471ff247ba19dc53b0a72353c1ca832122ee0bbc60241d39ffe32dc80887b9098a1c5c67240d182da0e5406881d285f31b7c478408988da022467b40e597c60392165c15703ce277c41f873710723ffc29c86ef19721ee42b1887719cd04361d08faa81cb0f2c08640859ffe170489385e30bca13a42a884c509ba277c5348b4b196e33f467281571bc2039477c870f0b0100567ff85c125361e9c1f381e7128a003456b8a69169633fc67e903d07a230f2006c57105961be445280150c0a07d400681f30e4e) (ReplayFast.packedGroup 6 0x7dc346803d17862a645e69293107e2e7439781a1063a20f4090800506b218fc35e86c9143a0b4400a41218d1a2a6441f8b9d034216c446a89a9107a001433186bd174e0054453855b104a209c3eb9019062e0ee201ec03d06261ff40ed803d02fa097418e83130ffa0dec09080350c2e15dc22886df0af213d4232841703ae35c40f686470985105e372817c86f70c4c34681db851e1b0c16b412184ba05f401e8035082e04842b78561089e1c9c37e83130ffa0dec0ed8048882f05f401a8247063a0dee07786ab015e160a123ce7d1d0e091c6fb423d86f605aa023c63305a6091c7d9403d862600d418e823d051e1ab44d386b70bee07cc12e817d0b061ff420b84970c2a00f486783f7106e40ec33680470b1a107c80384990e4e116c1ac86fb0dfa352c8f2836100921edc80f821723b63dda24cc6430896041410b80490fca05b40b281e91c1639b407b8f14882f03bc12e817d0d56141405788371ad639f474892c1042e135c639423d863a08f21d6c643075908f612e817d01de160c11e84970c2e1a3420b86e50aee18a422584ff0b8615ac0c3866f09321654322423d847a1aaa383d0e319d51b967798efb04763c3220bc617082e1a32336c56b0aea40ea11ec0af047a141473e92510cd918562c9914c847b18547be86e5047a3d6423c8e7a8dcb394423c8df68d0b3d8c7c382471c5d041673e8e2701ee3de201ac293063a0c4c37280350d0a352c08281d707d91a16372803506261a1416a88e50ba6037447186f91072167452180568d0b0c4c16a87fc83db17dc0f686848dcb0a7c05483070dca02f4383868d25261be405288390d7a005446988d5179a26a454c8bc3148616f42a98ba709b2414a383c68d02f91b9618982d50d1a2dba0fcc2d516da07e45b8459b84be3dea24dc05f0fc9110627b8445088216342cd80978936025a27bc4f51a6613da122c2451ab51b7e22892aa8d8b193c3e086c504611b36393857501151b1e2138d3f01e51b1600883250d711b0e96882d48d7f428c1ac85750c5602ca356c2d70ff915de30b868d011611442bb46ab99aa336c3ae8cdc81ab29dc06a8a788c8f152432382fa8d531a14341c64f080600b4118870500c220e42d0868324d11a8e32c817c8d3f09749498d3f043a196234ed0c91f6d1a567178e271c964b0c71d46858c861adc35985f70d0a43ec059468f86320b5c5b746158c2a3932346c68d12223dba346c68d047a48f47a5468d9c3208ec71f468188ca49fa319ce2f05a6392a30bc6330c2e3ee411d8f568ccb3d2c11e8f6e8c2b3d5411e8f7885070a0c72944778c2a3f4c30a847685ab199416a466d9cf608fc74946658cca3a941698ea68ccb0b7c16c8f6285ab3abc7bb82d51f11185e30b86328cbb3e3416d8fc88cb319647ab8e1904be3d2a32cc65904a6095472746599f72095c71f46319fba3e3416e8eb28c2f092411f8f4a8a0b18547eb86171d2911de23b8e9484971414318823f04963862141ce2f0506380231dce2f1ca60b7470046319eae393c11e8f7a85af0b5c3188f7f05a63e4216bcf891f9a0b5c7bb46358f42174c69f87570a7208b2319cf7b1e5a09547b7463185c20b6c7b1461b9f923ddc1258e4a8c2f11dc7e946159b5611e423a8e8e8c272b2c567875b1599129e2538e828c0b062c0c3854e8bdf1b5c2f74601952e1d8454e45fd95be17d657085f38eb62b8a2e8d19d12e91716315803e84ff00e413f45b399b233543b08cda8b1f0b04544458393d627a43ae89e286bf381c64c42bf95be4a0c56d40ef95c62b6c3ae8ae081d703bc6fb80eb1c0103be07780f51cc903766098c0b0ec2305202bc087011615e402b405980b2037212ec2bf24960d7c68a425193d2278c3b089e6849f093c70c825d1ead093e128824f1c9d10ce4c48309154500ce21980328b03048417a84b701bd15de225849684e309c432482eb020d15be2288561824213da2a5c989158601b44fa45338aaa14ca19dc56f0675150e64f8c7907a63042062c543130e03144bf4543817e0304550453f8aea41720f5c6f9253207aa29bcce3191a0f7459e451f89d606ca28dc6d3238229f2244c1d702c2122228cc77321d914561f2863888d315b423490488a27192417d450b879a2942284c13d135d13ee1d18b0a88cf3724233449388ba124a279c1350272146c00a44ef96ae1d6c5a944cd827202b2263c3cd07d512ee396872f195112ce3c4899a82bf14f42ea815e894b1c1c25244af909e1742256d211188d129e71a80e91d51128e24f866c80371cd42c883030ada051400d44138b6e16ec667431786420c5a0c7d0f70826063a17bc13905ed124e3fb83c6891f319430b44858ace16fc91680bb0c0615da0eac3d503a9120e24191c8823b184c08e42c98dfa0b2204ec47b013901be2db806e81a7131c069447f8c021c920eac72f08fd01d60ea807489071c2c587447d899e3782234c6c110f9116639c86c6886f2ff458280c31685103624f866a844b08841128e1f248209ca00dc01b0c1d102e410914a88132d0c20e8b3687f33ef47c382dd1d590dde53783771a110ec637083b087eb0f0490583c6876342441d843d7a4fa01221e1c7d721650ede1db9096877f13fc7f743b7893e0d621d8c6e1083605147a887e324a20d621cbc4ff0bd2170c22e90f086fb102c28e43778092)) (q (ReplayFast.packedGroup 6 0xfac015800124c60a8401a9293043e185a01ac00107d64964710926305420a5401a802b0cfa017c01d80910c7e185c0dd89a916de022c01c8104812300ac00090310c861dc48038465083e15d434b80350df220e41f685910b2e12540e483f7231a23c202fc00107d6496471082a1052a00d401581eb00be185c0dd8b6f09ea12dc16a405f8c8640c426d8770808f137c80d403d956e012201ac03507d500ee0188698806b0c6401a403981e218ca01ac3eb063a00ac000867d00720bd4359864b0d6e1094968803504ba0a84940803b049605f201dc08b1a9615d401d84528073000401a82a10c2e0a5418981f8806b0004015867d0482190c81886b1225e0004015862524e100ae1f58001052a00ac1f5403385420002015c001054200d40158001007200cc8a1867f0e660c0413a803105ae197c47288e30c1d00ce01a8301006500e63568301006b0c64015403385ae0372018c62d13a100ae02383eb006600ac16b89a500621d2c1898c168067185c00086251aea19dc924825c80633ecc7bb823b1ea500ae7bf8f5b04763ef2003c0070439009e65f8cc10ec232f2000c00107d500961278f3b1c6a095c7ce400186320002003c6490142018424d4001806a000417580070c9e1b141934007800e0c7401a800105d6061c14780251a7e1964083865104ba42d43664025830e00d4000828f05d603cc32c4007863a00d400082eb043a0284008868904e21d94003803500020bac10e80a100221a2402f806104e21d94149828f030e009427b84450d3e1bf4220858b0b2a025a012c4c1019604847ad82531f79001e7298e011c960b941634001863a001c01a8001084e39440128e95057209842018eb501d20bcc7c789b505b23f2a000c007006a009415c8f8f00023a540498fdb1fbe00ac0188e51004e061a018cdd71bb209840798107063a00e402a827f0842021a015c67b057a07bc1dd8fca8003001c6eb8dd9006a009415c82610c9200ac018857500020bcc01680a10dfa017c185402784be3eea003c31d004a0ae401a82610066193c20182f3005a08c4030805f01be269c0138007007a02441ac80a704450246949825104be03da01ece931f1a3acc07489b505b23f22013c031018610ac2a08d611a8a374404e809101d2009c23d803c81bf00d40198427004a0ae4130864f05e600b4118806100be34b469580c3002e001c0fa80df22b61c1441c820f0009037e2fb825d04261bf41ac872706c2353a061c62b0fc900ce18e8035004a0ae4130803301860c4c0c380df03fa34fc08b825f0ffa3ef47c382db1f65045e7ee865d0ff9037e01280df04be03dc1fc89b481ef0d1c75640df9d263acc31880e91369030e0198035004a0ae413080c304fe0c4c0e940c3806600d401282b904c2393c6fb80df018607f469f811f0ff9030e72982830c761eec4da8aa30ede030a06fc2bd05e205aa061c0af023900ce01282b9006a00060fa86490c560a6c130831301420874003806100be495c00087e4804b009406f8319004a0a7c7ac80350186193c21382f30462394409f811b08da062c7ed848b04ae00cc7e940c3804a0a7c7ac80c31fb603dc0c340c3806a19241898107018503de12a8fba804b0c7414f8035022e0bcc32780f7063208c409f846d0316122c01a82f3063200b42018427004a196494990b5077a073a0c5c64f04621a0c34086b6822f0a7c01a80f706320c4c0c5811703a71b1c07990b504b9062e07b8659030f0c640234025884e38bc70c8e010cf218743488833093a0094725416fa16a13ac11a411f9c5e047c729416b9c5e393c1418e531c9619e41dd411f85b6392a07bc0350c9209a408d80f70626041a08dc29f04d21d9432481f505e6269c01680a102de001c00b80610d52047c09f811b0e0a456c41c92bf0c4e1674002844d1a9e3c4c1b992c10a3e1a2a08dc5f70d6e401c05940f7863a0c4c061c03504d2087469f80a1027e0a7c3b280470236160c07b80350eca09a40508d330ffa030c3834121936a276c35089ea823718ec3fe4047808e4a4a07bcea304a63ab2075c0eb094d00d61f58319006903c607882d31d0203dc7c540f19f8e03dc74640df82363c5a065c0cb1d2203a475840cb81ee03c4732408385be392a02bc0391a6d011e4d2817c806b00d41f5403f8e361c748628056807b40dc0584035807a00d401f80470106032c15c81f3063a048431588d511e1032e37c883f03ee0c7418989a510721ae400e80cb254d020e9498047863a00f402386f9007e174c06f81f300720484315844311e20fb400b85010c0a020a090c6f90c7e1b3206fc03d008e1be441f80350572185c0fb8313134a029441c86870d72190c399801d20360912023c03f007a00d402381f300720c4c14780dd07da0b5c16a85c50b02014c6a580df010e18641d7818b030e1a9c25c804908a6085c31b8d8f20d2432a023c6171abe19c434e844b08ee125c2d9403f863a00fc46a812103e600f4949883f0df20c4c147868f0d7e029441c80cb06c2290c1c681cf0d2900fe18e8035048e048401e803f107e0c4c14789a5014a1afc36c8361071a1a54023861b009208f42cd816a808f1be441c8591134a07cc31588f100fe22c443c83fb015e074a01fc12106260a3c06e8685007e011c7b7859b1c4d00fe315803f05ad048601a82b904f6) (ReplayFast.packedGroup 6 0x27e0488a768073046c5ac400d8b823ffc01c85710bbe1ee42f181df07ce027c4ba8571098a01fc00689f50b9e29ec5308a7914ae282420e85bd03360f4451b905b002a029c3f5878d036e06d409a83cd061a292c1fe85af09fe131482e86fd0dae1c9c32a8d47033e192421c838b05f603d41328188814f42c43a581c4813f170401c85710bc63ffc3dc807f07ce00340ef80a71312027c08bc9eb13d226ec4c985bd18c2043e1e689ca813f17042b885e303be26241e5809e820b417496086c91b36005204fc9eb13d2272c4c985bd04b20f7400a809f1085030e37e8727071a40e428940a78b8200e42b885e31ffe1ee403f83e7001a029c08285c10ae2178c08b80c30ac6077c3dc807f0bbe13142e78049021e056c32a87270dde1bec37b813f033621dc6788c39107633ba09fcb5d16b62c4c460919d24fa458c00a8b2d03320e5a08bc0c30b8215c42f181df0f720f2c03685630092056c08b819b0246005437084f305da46d42de8cee822f2d6c59685bd034203248da80150dc213ca082c0390b8215c42f18fff0f7201fc1f3800d014e030c03681df0bbe131482e86fd0e4e1954082810f80da158c0878c3919de2d0409b85bd0336055c8da410f80da158c23e90a916b62c4c3f685bd0f1e4214083c3cd1659041636486fd25820d7400a83910b6e04e40a990dc818717042b885e303be1ee47ff8105166a3304661804901860f8c2de84f3108504162b8905d01871b2459a8cc11966066c6cd80c121da00543cd86e10f1e208c61440a78b8200e42b885e31ffe1ee403f83e7001a077c56180a701862b445448aab00920e6c77c40c381862b0a053cfff0ae21ee42e085e303be2b0c2b183cb01862b445718a89157e029c02440c38dfa1c9c32a8ad108fa2a2201cc5c11ffe00e426e87b90bca436c29c855103be005408383d1020a030c4fb8a3914161bb453e40c3802a045c061810f16b2048c3769028821f33140878b5e822f2a2c5728aad158a262c0ab806d133d041e41c83d10009041601c85c109ba179486d8fff07a20244374814d002a077c167810523d6045c083810f80da048a082caaf0eb62ac201cc03914ee00e403f85c11ffe173c08284ff21b6397c2b381df07ce02441e880050c1a438441c87550e061bfc20688890c06210463283cd058a4a442d3848708ce33e46aa82b503fe09ec2a38a1113fa28541408a12820b00e40828015021e0f44002814d21c2032c36586e9023f0cbc5e98ee481971ba451d8d21019604f4772410f8072024653c875b14f500e609f89e7027e043c3d381050b823ffc08f90db098a34442de83d1000a438441c8755238e1bbc37f869b111204d463280390122066c0da878d0f2242c43c48f3d196902468e38b37168602442048b230ac63cf42e4839b0f0a3494406411f827e043c3d381051ffe00542ac813902d605bc01c811f0dda2d0a0b7c1391ffe0f2c1a78ddb0f221e240b78cb51686055c79e416f87960d3c6ed878d205a350c5ac416b820a005409c813f021e1e9c7ff8cc519e60bb45af413f827e397c1f3856709fe043c3d3810500fe17047ff85cf07a2001430688390eaa438438186ff081a2224301884118ca0f3494885a708ce33e46aa81ff0a8e01245ce8af7019a2dfa09fc105021e00543d383d1000a053437490e1059e48240908bd30f49048658b8d670125043e087812119d9048e0cd815701d1048608781051ffe04844f38e5f03be0f4465f8b590586312a090c10f0242279a061c015132a030c6cd83cb13c1048608280150272043c7ff83d10dd2053408f81df17ea3b0a08fc1390072047c40587971bb60f341a7411f827201ec100848305da3312087c105021e0476677875b19e1043e08791f6822f00540ef811d022e0f2c374814d13c21d6c1678d9b162d04764f890571331045e3ad899704b2273a087c1170582043c00a8e5f03be046e5ae875b16b5043e267806d083a043c3c887fb1bb616140d084ab017a046c1e682c11659046e0ef89b2822f3ffc8fc410f827215943f08789100a42a40bc871500f5041e00a83d10dd205341678c2e820b27d456f81050bfa262456887a70b1d04167ff8ac2805716d401540f799462d6c66d8cef198233fc39881a30aaa0ffc14b870881e3156409c817a81d7111c6d040e98ab2376c09c8d508197359c06540df829a0b3a067c1a3176d032e51d839d148d03262ac81391aa242fa061c98b13de265412c89cc814f068c067405f80be282a050caad15ca27dc09d82b6813b0f741f18ab2812f0324257409382ae066c2db81392082418a048cb3700da265202fca7f07ba293202ac6f3070d00ee1968390807326f458a8c2b05da30ea01ad01d02461fe43ff80bd10261e8c296403387de30ca015c5b9199d0006015800107d600cc08782f104ce00d2019c033005600041f582f10eca498c20181fd1a7e1a8a019c03307d50006000802b1c420fac1339259006b1b1c12e8025820e194402a80a102de1b32000c3eb004a498c7109259005600041538295054218d40be87fd0b0618ec01a825301ed00969319259000200ec10f802504a20a9c01c4025843e0944012929280773884931802b0c9e08c400b802d000219f40fa87710d6600c42be403981d64a4c1508658804b03ac1568024806b3d6c75182dd1e6900ae00083eb054e)))) (q (q (q (ReplayFast.packedGroup 6 0x3b63768c3081af09644e44075801a336a01ec075007a41b453d40ad8e5e076203ac03d03be00ac81185931c86397c00a8d1507a20f340248ca5156e313a01ec1df0056408c2c98e431cbe0054056845507a201d401e80d713ea05ac02440d782ea06a408891ca807b01d405683d10056035c18e81df2046164c90385a308aa390c72f8015007a012437a815b01da14cc648927d187103b6614927d190900f6069803d158e2aec56984a9154d01d61e880ad0b4601fc01581df2046164c22a8e431cbe00542b88175001a043c07688a300ea27ca087c3d10056077c81185931c86397c00a800d01ae043c01e8c8907ae30c2087cacd18c630d493e8c8c81af02b401581df02ea405c7f8811524e902b60ef802b2046164c7218e5f002a074c0f580ad07a2035c08789bb0092274c1c489ca821f02b4087843f12e9043e0e983d1015a077c01590230b26390c4dd804924fa043a06cc3cd139d035e00689d5015b07ac0e981df0056408c2c98e430b52163472f801502ea15c400685cf07a2090c06c80ad01da02bc024816b087e472c0b0818f0f6e065403e84b501ae04d42a786fb046a067c1ff8e891d0a0de473f419f9852067c642416b94ae0cbc51b89af10021f5c85983cd149503b666d8049186232b452c813d0da610fc2878c8907862002056c1d307a207ac0ef802b2046164c7218e5f002a00340b9814d02d603b4056416b82e601240f68cda81db02bc09c81b102d603b2056c0af0272156405681b1185a317c259879083d7077c01590230b26390c72f801503d60f4483681ef1376174402441ef93d207ae015817509c2077c0e985cb2046164c7218e5f002a13e42d4800d07a241b40f5872d00920cbc0f681ef146e298423083cd149606846f190b283df02bc27c919d036230e43c683cd06ae068461141ed9862467452c41eb8056077c72f83d103a6408c2c98e43002a078e1e68049189a076e36d8ca283b3068440a403d955600f455f41d380560f440ef8e5f20da408c2c98e43002a071657089f5049a2aaa0ddcae113ea26b45554191801a2b220c1c6d51fd503d637080f5023505ae3648791100a01ea093c19b036e1e348168feb0091046e370811a823b0f8c2f6411b8ae200342df83b681eb436c339844506b1037e94f858d03c647cc2b885cf216a21540b28aff25d5034e3968731158100ae06f85fd005602ac00a84f9001a104c22a80d302360f4453b8e611a222fd465f814b10020f3407a411b81be17f401580ab002a13e4006841301a60f446888bf500f6366c4008b590b460c3c07ac4bb19da046c65040df801a034c66c402b81a600ac4f340d3801a03d422a80ab002a05ac06985731cc2047468a86cb19ba330c310870d0cae0c140c88bce81a705ac53d85fd01ea02ac00a80df001a11540b58cdd082605bc32088070fea20040c183ff0d96079c09c83d1063a1ba40a68eed22a243dc09380d309ca04720b7c4551985037e0b580f50156005454083d10dd2037c62a416b8bfa03d40558015001a1154378875b02d615cc8178e6102de33042628cef083a0f446268bf50e320c1432b81d882d71d6c53c80f501560f440a686e90eb600541678c4c81eb00ac8fb4091829a1ba4167405f88c243d2015c00d00561c8486d8e5f03be17f402f83d1079a0d3c04885bd01ea26843c68791205a1e245ac858714ee055c0b58c5319ea04dc2708f3d198d05ae8918ca081eb338452d8b3b19163184619409194fa2d7c68b8cdf18a2329c2dd8c6080bf17f40158e5f03be1c8400683d1079a017c3ad80f5015e2d746278211012103d661b8a5f207a2cfa02fc05f015e2d6c0cd89a10f1a0244816821102ae1e648b3405f94ba30d459e85370aca04dc1d484628057003407a816b005606ec00a84f900be07940e983d10dd20f3425d81db038a0abc8a88195069e2fd47918f1f1342361423891aa832b07942b9800d239605849228194838b076c0b580f503760f440e980af00be079400a800d0dd207143a08e7883b706ec0e9805f03ca03d419d906d16b2161c67641d381ea003466c405f83760054006816b01ea0f440a686e903a6017c53b80ed82723b0c9028741055e3b0202fc1bb001a03d40b583d103a61ba40a6801503be0f341a789a10f2220140768a3900be0e02076c34f01da080464b848304b2314a0e9c6e9029a005452d8c3307de04e42ac86ed1d86077c59d41c9a1da02f480541c58dd239e473a86d3082239c461541bb81ea2b7a0b5c0f5001a2b94209801502d615cc0f28d1712d2337c4b592af015e0f44628813d030e2d7c21f8489194e32040cfc1a1253a42ca0c3c0af0b0e066c8af8cf309c233120b5c0f515ca00341e88015082629f466f8c510272156405781b1015a1e446628789100a266c03d850d19020ff40b5848303be212488c416b827202b46628587024636a467940f581ea00542ab816b030e0f443ad906d16ba06663768c4e8317003466e41878be605ae57083d1002a061c0b5418983420a420b5c00d02de338a07ac16b0bea005405781890eb603d41e88a3d05220684285418982d617d400a83d1030f02bc7d68c4c82d705ac0068ccf030e338c52f8119079a323a0c3c00d02df1d6c66d416b801a184a09fc0af0f1a1fc40d88dbf1b59046e0d0835681eb04e421d907a801b3a2c00681e709d1) (ReplayFast.packedGroup 6 0xf2c07a8015082613e42aa80c321ca034c52c92b919b61cb44ea84e51912012466583dd0139034e0828259023a315a061c1e503ce035c4b840a78dea384204ec6f502ba1074408880f1ad21e8c430834b23f9016e03a802b01a6027405784d500b6066c4d087910f2620143fa83d1014e397c00a84cd02961fcc07240a780ea0f4402d819b013a26843c6902d25e21f5c06980af0b7600c40158571001a07940538a79024e28a40618321079a292c1ee819681cb0ffc8af814b09021d0451d40a7833626843c887890fc2071c26a80af0b76039c2b8806d0ac6055c2668181236a005409a81370b7e123c2428667061a49041fe8df10fce10f202dc0d3013a01d401e802b00b6397c00a84cd07a2282458982e3027a01244d788010fae0f348598b2c80b702740698075006200f4015800d03ca0f9c0538a09015e039c2b8806d099a005486d85bf171e123c2428df91be637d43a58dfd00b637b416688c116262c0c09b839b074a37bc0248af70c06417437e80c3044a1daa053c1e5007a00ac07a8015099a282204ec0d300ea00ac00680a71cbe00542aa809d01be0f44076819b14ba30d417190a10306318a06fc03d001a2ce2053c0d300ea00c401e802b001a079405380150236296459c819b00da158c0ab80df0b7a46d409b8c3081bf055c61a81371e7a1e1481691f1079a14da069c075006200ac2b880df1cbe005406780af01ca034c82e86c91c6e295c3da836905c50396018803d1669037e03a8031007a07940678b35033626843c6902d14ae448c1e68c8481a716ec09340cf8062003465640a783ca01d401e800d0aaa027452e8a030dda0f44518409d807a00ac2b8800d00da048c59e809d079a2c9a04ec12303420324168815b0d92417458d40758062172c01e802b001a01d405390e51cbe131400a84f915920274561855513ea262406f90ff09ca1b240a588011512012456886f520d50276006802b007a01d40538ac91cbe005427c90e50b9615640678ae107a22a240ab898909ca2aac09d820110022b4420e809d02a9033e0188ac2814f01d40f38988813b1d1c4064075806200f4015807521ca397c2628015014e064404e872d07a22b0c4fa90ff05c61b240a588010fae2a245558049079a0f8c0678abe813b0644053802b00ea397c00a90e5098a00c401e8ac713f22a3487f86c9029620043eb83cd07a2034c56092b9013a2abc0d183b506462aea067c1a31a5d029e03a8e5f002a00c401e80a707a22a240ab8ac300da267c55540a7832200ac03a90230b52397c00a8031007a2b1c546806d02ae0f341e88ac1155e08e409d8847068a437203ac1e513ea2b840f280e7006200f40068ac31512152c0ab83d11556267c00a848f079a2afc1ee8205047239043ce8343200500c60188075014e039407e872d0056397c00a84f9001a104c19d90e508aa00f42b8899313aa276c4ba819b1ada0d5c06781350f1a200442889bb03721b4c08ac74308f6144207ec0750229039603a803108aa07944ba40a780ea11544c4407580ea029c057816b0676397c07e85bd0062172c01581750b0e049c53080e5257105d6057802b1cbe005427c833b21ca16f401e8b41141211846b68135079a2cb40d080ad0f1a06e2053c02b02d64394262833b00ea03f42de8031007a003459c8a591996066c6b68135036a029c3c6416b80ea03f4018803d005607940b580af0b7a28240cd8587024e268453086fd03961e348058405080640b405e913f072905ae0f28031001a296207ec075007a003407e833b021e336a07ec03103ca29e203ac0310b962b8439681910b7201d40158e5f002a13e419d90e5007a15c44fa8a8915a2118406080cf05c601241e68d95157d033e6b6836906b21c8c228909e80eb00c40f289f4806305ac03a80311cbe00542ac80cf08aa00f44c980fd033642e44dd416b80ea045622a89e880eb033c01580311cbe005409c833b00ea16ec2e5803d0ae202bc0d88791100a01ec364905d02d6049c5a08461022905ae0158571019e00c472f8015027201d405781b10f22201403d86c920ba0f440f1403180ea033c2dd8455007a00c40b58daf201616fc05e8015027204444c9416b806201d406785bb08aa00f44c989db13d2066c39680fd1376479c411874b0f1a0d5c2ed84f9027f131486d801481fb00f422a8993019e00ac1e580f51396096400a4031819e01d422a802b0ae20034057813f1b5e402c202841f09c216fc05e8031254a005409c81b10f221e4c402877d00de0ff46d2845300ca014c33480fd11d211d4735413f80ea033c05785bb005615c409f819b0b0e049c0e58105176a1a9461c413f807a01d4067810f0e5a02bc2dd817308aa172c0158571001a2d042658461022a00542df80f5027e2c4c09b81b10f261fd46d683fd061a0f343018b2d1bbe1494056874b1a91045627c813903621e343c880ad100a2cb410083cb1625043e677858716b500c601886ba819f00ac0678daf0b7e00540b9803d1512055c1e88aab038a06ec0e585fa819f11544c48ae10e5a01d42dc803d079a2a2456880cf157d01d60c8803d001a01d46d7900b0b5216fc05e8015021e04e459e81118336146203ac19108aa00f4015800d00ea043c86d80f5098a2ce44ea8ccb1862066c053878d1045043e0c8803d001a00542ac83d11672)) (q (ReplayFast.packedGroup 6 0x158c6ed878d0f221e2440284f9027201bc406842f02f500ee380803a811f1d7465240798d921b842a2801480e301c4159407589fe15ac18540719a7e100c0d7406d8efe3dc202dc4ff0ada051402d812880bf030485f405b8ad20df2021cbf91a62323201ec00d1a0d00ae2b48370801b00ac006803787a20292019c53d230d003601e80370156005422a802b0f4e00341e8800521c200cc021805b1cc2001427c8b5918962fd465f804919da173409e85550296057420e815510022ee4406405b808600ac01e83d1000a438401b80ab002a079c3d38e0316b2024453b4043801a00ac01e803707a200cc00290e10156005422a87a70086398402d8bf500922d6c660805f19dd016e01b804300563984006803d07a200cc00290e10156005422a81e70f4e012418e83cd011e1bcc0ae8d190a6630e490d8c90808700ac01e803707a2001487080ab0dd200543d3814d0086032c1678120808700f4055814d0056001487080150d96047a019ccd9000a4384055801508aa1e9c03a80431b9600cc5d78c3518c60e9c1d94033882600cc6188049027a0e7403c404383ce380c021403780561e9c01e80370e4215cc0f285e7010a0f4402d806d079a01c44ca89ed137a273470389c280e300543d3807116b2312c2d78ca080e32d7c0c38c5080db016c01b872107a200ac0f28085007a005400684130f4e0f340368071137601244e5921b132501c64df89cf18ba2712036c3cd0aae00ac3d3803d015e01b40248071011f2c4c62e8b2c80e3066c37681b72312308a036c06d162e0624598406d83360a440db8c272312308202dc00d19b20f440158037007a1c8400a87a7001a155c6188b390dda336a01bc02b0f4e00342e7805b09fe436c72f85670b7e0f4400288390eaa152437f88890c0600dc25885a7079a4a4201bc60309fe13c423585a7025e48d401b8763011e1b9a02dc02b0f4e00f4006801507a20014374814d21c2016c038806d25d2024451b851b023e29da048c091013901c60a686e9090628240388b5f162a4674591406d833601b4053857f14fa298c763897680db066c048855900da42e4054405b80ea016c6198cdf0b56296a060d03f0c4502a64de85871875016e5868a0300b62cf2053c96f0b0e28ca048d067012101c6385813900e213ec77240758aae029c03a8a310dda2972053c70b161a01c450140a18336428436a81c2813b024c6cd85ed24060f7c1cd8bda8123066c83c812080eb066c8339079186901c60b98507012101b6679858713d900ce66786cb0065016e8ce8b1a807b00f41e8802b001a0294055801508aa001487087a700b639845648ac31512012456f8bf515a2017e379815d0609016e05586e9002a0014870814d155627d416780a107362ae201ec02b07a200f40528ade807b0f4401580050f4e43841e6803d131a26144c0897d2436260a01ec3d10056001487087a7079a0124379803d073a2afc54481d50fa602fc0608aa725d22b4a01ec3d1155500d62bd89f48063038469f402b801a00ac01e8031006a016c8728e5f098a0054209805f07a201b4038819b013a01d42728d1519e20ffc27c846114f643fc364814b1002201c1ab87f5059501d601a800d007a00c402d805f07a201b472f801500e201d42aa819880eb066c4f8835b18a901c6006802b007a00c401a805b00be0f440368e5f002a13e420990e516c22c6409e89af1002202c3cb83cd16661cbc0d0835703722d1c05784e513d501b672f80150aaa2cfc67186ed186d017e018816f07a2003401a805b1cbe0054018803d00be2d744f5858719e20cec661405f967e338c4ec8caf186e066c19d86ed21423334294904c80b700d4018803d001a07940f3805b07a2017c08b897a80bf07940f3805f16ba29ec05785bb033606dc3c8878902ae3cf409b8c4e80bf2cfc6718a5f13b230dc0cd85bd02ae01b42b181372369016e0f381e5006a00c401e805b16ba27ac0cd858713421e348168a7b19860724678405b8062062a01acae3006300ac03a807107a2033c8728e5f002a030c069809d00621cb402d84e5079a00d45308c3919220b8c09e83dd014e012201ac19b09f216ec02f8357006a308a02dc07507a201c401580cf1cbe005406180d3013a016c4dd8975027a0b8c4d7804910021f5c1e690b31395029e05389ae806b2004284403180ea01c401580cf1cbe005406180d3013a066c87284c507a216ec02d8031007a003406b84e5079a0c7401a40a7869a200201ac5cb194633bc07b80a70e620f74230841d00ca02a401a40a787fe15540538a7881af25e44df82e3027a27144d788010fae42cc06c40d380ea030c0cd802b019e397c00a84f921ca0f4403885bb00b600c44e984e501ae1cb46148cb3027a1b4c06940d780623302069c3570f1a200442881150371030e01580cf1cbe005427c90e500ea0f4403885bb0062172c01e8b35018613945ad8b13168204f423089af100202b408340cf80b607940f3897500ea0f440f3805b007a045a061c05b007a264a053d0ff0d9243ac677409d83360bda038c05b00ea172c0158571001a033c06f809d13aa079c05590e5002a139427c855500e2336c6188a59199604f436982e3083a143c02480a7100101c608e8d9b02461b2403883f120ba0c7c5c4409d80ea037c0cd80cf00b6172c0158571001a) (ReplayFast.packedGroup 6 0x36408a85d3000a0c548a1873b00921a6c083411581ea0394058802f0ad61d743978c4f04fa01240b2905d022a045e20c876b044d045637e802f01b215ac05880e50122175c66184fd0ffa453c25282fa81eb024407280b1005e17a43ae872f17ce03d400290e12286012434d80d9020f09f41a98c3911ea45aa07ac0e50122039c05ccc4f023629ea058c05316b60394029876116b2014c05280b0804f175c01340a78ba6030438284ed0c3242f442e86531b3210a2048c091014e175c2c1800521c227a402980491376264c70389ca80f7014c03d81e10bae0124191815d1e0e1f6c1cc8135054605f2048c31d0d260242053c02f0122175c20d835104a102462eb80a7012202e412880a50b0502e605c8ca3017203a400290e101da048c02480cd14f103b605280e98b6244e489a8c611a2902e63ae80ed0172029465240b981da02e418e80e881db1d842eb825d1896035400290e1024d03a63ae80bd814a066c2d8913914f6124409b855f02ae131408881252369029e01785d70142094435e858281430c74026409181da0f440298b2d00f6044c050406f894a3752009c013117900be074833f005e00542eb80f5020e029c037825d000a0c9480080490d360d4c04880dd25d233ba048c15d067e154c1ef8bf5091901be05380150aa603a409e802f020e066c7f280f5067e20fc037913505c601240ae87db07c63452037c19b0aa616c40ab806f10424344268809119b63304871900f21d9029e08380f501d20cfc00a8117014e1b3c09782ab022602f2053c01501d203d408b86c9020e04f419f80a5014e2154024815d03b621fc65540a7814e00bc07380530bae07a445d40a7802a00bc07480f5022e1b242a981150af2428c82e80a6822f154c2974115820e03d400a80e9067e02942eb87fd226a145468a4107822e03d607480150aa6014c36987610dda4714596807b107e2d62053c0530bae2d6c12e87fd017e012440d8c5907be1e7c81684c509b213443de88251982438c053841f0d360ba40ac817c81d3039408a913881c707a4099409182721e6c3ce878f0f120c6a037c8290f12209c3c78825205a066c09c815721da4b1c0ce402f805e01bc2eb8250805f00bc41f806f0bae160a037c13b01ca00bc00a855300a601bc41f810703362fd4425406f802a04ec09e80530bae01ec0cd878700de024417f87fd01c6320c0ae83df0fb5038e00a813d07ca1124024409180a601ec0cd87871a2a014c03d85d704ba038c024406f80a601ec0cd801502761e1c2eb825d01ca03d489a86390122014c03d815703361e1c2eb825d027a154c2d890a101d241dc6cd87910f1e0e943648805104e05f403790d10ece10c4664409180a601ec0ab819b0bae09742e387491b360244364853f198104ee072802f227220fc0914131938e20244dc408d87be0232083cb590ec22d6a071c55302ba0f8c27384c51fd61e743c4879b203213e407185d7226a04e4046806f02f605f41fe842d00ca115c66040b18eba2d7202bd1e500ae0632017c02f016204ba017c02f01ca0014870801500a6012405880bd162631745ac40bd8246012409e8fa681630394052802e8143014c589828d141100be0838015034203940178c4f0f0e3452017c095034213e42d885c70e620f743af802f189604f482180a10fb61e343c780bd0a62216c40a88270e9a117c195869b0942131425f8cec805f154c0179139238a1b6c114402f812a1d742d8802f18c229e2017c02f146d0256029807b96ba1d745ad402f87ba1cc40d0855309f216c42e381392246055c0a7879b0f3a48643c7901910261e240ce806f012a05ec017843101621dd481a807b0c3e100208bc05316b503d60f0816525761ed409882228113022415d4053822e03d402988fb087e04be65087611945045e07a8053022e075c0b081d10f5a069421f85a510721bfc19e87550532096c1e888f907e23c0c0078399009104a61e9833480a7014c18c924f01e9014e08e80f5035215e408b81d702c217542eb87ad03a2167c0298d7f02520fc40248313001e44e490f87fc825303d40eb8132823b175c12e411781ea075c72185a521c203d421f81d702ce045c19f83e902c231f40e883f106321f7a08bc0f503ae057c099811681eb175c08f80f4822b029409140f581ca0474052800501ea438409181290b6204548428ca282531d84093c28d1941048e4018c4c822b157c3c88789022904861d2806b1c09047608e85d7023f0f34000411d81ea07c408e8121023e16c42eb825d0b06328c0d08d1d00921a94426817c8243047407a811f0bae1ff412e8d150242328c190832320e60122090c5b119460684842873107b6206208fc0e52271047607a81f101ca44e408dc75d0b62175c12e8583194a0684248828d0d4a136437e817d082a330a07ad13301ca029407a4117a39a312a08ac99b0091042637a83e122b1041e652875d194502a6116822f09fe02a207ecbf116ce0d045f040f7864205da07ac5d701a903b62eb800081cb175c04e40ad8b7a02b2070c3d11ab501561d1805481a30034068401f87a2007a06fc00d07d9036637b85ee81af0f4472e40d387a20422067c3d106e5032e1e8836e81870f441b640c187a2137a028c3cf00a102ae1ba81a681531bec23f40a7914e16b4660910919b502761e880008123))) (q (q (ReplayFast.packedGroup 6 0x160a053c01b01dd0156027805501dd013e0e6804e810b29cc524809d0171013e02481dd00220afc00d83ed07e20f4418980a70732042a022c0450f9d0046008804f001e03940e6817c809f037c0088579009e05943da88650dfa0fb41e6905d117600941c9404f9176013a02bc04918860d7c5a8404f809200441f683d1009e021402b8579079a006c3fe80b1042e0f4407c80a91df9028e0738b1e809f013c57040578af2015c1ac872304de427a027c04f010b0734008404f95c61d7456d401181be097404280d101c2077407481510022180400d88d1119e028c02740e983ba0afc00d8c7303ba0afc00d80e101d22d4c4ab895301460972074c1dd057e22ec1d0801b014d039e0d08b5516021cbc000837f07a22c42053c25d014e037410b806c81c307740de80e1001e039410140e181be0382072c00d07e5038e703809d1889038645d81dd01c20afc00d8c9b18ea27946068d0b042e16f47038349188a04d41e8818d01e63bea070c2bf0336037402486f30219035e1d080cd842e0f7c7b840ad879a1cdc00440a182ae263c7fc81c0811f023c64c409b98ea03345a9408d905a310a034c05f1a19019e09b815b011a25444aa89e51936342c7a081a10b7a1cbc85f9163216e1e343c885230a4201a403387d702561f2405683b91fda0d5404d86d10ed1023609b8c9900be341a001c5590272023400180a081a70f943d440cf87b20f545f440c7939e2cc462d8bf303360f7c11b90d70f3a1e243e880c701fa17842938faa818f29347e88a2481872aa410b8abc818326244fa8a8904362a8a05ecc49188902ee9548a74817328d47038a06816f477c64d402d846e085c01680b187c2150a016cf670bfe00b40fe8f851f3e0b7475540a7809203741e98c9880fb01f460540a1932e2c94583806b02b620ac8ca817e800720c41f28002811b320c60d808d16c1025e5ef8c53017e02562b28dea812316f4352401d82721564418819b213a1e1481681311fd60072044c309145101f618489e280834a9c6b8401d93620f944c840199f562f72008cbc500a62a6a004c01d0022002400c8022805701f40158040810f20fc933407d9bbe0a92015c5c320fa48cc7d28289001602ec044862d005501062b685c320fa010428e81431fce181c044404180fa103c020802a80fb02ec044862f005501ee03781652012014437e86dd0b320e54275849280eb036c2f5406f8662108a02dc28f1ac501562eb811f0035014637e80750729008e80480228077190c3ac402b85620aec1458698802f0ca41c6802b002e35da015c0d705160a241948459004e030c065814702821b8c115402781ae0a2406983d120120834107884f00a1006e01d805316b6006c015803b00f6009c02a805b02464844024405b8056068401d807b0122337c640912d0f361e3c4d0928f13d9015603e8d10804f006c015807b0122175c013805b0aba0d44128804907aa057402a4027803600ac01d807b0122175c6f480271a221574128804907aa01562d984d709cd009e00d803b1bd200ac03d80910bae097402483d5225a0c743ce87890fa234442ae84e70b6629e426484d30f860154677802700ca085427180dd17660d8a00dc03b00a62d6c03d85d70036044c12e401b80de01ec01785d700360972037c05b005601ec037807d8bae0354844812280df014c2eb80a101c5016e01d807b1a2100ee3b0803b00f6014c5ac403b80f60394083802b80f604ba00dd07f03c205142b690bd02ca13fc2e983030e0a186442e803b06ce006c1188263018e033c37180a68037059401d8145018215b42e984ff06ce006c88a90bd0e0a2174181806f15e21abc371802b00b6021a03dc02f06ca01ec03e8ca280271dac8198013032501f6047807b805e024404b80b1012a02dc1d8807d034244e402483d5225a09f403d879b0e6227c43c789a119c502de04a80b1012e02dc89c8049019a44d205bc0950162025c01786e10be2036437780e1040e37a42eb8049226a05f41ea912d073e1e7472b87d1026a03dc1c140b18122025c04a80b102ca00bc37e81a10ad613fc02985b10bae336c94785831342043c3c790cb104e208466040b1805e4b0407440978bae00041e88095012e16bc89c4097812a00bc2b580910dfa417416487270caa025c05b81650d92175c00083d10eba337405885871986475487140b7812e039c2eb800107a21d7405c4097812a1d740488097251e27aa04bc75d012d02c639785b10b8e156c26985d9104a209c414878f10a61f848de874308f611cc21a852b0159025e37e85d700020f44017913913d633744b2896714f60c7424880bd09a6132405b8cc3012e438a048c09101da04ba048c053005e039407680f5012202c400291430d360d4c2e185d30e7617a400291431242324406c916a81eb03b4651808f01db03b407a80b101ca024401785b1022a001409190e100920f54908912d02ba40b43ed8825026a102a08ac11d01db039405280f501620394048802f0b6244e4076804907aa44b40ae827d205a1f6c3988825026a208489e40ed81da00bc2b5905d022e1bf40768165005e036407a80b101ca02442eb8cc109fa1ff4252914f036503b607280f501da02c207ac0b101ca03d4083c72f0bae0974401800504fa438402440f581220394058802f0bd21cbc2e1805301ea) (ReplayFast.packedGroup 6 0x40ef81e5001a173c0048e2100320094008802d96b600b40cd8d110756028406780c6805b27b407089cf132e27144db86f303423eaa012c00d1c42077c0f285cf0022077c0f2802500d600dc5968049034216f4006815b073e032401640378092066c03585bd001a0e7c049802d802a38fc85b90db01d6022a012c1df132601244da80e103363eac37989e6803300040068e21001e077c0f285cf003200462b886f90f5600443934019809228243bf8037005a28aa009c337001e00040ef81e50012004c012883f000701240f281df14f215c42e7839f0006005427f80e5045a010400c8b071dfe2d8200cc06b073e066c05a91f10f3a1e242f081790a4e04dc00c4041932627c43bb89b6804b009404f80390152009c024806b05521fa460c40258efe00940248c15073e03345ad402594fa291c50680d71459004e19b8013107e012400ec00f00120004027857103be173c1cf801d004a2c0c0cd8091012600540728bd8804b173c2b8804f073e01ac01281df001a010402c4025804a349c11640599dfe2d7200ec39f1326007400a84ff045a03344da404f8ae2077c0f2800d0b9e25d45048a290092010605f803707be07f46b2822c80270cdc007800103be07940048013013e00e4054819b007e01243f483df0142344a01fc76d1825004e0078009000207940ef8013066e0034056910b20020fac3bf85390e0600fc027806b00920cdc007800103be0794006839f00821d0471f8fbb00fe1dc2020c39f066e003c00081df03ca003400490ab002a16fc02084a31c4a3924722805b047e385a027c0e1136a012410b806d07be264a020d0db0b7e0034045807f088e3ffc3b8902106d6484c15c403f801a28240168a2b148a00de10b83df1eed00b602480d71451004e19b8013013e00e4054819b0122025c3ad8c4a80270cdc00680ad0e6e442c80083eb0efe1c0c37f83f5051e408403f80130052042c0054029874a002a009ca3700163bdc50f8a448017199471f4001801e002400581e90026047c0298d0703d2014c01a8a6f0b06023c0d0800101220f4462140138012003c00581e900a6341c004800f001607a4029811f04a2326400081a107a2310c0488a6e801700a400781d7001209742bc802d02ca215485a80370082388411383d100263d7c3608d592066140c0c9800b089600fc2c585348083006c0b2825d0dfa15e40eb807d050a00041f38040806f21541e68311066e0b8c03a807a805b00a400781d7001200b419b801b1a0e0124047800107a2310c7038b50805b00a42c1800f00121ff4184811f0036012401683e7000100a60148035806e0002014c00f03ae00241288029013a044a014c049006a00a403983370036327468584ad16a900a602480dd005202fc85783df0f3a1e7c3e887bd1fa20ba4685869b2002006a01ac03500e60cdc00d8047811a326201ac04901ba00a405f90af07be1e743cf87d10f7a3f44174869b2002006c0718c9a8053021c00d80a316550026570800f00e2079402389f5012a15c401486fd0e4e0b248d6800d1c42077c4c4806b151202ac004808b080e02cc1c68035074a2aac194836115c6013c714823b1c3500d67208e251c8e1d2c1708aa88013003c04a804700e200a40068e2103ca27d40ef8a890b9a262403584330ae21bf439382c9235a3ffc0048ae30e5a013c5518035157e2b2405f879f0f46068c2dc8bb70efa2b4408080fb080a11bc23c82411bba1622004c0c30a7a2a244fa898900d601d42b886fd0e4e00342e7806f016211742498aab0dd600242c983a500a20efc6d78059018a37fa014c00f00e2077c0f2804713ea02ac1898989009200a454487e9154502ae00683ea80e303bc023c095001e1be401b8e21008e077c2b887270066025437c80470ae21c9c3d5800f03be07942e9801196420042023c00f012a00dc023831500e207a2023c095107e38840238abf0efe27d45518049073e04a2023ce21012a003c308863f079215e437c80a5107a26942ce87350166190c35a90cb030a22c40234095812a17f2014c029157902560078095057e00340f281df1c4202ac56f4095879a0c9471082bf0efe07940ef89f5012a2ae45528a8b07be037a04acaa31512035c024407f811635c48054055833601ac5f78055194100ce2b882c921c2044c69f80330b4202cc03f80db2009009e0358c1b16c2025468b401780de066c04880970652005c01380151c12032a072c6e10be20d6437d885e81c30eac1cf89c281bf0e7c19a40c38df615d45d440b587be0f8c60d40b19c624684852404180820e52027c3dd046501066dc8db7061500a64fd8aa9151e030c1cf83df10361e743c487d1212a178200fd0e10e6a16842ce8d3f0e0a174c6e784030052193c18580610d6a177425e4011814a0be435e801e801f003c02780110162077406f83ed07a222ec05a800d0ffa006c537858300d60f4414280e11a1e01045aa40e1988602443d4829c81bf02c41f680d1801a03ba060c0bf1bcd025e0358c530756025a020c3e5017e38340208e9e8173005c3ce80150f1203c2058c2fd009d02ae0608abe815347dc4f340958336015605f83ab0129013e06f804f001f003c1f8404f809202c40558055009e0044537839f01520c4c32d83768163015456d40ab80aa013c00891e114de02a660582170156)) (q (ReplayFast.packedGroup 6 0x2005c00701a2000a004c00700060f3400680a6800f001c004803d0005002600183cd0036000c1e8800d014a0afa003c00307a2044c00183d1014a0014000831d18d6000c1e683d1001a0afc00d800e800b4a3c0004003a4b20006002800300020c642638ae10036341a002c0050001000e0008003000b0034931400380020c64002800b0dfa000c110884d07e209b41ca4003800e0024002800b00020c6400880130006013437e816d07220c8400d8c43011e1ff45378137111e0f6c68440138022001c004801b000a000418c81e9039a0a1432d801b0b7a310c53791e716a100460048005001600040b285790dfa215485a8227072a1dac13590bc801702740038009003600140008319014a002c1f881d70b7a29bc024808f1886056c842813707360684191878d0f2242dc84587cd0f920194293838506aa08540fd82728017001c004801b00ad001600288cd0001001612e8113000e000418c8005023e006c05e80b718e60fc470384ef03ae02ec09b927d00d100160038005000208dc004800b193206840248c43002205c406a401194e20e6c033400f8092011464c8c4301360212005c0010632493c0048007000a011a004c0010632131a002c0050ba6000418c801b005e014c1e691dd015a13fc0f4856d00120a1c90787ef24660fd423481ab0c7a17e437f8143030a008c3ac854f002a017403140098ada402427f80050ba600241058209001600440078593035618f4011807702c609dc03080130a9d002e2b684ff002a002c330800e802b40242e98593035618f4011821900271bfc834828b07e9003e1e2800f078e0a2c80485d320d21d64009864f0c9a181413b4013878e0f14804849320420ccc01181631aad00462e98d790cd6153401d400b878a002c007c0210c160ce2005c3c705160f1480485d30c1e41a41998219004500262b680050ba600ac2e18009001609d40d68278801715b427f915d093e35e40c290488013020428b8279201a182410c400781de000415f8003919a0292000c001179a001c000800f001200340f281df0006002c8d686fd0ae21b243938e21006600440728015143a2bdc71b89a8802316f450e8af7135200445b780d316fd00465b98b85017e04dc088400b8006003c0048007000204b40ef81e5001a0e3c8708e210e56007c018815306422bdc0098b6f05de2e72003c001179a0124000800f0012077c005812d000600340038e2115ee02640ad817322ce1ea43ce87a30f12219c5e78b6f16fe1cb402580e502121a6c00a8bb5080a073c078400b8006003c00481df001a173c00381730002388400889a916de2bdc0cd80bf21da01243cd879d0f1e1e240058b9d1796046402f91ef1342005409a8ba708322eaa005c00d07d6442c80083070a721bbc34d819b02b6003405f83df10360b9c3ce879f04f61f443be92330782177c19084c50706040407f83a3135602bc7ff8bac801300040be803500024a4a003c001001e001c0f28a1c800f00040078003000e080c0be883f2525001e0eb80531435000e54c80018002003c0ef800b16b6003c004800103ca077c00680031c4200640058a790b9e005c2b891ad0dfa1c9c16486c913d238dc00a84ff0b7e4b0486d83bf01b2001c2628d470dfa1c9c9608f6900d638842638051060e05a400e80bf1bce43b200ec06b18362f7409b83a5024239040a4874b245a0eb47234017833602a40138d1117d60282005c00f00120004001800d1c4200640ef81e5003a005c005803913262cb48d681a1012201e4589400b803207942e780250ae246b437e872705921b240058e37002a13fc96080d9000e351a005d1ad0d9215c416486fd0e4e00342e781051b3647444dd8015000e0e942df83bf1ed2002a012c157015200fc0358309017e43b43ce879f0f121df4078813f0201005e0078009000207940ef8003001a388400c801d0b9e131c0378017007215c48d686fd0e4e0b24058805b0dd647442df83bf000e00a458940178006131c1838001001a3884037800f001207940ef8019003a173c0ab80170ae246b437e8727059202c402d86eb23a216fc86d83bf000e131401489bb00d6313c5ec80c12301005e004819b001e00040f281df000600347108019003a055c03a80a9007e005c03580910eb6460405c8c4a803b0034710809f12ea28245148571011202fc00e8a4b25ca3d84057879f14b21df47ff87b914ae371c8c7401d92ea00347108a29017e066c044809f0ae20b2437e8727235a173c263806f00b602c437591d10b7e436c02883bf000e13140a9800b037e48f46f3401983be079438290e1064a34fc00f8591006214ec0a985df06420e2c71e8019003a00945ad85df098a00341f5830713d2066c0358d11075615944c78deb0f0a1e2c33a902d0efa1ee40818042804b00342e78025132601ac59680c9002a0efc7008e3f1c4e0eac0418b04804b00b401291670f361f640cb89ca805b00342e7806b00aa032400a83bf1c0238fc71383ab049210dc7278daf0ce100964da83d91395007653c80139412292c0098197218e459a00cc70500661c9a009ca4b07b228a2001c013001e000400680090032009400e8e2103be0794001802c803b00040068e21001e00240008019004a077c0f28049003a00e401b80a8804b003471081e5009e027a00cc013001e) (ReplayFast.packedGroup 1 0x1800d0012341c004800307a2003462180090002001c00183cd001a001400585bd011e29bc0078c6116a1003e001800d000e0024684400183e2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28653 : (runProg 6 (evenMask 217) (s28653,get4 s28653 0) p28653).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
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
  have Z1625 := (m.sepC 31 (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z1999 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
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
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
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
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 27] [40] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 30] [40] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6287 := (m.poolC false [15, 57] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6381 := (m.poolC false [18, 51] [40] 0 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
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
  have Z6449 := (m.poolC false [23, 24] [40] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6501 := (m.poolC false [24, 30] [40] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6613 := (m.poolC false [30, 53] [40] 0 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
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
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  intro h16 h30 h56 h64 h78 h86 h92 h95 h96 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u22 := (R u86 Z1095 86)
  have u32 := (R u96 Z1625 96)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s28653 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3707,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z906 u22 22),Z4925,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1754,Z5571,Z1754,Z1754⟩,⟨(R u113 Z2512 113),(R Z6739 u30 30),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z187,Z4054,Z187,Z187⟩,⟨(R Z1065 u22 22),(R Z5056 u126 126),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1966,(R Z5705 u126 126),Z1966,Z1966⟩,⟨(R u113 Z2714 113),(R Z6962 u30 30),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z378 u16 16),Z4472,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R Z1196 u95 95),Z5230,(R Z1196 u95 95),(R Z1196 u95 95)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z5859 u56 56) u120 120),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u107 Z3041 107),(R Z7318 u16 16),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R Z590 u16 16),(R Z4755 u78 78),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1382,Z5349,Z1382,Z1382⟩,⟨(R u45 Z2306 45),(R (R Z6260 u16 16) u30 30),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3401,(R Z7543 u95 95),Z3401,Z3401⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3741,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z967,Z4951,Z967,Z967⟩,⟨(R u107 Z1818 107),(R Z5596 u126 126),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2531 49),Z6794,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4148 u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u86 Z1134 86),(R Z5108 u78 78),(R u86 Z1134 86),(R u86 Z1134 86)⟩,⟨Z1999,(R (R Z5747 u56 56) u120 120),Z1999,Z1999⟩,⟨Z2807,(R Z7066 u16 16),Z2807,Z2807⟩⟩,⟨⟨Z398,(R (R Z4538 u56 56) u120 120),Z398,Z398⟩,⟨Z1254,(R (R Z5254 u56 56) u120 120),Z1254,Z1254⟩,⟨(R u43 Z2210 43),Z5980,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R (R Z3100 u92 92) u128 128),(R Z7389 u16 16),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨(R u45 Z628 45),Z4791,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1422,(R Z5371 u126 126),Z1422,Z1422⟩,⟨(R u109 Z2325 109),(R Z6416 u30 30),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3465,(R (R Z7688 u30 30) u92 92),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3825,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z994,Z4997,Z994,Z994⟩,⟨Z1869,Z5642,Z1869,Z1869⟩,⟨(R u49 Z2588 49),(R (R Z6840 u92 92) u95 95),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z309,(R (R Z4238 u56 56) u120 120),Z309,Z309⟩,⟨Z1150,(R (R Z5146 u78 78) u126 126),Z1150,Z1150⟩,⟨Z2047,(R (R (R Z5812 u56 56) u120 120) u126 126),Z2047,Z2047⟩,⟨(R u113 Z2928 113),(R Z7184 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z495,(R (R Z4677 u56 56) u120 120),Z495,Z495⟩,⟨Z1309,(R (R Z5294 u56 56) u120 120),Z1309,Z1309⟩,⟨(R u107 Z2234 107),Z6048,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u64 Z3169 64),(R Z7434 u92 92),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4845 u56 56) u120 120),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1513 u95 95),Z5407,(R Z1513 u95 95),(R Z1513 u95 95)⟩,⟨(R u109 Z2357 109),(R Z6501 u95 95),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3546,(R (R Z7745 u92 92) u95 95),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3883,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1016,(R (R Z5038 u56 56) u120 120),Z1016,Z1016⟩,⟨(R u45 Z1892 45),(R (R Z5683 u56 56) u120 120),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2664,Z6872,Z2664,Z2664⟩⟩,⟨⟨Z350,Z4404,Z350,Z350⟩,⟨Z1166,(R (R (R (R Z5188 u56 56) u78 78) u120 120) u126 126),Z1166,Z1166⟩,⟨Z2080,Z5836,Z2080,Z2080⟩,⟨Z2988,(R (R Z7248 u30 30) u92 92),Z2988,Z2988⟩⟩,⟨⟨(R u107 Z545 107),(R (R (R Z4714 u56 56) u120 120) u126 126),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1342,(R Z5312 u126 126),Z1342,Z1342⟩,⟨(R u43 Z2250 43),(R Z6134 u30 30),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u64 Z3276 64),Z7474,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩,⟨⟨(R u96 Z820 96),Z4891,(R u96 Z820 96),(R u96 Z820 96)⟩,⟨Z1590,Z5521,Z1590,Z1590⟩,⟨Z2483,(R Z6620 u95 95),Z2483,Z2483⟩,⟨Z3620,(R Z7792 u30 30),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3713,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u86 Z921 86),(R (R Z4933 u56 56) u120 120),(R u86 Z921 86),(R u86 Z921 86)⟩,⟨Z1771,(R Z5575 u126 126),Z1771,Z1771⟩,⟨(R u113 Z2516 113),(R (R Z6769 u16 16) u92 92),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z191,Z4080,Z191,Z191⟩,⟨(R u86 Z1076 86),(R (R (R Z5069 u56 56) u78 78) u120 120),(R u86 Z1076 86),(R u86 Z1076 86)⟩,⟨Z1975,(R (R Z5728 u56 56) u120 120),Z1975,Z1975⟩,⟨(R u113 Z2725 113),(R Z6994 u92 92),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z382,Z4494,Z382,Z382⟩,⟨Z1207,Z5234,Z1207,Z1207⟩,⟨Z2175,(R (R Z5865 u56 56) u120 120),Z2175,Z2175⟩,⟨Z3047,(R (R Z7344 u16 16) u30 30),Z3047,Z3047⟩⟩,⟨⟨Z602,(R (R (R Z4764 u56 56) u78 78) u120 120),Z602,Z602⟩,⟨Z1386,Z5355,Z1386,Z1386⟩,⟨(R u45 Z2312 45),(R Z6320 u95 95),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3434,(R (R Z7597 u30 30) u95 95),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3760,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z980,(R (R Z4975 u56 56) u120 120),Z980,Z980⟩,⟨Z1833,(R (R Z5621 u56 56) u120 120),Z1833,Z1833⟩,⟨(R u113 Z2551 113),(R Z6798 u95 95),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z247,(R Z4168 u78 78),Z247,Z247⟩,⟨(R u86 Z1138 86),(R Z5114 u78 78),(R u86 Z1138 86),(R u86 Z1138 86)⟩,⟨Z2017,Z5751,Z2017,Z2017⟩,⟨Z2828,(R Z7109 u30 30),Z2828,Z2828⟩⟩,⟨⟨(R u1 Z414 1),Z4552,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1281,Z5262,Z1281,Z1281⟩,⟨(R u43 Z2214 43),(R Z5992 u92 92),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R (R Z3104 u92 92) u128 128),Z7400,(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨(R u109 Z660 109),(R (R Z4795 u56 56) u120 120),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1429,Z5387,Z1429,Z1429⟩,⟨Z2329,Z6432,Z2329,Z2329⟩,⟨Z3491,(R (R Z7697 u30 30) u95 95),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z87,Z3859,Z87,Z87⟩,⟨Z998,Z5007,Z998,Z998⟩,⟨Z1877,Z5646,Z1877,Z1877⟩,⟨(R u113 Z2605 113),(R Z6846 u92 92),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z330,Z4252,Z330,Z330⟩,⟨Z1154,(R (R (R Z5168 u56 56) u78 78) u120 120),Z1154,Z1154⟩,⟨Z2051,(R Z5816 u126 126),Z2051,Z2051⟩,⟨Z2946,(R Z7192 u92 92),Z2946,Z2946⟩⟩,⟨⟨(R Z506 u78 78),(R Z4688 u126 126),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1316,Z5298,Z1316,Z1316⟩,⟨(R u107 Z2238 107),(R Z6069 u95 95),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u64 Z3218 64),Z7442,(R u64 Z3218 64),(R u64 Z3218 64)⟩⟩,⟨⟨Z755,Z4851,Z755,Z755⟩,⟨Z1517,Z5411,Z1517,Z1517⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6548 u92 92),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3566,(R (R Z7771 u30 30) u95 95),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z152,Z3976,Z152,Z152⟩,⟨Z1022,(R (R Z5043 u56 56) u120 120),Z1022,Z1022⟩,⟨(R u109 Z1931 109),Z5693,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2674,Z6911,Z2674,Z2674⟩⟩,⟨⟨Z354,(R Z4416 u126 126),Z354,Z354⟩,⟨Z1173,Z5195,Z1173,Z1173⟩,⟨Z2090,(R Z5841 u126 126),Z2090,Z2090⟩,⟨(R Z2995 u126 126),(R Z7263 u30 30),(R Z2995 u126 126),(R Z2995 u126 126)⟩⟩,⟨⟨(R u107 Z554 107),(R Z4722 u126 126),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1352,Z5333,Z1352,Z1352⟩,⟨(R u107 Z2270 107),Z6148,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3325,Z7506,Z3325,Z3325⟩⟩,⟨⟨(R Z825 u78 78),(R (R (R Z4899 u56 56) u120 120) u126 126),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R u96 (R (R Z1672 u92 92) u95 95) 96),(R Z5530 u126 126),(R u96 (R (R Z1672 u92 92) u95 95) 96),(R u96 (R (R Z1672 u92 92) u95 95) 96)⟩,⟨(R u49 Z2490 49),Z6684,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3719,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u86 Z928 86),Z4939,(R u86 Z928 86),(R u86 Z928 86)⟩,⟨Z1778,Z5580,Z1778,Z1778⟩,⟨Z2522,Z6779,Z2522,Z2522⟩⟩,⟨⟨(R u1 Z195 1),Z4102,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u86 Z1123 86),(R Z5074 u78 78),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨Z1988,(R (R Z5734 u56 56) u120 120),Z1988,Z1988⟩,⟨(R (R Z2757 u22 22) u56 56),(R Z7003 u30 30),(R (R Z2757 u22 22) u56 56),(R (R Z2757 u22 22) u56 56)⟩⟩,⟨⟨Z386,(R (R Z4499 u56 56) u120 120),Z386,Z386⟩,⟨(R (R (R Z1227 u22 22) u32 32) u56 56),Z5242,(R (R (R Z1227 u22 22) u32 32) u56 56),(R (R (R Z1227 u22 22) u32 32) u56 56)⟩,⟨Z2180,(R (R (R Z5869 u56 56) u120 120) u126 126),Z2180,Z2180⟩,⟨(R u64 Z3063 64),(R (R Z7360 u16 16) u92 92),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R Z614 u92 92),Z4772,(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R (R Z1409 u92 92) u95 95),Z5360,(R (R Z1409 u92 92) u95 95),(R (R Z1409 u92 92) u95 95)⟩,⟨(R u109 Z2316 109),(R Z6368 u30 30),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3454,(R Z7602 u30 30),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3800,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z985,Z4983,Z985,Z985⟩,⟨Z1850,(R (R Z5628 u56 56) u120 120),Z1850,Z1850⟩,⟨(R u113 Z2555 113),Z6812,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z270 u22 22),(R (R (R Z4176 u56 56) u78 78) u120 120),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u86 Z1142 86),(R Z5126 u78 78),(R u86 Z1142 86),(R u86 Z1142 86)⟩,⟨Z2025,Z5797,Z2025,Z2025⟩,⟨(R Z2834 u120 120),(R Z7139 u30 30),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R u65 Z440 65),Z4626,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1293,(R Z5266 u126 126),Z1293,Z1293⟩,⟨(R u43 Z2224 43),Z6008,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u45 Z3121 45),Z7405,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z4814,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1477,Z5396,Z1477,Z1477⟩,⟨(R u45 Z2333 45),Z6449,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3500,(R Z7710 u95 95),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3873,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1002,Z5011,Z1002,Z1002⟩,⟨Z1882,(R Z5650 u126 126),Z1882,Z1882⟩,⟨(R u113 Z2616 113),(R Z6852 u30 30),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z340,Z4296,Z340,Z340⟩,⟨Z1158,(R (R (R Z5174 u56 56) u78 78) u120 120),Z1158,Z1158⟩,⟨Z2058,Z5825,Z2058,Z2058⟩,⟨Z2964,Z7225,Z2964,Z2964⟩⟩,⟨⟨(R Z511 u78 78),Z4697,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1323,(R (R Z5303 u56 56) u120 120),Z1323,Z1323⟩,⟨Z2242,Z6084,Z2242,Z2242⟩,⟨(R Z3258 u128 128),(R Z7451 u92 92),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R Z775 u95 95),Z4870,(R Z775 u95 95),(R Z775 u95 95)⟩,⟨(R u96 (R u86 Z1556 86) 96),(R Z5415 u126 126),(R u96 (R u86 Z1556 86) 96),(R u96 (R u86 Z1556 86) 96)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6574 u30 30),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3575,(R Z7776 u30 30),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z161,Z4008,Z161,Z161⟩,⟨Z1034,Z5048,Z1034,Z1034⟩,⟨Z1949,Z5697,Z1949,Z1949⟩,⟨(R Z2679 u120 120),(R Z6925 u16 16),(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨Z360,Z4448,Z360,Z360⟩,⟨Z1180,Z5201,Z1180,Z1180⟩,⟨(R Z2098 u120 120),(R (R Z5849 u56 56) u120 120),(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨(R u43 Z3005 43),Z7285,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z559,Z4743,Z559,Z559⟩,⟨(R Z1356 u92 92),(R Z5338 u126 126),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u107 Z2274 107),Z6184,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3357,(R (R Z7523 u92 92) u95 95),Z3357,Z3357⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4903 u126 126),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R u96 (R (R Z1676 u92 92) u95 95) 96) u128 128),Z5539,(R (R u96 (R (R Z1676 u92 92) u95 95) 96) u128 128),(R (R u96 (R (R Z1676 u92 92) u95 95) 96) u128 128)⟩,⟨(R u49 Z2496 49),Z6716,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3733,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z957,Z4946,Z957,Z957⟩,⟨Z1782,(R Z5584 u126 126),Z1782,Z1782⟩,⟨(R u49 Z2527 49),(R Z6784 u30 30),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u1 Z211 1),(R Z4116 u126 126),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u86 Z1127 86),(R (R (R Z5084 u56 56) u78 78) u120 120),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z1993,(R (R Z5743 u56 56) u120 120),Z1993,Z1993⟩,⟨(R (R Z2781 u120 120) u126 126),Z7025,(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨Z392,Z4520,Z392,Z392⟩,⟨(R u96 (R u86 Z1238 86) 96),Z5246,(R u96 (R u86 Z1238 86) 96),(R u96 (R u86 Z1238 86) 96)⟩,⟨Z2203,Z5956,Z2203,Z2203⟩,⟨Z3076,(R (R Z7367 u16 16) u30 30),Z3076,Z3076⟩⟩,⟨⟨Z618,Z4783,Z618,Z618⟩,⟨Z1415,Z5367,Z1415,Z1415⟩,⟨(R u109 Z2321 109),Z6384,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3460,(R Z7646 u92 92),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3817,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z990,Z4988,Z990,Z990⟩,⟨Z1860,(R (R Z5634 u56 56) u120 120),Z1860,Z1860⟩,⟨Z2575,Z6824,Z2575,Z2575⟩⟩,⟨⟨(R u86 Z289 86),Z4220,(R u86 Z289 86),(R u86 Z289 86)⟩,⟨(R u86 Z1146 86),(R Z5135 u78 78),(R u86 Z1146 86),(R u86 Z1146 86)⟩,⟨Z2041,Z5804,Z2041,Z2041⟩,⟨(R Z2838 u120 120),(R Z7149 u95 95),(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩,⟨⟨Z472,(R Z4644 u126 126),Z472,Z472⟩,⟨Z1304,(R (R Z5288 u56 56) u120 120),Z1304,Z1304⟩,⟨(R u107 Z2229 107),Z6032,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u109 Z3150 109),(R Z7424 u92 92),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R Z696 u30 30),Z4825,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R Z1491 u30 30),Z5402,(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u45 Z2337 45),(R Z6464 u95 95),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3521,(R (R Z7736 u30 30) u92 92),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3879,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1006,(R (R Z5032 u56 56) u120 120),Z1006,Z1006⟩,⟨Z1887,(R (R Z5659 u56 56) u120 120),Z1887,Z1887⟩,⟨(R Z2650 u56 56),Z6863,(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨Z346,(R Z4308 u126 126),Z346,Z346⟩,⟨Z1162,(R Z5180 u78 78),Z1162,Z1162⟩,⟨Z2067,(R (R Z5832 u56 56) u120 120),Z2067,Z2067⟩,⟨Z2976,(R Z7238 u92 92),Z2976,Z2976⟩⟩,⟨⟨(R u43 Z521 43),(R Z4702 u126 126),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1338,(R (R Z5307 u56 56) u120 120),Z1338,Z1338⟩,⟨(R u43 Z2246 43),Z6116,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R Z3263 u95 95),(R Z7457 u30 30),(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨Z810,Z4882,Z810,Z810⟩,⟨Z1586,(R (R Z5517 u56 56) u120 120),Z1586,Z1586⟩,⟨(R Z2457 u16 16),(R Z6588 u30 30),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3591,(R Z7785 u30 30),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z178,(R (R Z4036 u56 56) u120 120),Z178,Z178⟩,⟨(R Z1041 u92 92),(R (R (R Z5052 u56 56) u120 120) u126 126),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1959,Z5701,Z1959,Z1959⟩,⟨(R u49 Z2688 49),(R Z6930 u16 16),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z372,Z4458,Z372,Z372⟩,⟨Z1187,Z5205,Z1187,Z1187⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5854,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u107 Z3031 107),(R (R Z7310 u16 16) u92 92),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R Z586 u16 16),(R Z4749 u126 126),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1362,Z5344,Z1362,Z1362⟩,⟨(R u107 Z2278 107),(R Z6244 u16 16),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3392,(R Z7533 u30 30),Z3392,Z3392⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4919 u78 78) u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5564 u126 126),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2508 113),(R Z6723 u95 95),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3708,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z907,Z4929,Z907,Z907⟩,⟨Z1755,Z5572,Z1755,Z1755⟩,⟨(R u113 Z2513 113),Z6742,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z188,Z4056,Z188,Z188⟩,⟨(R Z1067 u22 22),(R Z5057 u78 78),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z1967,(R Z5707 u126 126),Z1967,Z1967⟩,⟨(R u113 Z2718 113),(R Z6973 u30 30),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z379 u16 16),Z4484,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R Z1198 u95 95),(R (R Z5231 u56 56) u120 120),(R Z1198 u95 95),(R Z1198 u95 95)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5860 u126 126),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u107 Z3042 107),(R (R Z7322 u16 16) u92 92),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R Z591 u16 16),(R Z4756 u78 78),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1383,(R Z5350 u126 126),Z1383,Z1383⟩,⟨(R u45 Z2308 45),(R Z6276 u16 16),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3412,Z7552,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3756,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z968,Z4967,Z968,Z968⟩,⟨(R u107 Z1819 107),(R (R Z5604 u56 56) u120 120),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2532 49),Z6795,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z231 65),(R Z4158 u78 78),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u86 Z1135 86),(R (R (R Z5111 u56 56) u78 78) u120 120),(R u86 Z1135 86),(R u86 Z1135 86)⟩,⟨Z2000,(R (R (R Z5748 u56 56) u120 120) u126 126),Z2000,Z2000⟩,⟨(R Z2809 u56 56),(R Z7073 u30 30),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨Z400,(R (R Z4540 u56 56) u120 120),Z400,Z400⟩,⟨Z1255,Z5255,Z1255,Z1255⟩,⟨(R u43 Z2211 43),Z5984,(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨(R (R Z3101 u92 92) u128 128),(R Z7393 u16 16),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨(R u45 Z634 45),Z4792,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1423,Z5372,Z1423,Z1423⟩,⟨(R u109 Z2326 109),(R Z6420 u95 95),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3467,(R (R Z7689 u92 92) u95 95),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3830,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z995,(R (R Z4998 u56 56) u120 120),Z995,Z995⟩,⟨Z1873,(R (R Z5643 u56 56) u120 120),Z1873,Z1873⟩,⟨(R u113 Z2602 113),(R Z6842 u92 92),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z310,(R (R Z4240 u56 56) u120 120),Z310,Z310⟩,⟨Z1151,(R (R (R Z5161 u56 56) u78 78) u120 120),Z1151,Z1151⟩,⟨Z2048,(R (R Z5813 u56 56) u120 120),Z2048,Z2048⟩,⟨(R u113 Z2934 113),(R Z7186 u16 16),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z500,(R (R Z4678 u56 56) u120 120),Z500,Z500⟩,⟨Z1310,Z5295,Z1310,Z1310⟩,⟨(R u107 Z2235 107),(R Z6064 u92 92),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R Z3183 u30 30),(R Z7435 u30 30),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R Z748 u16 16),Z4846,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1514 u95 95),(R (R Z5408 u56 56) u120 120),(R Z1514 u95 95),(R Z1514 u95 95)⟩,⟨(R u109 Z2360 109),(R Z6504 u95 95),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3547,(R Z7754 u92 92),Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z139,Z3884,Z139,Z139⟩,⟨Z1018,Z5039,Z1018,Z1018⟩,⟨(R u45 Z1905 45),(R Z5685 u126 126),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨Z2668,(R Z6885 u16 16),Z2668,Z2668⟩⟩,⟨⟨Z351,(R (R Z4406 u56 56) u120 120),Z351,Z351⟩,⟨Z1167,(R (R (R Z5189 u56 56) u78 78) u120 120),Z1167,Z1167⟩,⟨Z2082,(R Z5837 u126 126),Z2082,Z2082⟩,⟨Z2992,(R Z7251 u92 92),Z2992,Z2992⟩⟩,⟨⟨(R u107 Z547 107),(R (R (R Z4716 u56 56) u120 120) u126 126),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1343,Z5327,Z1343,Z1343⟩,⟨(R u43 Z2251 43),(R Z6136 u30 30),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3318,(R Z7492 u30 30),Z3318,Z3318⟩⟩,⟨⟨Z821,(R (R Z4894 u56 56) u120 120),Z821,Z821⟩,⟨Z1591,Z5525,Z1591,Z1591⟩,⟨(R Z2484 u128 128),Z6640,(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3632,(R Z7800 u95 95),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3715,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u86 Z922 86),Z4934,(R u86 Z922 86),(R u86 Z922 86)⟩,⟨Z1772,(R (R Z5577 u56 56) u120 120),Z1772,Z1772⟩,⟨(R u113 Z2518 113),(R (R Z6770 u16 16) u30 30),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z192,Z4088,Z192,Z192⟩,⟨(R u86 Z1077 86),(R Z5070 u78 78),(R u86 Z1077 86),(R u86 Z1077 86)⟩,⟨Z1982,Z5729,Z1982,Z1982⟩,⟨Z2731,(R Z6995 u92 92),Z2731,Z2731⟩⟩,⟨⟨Z383,Z4496,Z383,Z383⟩,⟨(R (R Z1222 u22 22) u32 32),Z5235,(R (R Z1222 u22 22) u32 32),(R (R Z1222 u22 22) u32 32)⟩,⟨Z2176,(R Z5866 u126 126),Z2176,Z2176⟩,⟨Z3052,(R (R Z7345 u16 16) u95 95),Z3052,Z3052⟩⟩,⟨⟨Z609,(R Z4765 u78 78),Z609,Z609⟩,⟨Z1400,Z5356,Z1400,Z1400⟩,⟨(R u109 Z2313 109),Z6352,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3436,(R Z7599 u30 30),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3763,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z982,Z4976,Z982,Z982⟩,⟨Z1837,Z5622,Z1837,Z1837⟩,⟨(R u113 Z2552 113),Z6800,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z249,(R Z4170 u78 78),Z249,Z249⟩,⟨(R u86 Z1139 86),(R (R (R Z5123 u56 56) u78 78) u120 120),(R u86 Z1139 86),(R u86 Z1139 86)⟩,⟨Z2018,(R Z5752 u126 126),Z2018,Z2018⟩,⟨Z2830,(R Z7110 u95 95),Z2830,Z2830⟩⟩,⟨⟨Z429,Z4600,Z429,Z429⟩,⟨Z1283,Z5263,Z1283,Z1283⟩,⟨(R u43 Z2216 43),(R Z5994 u30 30),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z3105,(R Z7401 u92 92),Z3105,Z3105⟩⟩,⟨⟨(R u109 Z663 109),Z4796,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1433,(R (R Z5393 u56 56) u120 120),Z1433,Z1433⟩,⟨(R u45 Z2330 45),Z6436,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3495,(R Z7701 u30 30),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z88,Z3861,Z88,Z88⟩,⟨Z999,(R (R Z5008 u56 56) u120 120),Z999,Z999⟩,⟨Z1879,(R (R Z5647 u56 56) u120 120),Z1879,Z1879⟩,⟨(R u113 Z2612 113),(R (R Z6848 u30 30) u95 95),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z334,Z4258,Z334,Z334⟩,⟨Z1155,(R Z5169 u78 78),Z1155,Z1155⟩,⟨Z2053,(R (R Z5819 u56 56) u120 120),Z2053,Z2053⟩,⟨Z2958,(R Z7193 u30 30),Z2958,Z2958⟩⟩,⟨⟨(R Z507 u78 78),Z4692,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1317,(R (R Z5299 u56 56) u120 120),Z1317,Z1317⟩,⟨(R u107 Z2239 107),(R Z6070 u95 95),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u64 Z3220 64),(R (R Z7444 u30 30) u92 92),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z772,(R (R Z4855 u56 56) u120 120),Z772,Z772⟩,⟨(R u96 Z1546 96),(R (R Z5412 u56 56) u120 120),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6552 u92 92),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3569,(R (R Z7772 u30 30) u95 95),Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z158,(R Z3980 u78 78),Z158,Z158⟩,⟨Z1025,Z5044,Z1025,Z1025⟩,⟨Z1939,(R (R Z5694 u56 56) u120 120),Z1939,Z1939⟩,⟨(R Z2675 u120 120),Z6913,(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨Z356,Z4428,Z356,Z356⟩,⟨Z1175,Z5196,Z1175,Z1175⟩,⟨Z2093,(R (R Z5843 u56 56) u120 120),Z2093,Z2093⟩,⟨(R Z2997 u126 126),(R Z7270 u95 95),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4724 u126 126),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1353,Z5334,Z1353,Z1353⟩,⟨(R u107 Z2271 107),Z6152,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3326,Z7507,Z3326,Z3326⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4900 u56 56) u120 120),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R u96 (R (R Z1673 u92 92) u95 95) 96) u128 128),Z5535,(R (R u96 (R (R Z1673 u92 92) u95 95) 96) u128 128),(R (R u96 (R (R Z1673 u92 92) u95 95) 96) u128 128)⟩,⟨(R u49 Z2491 49),Z6696,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3721,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z933,Z4940,Z933,Z933⟩,⟨Z1779,(R (R Z5581 u56 56) u120 120),Z1779,Z1779⟩,⟨(R u49 Z2523 49),Z6781,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u1 Z200 1),Z4104,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u86 Z1124 86),(R Z5075 u78 78),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z1990,(R Z5736 u126 126),Z1990,Z1990⟩,⟨(R Z2759 u22 22),(R Z7004 u30 30),(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨Z388,(R (R Z4500 u56 56) u120 120),Z388,Z388⟩,⟨(R u96 (R u86 Z1229 86) 96),(R (R Z5243 u56 56) u120 120),(R u96 (R u86 Z1229 86) 96),(R u96 (R u86 Z1229 86) 96)⟩,⟨Z2196,(R (R Z5870 u56 56) u120 120),Z2196,Z2196⟩,⟨(R u64 Z3065 64),(R (R (R Z7362 u16 16) u30 30) u95 95),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨(R Z615 u92 92),(R (R Z4780 u56 56) u120 120),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R Z1410 u92 92),(R Z5361 u126 126),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2317 109),(R Z6372 u95 95),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3455,(R Z7603 u30 30),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3810,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z986,Z4984,Z986,Z986⟩,⟨Z1853,Z5629,Z1853,Z1853⟩,⟨(R u113 Z2556 113),(R Z6819 u92 92),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z272 u22 22),(R (R Z4184 u78 78) u126 126),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R u86 Z1143 86),(R Z5127 u78 78),(R u86 Z1143 86),(R u86 Z1143 86)⟩,⟨Z2028,(R (R Z5798 u56 56) u120 120),Z2028,Z2028⟩,⟨(R Z2835 u120 120),(R Z7140 u30 30),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z455,Z4628,Z455,Z455⟩,⟨Z1299,Z5267,Z1299,Z1299⟩,⟨(R u43 Z2225 43),Z6012,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u109 Z3143 109),Z7406,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R Z693 u16 16),Z4815,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R Z1487 u30 30),Z5398,(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨(R u45 Z2334 45),(R Z6456 u92 92),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3501,(R (R (R Z7733 u30 30) u92 92) u95 95),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3874,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1003,Z5023,Z1003,Z1003⟩,⟨Z1884,Z5651,Z1884,Z1884⟩,⟨(R u113 Z2617 113),(R Z6853 u30 30),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z341,(R (R Z4298 u56 56) u120 120),Z341,Z341⟩,⟨Z1159,(R (R Z5176 u78 78) u126 126),Z1159,Z1159⟩,⟨Z2060,(R Z5826 u126 126),Z2060,Z2060⟩,⟨Z2965,Z7227,Z2965,Z2965⟩⟩,⟨⟨Z512,Z4698,Z512,Z512⟩,⟨Z1327,Z5304,Z1327,Z1327⟩,⟨(R u43 Z2243 43),Z6092,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R (R Z3260 u95 95) u128 128),(R (R Z7453 u30 30) u95 95),(R (R Z3260 u95 95) u128 128),(R (R Z3260 u95 95) u128 128)⟩⟩,⟨⟨(R Z776 u95 95),(R (R Z4872 u56 56) u120 120),(R Z776 u95 95),(R Z776 u95 95)⟩,⟨Z1583,Z5416,Z1583,Z1583⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6576 u30 30),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3578,(R Z7778 u30 30),Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z164,Z4016,Z164,Z164⟩,⟨(R Z1036 u92 92),(R Z5049 u126 126),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1953,(R (R Z5698 u56 56) u120 120),Z1953,Z1953⟩,⟨(R Z2680 u120 120),(R Z6926 u16 16),(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨Z363,Z4452,Z363,Z363⟩,⟨Z1181,Z5202,Z1181,Z1181⟩,⟨(R Z2099 u120 120),(R Z5850 u126 126),(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨(R u43 Z3009 43),(R (R Z7298 u16 16) u30 30),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z565,Z4745,Z565,Z565⟩,⟨(R Z1359 u92 92),Z5339,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u107 Z2275 107),Z6216,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3372,(R Z7525 u92 92),Z3372,Z3372⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4913 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R u96 (R Z1677 u92 92) 96) u128 128),(R Z5540 u126 126),(R (R u96 (R Z1677 u92 92) 96) u128 128),(R (R u96 (R Z1677 u92 92) 96) u128 128)⟩,⟨(R u49 Z2505 49),Z6719,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3735,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z958,Z4947,Z958,Z958⟩,⟨Z1784,(R Z5586 u126 126),Z1784,Z1784⟩,⟨(R u49 Z2528 49),(R Z6785 u95 95),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4124 u78 78),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u86 Z1131 86),(R Z5085 u78 78),(R u86 Z1131 86),(R u86 Z1131 86)⟩,⟨Z1994,Z5744,Z1994,Z1994⟩,⟨Z2787,(R Z7044 u30 30),Z2787,Z2787⟩⟩,⟨⟨Z393,Z4524,Z393,Z393⟩,⟨(R u86 Z1239 86),Z5250,(R u86 Z1239 86),(R u86 Z1239 86)⟩,⟨Z2204,Z5960,Z2204,Z2204⟩,⟨Z3080,(R (R Z7374 u16 16) u95 95),Z3080,Z3080⟩⟩,⟨⟨(R u45 Z622 45),Z4785,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1416,Z5368,Z1416,Z1416⟩,⟨(R u109 Z2322 109),Z6388,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3462,(R Z7647 u92 92),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3818,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z991,(R Z4989 u126 126),Z991,Z991⟩,⟨Z1862,Z5635,Z1862,Z1862⟩,⟨(R u49 Z2576 49),(R Z6830 u30 30),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z295 u78 78),Z4224,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u86 Z1147 86),(R (R Z5136 u78 78) u126 126),(R u86 Z1147 86),(R u86 Z1147 86)⟩,⟨Z2043,(R Z5805 u126 126),Z2043,Z2043⟩,⟨Z2839,(R Z7177 u16 16),Z2839,Z2839⟩⟩,⟨⟨Z475,(R (R Z4660 u56 56) u120 120),Z475,Z475⟩,⟨Z1305,Z5289,Z1305,Z1305⟩,⟨(R u107 Z2230 107),Z6036,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u109 Z3151 109),(R Z7425 u30 30),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R (R Z4834 u56 56) u120 120),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1497,Z5403,Z1497,Z1497⟩,⟨(R u45 Z2338 45),Z6476,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3525,(R (R Z7737 u30 30) u92 92),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3880,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1007,Z5033,Z1007,Z1007⟩,⟨Z1888,(R Z5661 u126 126),Z1888,Z1888⟩,⟨(R Z2651 u56 56),Z6869,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z347,Z4374,Z347,Z347⟩,⟨Z1163,(R (R (R Z5183 u56 56) u78 78) u120 120),Z1163,Z1163⟩,⟨Z2076,(R (R (R Z5833 u56 56) u120 120) u126 126),Z2076,Z2076⟩,⟨Z2982,(R Z7240 u95 95),Z2982,Z2982⟩⟩,⟨⟨(R u43 Z522 43),(R Z4704 u126 126),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1339,(R (R (R Z5308 u56 56) u120 120) u126 126),Z1339,Z1339⟩,⟨(R u43 Z2247 43),Z6120,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u64 Z3265 64),(R Z7458 u30 30),(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩,⟨⟨(R u96 Z811 96),(R (R Z4885 u56 56) u120 120),(R u96 Z811 96),(R u96 Z811 96)⟩,⟨Z1587,Z5518,Z1587,Z1587⟩,⟨Z2476,(R Z6592 u30 30),Z2476,Z2476⟩,⟨Z3593,(R Z7787 u30 30),Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z183,(R Z4042 u126 126),Z183,Z183⟩,⟨Z1042,(R (R Z5053 u56 56) u120 120),Z1042,Z1042⟩,⟨Z1962,(R (R Z5702 u56 56) u120 120),Z1962,Z1962⟩,⟨(R u49 Z2694 49),(R Z6937 u30 30),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z374 u16 16),Z4460,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1190,(R Z5206 u126 126),Z1190,Z1190⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z5855 u126 126),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u107 Z3033 107),(R (R Z7311 u16 16) u30 30),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R Z587 u16 16),Z4750,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1365,Z5346,Z1365,Z1365⟩,⟨(R u45 Z2299 45),(R Z6248 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3393,(R Z7534 u30 30),Z3393,Z3393⟩⟩,⟨⟨Z883,(R Z4920 u78 78),Z883,Z883⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5568 u56 56) u120 120),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2509 113),Z6725,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3710,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z908 u22 22),Z4931,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1756,(R (R Z5573 u56 56) u120 120),Z1756,Z1756⟩,⟨(R u113 Z2514 113),(R Z6754 u92 92),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z189,Z4074,Z189,Z189⟩,⟨Z1068,(R Z5067 u78 78),Z1068,Z1068⟩,⟨Z1969,(R (R Z5721 u56 56) u120 120),Z1969,Z1969⟩,⟨(R u113 Z2719 113),Z6985,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z380,Z4490,Z380,Z380⟩,⟨(R Z1199 u95 95),Z5232,(R Z1199 u95 95),(R Z1199 u95 95)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z5863 u56 56) u120 120),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u107 Z3044 107),(R (R Z7323 u16 16) u30 30),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z592,(R Z4757 u78 78),Z592,Z592⟩,⟨Z1384,Z5351,Z1384,Z1384⟩,⟨(R u45 Z2310 45),(R Z6287 u16 16),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3432,(R Z7570 u95 95),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z35,Z3758,Z35,Z35⟩,⟨Z970,Z4968,Z970,Z970⟩,⟨(R u107 Z1827 107),Z5605,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2549 113),(R Z6796 u92 92),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4160 u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u86 Z1136 86),(R Z5112 u78 78),(R u86 Z1136 86),(R u86 Z1136 86)⟩,⟨Z2008,(R (R Z5749 u56 56) u120 120),Z2008,Z2008⟩,⟨(R Z2811 u56 56),(R Z7086 u30 30),(R Z2811 u56 56),(R Z2811 u56 56)⟩⟩,⟨⟨Z402,(R Z4546 u126 126),Z402,Z402⟩,⟨Z1276,(R Z5256 u126 126),Z1276,Z1276⟩,⟨(R u43 Z2212 43),(R Z5989 u92 92),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z3102 u92 92),(R Z7395 u16 16),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R u109 Z657 109),Z4793,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1427,Z5384,Z1427,Z1427⟩,⟨(R u109 Z2327 109),Z6424,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3488,(R Z7691 u92 92),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3842,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z996,Z4999,Z996,Z996⟩,⟨Z1875,Z5644,Z1875,Z1875⟩,⟨(R u113 Z2603 113),(R Z6843 u92 92),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z320,(R Z4246 u126 126),Z320,Z320⟩,⟨Z1152,(R Z5162 u78 78),Z1152,Z1152⟩,⟨Z2049,(R Z5814 u126 126),Z2049,Z2049⟩,⟨(R u113 Z2937 113),Z7190,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z501,(R (R Z4680 u56 56) u120 120),Z501,Z501⟩,⟨Z1311,(R Z5296 u126 126),Z1311,Z1311⟩,⟨(R u107 Z2236 107),(R Z6066 u30 30),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3211,(R Z7436 u95 95),Z3211,Z3211⟩⟩,⟨⟨(R Z749 u16 16),(R Z4847 u126 126),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R Z1515 u95 95),Z5409,(R Z1515 u95 95),(R Z1515 u95 95)⟩,⟨Z2382,(R (R Z6536 u30 30) u92 92),Z2382,Z2382⟩,⟨Z3557,(R Z7757 u92 92),Z3557,Z3557⟩⟩⟩,⟨⟨⟨Z141,Z3885,Z141,Z141⟩,⟨Z1019,(R Z5040 u126 126),Z1019,Z1019⟩,⟨(R u109 Z1918 109),(R (R Z5689 u56 56) u120 120),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2669,(R Z6892 u30 30),Z2669,Z2669⟩⟩,⟨⟨Z352,(R (R Z4408 u56 56) u120 120),Z352,Z352⟩,⟨Z1168,(R (R Z5190 u78 78) u126 126),Z1168,Z1168⟩,⟨Z2084,(R (R Z5839 u56 56) u120 120),Z2084,Z2084⟩,⟨(R Z2993 u126 126),(R Z7255 u92 92),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4718 u56 56) u120 120),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1350,Z5328,Z1350,Z1350⟩,⟨(R u43 Z2252 43),(R Z6138 u95 95),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3320,(R Z7502 u92 92),Z3320,Z3320⟩⟩,⟨⟨(R u96 Z822 96),Z4895,(R u96 Z822 96),(R u96 Z822 96)⟩,⟨Z1592,Z5527,Z1592,Z1592⟩,⟨(R Z2485 u128 128),Z6656,(R Z2485 u128 128),(R Z2485 u128 128)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3716,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u86 Z926 86),(R Z4935 u126 126),(R u86 Z926 86),(R u86 Z926 86)⟩,⟨Z1774,Z5578,Z1774,Z1774⟩,⟨(R u113 Z2519 113),(R (R Z6771 u16 16) u95 95),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z193,Z4092,Z193,Z193⟩,⟨Z1094,(R (R Z5071 u78 78) u126 126),Z1094,Z1094⟩,⟨Z1985,(R Z5730 u126 126),Z1985,Z1985⟩,⟨Z2734,(R (R Z7001 u30 30) u95 95),Z2734,Z2734⟩⟩,⟨⟨Z384,(R (R Z4497 u56 56) u120 120),Z384,Z384⟩,⟨(R (R (R Z1223 u22 22) u32 32) u56 56),Z5239,(R (R (R Z1223 u22 22) u32 32) u56 56),(R (R (R Z1223 u22 22) u32 32) u56 56)⟩,⟨Z2177,Z5867,Z2177,Z2177⟩,⟨(R u64 Z3057 64),(R (R (R Z7353 u16 16) u30 30) u92 92),(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨(R Z612 u92 92),(R (R Z4766 u78 78) u126 126),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R (R Z1407 u92 92) u95 95),Z5358,(R (R Z1407 u92 92) u95 95),(R (R Z1407 u92 92) u95 95)⟩,⟨(R u109 Z2314 109),Z6356,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3451,(R Z7600 u30 30),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3764,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z983,(R Z4977 u126 126),Z983,Z983⟩,⟨Z1838,(R Z5623 u126 126),Z1838,Z1838⟩,⟨(R u113 Z2553 113),Z6801,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z258,(R Z4172 u78 78),Z258,Z258⟩,⟨(R u86 Z1140 86),(R Z5124 u78 78),(R u86 Z1140 86),(R u86 Z1140 86)⟩,⟨Z2020,(R (R Z5792 u56 56) u120 120),Z2020,Z2020⟩,⟨Z2831,(R (R Z7128 u30 30) u92 92),Z2831,Z2831⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4608 u56 56) u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1284,(R (R Z5264 u56 56) u120 120),Z1284,Z1284⟩,⟨(R u43 Z2218 43),(R Z5996 u30 30),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u45 Z3108 45),(R Z7402 u30 30),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u109 Z664 109),(R Z4797 u126 126),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R Z1435 u32 32),Z5394,(R Z1435 u32 32),(R Z1435 u32 32)⟩,⟨(R u45 Z2331 45),Z6440,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3496,(R Z7703 u30 30),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3866,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1000,Z5009,Z1000,Z1000⟩,⟨Z1880,(R (R (R Z5648 u56 56) u120 120) u126 126),Z1880,Z1880⟩,⟨(R u113 Z2613 113),(R Z6850 u30 30),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z335,Z4272,Z335,Z335⟩,⟨Z1156,(R (R Z5170 u78 78) u126 126),Z1156,Z1156⟩,⟨Z2054,Z5822,Z2054,Z2054⟩,⟨Z2959,Z7196,Z2959,Z2959⟩⟩,⟨⟨(R Z508 u78 78),(R (R Z4694 u56 56) u120 120),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1321,Z5300,Z1321,Z1321⟩,⟨(R u107 Z2240 107),(R Z6072 u95 95),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3237,(R Z7447 u92 92),Z3237,Z3237⟩⟩,⟨⟨(R Z773 u95 95),Z4856,(R Z773 u95 95),(R Z773 u95 95)⟩,⟨(R u96 (R u86 Z1547 86) 96),(R (R (R Z5413 u56 56) u120 120) u126 126),(R u96 (R u86 Z1547 86) 96),(R u96 (R u86 Z1547 86) 96)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6556 u92 92),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3572,(R (R Z7773 u30 30) u95 95),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z159,Z3984,Z159,Z159⟩,⟨Z1028,(R Z5045 u126 126),Z1028,Z1028⟩,⟨Z1943,Z5695,Z1943,Z1943⟩,⟨(R Z2676 u120 120),(R (R Z6923 u16 16) u30 30),(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨Z357,Z4436,Z357,Z357⟩,⟨Z1177,Z5197,Z1177,Z1177⟩,⟨(R Z2096 u120 120),(R (R Z5847 u56 56) u120 120),(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨(R Z2998 u126 126),Z7276,(R Z2998 u126 126),(R Z2998 u126 126)⟩⟩,⟨⟨(R u107 Z557 107),(R Z4732 u126 126),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R Z1354 u92 92),Z5335,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u107 Z2272 107),Z6156,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3327,(R Z7512 u92 92),Z3327,Z3327⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4901 u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R u96 (R (R Z1674 u92 92) u95 95) 96) u128 128),Z5537,(R (R u96 (R (R Z1674 u92 92) u95 95) 96) u128 128),(R (R u96 (R (R Z1674 u92 92) u95 95) 96) u128 128)⟩,⟨(R u49 Z2492 49),Z6713,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3653⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3722,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z936,Z4941,Z936,Z936⟩,⟨Z1780,(R (R (R Z5582 u56 56) u120 120) u126 126),Z1780,Z1780⟩,⟨(R u49 Z2524 49),Z6782,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4106 u56 56) u120 120),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u86 Z1125 86),(R Z5077 u78 78),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z1991,(R (R Z5739 u56 56) u120 120),Z1991,Z1991⟩,⟨(R u86 Z2770 86),(R Z7005 u30 30),(R u86 Z2770 86),(R u86 Z2770 86)⟩⟩,⟨⟨Z389,(R Z4506 u126 126),Z389,Z389⟩,⟨(R u96 Z1232 96),Z5244,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2201,(R (R (R Z5871 u56 56) u120 120) u126 126),Z2201,Z2201⟩,⟨Z3067,(R (R Z7364 u16 16) u30 30),Z3067,Z3067⟩⟩,⟨⟨(R Z616 u92 92),Z4781,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R (R Z1411 u92 92) u95 95),Z5362,(R (R Z1411 u92 92) u95 95),(R (R Z1411 u92 92) u95 95)⟩,⟨(R u109 Z2319 109),Z6380,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3456,(R Z7609 u95 95),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3813,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z988,Z4986,Z988,Z988⟩,⟨Z1858,(R Z5630 u126 126),Z1858,Z1858⟩,⟨(R u113 Z2557 113),(R Z6820 u30 30),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u86 Z283 86),Z4198,(R u86 Z283 86),(R u86 Z283 86)⟩,⟨(R u86 Z1144 86),(R Z5133 u78 78),(R u86 Z1144 86),(R u86 Z1144 86)⟩,⟨Z2029,Z5799,Z2029,Z2029⟩,⟨(R Z2836 u120 120),(R Z7141 u30 30),(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨Z459,(R (R Z4634 u56 56) u120 120),Z459,Z459⟩,⟨Z1301,(R (R Z5281 u56 56) u120 120),Z1301,Z1301⟩,⟨(R u107 Z2227 107),Z6016,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u109 Z3145 109),(R Z7414 u30 30),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R (R Z4822 u56 56) u120 120),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R Z1489 u30 30),(R (R Z5399 u56 56) u120 120),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u45 Z2335 45),(R Z6460 u30 30),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3517,(R (R Z7734 u30 30) u92 92),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3875,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1004,Z5024,Z1004,Z1004⟩,⟨Z1885,(R Z5652 u126 126),Z1885,Z1885⟩,⟨Z2628,(R Z6854 u30 30),Z2628,Z2628⟩⟩,⟨⟨Z343,(R (R Z4300 u56 56) u120 120),Z343,Z343⟩,⟨Z1160,(R Z5178 u78 78),Z1160,Z1160⟩,⟨Z2062,(R (R Z5828 u56 56) u120 120),Z2062,Z2062⟩,⟨Z2970,(R Z7228 u92 92),Z2970,Z2970⟩⟩,⟨⟨(R u43 Z516 43),Z4699,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R Z1328 u30 30),(R Z5305 u126 126),(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨(R u43 Z2244 43),Z6096,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R (R Z3261 u95 95) u128 128),(R Z7455 u30 30),(R (R Z3261 u95 95) u128 128),(R (R Z3261 u95 95) u128 128)⟩⟩,⟨⟨Z808,(R (R Z4879 u56 56) u120 120),Z808,Z808⟩,⟨Z1584,(R Z5417 u126 126),Z1584,Z1584⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6580 u30 30),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3582,(R Z7780 u30 30),Z3582,Z3582⟩⟩⟩,⟨⟨⟨Z172,Z4020,Z172,Z172⟩,⟨(R Z1037 u92 92),Z5050,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1955,Z5699,Z1955,Z1955⟩,⟨Z2681,(R Z6928 u16 16),Z2681,Z2681⟩⟩,⟨⟨Z365,(R (R Z4454 u56 56) u120 120),Z365,Z365⟩,⟨Z1184,Z5203,Z1184,Z1184⟩,⟨(R Z2100 u120 120),Z5851,(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨(R u43 Z3018 43),(R (R Z7299 u16 16) u95 95),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z573,(R (R Z4747 u56 56) u120 120),Z573,Z573⟩,⟨Z1360,Z5340,Z1360,Z1360⟩,⟨(R u107 Z2276 107),Z6220,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3375,(R Z7526 u92 92),Z3375,Z3375⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z4917 u56 56) u78 78) u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5541,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2506 113),(R Z6721 u92 92),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3737,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z959,(R (R Z4948 u56 56) u120 120),Z959,Z959⟩,⟨(R u43 Z1789 43),(R (R Z5594 u56 56) u120 120),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2529 49),Z6787,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4142 u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u86 Z1132 86),(R (R Z5086 u78 78) u126 126),(R u86 Z1132 86),(R u86 Z1132 86)⟩,⟨Z1995,(R Z5745 u126 126),Z1995,Z1995⟩,⟨Z2801,Z7051,Z2801,Z2801⟩⟩,⟨⟨Z394,Z4532,Z394,Z394⟩,⟨(R u96 (R u86 Z1241 86) 96),Z5252,(R u96 (R u86 Z1241 86) 96),(R u96 (R u86 Z1241 86) 96)⟩,⟨Z2205,Z5964,Z2205,Z2205⟩,⟨Z3092,(R (R Z7375 u16 16) u95 95),Z3092,Z3092⟩⟩,⟨⟨(R u45 Z625 45),Z4786,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1417,(R (R Z5369 u56 56) u120 120),Z1417,Z1417⟩,⟨(R u109 Z2323 109),Z6404,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3463,(R Z7655 u30 30),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3820,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z992,Z4990,Z992,Z992⟩,⟨Z1863,(R (R Z5639 u56 56) u120 120),Z1863,Z1863⟩,⟨(R u49 Z2579 49),Z6833,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z300,Z4232,Z300,Z300⟩,⟨Z1148,(R Z5137 u78 78),Z1148,Z1148⟩,⟨Z2044,(R (R Z5807 u56 56) u120 120),Z2044,Z2044⟩,⟨(R u49 Z2902 49),(R (R Z7179 u16 16) u30 30),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z478,(R Z4666 u126 126),Z478,Z478⟩,⟨Z1306,(R Z5290 u126 126),Z1306,Z1306⟩,⟨(R u107 Z2232 107),(R Z6037 u16 16),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R Z3153 u126 126),Z7428,(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨Z724,Z4835,Z724,Z724⟩,⟨Z1498,(R (R Z5404 u56 56) u120 120),Z1498,Z1498⟩,⟨(R u45 Z2339 45),Z6484,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3540,(R (R Z7738 u30 30) u92 92),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3881,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1008,(R Z5034 u126 126),Z1008,Z1008⟩,⟨Z1889,(R (R Z5676 u56 56) u120 120),Z1889,Z1889⟩,⟨Z2662,Z6870,Z2662,Z2662⟩⟩,⟨⟨Z348,Z4400,Z348,Z348⟩,⟨Z1164,(R Z5184 u78 78),Z1164,Z1164⟩,⟨Z2077,(R (R Z5834 u56 56) u120 120),Z2077,Z2077⟩,⟨Z2986,Z7242,Z2986,Z2986⟩⟩,⟨⟨(R u43 Z531 43),Z4708,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1340,(R (R Z5309 u56 56) u120 120),Z1340,Z1340⟩,⟨(R u43 Z2248 43),Z6124,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u64 Z3267 64),(R Z7459 u30 30),(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨Z812,(R Z4887 u126 126),Z812,Z812⟩,⟨Z1588,(R Z5519 u126 126),Z1588,Z1588⟩,⟨Z2479,(R Z6613 u95 95),Z2479,Z2479⟩,⟨Z3595,(R Z7788 u30 30),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z184,(R Z4044 u126 126),Z184,Z184⟩,⟨(R Z1063 u22 22),(R Z5054 u126 126),(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨Z1964,(R (R (R Z5703 u56 56) u120 120) u126 126),Z1964,Z1964⟩,⟨(R u113 Z2708 113),(R Z6950 u30 30),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z375 u16 16),(R Z4464 u126 126),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1193,Z5207,Z1193,Z1193⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z5857 u56 56) u120 120),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u107 Z3035 107),(R (R Z7312 u16 16) u95 95),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R Z588 u16 16),(R Z4751 u78 78),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1371,Z5347,Z1371,Z1371⟩,⟨(R u45 Z2300 45),(R (R Z6253 u16 16) u92 92),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3395,(R Z7535 u30 30),Z3395,Z3395⟩⟩,⟨⟨(R Z904 u22 22),Z4921,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1731,Z5569,Z1731,Z1731⟩,⟨(R u113 Z2510 113),Z6728,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3712,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u86 Z920 86),Z4932,(R u86 Z920 86),(R u86 Z920 86)⟩,⟨Z1768,Z5574,Z1768,Z1768⟩,⟨(R u113 Z2515 113),Z6758,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z190,Z4076,Z190,Z190⟩,⟨(R u86 Z1070 86),(R Z5068 u78 78),(R u86 Z1070 86),(R u86 Z1070 86)⟩,⟨Z1973,(R Z5723 u126 126),Z1973,Z1973⟩,⟨(R u113 Z2720 113),(R (R Z6992 u30 30) u92 92),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z381,Z4492,Z381,Z381⟩,⟨Z1201,(R Z5233 u126 126),Z1201,Z1201⟩,⟨Z2155,(R (R (R Z5864 u56 56) u120 120) u126 126),Z2155,Z2155⟩,⟨(R u107 Z3045 107),(R (R Z7343 u16 16) u92 92),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z596,(R Z4761 u78 78),Z596,Z596⟩,⟨Z1385,Z5352,Z1385,Z1385⟩,⟨(R u45 Z2311 45),(R Z6316 u30 30),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3433,(R (R Z7588 u30 30) u92 92),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3759,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z979,Z4974,Z979,Z979⟩,⟨(R u107 Z1828 107),(R Z5606 u126 126),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2550 113),(R Z6797 u30 30),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z244,(R Z4166 u78 78),Z244,Z244⟩,⟨(R u86 Z1137 86),(R (R Z5113 u78 78) u126 126),(R u86 Z1137 86),(R u86 Z1137 86)⟩,⟨Z2012,(R Z5750 u126 126),Z2012,Z2012⟩,⟨Z2827,(R Z7098 u30 30),Z2827,Z2827⟩⟩,⟨⟨Z405,(R Z4548 u126 126),Z405,Z405⟩,⟨Z1278,Z5260,Z1278,Z1278⟩,⟨(R u43 Z2213 43),(R Z5990 u92 92),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R (R Z3103 u92 92) u128 128),Z7399,(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨(R u109 Z659 109),Z4794,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1428,(R (R Z5386 u56 56) u120 120),Z1428,Z1428⟩,⟨(R u109 Z2328 109),Z6428,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3489,(R Z7695 u92 92),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3854,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z997,(R Z5000 u126 126),Z997,Z997⟩,⟨Z1876,(R Z5645 u126 126),Z1876,Z1876⟩,⟨(R u113 Z2604 113),(R Z6845 u92 92),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z328,(R Z4248 u126 126),Z328,Z328⟩,⟨Z1153,(R (R Z5163 u78 78) u126 126),Z1153,Z1153⟩,⟨Z2050,Z5815,Z2050,Z2050⟩,⟨Z2942,Z7191,Z2942,Z2942⟩⟩,⟨⟨Z505,(R Z4686 u126 126),Z505,Z505⟩,⟨Z1315,Z5297,Z1315,Z1315⟩,⟨(R u107 Z2237 107),(R Z6068 u30 30),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u64 Z3216 64),Z7438,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨Z750,Z4848,Z750,Z750⟩,⟨(R Z1516 u95 95),(R Z5410 u126 126),(R Z1516 u95 95),(R Z1516 u95 95)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z6540 u92 92) u95 95),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3564,(R (R Z7770 u30 30) u95 95),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z146,Z3886,Z146,Z146⟩,⟨Z1021,Z5042,Z1021,Z1021⟩,⟨(R u109 Z1924 109),(R Z5691 u126 126),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2670,(R Z6901 u16 16),Z2670,Z2670⟩⟩,⟨⟨Z353,(R Z4414 u126 126),Z353,Z353⟩,⟨Z1172,Z5194,Z1172,Z1172⟩,⟨Z2086,Z5840,Z2086,Z2086⟩,⟨(R Z2994 u126 126),(R Z7261 u30 30),(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4720 u56 56) u120 120),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1351,Z5329,Z1351,Z1351⟩,⟨(R u107 Z2269 107),(R Z6140 u95 95),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3322,(R Z7504 u95 95),Z3322,Z3322⟩⟩,⟨⟨(R u96 Z823 96),(R (R Z4898 u56 56) u120 120),(R u96 Z823 96),(R u96 Z823 96)⟩,⟨(R u96 Z1665 96),(R (R Z5528 u56 56) u120 120),(R u96 Z1665 96),(R u96 Z1665 96)⟩,⟨(R Z2486 u128 128),Z6676,(R Z2486 u128 128),(R Z2486 u128 128)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3718,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u86 Z927 86),Z4938,(R u86 Z927 86),(R u86 Z927 86)⟩,⟨Z1777,(R Z5579 u126 126),Z1777,Z1777⟩,⟨(R u113 Z2521 113),(R Z6774 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z194,Z4100,Z194,Z194⟩,⟨(R u86 Z1122 86),(R Z5072 u78 78),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z1986,Z5731,Z1986,Z1986⟩,⟨Z2751,(R Z7002 u30 30),Z2751,Z2751⟩⟩,⟨⟨Z385,(R (R Z4498 u56 56) u120 120),Z385,Z385⟩,⟨(R (R Z1224 u22 22) u56 56),Z5241,(R (R Z1224 u22 22) u56 56),(R (R Z1224 u22 22) u56 56)⟩,⟨Z2178,(R Z5868 u126 126),Z2178,Z2178⟩,⟨Z3061,(R (R (R Z7354 u16 16) u92 92) u95 95),Z3061,Z3061⟩⟩,⟨⟨Z613,Z4768,Z613,Z613⟩,⟨(R (R Z1408 u92 92) u95 95),(R (R Z5359 u56 56) u120 120),(R (R Z1408 u92 92) u95 95),(R (R Z1408 u92 92) u95 95)⟩,⟨(R u109 Z2315 109),(R Z6366 u30 30),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3452,(R Z7601 u30 30),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3774,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z984,Z4979,Z984,Z984⟩,⟨Z1841,Z5624,Z1841,Z1841⟩,⟨(R u113 Z2554 113),(R Z6809 u30 30),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z262,(R (R (R Z4174 u56 56) u78 78) u120 120),Z262,Z262⟩,⟨(R u86 Z1141 86),(R (R Z5125 u78 78) u126 126),(R u86 Z1141 86),(R u86 Z1141 86)⟩,⟨Z2021,Z5795,Z2021,Z2021⟩,⟨Z2833,(R (R Z7137 u30 30) u95 95),Z2833,Z2833⟩⟩,⟨⟨(R u65 Z437 65),(R Z4616 u126 126),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1292,Z5265,Z1292,Z1292⟩,⟨(R u43 Z2223 43),Z6006,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u45 Z3115 45),(R Z7403 u95 95),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R Z665 u78 78),Z4798,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1466,(R Z5395 u126 126),Z1466,Z1466⟩,⟨(R u45 Z2332 45),Z6444,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3498,(R Z7709 u95 95),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3868,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1001,(R Z5010 u126 126),Z1001,Z1001⟩,⟨Z1881,(R (R Z5649 u56 56) u120 120),Z1881,Z1881⟩,⟨(R u113 Z2614 113),(R Z6851 u30 30),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z336,Z4294,Z336,Z336⟩,⟨Z1157,(R Z5171 u78 78),Z1157,Z1157⟩,⟨Z2056,(R (R Z5824 u56 56) u120 120),Z2056,Z2056⟩,⟨Z2962,Z7200,Z2962,Z2962⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4696 u56 56) u120 120),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1322,(R Z5301 u126 126),Z1322,Z1322⟩,⟨(R u107 Z2241 107),Z6076,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3248,(R Z7448 u92 92),Z3248,Z3248⟩⟩,⟨⟨(R Z774 u95 95),(R Z4857 u126 126),(R Z774 u95 95),(R Z774 u95 95)⟩,⟨(R u86 Z1550 86),(R (R Z5414 u56 56) u120 120),(R u86 Z1550 86),(R u86 Z1550 86)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z6572 u30 30) u95 95),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3574,(R (R Z7774 u30 30) u95 95),Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z160,Z4002,Z160,Z160⟩,⟨Z1031,(R (R Z5047 u56 56) u120 120),Z1031,Z1031⟩,⟨Z1947,(R Z5696 u126 126),Z1947,Z1947⟩,⟨(R Z2677 u120 120),(R (R Z6924 u16 16) u95 95),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z359,Z4440,Z359,Z359⟩,⟨Z1178,Z5200,Z1178,Z1178⟩,⟨Z2097,(R (R (R Z5848 u56 56) u120 120) u126 126),Z2097,Z2097⟩,⟨Z2999,Z7281,Z2999,Z2999⟩⟩,⟨⟨(R u107 Z558 107),Z4738,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R Z1355 u92 92),(R (R Z5336 u56 56) u120 120),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u107 Z2273 107),Z6160,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3328,(R (R Z7522 u30 30) u92 92),Z3328,Z3328⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4902,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R u96 (R Z1675 u95 95) 96) u128 128),(R (R Z5538 u56 56) u120 120),(R (R u96 (R Z1675 u95 95) 96) u128 128),(R (R u96 (R Z1675 u95 95) 96) u128 128)⟩,⟨(R u49 Z2495 49),Z6714,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3724,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z941,Z4944,Z941,Z941⟩,⟨Z1781,(R (R Z5583 u56 56) u120 120),Z1781,Z1781⟩,⟨(R u49 Z2526 49),(R Z6783 u92 92),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z4108 u56 56) u120 120),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u86 Z1126 86),(R Z5083 u78 78),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z1992,Z5740,Z1992,Z1992⟩,⟨(R u86 Z2779 86),(R Z7007 u30 30),(R u86 Z2779 86),(R u86 Z2779 86)⟩⟩,⟨⟨Z391,(R Z4508 u126 126),Z391,Z391⟩,⟨(R u96 Z1235 96),(R Z5245 u126 126),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2202,(R Z5872 u126 126),Z2202,Z2202⟩,⟨(R u64 Z3070 64),(R (R Z7366 u16 16) u30 30),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R Z617 u92 92),(R Z4782 u126 126),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R Z1412 u95 95),Z5366,(R Z1412 u95 95),(R Z1412 u95 95)⟩,⟨(R u109 Z2320 109),Z6381,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3458,(R Z7633 u92 92),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3816,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z989,(R (R Z4987 u56 56) u120 120),Z989,Z989⟩,⟨Z1859,Z5631,Z1859,Z1859⟩,⟨(R u113 Z2558 113),Z6823,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u86 Z285 86),Z4206,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R u86 Z1145 86),(R (R (R Z5134 u56 56) u78 78) u120 120),(R u86 Z1145 86),(R u86 Z1145 86)⟩,⟨Z2032,(R (R Z5803 u56 56) u120 120),Z2032,Z2032⟩,⟨(R Z2837 u120 120),(R Z7143 u30 30),(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩,⟨⟨Z471,(R (R Z4636 u56 56) u120 120),Z471,Z471⟩,⟨Z1302,Z5282,Z1302,Z1302⟩,⟨(R u107 Z2228 107),Z6024,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u109 Z3147 109),Z7423,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R Z4824 u126 126),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R Z1490 u30 30),(R Z5401 u126 126),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u45 Z2336 45),(R Z6462 u95 95),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3519,(R (R Z7735 u30 30) u92 92),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3876,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1005,(R (R Z5025 u56 56) u120 120),Z1005,Z1005⟩,⟨Z1886,Z5655,Z1886,Z1886⟩,⟨Z2648,(R Z6857 u95 95),Z2648,Z2648⟩⟩,⟨⟨Z344,(R Z4306 u126 126),Z344,Z344⟩,⟨Z1161,(R (R (R Z5179 u56 56) u78 78) u120 120),Z1161,Z1161⟩,⟨Z2064,(R Z5830 u126 126),Z2064,Z2064⟩,⟨Z2975,Z7236,Z2975,Z2975⟩⟩,⟨⟨(R u43 Z519 43),Z4700,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R Z1330 u30 30),Z5306,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u43 Z2245 43),(R Z6108 u16 16),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R (R Z3262 u95 95) u128 128),(R Z7456 u30 30),(R (R Z3262 u95 95) u128 128),(R (R Z3262 u95 95) u128 128)⟩⟩,⟨⟨(R u96 Z809 96),(R Z4881 u126 126),(R u96 Z809 96),(R u96 Z809 96)⟩,⟨Z1585,Z5509,Z1585,Z1585⟩,⟨Z2435,(R Z6586 u30 30),Z2435,Z2435⟩,⟨Z3589,(R Z7783 u30 30),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z175,Z4032,Z175,Z175⟩,⟨(R Z1040 u92 92),(R (R Z5051 u56 56) u120 120),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1956,(R Z5700 u126 126),Z1956,Z1956⟩,⟨(R u49 Z2682 49),(R Z6929 u16 16),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z366,(R (R Z4456 u56 56) u120 120),Z366,Z366⟩,⟨Z1186,(R (R Z5204 u56 56) u120 120),Z1186,Z1186⟩,⟨(R Z2101 u120 120),(R (R Z5853 u56 56) u120 120),(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨(R u107 Z3028 107),(R Z7302 u16 16),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z579,Z4748,Z579,Z579⟩,⟨Z1361,Z5343,Z1361,Z1361⟩,⟨(R u107 Z2277 107),(R Z6240 u16 16),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3378,(R (R Z7531 u30 30) u95 95),Z3378,Z3378⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4918 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5557 u126 126),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2507 113),(R Z6722 u30 30),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3739,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z962,Z4949,Z962,Z962⟩,⟨(R u107 Z1815 107),Z5595,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2530 49),Z6788,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4144 u78 78),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u86 Z1133 86),(R Z5104 u78 78),(R u86 Z1133 86),(R u86 Z1133 86)⟩,⟨Z1996,Z5746,Z1996,Z1996⟩,⟨Z2804,(R (R Z7060 u16 16) u95 95),Z2804,Z2804⟩⟩,⟨⟨Z395,Z4536,Z395,Z395⟩,⟨(R u96 Z1244 96),Z5253,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2206,Z5976,Z2206,Z2206⟩,⟨(R Z3099 u128 128),(R Z7381 u16 16),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u45 Z627 45),Z4787,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1421,Z5370,Z1421,Z1421⟩,⟨(R u109 Z2324 109),(R Z6412 u92 92),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3464,(R Z7664 u95 95),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3821,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z993,Z4996,Z993,Z993⟩,⟨Z1866,(R Z5641 u126 126),Z1866,Z1866⟩,⟨(R u49 Z2587 49),(R (R Z6839 u30 30) u92 92),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z308,Z4236,Z308,Z308⟩,⟨Z1149,(R (R (R Z5144 u56 56) u78 78) u120 120),Z1149,Z1149⟩,⟨Z2046,(R (R Z5811 u56 56) u120 120),Z2046,Z2046⟩,⟨(R u113 Z2921 113),(R (R Z7180 u16 16) u95 95),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z483,Z4676,Z483,Z483⟩,⟨Z1307,Z5291,Z1307,Z1307⟩,⟨(R u107 Z2233 107),(R Z6040 u16 16),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u64 Z3160 64),Z7429,(R u64 Z3160 64),(R u64 Z3160 64)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4836 u126 126),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1499,(R Z5406 u126 126),Z1499,Z1499⟩,⟨(R u109 Z2356 109),(R Z6500 u30 30),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3545,(R (R Z7739 u30 30) u92 92),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3882,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1009,Z5035,Z1009,Z1009⟩,⟨Z1890,(R Z5678 u126 126),Z1890,Z1890⟩,⟨Z2663,Z6871,Z2663,Z2663⟩⟩,⟨⟨Z349,Z4402,Z349,Z349⟩,⟨Z1165,(R (R (R Z5187 u56 56) u78 78) u120 120),Z1165,Z1165⟩,⟨Z2079,(R Z5835 u126 126),Z2079,Z2079⟩,⟨Z2987,Z7246,Z2987,Z2987⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4712 u56 56) u120 120),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1341,(R Z5310 u126 126),Z1341,Z1341⟩,⟨(R u43 Z2249 43),(R Z6132 u92 92),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u64 Z3270 64),(R Z7465 u95 95),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨(R u96 Z813 96),(R (R Z4890 u56 56) u120 120),(R u96 Z813 96),(R u96 Z813 96)⟩,⟨Z1589,Z5520,Z1589,Z1589⟩,⟨(R Z2482 u128 128),(R Z6616 u95 95),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3613,(R Z7791 u30 30),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z186,(R Z4052 u78 78),Z186,Z186⟩,⟨(R Z1064 u22 22),Z5055,(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨Z1965,(R (R Z5704 u56 56) u120 120),Z1965,Z1965⟩,⟨(R u113 Z2712 113),Z6952,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z377 u16 16),Z4468,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R Z1195 u95 95),Z5224,(R Z1195 u95 95),(R Z1195 u95 95)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R (R Z5858 u56 56) u120 120) u126 126),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u107 Z3037 107),(R Z7315 u16 16),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z589,(R Z4754 u78 78),Z589,Z589⟩,⟨Z1381,(R (R Z5348 u56 56) u120 120),Z1381,Z1381⟩,⟨(R u45 Z2301 45),(R (R Z6256 u16 16) u92 92),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3399,(R Z7536 u30 30),Z3399,Z3399⟩⟩,⟨⟨(R Z905 u22 22),Z4924,(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1742,(R Z5570 u126 126),Z1742,Z1742⟩,⟨(R u113 Z2511 113),(R Z6738 u92 92),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3688⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28653 ok28653)
