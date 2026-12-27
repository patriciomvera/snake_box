import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s33705 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 70926889525345) (lf 7010609525898806263864) (lf 57349)) (node (lf 1433647) (lf 864786790262095896) (lf 1433647) (lf 1433647)) (node (lf 97926681079912863791333380) (lf 136352864600136) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852630117) (lf 6494019600652427411464) (lf 7852630117) (lf 7852630117))) (node (node (lf 2885902347) (lf 3244331) (lf 2885902347) (lf 2885902347)) (node (lf 131954281685166) (lf 16107044888) (lf 131954281685166) (lf 131954281685166)) (node (lf 14027432139) (lf 1004392886386851854) (lf 14027432139) (lf 14027432139)) (node (lf 68727060930667) (lf 6936723447322287325198) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 3691241495) (lf 3195245) (lf 3691241495) (lf 3691241495)) (node (lf 4362543159) (lf 138549069316126) (lf 4362543159) (lf 4362543159)) (node (lf 1744981) (lf 950363986388828202) (lf 1744981) (lf 1744981)) (node (lf 70926083956785) (lf 8707691955289546227748) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 88859811120685952352403462) (lf 13087653934) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 35738356211743) (lf 105565330604086) (lf 35738356211743) (lf 35738356211743)) (node (lf 1663131) (lf 1071979319478042684) (lf 1663131) (lf 1663131)) (node (lf 16577880247) (lf 9445534699940041080874) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 1204363) (lf 141303419248833) (lf 9003074058645175894072) (lf 1204363)) (node (lf 61026049810447) (lf 1008906378532012056) (lf 61026049810447) (lf 61026049810447)) (node (lf 1646665) (lf 123159127523406) (lf 1646665) (lf 1646665)) (node (lf 9003074085041038983332) (lf 8781442887394336833544) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 3154370575) (lf 3350935) (lf 3154370575) (lf 3154370575)) (node (lf 12416606357) (lf 8264925058224903012382) (lf 12416606357) (lf 12416606357)) (node (lf 131405666967751) (lf 1004399483859370004) (lf 131405666967751) (lf 131405666967751)) (node (lf 139104127590605) (lf 7231970431693979353102) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1269899) (lf 3228021) (lf 1269899) (lf 1269899)) (node (lf 34638710399019) (lf 1117024660526923888) (lf 34638710399019) (lf 34638710399019)) (node (lf 1827033) (lf 1004403883784994864) (lf 1827033) (lf 1827033)) (node (lf 132507057856689) (lf 9445669804630327558180) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 7046832167) (lf 1135012670153392192) (lf 7046832167) (lf 7046832167)) (node (lf 105015911243935) (lf 9298023806540972556346) (lf 105015911243935) (lf 105015911243935)) (node (lf 16980353229) (lf 1153044114113036368) (lf 16980353229) (lf 16980353229)) (node (lf 136905775456441) (lf 8707800044979138199594) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 1220741) (lf 3482023) (lf 9445669817824467091516) (lf 1220741)) (node (lf 96218744414351) (lf 1080969471201902616) (lf 96218744414351) (lf 96218744414351)) (node (lf 119311039013061) (lf 9298276037806919712880) (lf 119311039013061) (lf 119311039013061)) (node (lf 66528037642313) (lf 7010609499510527197192) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 927837191354310790) (lf 3457357) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 16443220117) (lf 8855274911780210950174) (lf 16443220117) (lf 16443220117)) (node (lf 6510223439) (lf 1044951123033391140) (lf 6510223439) (lf 6510223439)) (node (lf 132507192090831) (lf 6936723450620822208532) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 105014032031887) (lf 3441021) (lf 105014032031887) (lf 105014032031887)) (node (lf 9224227824150619963546) (lf 7600923345159537033262) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 5973385289) (lf 950360688390766642) (lf 5973385289) (lf 5973385289)) (node (lf 16577896691) (lf 9445525690541763067942) (lf 16577896691) (lf 16577896691))) (node (node (lf 10994520702000933650442) (lf 15033983072) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 4362592305) (lf 9298077853035035983936) (lf 4362592305) (lf 4362592305)) (node (lf 1153045214564942040) (lf 6493893499862860808200) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 8389615675) (lf 8560136023695180660784) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 11208417415) (lf 3359007) (lf 8781695118660283990078) (lf 11208417415)) (node (lf 4362477615) (lf 13690830872) (lf 4362477615) (lf 4362477615)) (node (lf 5302231115) (lf 828737104602660872) (lf 5302231115) (lf 5302231115)) (node (lf 1117024664621449416) (lf 9002893888271801679880) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 12013707411) (lf 3359067) (lf 12013707411) (lf 12013707411)) (node (lf 105015777091735) (lf 8265060166213724373022) (lf 105015777091735) (lf 105015777091735)) (node (lf 132505178595529) (lf 950373881725190182) (lf 132505178595529) (lf 132505178595529)) (node (lf 62129856946225) (lf 9445480653445977653284) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 794689) (lf 138549404860440) (lf 794689) (lf 794689)) (node (lf 16980091067) (lf 9150539919346505515054) (lf 16980091067) (lf 16980091067)) (node (lf 761931) (lf 1044957721445335096) (lf 761931) (lf 761931)) (node (lf 16980549875) (lf 9445579733737291612198) (lf 16980549875) (lf 16980549875))) (node (node (lf 97318390292645) (lf 1008893184392282136) (lf 97318390292645) (lf 97318390292645)) (node (lf 141300197744825) (lf 131954281152576) (lf 141300197744825) (lf 141300197744825)) (node (lf 1925351) (lf 6936714436824497684488) (lf 1925351) (lf 1925351)) (node (lf 114852675792889672121417788) (lf 9445777897618454413360) (lf 114852675792889672121417788) (lf 114852675792889672121417788))))) (node (node (node (node (lf 90119) (lf 70926621089857) (lf 9002857885863061717048) (lf 90119)) (node (lf 61026184060971) (lf 954858784151683096) (lf 61026184060971) (lf 61026184060971)) (node (lf 125907840344261) (lf 113263388508236) (lf 125907840344261) (lf 125907840344261)) (node (lf 7852564517) (lf 7231889363602151653384) (lf 7852564517) (lf 7852564517))) (node (node (lf 1400971) (lf 3162419) (lf 1400971) (lf 1400971)) (node (lf 11289920815357227327522) (lf 819749700785061918) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 15906513101) (lf 1004399483456716814) (lf 15906513101) (lf 15906513101)) (node (lf 13429788191944845590604) (lf 6936768483318561112078) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 12282224791) (lf 3162479) (lf 12282224791) (lf 12282224791)) (node (lf 66524279136281) (lf 12215222326) (lf 66524279136281) (lf 66524279136281)) (node (lf 102762974726248130400632852) (lf 1044951123436044330) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507192107241) (lf 7010609514903689986084) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 127005875298439) (lf 878307492936286266) (lf 127005875298439) (lf 127005875298439)) (node (lf 34638576082975) (lf 9298077847537477845046) (lf 34638576082975) (lf 34638576082975)) (node (lf 6510321741) (lf 1004410481794383934) (lf 6510321741) (lf 6510321741)) (node (lf 70926621122665) (lf 7010609518202224869418) (lf 70926621122665) (lf 70926621122665)))) (node (node (node (lf 7158066364012550996100) (lf 1157563658807279808) (lf 8560145037491505184828) (lf 7158066364012550996100)) (node (lf 61027123585039) (lf 900822184887795736) (lf 61027123585039) (lf 61027123585039)) (node (lf 57729259970569) (lf 138552290541646) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449927719) (lf 6936777487219280986120) (lf 7449927719) (lf 7449927719))) (node (node (lf 81605370723245044522893318) (lf 3195205) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 16443220147) (lf 7084369466302363254814) (lf 16443220147) (lf 16443220147)) (node (lf 131405532684431) (lf 1004396186398179364) (lf 131405532684431) (lf 131405532684431)) (node (lf 9298240007368016167116) (lf 8781496933888400261134) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 12550660251) (lf 3252619) (lf 12550660251) (lf 12550660251)) (node (lf 34638576115755) (lf 16912842876) (lf 34638576115755) (lf 34638576115755)) (node (lf 1728711) (lf 950367285326413872) (lf 1728711) (lf 1728711)) (node (lf 141303419314385) (lf 6494019617145101828134) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 3825606693) (lf 1080973874818842696) (lf 3825606693) (lf 3825606693)) (node (lf 864796144299327646) (lf 9150593969139103825978) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 778319) (lf 1071984269629177960) (lf 778319) (lf 778319)) (node (lf 136905641238713) (lf 6936777509209513541680) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 13221666949) (lf 3408145) (lf 9445777904215524180028) (lf 13221666949)) (node (lf 131403384971407) (lf 927851479636181016) (lf 131403384971407) (lf 131403384971407)) (node (lf 119310502109321) (lf 1004380791356112904) (lf 119310502109321) (lf 119310502109321)) (node (lf 108807751488355205487820872) (lf 8707709954294892953608) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 5435940873) (lf 3440975) (lf 5435940873) (lf 5435940873)) (node (lf 1098981675520901268) (lf 7379562407478526738462) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 62128917192781) (lf 1099000915631702052) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507191861423) (lf 9445561709443177447444) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 999903581552459918) (lf 3383707) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1423205656265465914) (lf 9150449847353957941294) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 8120967257) (lf 950373882530496562) (lf 8120967257) (lf 8120967257)) (node (lf 16846315699) (lf 7674674288259443916838) (lf 16846315699) (lf 16846315699))) (node (node (lf 90068884532267569981440010) (lf 16644595832) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 70922862567481) (lf 113262583201856) (lf 70922862567481) (lf 70922862567481)) (node (lf 876645) (lf 7674485120582419595272) (lf 876645) (lf 876645)) (node (lf 16846315707) (lf 9445579739234849751088) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 204809) (lf 3195173) (lf 9445777908613570691140) (lf 204809)) (node (lf 7583703087) (lf 13825064984) (lf 7583703087) (lf 7583703087)) (node (lf 8634004080183119200394) (lf 1004407179635572744) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7449960491) (lf 8781587002582412951560) (lf 7449960491) (lf 7449960491))) (node (node (lf 1220629) (lf 3375457) (lf 1220629) (lf 1220629)) (node (lf 105015642841255) (lf 8265096195010743402526) (lf 105015642841255) (lf 105015642841255)) (node (lf 132506252353741) (lf 1062972118746890278) (lf 132506252353741) (lf 132506252353741)) (node (lf 70926084202577) (lf 6789194542823244169252) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 417827) (lf 878307491057238046) (lf 417827) (lf 417827)) (node (lf 12953559213) (lf 9298167915131978907694) (lf 12953559213) (lf 12953559213)) (node (lf 1827037) (lf 1071979319209607224) (lf 1827037) (lf 1827037)) (node (lf 16980582645) (lf 9445588740936546369574) (lf 16980582645) (lf 16980582645))) (node (node (lf 11611234469) (lf 10603446296) (lf 11611234469) (lf 11611234469)) (node (lf 141300197695665) (lf 7600977402648716738632) (lf 141300197695665) (lf 141300197695665)) (node (lf 1990891) (lf 8781388844198808289288) (lf 1990891) (lf 1990891)) (node (lf 141304224719085) (lf 9445804919216218685488) (lf 141304224719085) (lf 141304224719085))))) (node (node (node (node (lf 1138821) (lf 141304224751841) (lf 9002893914660080746552) (lf 1138821)) (node (lf 34637904994319) (lf 1135002771930857496) (lf 34637904994319) (lf 34637904994319)) (node (lf 8412670170696942895236) (lf 123158993305676) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638241477) (lf 9445498652451324379144) (lf 15638241477) (lf 15638241477))) (node (node (lf 13624500363) (lf 3359031) (lf 13624500363) (lf 13624500363)) (node (lf 12282388627) (lf 954857689606422558) (lf 12282388627) (lf 12282388627)) (node (lf 8707854109071898132676) (lf 1004407180038225934) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104127639757) (lf 8781442890692871716878) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 3825410069) (lf 3342703) (lf 3825410069) (lf 3825410069)) (node (lf 11511308769138242404376) (lf 1008918478260535372) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 8117540287063797563540) (lf 1071972721200316458) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 141303419363561) (lf 8707709969688055742500) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1035927981061849222) (lf 918839888039215168) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 106115691405495) (lf 116560447045686) (lf 106115691405495) (lf 106115691405495)) (node (lf 8389369933) (lf 1062965523287736382) (lf 8389369933) (lf 8389369933)) (node (lf 113643749955258445950943288) (lf 8781496949281563050026) (lf 113643749955258445950943288) (lf 113643749955258445950943288)))) (node (node (node (lf 4630585349) (lf 3187075) (lf 9445588753031174275132) (lf 4630585349)) (node (lf 131403519221931) (lf 1008908577555300376) (lf 131403519221931) (lf 131403519221931)) (node (lf 99135754527527676485877768) (lf 9298276022413756923988) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638257831) (lf 7010591485112017682440) (lf 15638257831) (lf 15638257831))) (node (node (lf 96217938911367) (lf 3342661) (lf 96217938911367) (lf 96217938911367)) (node (lf 12685090981) (lf 9150404802561591132190) (lf 12685090981) (lf 12685090981)) (node (lf 8781650092566125265038) (lf 950360687451242532) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9298226494919463764140) (lf 8560226076996030562318) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1548443) (lf 3449251) (lf 1548443) (lf 1548443)) (node (lf 105015911276715) (lf 8264961095818015064110) (lf 105015911276715) (lf 105015911276715)) (node (lf 2023647) (lf 1044957720908464176) (lf 2023647) (lf 2023647)) (node (lf 9445818464107210014928) (lf 6789194543922755797030) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 7046897701) (lf 1008922877850550356) (lf 7046897701) (lf 7046897701)) (node (lf 1581121) (lf 138550948364346) (lf 1581121) (lf 1581121)) (node (lf 1826975) (lf 1153049062921994344) (lf 1826975) (lf 1826975)) (node (lf 136904835801273) (lf 7674674293757002055728) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 2617368583) (lf 3277077) (lf 9445831947411052724284) (lf 2617368583)) (node (lf 131404458745999) (lf 1117002666804314136) (lf 131404458745999) (lf 131404458745999)) (node (lf 128107132035209) (lf 950352988990685192) (lf 128107132035209) (lf 128107132035209)) (node (lf 136905372803301) (lf 7231979435594699227144) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 401417) (lf 3375445) (lf 401417) (lf 401417)) (node (lf 34638441930803) (lf 8265006123018195828766) (lf 34638441930803) (lf 34638441930803)) (node (lf 6510223433) (lf 1004396186532397094) (lf 6510223433) (lf 6510223433)) (node (lf 8855513644349823500462) (lf 6272640672762163413028) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 4362330137) (lf 107215269134360) (lf 4362330137) (lf 4362330137)) (node (lf 106115557187757) (lf 9150485876150976970798) (lf 106115557187757) (lf 106115557187757)) (node (lf 8120901657) (lf 1062972119552196658) (lf 8120901657) (lf 8120901657)) (node (lf 13724936103172250681444) (lf 9445561719338782097446) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 102815948431499) (lf 783713199668314136) (lf 102815948431499) (lf 102815948431499)) (node (lf 4362543153) (lf 9298113881832055013440) (lf 4362543153) (lf 4362543153)) (node (lf 942187) (lf 9445372551661757775880) (lf 942187) (lf 942187)) (node (lf 68727732019261) (lf 8781505959779352690736) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 9195012228) (lf 3326245) (lf 8781713142954398154832) (lf 9195012228)) (node (lf 106114751783085) (lf 1135023662652096536) (lf 106114751783085) (lf 106114751783085)) (node (lf 59929625468997) (lf 1044957718224109576) (lf 59929625468997) (lf 59929625468997)) (node (lf 15906726059) (lf 8781695088973470040072) (lf 15906726059) (lf 15906726059))) (node (node (lf 1220755) (lf 3490145) (lf 1220755) (lf 1220755)) (node (lf 135801968418983) (lf 9150593953745941037086) (lf 135801968418983) (lf 135801968418983)) (node (lf 1080987069898670284) (lf 1153044111294464038) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 62129722695761) (lf 7674638258362913259556) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1466531) (lf 123158389948512) (lf 1466531) (lf 1466531)) (node (lf 16980091053) (lf 9298276001523035996206) (lf 16980091053) (lf 16980091053)) (node (lf 1810587) (lf 1004407183125233724) (lf 1810587) (lf 1810587)) (node (lf 16980549861) (lf 8781695105466144456742) (lf 16980549861) (lf 16980549861))) (node (node (lf 11879686309) (lf 112161729380376) (lf 11879686309) (lf 11879686309)) (node (lf 1153027620231151792) (lf 112163608428616) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1990819) (lf 6789149491433807593480) (lf 1990819) (lf 1990819)) (node (lf 9445872513900345000124) (lf 8560136024794692288562) (lf 9445872513900345000124) (lf 9445872513900345000124))))) (node (node (node (node (lf 1138823) (lf 141304224555201) (lf 8707908139066776682552) (lf 1138823)) (node (lf 25841409253391) (lf 900819985864507416) (lf 25841409253391) (lf 25841409253391)) (node (lf 15503794375) (lf 136353133035596) (lf 15503794375) (lf 15503794375)) (node (lf 15906676901) (lf 7231916385199915925512) (lf 15906676901) (lf 15906676901))) (node (node (lf 1679533) (lf 3244349) (lf 1679533) (lf 1679533)) (node (lf 133603213631667) (lf 11544018974) (lf 133603213631667) (lf 133603213631667)) (node (lf 100949364644900102929465358) (lf 1099000914155307022) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507057823917) (lf 6936804512115580141582) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1269787) (lf 3482023) (lf 1269787) (lf 1269787)) (node (lf 16711688377) (lf 1080980470345105492) (lf 16711688377) (lf 16711688377)) (node (lf 974919) (lf 1153044111562899498) (lf 974919) (lf 974919)) (node (lf 141303419363505) (lf 8560145024297365651492) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 2617548809) (lf 1008913531800387648) (lf 2617548809) (lf 2617548809)) (node (lf 106115691372703) (lf 136351656640566) (lf 106115691372703) (lf 106115691372703)) (node (lf 1843421) (lf 1099000917376532542) (lf 1843421) (lf 1843421)) (node (lf 136905775554793) (lf 8707718980185845383210) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 1122437) (lf 3285391) (lf 9445615774628938547260) (lf 1122437)) (node (lf 105015240155279) (lf 918839882200645656) (lf 105015240155279) (lf 105015240155279)) (node (lf 110514274869385) (lf 131956428636256) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577781927) (lf 8707691939896383438856) (lf 16577781927) (lf 16577781927))) (node (node (lf 783713206178758790) (lf 3457353) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 16443187365) (lf 7379535385880762466334) (lf 16443187365) (lf 16443187365)) (node (lf 53331750412365) (lf 1004407181514620964) (lf 53331750412365) (lf 53331750412365)) (node (lf 13503521126143666995246) (lf 8781713106670514438158) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 120958896783508) (lf 3187075) (lf 120958896783508) (lf 120958896783508)) (node (lf 138001260109995) (lf 7600896323561772761134) (lf 138001260109995) (lf 138001260109995)) (node (lf 2023575) (lf 1071979318672736304) (lf 2023575) (lf 2023575)) (node (lf 9445818464106941382832) (lf 7674638259462424887334) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 7046832137) (lf 1117015865977405536) (lf 7046832137) (lf 7046832137)) (node (lf 70922862583869) (lf 9298059838636526469184) (lf 70922862583869) (lf 70922862583869)) (node (lf 141302345474257) (lf 1153051261945249900) (lf 141302345474257) (lf 141302345474257)) (node (lf 9187586568371679461560) (lf 9445561724836340236336) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 13355786375) (lf 3408153) (lf 8707800055974254477374) (lf 13355786375)) (node (lf 8781505959783715651726) (lf 1008918473160097816) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8560226109437932765320) (lf 950357387037261832) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1117024664621465828) (lf 9445588724443871952904) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 1225023082331226120) (lf 3490133) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 93696104730989123407757334) (lf 105563719991326) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 114912858317001) (lf 1004403883113906214) (lf 114912858317001) (lf 114912858317001)) (node (lf 1974385) (lf 7010510435711887654948) (lf 1974385) (lf 1974385))) (node (node (lf 6510092319) (lf 116561319460888) (lf 6510092319) (lf 6510092319)) (node (lf 1548475) (lf 112161863598126) (lf 1548475) (lf 1548475)) (node (lf 15101272265) (lf 1004407182856798264) (lf 15101272265) (lf 15101272265)) (node (lf 139104933028083) (lf 8560136018197622521894) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 8633913991695816810658) (lf 900806791724777496) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 96718788228421268288241712) (lf 9298167925027583557696) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1925349) (lf 6125057697579801018376) (lf 1925349) (lf 1925349)) (node (lf 68727329366077) (lf 8781587024572645507120) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 13422895238) (lf 3260711) (lf 9445795942803289505896) (lf 13422895238)) (node (lf 105564995961004) (lf 1135030259721961496) (lf 105564995961004) (lf 105564995961004)) (node (lf 12249124504285802504266) (lf 1098994316682887176) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 16846250155) (lf 9445831918823750402056) (lf 16846250155) (lf 16846250155))) (node (node (lf 1745045) (lf 3178857) (lf 1745045) (lf 1745045)) (node (lf 9076626847213796245654) (lf 9298239963929923944478) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1745107) (lf 950360687853895722) (lf 1745107) (lf 1745107)) (node (lf 62129722499121) (lf 6936804524210208047140) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 15369347237) (lf 918829992434565166) (lf 15369347237) (lf 15369347237)) (node (lf 35738356244535) (lf 9150422830154240180278) (lf 35738356244535) (lf 35738356244535)) (node (lf 1728715) (lf 1044951124644003900) (lf 1728715) (lf 1728715)) (node (lf 8121147447) (lf 7674638261661448142890) (lf 8121147447) (lf 8121147447))) (node (node (lf 15906250925) (lf 131952938975256) (lf 15906250925) (lf 15906250925)) (node (lf 1630403) (lf 9298167929425630068808) (lf 1630403) (lf 1630403)) (node (lf 7315726437) (lf 8560036922513145774088) (lf 7315726437) (lf 7315726437)) (node (lf 2105473) (lf 8560145031993947045938) (lf 2105473) (lf 2105473)))))) (node (node (node (node (node (lf 90117) (lf 70926889525313) (lf 7674692312553558081592) (lf 90117)) (node (lf 26941189349415) (lf 900815587817930776) (lf 26941189349415) (lf 26941189349415)) (node (lf 97926681115941660810297348) (lf 138551887888456) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315693637) (lf 6789167505832317108232) (lf 7315693637) (lf 7315693637))) (node (node (lf 5033517067) (lf 3260715) (lf 5033517067) (lf 5033517067)) (node (lf 131954281685164) (lf 1135043453861691416) (lf 131954281685164) (lf 131954281685164)) (node (lf 15906480331) (lf 1004393985898496014) (lf 15906480331) (lf 15906480331)) (node (lf 68727060930637) (lf 7674593210272011567118) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10671546515) (lf 3244397) (lf 10671546515) (lf 10671546515)) (node (lf 66524816023607) (lf 927837192293302318) (lf 66524816023607) (lf 66524816023607)) (node (lf 64327135043605) (lf 1004407181917274154) (lf 64327135043605) (lf 64327135043605)) (node (lf 111225898279995991998988336) (lf 8781478931584518651940) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 100617059360903) (lf 878307492667850806) (lf 100617059360903) (lf 100617059360903)) (node (lf 35738356146207) (lf 9298059833138968330294) (lf 35738356146207) (lf 35738356146207)) (node (lf 2056347) (lf 1099000917242314812) (lf 2056347) (lf 2056347)) (node (lf 16577781943) (lf 6936804527508742930474) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1335435) (lf 1157563659344281824) (lf 9445795916415010439224) (lf 1335435)) (node (lf 34637770711055) (lf 1116992771199516696) (lf 34637770711055) (lf 34637770711055)) (node (lf 40136939708425) (lf 131955220676686) (lf 40136939708425) (lf 40136939708425)) (node (lf 1892455) (lf 9002803816279254106120) (lf 1892455) (lf 1892455))) (node (node (lf 5301854223) (lf 3522881) (lf 5301854223) (lf 5301854223)) (node (lf 16443187379) (lf 9297942726354516951070) (lf 16443187379) (lf 16443187379)) (node (lf 114912858267791) (lf 1004407180440879124) (lf 114912858267791) (lf 114912858267791)) (node (lf 139104127590573) (lf 7674692289463813898254) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1532059) (lf 3277173) (lf 1532059) (lf 1532059)) (node (lf 33539064487979) (lf 1135039059036438640) (lf 33539064487979) (lf 33539064487979)) (node (lf 1777863) (lf 950362887279837232) (lf 1777863) (lf 1777863)) (node (lf 141303419347153) (lf 8707908128071660404772) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 3825524745) (lf 1135014321366990912) (lf 3825524745) (lf 3825524745)) (node (lf 105015642808479) (lf 105565599039546) (lf 105015642808479) (lf 105015642808479)) (node (lf 1810637) (lf 1062977069569114216) (lf 1810637) (lf 1810637)) (node (lf 141303956283625) (lf 8781587021274110623786) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 1351813) (lf 3514795) (lf 8707908141265799938108) (lf 1351813)) (node (lf 131403384971431) (lf 1116998268757737496) (lf 131403384971431) (lf 131403384971431)) (node (lf 128107132035269) (lf 136355548954736) (lf 128107132035269) (lf 128107132035269)) (node (lf 8121098345) (lf 7231970428395444469768) (lf 8121098345) (lf 8121098345))) (node (node (lf 7600842271574514024582) (lf 3490125) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 16443023509) (lf 9150422816960100646942) (lf 16443023509) (lf 16443023509)) (node (lf 7583965263) (lf 1044957720103157796) (lf 7583965263) (lf 7583965263)) (node (lf 132507192090799) (lf 6936768486617095995412) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 105014031999119) (lf 3473789) (lf 105014031999119) (lf 105014031999119)) (node (lf 9224218816401005428890) (lf 7822284274044454305838) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 8120901717) (lf 1004403883919212594) (lf 8120901717) (lf 8120901717)) (node (lf 16846332147) (lf 6936777503711955402790) (lf 16846332147) (lf 16846332147))) (node (node (lf 10994736881380318601250) (lf 16107462768) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 70922862583857) (lf 112163071557696) (lf 70922862583857) (lf 70922862583857)) (node (lf 1153045214564942032) (lf 6789041405042750504968) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 16980599027) (lf 8707709976285125509168) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 13356032135) (lf 3440927) (lf 8781713133058793504830) (lf 13356032135)) (node (lf 401455) (lf 954876376337989656) (lf 401455) (lf 401455)) (node (lf 13893214411) (lf 1004403881100640264) (lf 13893214411) (lf 13893214411)) (node (lf 1925227) (lf 9445615746041636225032) (lf 1925227) (lf 1925227))) (node (node (lf 12013723795) (lf 3391835) (lf 12013723795) (lf 12013723795)) (node (lf 135802505339063) (lf 8855355976573503766558) (lf 135802505339063) (lf 135802505339063)) (node (lf 132506252353743) (lf 1004417077253636134) (lf 132506252353743) (lf 132506252353743)) (node (lf 70926084202601) (lf 6936741473815424745508) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 303139) (lf 138551552344088) (lf 303139) (lf 303139)) (node (lf 12953559213) (lf 116559910174766) (lf 12953559213) (lf 12953559213)) (node (lf 680011) (lf 1062965522885083192) (lf 680011) (lf 680011)) (node (lf 16443662549) (lf 8560145025396877279270) (lf 16443662549) (lf 16443662549))) (node (node (lf 103915728511147) (lf 1080950779503951896) (lf 103915728511147) (lf 103915728511147)) (node (lf 141300197744817) (lf 9298276011418640646208) (lf 141300197744817) (lf 141300197744817)) (node (lf 1990887) (lf 7010501413119470108680) (lf 1990887) (lf 1990887)) (node (lf 141304224768245) (lf 8781713125362212110384) (lf 141304224768245) (lf 141304224768245))))) (node (node (node (node (lf 155659) (lf 70926620958785) (lf 9445579743632896262200) (lf 155659)) (node (lf 34637904994343) (lf 1008901980485435416) (lf 34637904994343) (lf 34637904994343)) (node (lf 8412670172896167502018) (lf 116561923440716) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6778560549) (lf 7674611221371986198536) (lf 6778560549) (lf 6778560549))) (node (node (lf 1663115) (lf 3195187) (lf 1663115) (lf 1663115)) (node (lf 11289920813158002606098) (lf 900814494077878302) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 14832738501) (lf 1004403881503293454) (lf 14832738501) (lf 14832738501)) (node (lf 13429788193594314358860) (lf 7010555459613533536270) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 12282159239) (lf 3211631) (lf 12282159239) (lf 12282159239)) (node (lf 4362543129) (lf 12483657786) (lf 4362543129) (lf 4362543129)) (node (lf 134704738771141) (lf 1044957720505810986) (lf 134704738771141) (lf 134704738771141)) (node (lf 141303419363565) (lf 7231970443788607258660) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 819750800901554310) (lf 1008913531397734458) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 34638307647519) (lf 112162400469046) (lf 34638307647519) (lf 34638307647519)) (node (lf 8389402717) (lf 1004417078864248894) (lf 8389402717) (lf 8389402717)) (node (lf 66528306077753) (lf 7674692304856976687146) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 1089541) (lf 1157561459784024256) (lf 8707718990081450033212) (lf 1089541)) (node (lf 97318524510375) (lf 918836583665713176) (lf 97318524510375) (lf 97318524510375)) (node (lf 57729796874249) (lf 9150593983432754987092) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040927463) (lf 7010564463514253410312) (lf 16040927463) (lf 16040927463))) (node (node (lf 96217938911371) (lf 3227973) (lf 96217938911371) (lf 96217938911371)) (node (lf 12013838485) (lf 7527091324072197799966) (lf 12013838485) (lf 12013838485)) (node (lf 8781650092566125297862) (lf 950356289404665892) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 9298240007368016167084) (lf 9002857862773317533710) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 12550627475) (lf 3375481) (lf 12550627475) (lf 12550627475)) (node (lf 105016045559987) (lf 6863008546213539004462) (lf 105016045559987) (lf 105016045559987)) (node (lf 2023635) (lf 1004410480854859824) (lf 2023635) (lf 2023635)) (node (lf 141303419314353) (lf 6936741474914936373286) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 3288637449) (lf 13691543628) (lf 3288637449) (lf 3288637449)) (node (lf 864796144299262110) (lf 123157785346106) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 778271) (lf 1099005866588143720) (lf 778271) (lf 778271)) (node (lf 136905641107641) (lf 9445534703238575964208) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 13221798021) (lf 3457297) (lf 8781713131959281877052) (lf 13221798021)) (node (lf 105015105872015) (lf 954873077803057176) (lf 105015105872015) (lf 105015105872015)) (node (lf 128106595131529) (lf 950349690455752712) (lf 128106595131529) (lf 128106595131529)) (node (lf 136905372803303) (lf 8781496930589865377800) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 401423) (lf 3457359) (lf 401423) (lf 401423)) (node (lf 1098981675118133396) (lf 7527136360068471586846) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 6510223437) (lf 1153037514090479652) (lf 6510223437) (lf 6510223437)) (node (lf 131407143362735) (lf 7231970434992514236436) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 999903581552427150) (lf 107214597963800) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 173731159187514) (lf 9298023799943902789678) (lf 173731159187514) (lf 173731159187514)) (node (lf 6510288921) (lf 1044951123972915250) (lf 6510288921) (lf 6510288921)) (node (lf 9224480056519836713138) (lf 8560118003799113007142) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 102816082665643) (lf 16912769148) (lf 102816082665643) (lf 102816082665643)) (node (lf 4362575921) (lf 8265096213702441074752) (lf 4362575921) (lf 4362575921)) (node (lf 942181) (lf 8707502788712033533960) (lf 942181) (lf 942181)) (node (lf 16846250171) (lf 7674701315354766327856) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 4899151881) (lf 3227941) (lf 8707908152260916215888) (lf 4899151881)) (node (lf 532529) (lf 1008922871206674456) (lf 532529) (lf 532529)) (node (lf 1679437) (lf 950373879711924232) (lf 1679437) (lf 1679437)) (node (lf 16040960235) (lf 9002947931467330224136) (lf 16040960235) (lf 16040960235))) (node (node (lf 1243006692703223812) (lf 3408225) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 105015642841239) (lf 8855392005370522796062) (lf 105015642841239) (lf 105015642841239)) (node (lf 132506252353737) (lf 1071979318001647654) (lf 132506252353737) (lf 132506252353737)) (node (lf 70926084202545) (lf 6936768495413189017636) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 1351843) (lf 1008913529518686238) (lf 1351843) (lf 1351843)) (node (lf 139101174472877) (lf 123156980039726) (lf 139101174472877) (lf 139101174472877)) (node (lf 1810643) (lf 1098994319904112696) (lf 1810643) (lf 1810643)) (node (lf 16712114405) (lf 8560226090190170095654) (lf 16712114405) (lf 16712114405))) (node (node (lf 130303739125925) (lf 100067101294616) (lf 130303739125925) (lf 130303739125925)) (node (lf 869299194305118384) (lf 8265060189303468556360) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1925315) (lf 9445471630853560107016) (lf 1925315) (lf 1925315)) (node (lf 139104664527069) (lf 9445831940813982957616) (lf 139104664527069) (lf 139104664527069))))) (node (node (node (node (lf 1204357) (lf 141304224751809) (lf 8560226100085774745656) (lf 1204357)) (node (lf 61027123601455) (lf 11677319192) (lf 61027123601455) (lf 61027123601455)) (node (lf 8412670172895966150788) (lf 9150666036628746534988) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638241445) (lf 6789194527430081380360) (lf 15638241445) (lf 15638241445))) (node (node (lf 1417355) (lf 3506487) (lf 1417355) (lf 1417355)) (node (lf 16308953267) (lf 1008900885134966814) (lf 16308953267) (lf 16308953267)) (node (lf 1695823) (lf 1044957718626762766) (lf 1695823) (lf 1695823)) (node (lf 139104127639725) (lf 9002803819577788989454) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 31337759285257) (lf 3408241) (lf 31337759285257) (lf 31337759285257)) (node (lf 12953526455) (lf 13691617356) (lf 12953526455) (lf 12953526455)) (node (lf 9003002018649834406036) (lf 1071979318270083114) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507192074449) (lf 8781496945983028166692) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 8486322024707295297670) (lf 918841539252813888) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 106115691405487) (lf 9150593966940080570422) (lf 106115691405487) (lf 106115691405487)) (node (lf 15101305045) (lf 1062972120357503038) (lf 15101305045) (lf 15101305045)) (node (lf 113643749955258445950812216) (lf 9445579735936314867754) (lf 113643749955258445950812216) (lf 113643749955258445950812216)))) (node (node (node (lf 2483200005) (lf 3195139) (lf 7674728343549600366652) (lf 2483200005)) (node (lf 105015240155303) (lf 1116994970222805016) (lf 105015240155303) (lf 105015240155303)) (node (lf 99135754527527676485861384) (lf 136353669906516) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16577847527) (lf 7231952413996934955016) (lf 16577847527) (lf 16577847527))) (node (node (lf 113810124955783) (lf 3375433) (lf 113810124955783) (lf 113810124955783)) (node (lf 12685090965) (lf 9297978755151535980574) (lf 12685090965) (lf 12685090965)) (node (lf 8781650092016033906830) (lf 1004403882979688484) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9298240007367613317292) (lf 8707800029585975410702) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1548437) (lf 3473785) (lf 1548437) (lf 1548437)) (node (lf 138001528610995) (lf 9150404811357684154414) (lf 138001528610995) (lf 138001528610995)) (node (lf 1826967) (lf 1062965522348212272) (lf 1826967) (lf 1826967)) (node (lf 9445818464107210014896) (lf 6936768496512700645414) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 7046733833) (lf 14228676692) (lf 7046733833) (lf 7046733833)) (node (lf 35738356260921) (lf 8265042170506912530496) (lf 35738356260921) (lf 35738356260921)) (node (lf 1843297) (lf 1071986467847127148) (lf 1843297) (lf 1843297)) (node (lf 9445854497302812360920) (lf 8560118009296671146032) (lf 9445854497302812360920) (lf 9445854497302812360920)))) (node (node (node (lf 9597689991) (lf 3293461) (lf 7674728344649111994430) (lf 9597689991)) (node (lf 7010555477762724118670) (lf 1135017065582231576) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 128107668906121) (lf 1004396184519131144) (lf 128107668906121) (lf 128107668906121)) (node (lf 132506789388489) (lf 7674701293364533772296) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 663561) (lf 3391829) (lf 663561) (lf 663561)) (node (lf 31339772796967) (lf 8855301933377975222302) (lf 31339772796967) (lf 31339772796967)) (node (lf 7583965257) (lf 950356289538883622) (lf 7583965257) (lf 7583965257)) (node (lf 1080995317913600174) (lf 6494001601647080685604) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 6509813785) (lf 112161125400600) (lf 6509813785) (lf 6509813785)) (node (lf 12953559227) (lf 109962840309806) (lf 12953559227) (lf 12953559227)) (node (lf 15101272277) (lf 1153044112099770418) (lf 15101272277) (lf 15101272277)) (node (lf 13724918087124272316500) (lf 7010609516003201613862) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 129205167038635) (lf 819741997224149016) (lf 129205167038635) (lf 129205167038635)) (node (lf 70922862534705) (lf 116561118134336) (lf 70922862534705) (lf 70922862534705)) (node (lf 876611) (lf 6789068426640514777096) (lf 876611) (lf 876611)) (node (lf 70926889558125) (lf 9445615768031868780592) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 109960357789828) (lf 3162407) (lf 9445795929609149972560) (lf 109960357789828)) (node (lf 132503030849709) (lf 14227767320) (lf 132503030849709) (lf 132503030849709)) (node (lf 100344827939109294114947140) (lf 1062965519663857672) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16846282987) (lf 9445777875628221857800) (lf 16846282987) (lf 16846282987))) (node (node (lf 14295408787) (lf 3514795) (lf 14295408787) (lf 14295408787)) (node (lf 7010591510958326464662) (lf 9298167906335885885470) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1080987069898670280) (lf 950356289807319082) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 62129722695729) (lf 8560081973902582349860) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1351717) (lf 131954482970736) (lf 1351717) (lf 1351717)) (node (lf 2072765) (lf 136351119769646) (lf 2072765) (lf 2072765)) (node (lf 1827019) (lf 950367286131720252) (lf 1827019) (lf 1827019)) (node (lf 16980549845) (lf 9445777892120896274470) (lf 16980549845) (lf 16980549845))) (node (node (lf 130304007577765) (lf 113261241024536) (lf 130304007577765) (lf 130304007577765)) (node (lf 1153027620096901296) (lf 8855365006862502707272) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1597603) (lf 6936723444023752441864) (lf 1597603) (lf 1597603)) (node (lf 9445872513899808129212) (lf 8707709977384637136946) (lf 9445872513899808129212) (lf 9445872513899808129212))))) (node (node (node (node (lf 1204359) (lf 141303956250849) (lf 8781695115361749106744) (lf 1204359)) (node (lf 61026049810471) (lf 918834384642424856) (lf 61026049810471) (lf 61026049810471)) (node (lf 13490512007) (lf 138552156323916) (lf 13490512007) (lf 13490512007)) (node (lf 16443547845) (lf 7674638242969750470664) (lf 16443547845) (lf 16443547845))) (node (node (lf 112161729888388) (lf 3277117) (lf 112161729888388) (lf 112161729888388)) (node (lf 8929061901273685835922) (lf 6715398556030482104350) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 100949364644900102929432590) (lf 1153044109683851278) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104396091597) (lf 7010591488410552565774) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 3959676955) (lf 3506545) (lf 3959676955) (lf 3959676955)) (node (lf 136352328261814) (lf 14228488276) (lf 136352328261814) (lf 136352328261814)) (node (lf 581655) (lf 950357389721616432) (lf 581655) (lf 581655)) (node (lf 132507191877809) (lf 9445588739837034741796) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 7046750245) (lf 1080969474624847936) (lf 7046750245) (lf 7046750245)) (node (lf 106115691307167) (lf 138550679928886) (lf 106115691307167) (lf 106115691307167)) (node (lf 14832804045) (lf 1153044112905076798) (lf 14832804045) (lf 14832804045)) (node (lf 136905775554745) (lf 9445588743135569625130) (lf 136905775554745) (lf 136905775554745)))) (node (node (node (lf 10000343173) (lf 3318163) (lf 8560226102284798001212) (lf 10000343173)) (node (lf 131404458762415) (lf 927847081589604376) (lf 131404458762415) (lf 131404458762415)) (node (lf 128107132035271) (lf 9298276029010826690656) (lf 128107132035271) (lf 128107132035271)) (node (lf 15503777959) (lf 8781478916191355863048) (lf 15503777959) (lf 15503777959))) (node (node (lf 927828394254614662) (lf 3375437) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 16443187349) (lf 7527109338470707314718) (lf 16443187349) (lf 16443187349)) (node (lf 62127843434573) (lf 1004410480049553444) (lf 62127843434573) (lf 62127843434573)) (node (lf 110620845065368920025317422) (lf 9003074035555431710734) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1302559) (lf 3219847) (lf 1302559) (lf 1302559)) (node (lf 7010609527555859234970) (lf 9150422825756193669166) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 9076798002143725928598) (lf 1098994319367241776) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 9445818463007429755056) (lf 8560081975002093977638) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 7046897673) (lf 1135030264486920288) (lf 7046897673) (lf 7046897673)) (node (lf 35738356228145) (lf 109964048269376) (lf 35738356228145) (lf 35738356228145)) (node (lf 141302345441489) (lf 1153052361456877678) (lf 141302345441489) (lf 141302345441489)) (node (lf 9445854497302006923448) (lf 7010609521500759752752) (lf 9445854497302006923448) (lf 9445854497302006923448)))) (node (node (node (lf 10134610055) (lf 3424537) (lf 8781587032269226901566) (lf 10134610055)) (node (lf 8781505959783715618958) (lf 1080976068271767576) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8560262138234951729288) (lf 1004400582565707784) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1080992019110461640) (lf 7674728314962298044424) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1204243) (lf 3359063) (lf 1204243) (lf 1204243)) (node (lf 105015777091763) (lf 8855337962174994251806) (lf 105015777091763) (lf 105015777091763)) (node (lf 123709085573325) (lf 950362886608748582) (lf 123709085573325) (lf 123709085573325)) (node (lf 62129856946281) (lf 7674593222366639472676) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 532505) (lf 123156241842200) (lf 532505) (lf 532505)) (node (lf 16980091067) (lf 7822347324439237607470) (lf 16980091067) (lf 16980091067)) (node (lf 16711950553) (lf 950367285863284792) (lf 16711950553) (lf 16711950553)) (node (lf 136905641320661) (lf 8707709970787567370278) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 8633859947400709554314) (lf 918821190502694936) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 106115691421881) (lf 123158187999296) (lf 106115691421881) (lf 106115691421881)) (node (lf 1990885) (lf 6272631650169745866760) (lf 1990885) (lf 1990885)) (node (lf 68726792364093) (lf 9445669811227397324848) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 13422895236) (lf 3522857) (lf 9445804950002544263272) (lf 13422895236)) (node (lf 1080969475564880044) (lf 15033171992) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 12249124504285601153092) (lf 1099000913752653832) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 15772246187) (lf 6936642382528994508814) (lf 15772246187) (lf 15772246187))) (node (node (lf 14295408773) (lf 3211625) (lf 14295408773) (lf 14295408773)) (node (lf 9076653869361651826838) (lf 131951999451166) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1728707) (lf 1004403883382341674) (lf 1728707) (lf 1728707)) (node (lf 70926084153425) (lf 7010591500505180471332) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 1026915284114751620) (lf 927837191689322542) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 35738356244527) (lf 102266795671606) (lf 35738356244527) (lf 35738356244527)) (node (lf 2056403) (lf 1044957721713770556) (lf 2056403) (lf 2056403)) (node (lf 16712130803) (lf 9445525692740786323498) (lf 16712130803) (lf 16712130803))) (node (node (lf 12684992677) (lf 136350985551896) (lf 12684992677) (lf 12684992677)) (node (lf 1663171) (lf 123158724870216) (lf 1663171) (lf 1663171)) (node (lf 7852597349) (lf 8781397851398063046664) (lf 7852597349) (lf 7852597349)) (node (lf 70926889590897) (lf 8707718984583891894322) (lf 70926889590897) (lf 70926889590897)))))) (node (node (node (node (node (lf 155653) (lf 70926889394241) (lf 8560136028093227171896) (lf 155653)) (node (lf 34637904994347) (lf 918829986595848216) (lf 34637904994347) (lf 34637904994347)) (node (lf 97926681115943859833552900) (lf 8265069198701746569292) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315693605) (lf 6936741458422261956616) (lf 7315693605) (lf 7315693605))) (node (node (lf 1171595) (lf 3309867) (lf 1171595) (lf 1171595)) (node (lf 1466419) (lf 16643981336) (lf 1466419) (lf 1466419)) (node (lf 130306155323589) (lf 950352989393338382) (lf 130306155323589) (lf 130306155323589)) (node (lf 13429788193594314408036) (lf 8781397854696597929998) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 12282159251) (lf 3260781) (lf 12282159251) (lf 12282159251)) (node (lf 3825655833) (lf 11678351406) (lf 3825655833) (lf 3825655833)) (node (lf 102762974726248130400632900) (lf 950367284923760682) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 111225898279995991730552880) (lf 9002839860469435924516) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 127005875364007) (lf 1008913531129298998) (lf 127005875364007) (lf 127005875364007)) (node (lf 34638576148527) (lf 109963377180726) (lf 34638576148527) (lf 34638576148527)) (node (lf 9224371956932425629850) (lf 1153037515701092412) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1117028513516142774) (lf 7010591503803715354666) (lf 1117028513516142774) (lf 1117028513516142774)))) (node (node (node (lf 1597579) (lf 1157563659344281792) (lf 7231979464182001549372) (lf 1597579)) (node (lf 61027123585063) (lf 1135007169977434136) (lf 61027123585063) (lf 61027123585063)) (node (lf 57729796874309) (lf 9298276019115222040654) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449944167) (lf 9445525674049088651272) (lf 7449944167) (lf 7449944167))) (node (node (lf 5301985295) (lf 3547567) (lf 5301985295) (lf 5301985295)) (node (lf 12685041829) (lf 95668115193886) (lf 12685041829) (lf 12685041829)) (node (lf 131405666967695) (lf 1004393987374891044) (lf 131405666967695) (lf 131405666967695)) (node (lf 130307497500845) (lf 8560136005003482988558) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10671579283) (lf 3309941) (lf 10671579283) (lf 10671579283)) (node (lf 33539064422427) (lf 16107536496) (lf 33539064422427) (lf 33539064422427)) (node (lf 2023641) (lf 1004406082808283184) (lf 2023641) (lf 2023641)) (node (lf 141303419347121) (lf 8781695104366632828964) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 7046897703) (lf 12886237248) (lf 7046897703) (lf 7046897703)) (node (lf 7084410014100092207262) (lf 109963645616186) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 2072797) (lf 1062977070374420584) (lf 2072797) (lf 2072797)) (node (lf 141303956283577) (lf 9445669807928862441514) (lf 141303956283577) (lf 141303956283577)))) (node (node (node (lf 1613957) (lf 3293455) (lf 8781695117560772362300) (lf 1613957)) (node (lf 105015105904783) (lf 1135012667535654936) (lf 105015105904783) (lf 105015105904783)) (node (lf 114912455598217) (lf 138554572243056) (lf 114912455598217) (lf 114912455598217)) (node (lf 7584161865) (lf 7674692286165279014920) (lf 7584161865) (lf 7584161865))) (node (node (lf 122889) (lf 3359055) (lf 122889) (lf 122889)) (node (lf 846777896962130068) (lf 9297996769550045495326) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 62127843418185) (lf 1062972118612672548) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507192058063) (lf 6936804515414115024916) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 999886538786652302) (lf 3506557) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 68723839311931) (lf 8265006131814288850990) (lf 68723839311931) (lf 68723839311931)) (node (lf 5973385241) (lf 1004407182454145074) (lf 5973385241) (lf 5973385241)) (node (lf 16443662515) (lf 6936804525309719674918) (lf 16443662515) (lf 16443662515))) (node (node (lf 10994736874783047434250) (lf 16107724912) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 35738222010417) (lf 8265069192104676802624) (lf 35738222010417) (lf 35738222010417)) (node (lf 1153045214564909264) (lf 6936615357632695353352) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 16980599019) (lf 8781496952580097933360) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 7305658333200028598407) (lf 3473695) (lf 9003074061943710777406) (lf 7305658333200028598407)) (node (lf 7583703087) (lf 1117005965339246616) (lf 7583703087) (lf 7583703087)) (node (lf 15772278987) (lf 950362884595482632) (lf 15772278987) (lf 15772278987)) (node (lf 7449976939) (lf 8560226073697495678984) (lf 7449976939) (lf 7449976939))) (node (node (lf 12013756563) (lf 3473755) (lf 12013756563) (lf 12013756563)) (node (lf 101717107859607) (lf 112160789856286) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709085556937) (lf 1044957720237375526) (lf 123709085556937) (lf 123709085556937)) (node (lf 62129856913489) (lf 7674611236765148987428) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 319523) (lf 1335320) (lf 319523) (lf 319523)) (node (lf 1581245) (lf 8855446057362144362542) (lf 1581245) (lf 1581245)) (node (lf 1007691) (lf 1062972119954849848) (lf 1007691) (lf 1007691)) (node (lf 139104933028069) (lf 8707718977986822127654) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 11879686315) (lf 1116979577059786776) (lf 11879686315) (lf 11879686315)) (node (lf 106115557171377) (lf 136352327729216) (lf 106115557171377) (lf 106115557171377)) (node (lf 1892547) (lf 7674584199774221926408) (lf 1892547) (lf 1892547)) (node (lf 141304224768237) (lf 9003074054247129382960) (lf 141304224768237) (lf 141304224768237))))) (node (node (node (node (lf 77978150488493595035746308) (lf 70926084087873) (lf 7674701319752812838968) (lf 77978150488493595035746308)) (node (lf 26941189316623) (lf 1080959575597105176) (lf 26941189316623) (lf 26941189316623)) (node (lf 7822338331541218279556) (lf 8855446073854818779212) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906709733) (lf 8560054936911655288840) (lf 15906709733) (lf 15906709733))) (node (node (lf 11476787339) (lf 3227955) (lf 11476787339) (lf 11476787339)) (node (lf 11289920815357025861650) (lf 918828892587393054) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 15906480325) (lf 950362884998135822) (lf 15906480325) (lf 15906480325)) (node (lf 139104396091627) (lf 7674638246268285353998) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 819742003734659206) (lf 3260783) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 8120705081) (lf 12886310976) (lf 8120705081) (lf 8120705081)) (node (lf 134704470204565) (lf 1062965521945559082) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507192107217) (lf 7674692301558441803812) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1035927981531652258) (lf 13087752250) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 96111964126363120197550110) (lf 113261912113206) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6241820749) (lf 1044951124778221630) (lf 6241820749) (lf 6241820749)) (node (lf 70926621024313) (lf 8560136020396645777450) (lf 70926621024313) (lf 70926621024313)))) (node (node (node (lf 1409359877) (lf 9482761497348356702400) (lf 8781505966376422457404) (lf 1409359877)) (node (lf 105015240155307) (lf 927843783054671896) (lf 105015240155307) (lf 105015240155307)) (node (lf 99135754527527676485877828) (lf 123159530176596) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16577798375) (lf 7674647250169005228040) (lf 16577798375) (lf 16577798375))) (node (node (lf 113810124955787) (lf 3260741) (lf 113810124955787) (lf 113810124955787)) (node (lf 16443138213) (lf 7822239229252087496734) (lf 16443138213) (lf 16443138213)) (node (lf 8191291231262545068174) (lf 1004399484933111844) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8855504637150434525356) (lf 9445579720543152078862) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 12550627467) (lf 3408249) (lf 12550627467) (lf 12550627467)) (node (lf 103916399648939) (lf 7084369475098456277038) (lf 103916399648939) (lf 103916399648939)) (node (lf 1728663) (lf 1004417077924724784) (lf 1728663) (lf 1728663)) (node (lf 132506789224625) (lf 8560054953404329705510) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 7046832165) (lf 1008919577168183374) (lf 7046832165) (lf 7046832165)) (node (lf 864796144030826654) (lf 131953878499386) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1843423) (lf 1099005867393450088) (lf 1843423) (lf 1843423)) (node (lf 141303956185273) (lf 6936804530807277813808) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 1105927) (lf 3178773) (lf 9445795918614033694780) (lf 1105927)) (node (lf 131404458746023) (lf 1008916274136809496) (lf 131404458746023) (lf 131404458746023)) (node (lf 128107668971721) (lf 1004392885984198664) (lf 128107668971721) (lf 128107668971721)) (node (lf 132506789404873) (lf 9002857859474782650376) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 663567) (lf 3490127) (lf 663567) (lf 663567)) (node (lf 1098981675520786580) (lf 7600923336363444011038) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 7583965261) (lf 1153044111160246308) (lf 7583965261) (lf 7583965261)) (node (lf 1080995317913796814) (lf 8560136008302017871892) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 8191210140077751713934) (lf 107214866432024) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 173731159212093) (lf 105564793733166) (lf 173731159212093) (lf 173731159212093)) (node (lf 8120901705) (lf 1044957721042681906) (lf 8120901705) (lf 8120901705)) (node (lf 2007157) (lf 8707691956389057855526) (lf 2007157) (lf 2007157))) (node (node (lf 96218878664843) (lf 16913031292) (lf 96218878664843) (lf 96218878664843)) (node (lf 70922862567473) (lf 8855392024062220468288) (lf 70922862567473) (lf 70922862567473)) (node (lf 876647) (lf 8781289765007005958152) (lf 876647) (lf 876647)) (node (lf 1135045111048913082) (lf 8560145030894435418160) (lf 1135045111048913082) (lf 1135045111048913082)))) (node (node (node (lf 598025) (lf 3260709) (lf 8781695128555888640080) (lf 598025)) (node (lf 925745) (lf 1080980466318344216) (lf 925745) (lf 925745)) (node (lf 59928551710789) (lf 1004417075240370184) (lf 59928551710789) (lf 59928551710789)) (node (lf 16846266603) (lf 9445669789237164769288) (lf 16846266603) (lf 16846266603))) (node (node (lf 10182981044251920580612) (lf 3440993) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 135802505322675) (lf 116558836432926) (lf 135802505322675) (lf 135802505322675)) (node (lf 1008921229322191048) (lf 1098994318696153126) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 62129856716849) (lf 7010555471708161441828) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1368227) (lf 13087522846) (lf 1368227) (lf 1368227)) (node (lf 16980123837) (lf 9150666020136072118318) (lf 16980123837) (lf 16980123837)) (node (lf 1810635) (lf 1099000916973879352) (lf 1810635) (lf 1810635)) (node (lf 16712114389) (lf 9445669805729839185958) (lf 16712114389) (lf 16712114389))) (node (node (lf 12684992683) (lf 102266124582936) (lf 12684992683) (lf 12684992683)) (node (lf 9445602264933595545776) (lf 8855355999663247949896) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1925283) (lf 6272640657369000624136) (lf 1925283) (lf 1925283)) (node (lf 139104664527037) (lf 7010591508201761865778) (lf 139104664527037) (lf 139104664527037))))) (node (node (node (node (lf 1335429) (lf 141304224686305) (lf 8781587028970692018232) (lf 1335429)) (node (lf 61026184060943) (lf 837769590141796376) (lf 61026184060943) (lf 61026184060943)) (node (lf 5302198343) (lf 131955086458956) (lf 5302198343) (lf 5302198343)) (node (lf 16443613413) (lf 6936768480020026228744) (lf 16443613413) (lf 16443613413))) (node (node (lf 1679499) (lf 3211577) (lf 1679499) (lf 1679499)) (node (lf 12550824083) (lf 1080958479173025822) (lf 12550824083) (lf 12550824083)) (node (lf 61028331806735) (lf 1062972117136277518) (lf 61028331806735) (lf 61028331806735)) (node (lf 130307900154029) (lf 9445525677347623534606) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 3825410057) (lf 3441009) (lf 3825410057) (lf 3825410057)) (node (lf 16711622839) (lf 1117005968829251662) (lf 16711622839) (lf 16711622839)) (node (lf 9003002017000365523092) (lf 1098994318964588586) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507192074417) (lf 9002857874867945439268) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 3288653861) (lf 954870336271843392) (lf 3288653861) (lf 3288653861)) (node (lf 106115691405471) (lf 123157516910646) (lf 106115691405471) (lf 106115691405471)) (node (lf 15101305037) (lf 1071972722542493758) (lf 15101305037) (lf 15101305037)) (node (lf 113643749955258445145505848) (lf 7231979454286396899370) (lf 113643749955258445145505848) (lf 113643749955258445145505848)))) (node (node (node (lf 4630683653) (lf 3219847) (lf 8560172059089269456956) (lf 4630683653)) (node (lf 97318524477583) (lf 12482723864) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912455614661) (lf 138552693194836) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040911047) (lf 7674674271766769500168) (lf 16040911047) (lf 16040911047))) (node (node (lf 113811198697607) (lf 3408201) (lf 113811198697607) (lf 113811198697607)) (node (lf 16443220153) (lf 100066161770526) (lf 16443220153) (lf 16443220153)) (node (lf 1712209) (lf 950362886474530852) (lf 1712209) (lf 1712209)) (node (lf 1957999) (lf 8781587005880947834894) (lf 1957999) (lf 1957999))) (node (node (lf 1810581) (lf 3506553) (lf 1810581) (lf 1810581)) (node (lf 105015911211163) (lf 100067235512366) (lf 105015911211163) (lf 105015911211163)) (node (lf 2023623) (lf 1062972119417978928) (lf 2023623) (lf 2023623)) (node (lf 8892402629997261095088) (lf 7010555472807673069606) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 3825606665) (lf 1080987066810892384) (lf 3825606665) (lf 3825606665)) (node (lf 35738356260913) (lf 8855337980866691924032) (lf 35738356260913) (lf 35738356260913)) (node (lf 8657838161) (lf 1099008065611399276) (lf 8657838161) (lf 8657838161)) (node (lf 9445854497302812360888) (lf 8707691961886615994416) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 10134560903) (lf 3326229) (lf 8560172060188781084734) (lf 10134560903)) (node (lf 8781505959783715651750) (lf 13422362648) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8560262142083443769540) (lf 950356287525617672) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 136905372803273) (lf 8560145008904202862600) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 5436219401) (lf 3424597) (lf 5436219401) (lf 5436219401)) (node (lf 34638441930791) (lf 9150449838557864919070) (lf 34638441930791) (lf 34638441930791)) (node (lf 7584096337) (lf 1004399485067329574) (lf 7584096337) (lf 7584096337)) (node (lf 1080995317645164718) (lf 6789149506826970382372) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 532511) (lf 112163272884248) (lf 532511) (lf 532511)) (node (lf 139101174472891) (lf 8265060175009817395246) (lf 139101174472891) (lf 139101174472891)) (node (lf 14564368585) (lf 950362887816708152) (lf 14564368585) (lf 14564368585)) (node (lf 13724936101522781798484) (lf 7231970444888118886438) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 129205167055019) (lf 837756396002066456) (lf 129205167055019) (lf 129205167055019)) (node (lf 8657575993) (lf 8855446067257749012544) (lf 8657575993) (lf 8657575993)) (node (lf 106994141370981130044981282) (lf 6936642379230459625480) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 70926889558077) (lf 8560226095687728234544) (lf 70926889558077) (lf 70926889558077)))) (node (node (node (lf 109960357789828) (lf 3211559) (lf 9445804936808404729936) (lf 109960357789828)) (node (lf 132504104607919) (lf 1080987063388209176) (lf 132504104607919) (lf 132504104607919)) (node (lf 12249052440094493458500) (lf 1062972116733624328) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 16040943819) (lf 9003074032256896827400) (lf 16040943819) (lf 16040943819))) (node (node (lf 1220741) (lf 3162467) (lf 1220741) (lf 1220741)) (node (lf 9076653869361651925158) (lf 123155906297886) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1080987069898653896) (lf 1004399485335765034) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 70926084186193) (lf 8707655926492527198244) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 1315106069256880132) (lf 138551552737404) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 16980091053) (lf 138550143057966) (lf 16980091053) (lf 16980091053)) (node (lf 2056415) (lf 950373883201585212) (lf 2056415) (lf 2056415)) (node (lf 16443547861) (lf 6936768498711723900970) (lf 16443547861) (lf 16443547861))) (node (node (lf 12685025453) (lf 116559775957016) (lf 12685025453) (lf 12685025453)) (node (lf 565315) (lf 116561655005256) (lf 565315) (lf 565315)) (node (lf 8929278100447367282850) (lf 7010510420318724866056) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 9335178535360133824700) (lf 9445579740334361378866) (lf 9335178535360133824700) (lf 9335178535360133824700))))) (node (node (node (node (lf 1335431) (lf 141303956250817) (lf 9445777902016500924472) (lf 1335431)) (node (lf 34637770743823) (lf 927841584031383576) (lf 34637770743823) (lf 34637770743823)) (node (lf 15503843527) (lf 116562057658446) (lf 15503843527) (lf 15503843527)) (node (lf 16443547813) (lf 8560081958509419560968) (lf 16443547813) (lf 16443547813))) (node (node (lf 1171471) (lf 3326269) (lf 1171471) (lf 1171471)) (node (lf 12685090995) (lf 6862972508620426952734) (lf 12685090995) (lf 12685090995)) (node (lf 131405666967755) (lf 1004393986301149204) (lf 131405666967755) (lf 131405666967755)) (node (lf 139104396091565) (lf 9445561706144642564110) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1302683) (lf 3178869) (lf 1302683) (lf 1302683)) (node (lf 1531963) (lf 1080987067414872160) (lf 1531963) (lf 1531963)) (node (lf 103367511432038938879508502) (lf 1004400585250062384) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 141303419347177) (lf 8560226089090658467876) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 3825606695) (lf 1080971125838446656) (lf 3825606695) (lf 3825606695)) (node (lf 105015911309487) (lf 7822284280641524072506) (lf 105015911309487) (lf 105015911309487)) (node (lf 16980353237) (lf 1044951125986181200) (lf 16980353237) (lf 16980353237)) (node (lf 141303956300009) (lf 7674728333653995716650) (lf 141303956300009) (lf 141303956300009)))) (node (node (node (lf 11074084997) (lf 3326211) (lf 8707800054874742849596) (lf 11074084997)) (node (lf 131403519221903) (lf 954868679756480536) (lf 131403519221903) (lf 131403519221903)) (node (lf 114912455614601) (lf 136354475212896) (lf 114912455614601) (lf 114912455614601)) (node (lf 9076870068535266164902) (lf 9002839845076273135624) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 927837190347636870) (lf 3391821) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 12684927125) (lf 7822257243650597011486) (lf 12684927125) (lf 12684927125)) (node (lf 5436465229) (lf 950373881590972452) (lf 5436465229) (lf 5436465229)) (node (lf 13503521126143666798638) (lf 9445831922122285285390) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 4228112399) (lf 3391869) (lf 4228112399) (lf 4228112399)) (node (lf 9224227824150620029098) (lf 9297996778346138517550) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1777753) (lf 1099000916437008432) (lf 1777753) (lf 1777753)) (node (lf 1990771) (lf 8707655927592038826022) (lf 1990771) (lf 1990771))) (node (node (lf 10920940896786848202760) (lf 15033720928) (lf 10920940896786848202760) (lf 10920940896786848202760)) (node (lf 4362592313) (lf 8265060184905422045248) (lf 4362592313) (lf 4362592313)) (node (lf 9445746397716005191888) (lf 1153055659991761012) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 9445854496202495295672) (lf 7231970450385677025328) (lf 9445854496202495295672) (lf 9445854496202495295672)))) (node (node (node (lf 11208351879) (lf 3473689) (lf 9445669818923978719294) (lf 11208351879)) (node (lf 8781505959233624260750) (lf 1117004865827602456) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8560262142083443769480) (lf 828737103797354504) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1117020816129425608) (lf 8560172030501967134728) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 3422724115) (lf 3424599) (lf 3422724115) (lf 3422724115)) (node (lf 101717107957927) (lf 9150485867354883948574) (lf 101717107957927) (lf 101717107957927)) (node (lf 132505178595533) (lf 1004406082137194534) (lf 132505178595533) (lf 132505178595533)) (node (lf 70926084202605) (lf 8560036937906308562980) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 794649) (lf 123158389325848) (lf 794649) (lf 794649)) (node (lf 12685107373) (lf 9150512897748741242926) (lf 12685107373) (lf 12685107373)) (node (lf 16711885001) (lf 1004410481391730744) (lf 16711885001) (lf 16711885001)) (node (lf 16712114419) (lf 8781496947082539794470) (lf 16712114419) (lf 16712114419))) (node (node (lf 8633913990596238000266) (lf 927828389891653656) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 141300197744829) (lf 9150666030031676768320) (lf 141300197744829) (lf 141300197744829)) (node (lf 1876163) (lf 6493992579054663139336) (lf 1876163) (lf 1876163)) (node (lf 114852675792889672658419804) (lf 8707908134668730171440) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 1138699) (lf 3162411) (lf 9445804952201567518828) (lf 1138699)) (node (lf 131953275027628) (lf 1117024657037197336) (lf 131953275027628) (lf 131953275027628)) (node (lf 12249124504285802504260) (lf 1153037512211431432) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 9224444023324234301610) (lf 6936714440123032567822) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1237015) (lf 3228009) (lf 1237015) (lf 1237015)) (node (lf 9076653868811560468630) (lf 9298275992726942973982) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1990867) (lf 950362886877184042) (lf 1990867) (lf 1990867)) (node (lf 70926084153393) (lf 7674674287159932289060) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 1368103) (lf 954858789453594670) (lf 1368103) (lf 1368103)) (node (lf 35738356244511) (lf 8265006136212335362102) (lf 35738356244511) (lf 35738356244511)) (node (lf 1728667) (lf 1062965523153518652) (lf 1728667) (lf 1728667)) (node (lf 16712130791) (lf 8560090984400371990570) (lf 16712130791) (lf 16712130791))) (node (node (lf 15906218149) (lf 1409048) (lf 15906218149) (lf 15906218149)) (node (lf 1613893) (lf 9298239987019668127816) (lf 1613893) (lf 1613893)) (node (lf 7047258181) (lf 9002758780282980319240) (lf 7047258181) (lf 7047258181)) (node (lf 70926889590881) (lf 9445588747533616136242) (lf 70926889590881) (lf 70926889590881)))))) (node (node (node (node (node (lf 548869) (lf 70926621089889) (lf 8707709980683172020280) (lf 548869)) (node (lf 26941189349391) (lf 927837185984806936) (lf 26941189349391) (lf 26941189349391)) (node (lf 117111747322053) (lf 8855365009061525962828) (lf 117111747322053) (lf 117111747322053)) (node (lf 7852564549) (lf 7010528434717234380808) (lf 7852564549) (lf 7852564549))) (node (node (lf 1269899) (lf 3326251) (lf 1269899) (lf 1269899)) (node (lf 11289668611578869858322) (lf 16912449560) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 14027432133) (lf 1004396184921784334) (lf 14027432133) (lf 14027432133)) (node (lf 13429734148749317144652) (lf 6936741461720796839950) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 10671546503) (lf 3342701) (lf 10671546503) (lf 10671546503)) (node (lf 8120639543) (lf 864791195556511798) (lf 8120639543) (lf 8120639543)) (node (lf 102762089264516544363790356) (lf 950373881993625642) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 111225898279994892218925104) (lf 9445561718239270469668) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 127005338427527) (lf 13087719478) (lf 127005338427527) (lf 127005338427527)) (node (lf 34638576148511) (lf 8265060179407863906358) (lf 34638576148511) (lf 34638576148511)) (node (lf 6510321749) (lf 1153044112770859068) (lf 6510321749) (lf 6510321749)) (node (lf 2039929) (lf 8707691958588081111082) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1597587) (lf 1157563659344150720) (lf 7674701321951836094524) (lf 1597587)) (node (lf 61026049777679) (lf 12214255640) (lf 61026049777679) (lf 61026049777679)) (node (lf 44535120437257) (lf 136353267253326) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047274535) (lf 6789203534629336137736) (lf 7047274535) (lf 7047274535))) (node (node (lf 43433863667727) (lf 3178821) (lf 43433863667727) (lf 43433863667727)) (node (lf 12685041813) (lf 6863008537417445982238) (lf 12685041813) (lf 12685041813)) (node (lf 131405532717199) (lf 950352990869733412) (lf 131405532717199) (lf 131405532717199)) (node (lf 139104127393965) (lf 8707709957593427836942) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10671579275) (lf 3342709) (lf 10671579275) (lf 10671579275)) (node (lf 67624059232299) (lf 16644407416) (lf 67624059232299) (lf 67624059232299)) (node (lf 1777815) (lf 1004407182319927344) (lf 1777815) (lf 1777815)) (node (lf 132507057660081) (lf 9445777891021384646692) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 7046750217) (lf 13087801408) (lf 7046750217) (lf 7046750217)) (node (lf 864796144299327662) (lf 9298086856935755857978) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 794719) (lf 1071984268823871592) (lf 794719) (lf 794719)) (node (lf 136905641238745) (lf 8707908131370195288106) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 11074183301) (lf 3375377) (lf 9003056046445689634876) (lf 11074183301)) (node (lf 131404458746027) (lf 12885426200) (lf 131404458746027) (lf 131404458746027)) (node (lf 128107668906181) (lf 138555109113976) (lf 128107668906181) (lf 128107668906181)) (node (lf 8121032777) (lf 8560136001704948105224) (lf 8121032777) (lf 8121032777))) (node (node (lf 3288457225) (lf 3408207) (lf 3288457225) (lf 3288457225)) (node (lf 1098981675520901284) (lf 102265185058846) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 5436448841) (lf 1071979317867429924) (lf 5436448841) (lf 5436448841)) (node (lf 132507192058031) (lf 8707691946493453205524) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 999903581552459926) (lf 3539325) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 173727132655674) (lf 8855301942174068244526) (lf 173727132655674) (lf 173727132655674)) (node (lf 6510288969) (lf 950367285460631602) (lf 6510288969) (lf 6510288969)) (node (lf 16577880243) (lf 7010591501604692099110) (lf 16577880243) (lf 16577880243))) (node (node (lf 10994736881380117200906) (lf 16644333688) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 4362575929) (lf 9150512907644345892928) (lf 4362575929) (lf 4362575929)) (node (lf 843877) (lf 7010402333927667777544) (lf 843877) (lf 843877)) (node (lf 16980598971) (lf 9002857881465015205936) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 1122313) (lf 3178789) (lf 9445669822222513602628) (lf 1122313)) (node (lf 62126769446959) (lf 1135020364117164056) (lf 62126769446959) (lf 62126769446959)) (node (lf 13893197963) (lf 1004406080123928584) (lf 13893197963) (lf 13893197963)) (node (lf 7315742763) (lf 8707800026287440527368) (lf 7315742763) (lf 7315742763))) (node (node (lf 7748434236364146507923) (lf 3318163) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802102669479) (lf 113260301500446) (lf 135802102669479) (lf 135802102669479)) (node (lf 132505178579145) (lf 1062965521677123622) (lf 132505178579145) (lf 132505178579145)) (node (lf 62129856913457) (lf 8560054952304818077732) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 352291) (lf 1597464) (lf 352291) (lf 352291)) (node (lf 16980123837) (lf 9150593962542034059310) (lf 16980123837) (lf 16980123837)) (node (lf 104576584825608356753915930) (lf 1071972722139840568) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 139104933028053) (lf 9002866883166711824422) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 130304007577771) (lf 1134993975837704216) (lf 130304007577771) (lf 130304007577771)) (node (lf 141300197728433) (lf 138551351017536) (lf 141300197728433) (lf 141300197728433)) (node (lf 1892515) (lf 8560027915313891016712) (lf 1892515) (lf 1892515)) (node (lf 139105067245805) (lf 9445795912016963928112) (lf 139105067245805) (lf 139105067245805))))) (node (node (node (node (lf 1106053) (lf 141304224751857) (lf 8560145035292481929272) (lf 1106053)) (node (lf 61026184060967) (lf 1116988373152940056) (lf 61026184060967) (lf 61026184060967)) (node (lf 8412634141899923931268) (lf 9298167931624653324364) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443580645) (lf 8781415865796572561416) (lf 16443580645) (lf 16443580645))) (node (node (lf 13624270987) (lf 3277107) (lf 13624270987) (lf 13624270987)) (node (lf 12550856883) (lf 927836091842150430) (lf 12550856883) (lf 12550856883)) (node (lf 15906611405) (lf 1004406080526581774) (lf 15906611405) (lf 15906611405)) (node (lf 132507057873069) (lf 8707655914397899292686) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1677893641) (lf 3285391) (lf 1677893641) (lf 1677893641)) (node (lf 8120639513) (lf 13423181896) (lf 8120639513) (lf 8120639513)) (node (lf 9003002018649834406084) (lf 1062972119015325738) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507192107185) (lf 8560136017098110894116) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1035923583015338118) (lf 900827140743299136) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 11732417495893935570990) (lf 9298113876334496874550) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 8389369941) (lf 1044957721847988286) (lf 8389369941) (lf 8389369941)) (node (lf 113643749955258445950943320) (lf 8707709972986590625834) (lf 113643749955258445950943320) (lf 113643749955258445950943320)))) (node (node (node (lf 2483101701) (lf 3162371) (lf 9002866895261339729980) (lf 2483101701)) (node (lf 97318524510351) (lf 954865381221548056) (lf 97318524510351) (lf 97318524510351)) (node (lf 99135164195684672269221896) (lf 131955623329876) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15638257863) (lf 6936804508817045258248) (lf 15638257863) (lf 15638257863))) (node (node (lf 113811198697611) (lf 3293509) (lf 113811198697611) (lf 113811198697611)) (node (lf 16443138197) (lf 8264961087021922041886) (lf 16443138197) (lf 16443138197)) (node (lf 8781650092566125297806) (lf 1004400584444756004) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 9298240007368015970476) (lf 8781505941087655018510) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1269909) (lf 3424633) (lf 1269909) (lf 1269909)) (node (lf 138001394393267) (lf 7822239238048180518958) (lf 138001394393267) (lf 138001394393267)) (node (lf 1827015) (lf 1044951123838697520) (lf 1827015) (lf 1827015)) (node (lf 141303419117745) (lf 6567833615037838524454) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 3825508361) (lf 13826023502) (lf 3825508361) (lf 3825508361)) (node (lf 860289795624386718) (lf 9298276008120105762874) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1827023) (lf 1153049062116687976) (lf 1827023) (lf 1827023)) (node (lf 141303956054201) (lf 7010591507102250238000) (lf 141303956054201) (lf 141303956054201)))) (node (node (node (lf 1006706695) (lf 3227925) (lf 9445804925813288452156) (lf 1006706695)) (node (lf 131403384938639) (lf 1080973869248479256) (lf 131403384938639) (lf 131403384938639)) (node (lf 119311039013001) (lf 1004393985495842824) (lf 119311039013001) (lf 119311039013001)) (node (lf 136904835915977) (lf 9445579717244617195528) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 5436219407) (lf 3211601) (lf 5436219407) (lf 5436219407)) (node (lf 1499191) (lf 7822284265248361283614) (lf 1499191) (lf 1499191)) (node (lf 62128917192777) (lf 950352991003951142) (lf 62128917192777) (lf 62128917192777)) (node (lf 1080995317913796782) (lf 9445579723841686962196) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 253977) (lf 105564055535640) (lf 253977) (lf 253977)) (node (lf 12953559227) (lf 7822320302841473335342) (lf 12953559227) (lf 12953559227)) (node (lf 5973286937) (lf 1062965522482430002) (lf 5973286937) (lf 5973286937)) (node (lf 68727597867093) (lf 8781478932684030279718) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 129204361732267) (lf 94568603435032) (lf 129204361732267) (lf 129204361732267)) (node (lf 8657575997) (lf 9150539929242110165056) (lf 8657575997) (lf 8657575997)) (node (lf 942183) (lf 9002650693891923230728) (lf 942183) (lf 942183)) (node (lf 2072701) (lf 8707718983484380266544) (lf 2072701) (lf 2072701)))) (node (node (node (lf 4899151881) (lf 3309861) (lf 9445777915210640457808) (lf 4899151881)) (node (lf 7583834161) (lf 1117009263874179096) (lf 7583834161) (lf 7583834161)) (node (lf 59928820162629) (lf 1044951121154342920) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906726091) (lf 8707908112678497615880) (lf 15906726091) (lf 15906726091))) (node (node (lf 1243039678052057092) (lf 3473761) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 100617327796375) (lf 8855446048566051340318) (lf 100617327796375) (lf 100617327796375)) (node (lf 1080978823360118984) (lf 1099000915765919782) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 70926084186217) (lf 7231916400593078714404) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1400995) (lf 112163273670732) (lf 1400995) (lf 1400995)) (node (lf 1548461) (lf 131953073193006) (lf 1548461) (lf 1548461)) (node (lf 2056413) (lf 1153044112502423608) (lf 2056413) (lf 2056413)) (node (lf 139104664461525) (lf 8707908129171172032550) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 15906218155) (lf 105564659515416) (lf 15906218155) (lf 15906218155)) (node (lf 1153027620231151800) (lf 9150503904843137646664) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990851) (lf 6494001586253917896712) (lf 1990851) (lf 1990851)) (node (lf 9445872513900345131196) (lf 8707691962986127622194) (lf 9445872513900345131196) (lf 9445872513900345131196))))) (node (node (node (node (lf 1597573) (lf 141304224686273) (lf 9445669815625443835960) (lf 1597573)) (node (lf 34637770743847) (lf 864791188308672536) (lf 34637770743847) (lf 34637770743847)) (node (lf 13893181639) (lf 9298276018015710412876) (lf 13893181639) (lf 13893181639)) (node (lf 15906676933) (lf 7010555456314998652936) (lf 15906676933) (lf 15906676933))) (node (node (lf 1417349) (lf 3178813) (lf 1417349) (lf 1417349)) (node (lf 16308986035) (lf 1116987276192055326) (lf 16308986035) (lf 16308986035)) (node (lf 100948774286038799349235726) (lf 1071979316391034894) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139104396091621) (lf 6936777490517815869454) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 84628054252196339615170568) (lf 3457393) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 136902151184567) (lf 13825835086) (lf 136902151184567) (lf 136902151184567)) (node (lf 974937) (lf 1153037514493132842) (lf 974937) (lf 974937)) (node (lf 141303419363537) (lf 9445579732637779984420) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 3825524773) (lf 1008911880586788928) (lf 3825524773) (lf 3825524773)) (node (lf 106115691372719) (lf 131953610063926) (lf 106115691372719) (lf 106115691372719)) (node (lf 16980386013) (lf 1071979319612260414) (lf 16980386013) (lf 16980386013)) (node (lf 113643749955257345633878072) (lf 8560145027595900534826) (lf 113643749955257345633878072) (lf 113643749955257345633878072)))) (node (node (node (lf 4630814725) (lf 3252619) (lf 8707746011679214305340) (lf 4630814725)) (node (lf 131403519221927) (lf 900825483422728216) (lf 131403519221927) (lf 131403519221927)) (node (lf 128106595147973) (lf 9298240000213807661152) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040911015) (lf 8560117987306438590472) (lf 16040911015) (lf 16040911015))) (node (node (lf 113811198828687) (lf 3424585) (lf 113811198828687) (lf 113811198828687)) (node (lf 12416491669) (lf 7084387480700872769566) (lf 12416491669) (lf 12416491669)) (node (lf 44535523156041) (lf 1004406082002976804) (lf 44535523156041) (lf 44535523156041)) (node (lf 62129856700463) (lf 8707908115977032499214) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1810621) (lf 3539321) (lf 1810621) (lf 1810621)) (node (lf 138001528610987) (lf 7084387489496965791790) (lf 138001528610987) (lf 138001528610987)) (node (lf 1630359) (lf 1071972721602969648) (lf 1630359) (lf 1630359)) (node (lf 9445818464107209818288) (lf 7231916401692590342182) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 7046897713) (lf 1117015863829921888) (lf 7046897713) (lf 7046897713)) (node (lf 4362592317) (lf 9150485886046581620800) (lf 4362592317) (lf 4362592317)) (node (lf 106390194929471084095537232) (lf 1099008066416705644) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 9445854497302812229816) (lf 8781478938181588418608) (lf 9445854497302812229816) (lf 9445854497302812229816)))) (node (node (node (lf 11208302727) (lf 3375385) (lf 8560226103384309628990) (lf 11208302727)) (node (lf 8781442908838841073806) (lf 927853678659469336) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 7969930299079227113608) (lf 1004399483054063624) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 9150666052579048063176) (lf 8781505937789120135176) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 663601) (lf 3473749) (lf 663601) (lf 663601)) (node (lf 34638307680295) (lf 9298023791147809767454) (lf 34638307680295) (lf 34638307680295)) (node (lf 101553901350691461298487368) (lf 950360687585460262) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 1076488969238724782) (lf 6936723459416915230756) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 794655) (lf 116559171977240) (lf 794655) (lf 794655)) (node (lf 12685107373) (lf 8855355985369596788782) (lf 12685107373) (lf 12685107373)) (node (lf 16711885013) (lf 1004406083345154104) (lf 16711885013) (lf 16711885013)) (node (lf 13724936103172250566740) (lf 7674692302657953431590) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 6862972516324592599178) (lf 864777994168942616) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8657575985) (lf 9150593972437638709312) (lf 8657575985) (lf 8657575985)) (node (lf 1892581) (lf 7674512142180183867400) (lf 1892581) (lf 1892581)) (node (lf 70926889492541) (lf 8707800048277673082928) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 109960357789828) (lf 3227943) (lf 8781713156148537688168) (lf 109960357789828)) (node (lf 132504104607917) (lf 1117015860944044056) (lf 132504104607917) (lf 132504104607917)) (node (lf 12249124497688531386436) (lf 1071979315988381704) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 16040943787) (lf 9445795890026731372552) (lf 16040943787) (lf 16040943787))) (node (node (lf 14295408773) (lf 3228003) (lf 14295408773) (lf 14295408773)) (node (lf 9076653869361651925142) (lf 9150666011339979096094) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 696403) (lf 950357389318963242) (lf 696403) (lf 696403)) (node (lf 70926084186161) (lf 9445525689442251440164) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 11611185285) (lf 900815593925050414) (lf 11611185285) (lf 11611185285)) (node (lf 1564735) (lf 7084387493895012302902) (lf 1564735) (lf 1564735)) (node (lf 1826971) (lf 1004417078730031164) (lf 1826971) (lf 1826971)) (node (lf 9298276040563618513108) (lf 7010555475006696325162) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 130304812916909) (lf 123156845821976) (lf 130304812916909) (lf 130304812916909)) (node (lf 1614019) (lf 8855446071655795523656) (lf 1614019) (lf 1614019)) (node (lf 1876069) (lf 7674593206973476683784) (lf 1876069) (lf 1876069)) (node (lf 9445872510601273245884) (lf 7231979458684443410482) (lf 9445872510601273245884) (lf 9445872510601273245884))))) (node (node (node (node (lf 1597575) (lf 141303956119745) (lf 8781713129760258621496) (lf 1597575)) (node (lf 61027123585067) (lf 954863182198259736) (lf 61027123585067) (lf 61027123585067)) (node (lf 13893165191) (lf 8855446074954330406990) (lf 13893165191) (lf 13893165191)) (node (lf 15369543845) (lf 8707655911099364409352) (lf 15369543845) (lf 15369543845))) (node (node (lf 3154239499) (lf 3211583) (lf 3154239499) (lf 3154239499)) (node (lf 12416606373) (lf 7084333437505344225310) (lf 12416606373) (lf 12416606373)) (node (lf 114912858300559) (lf 950352989795991572) (lf 114912858300559) (lf 114912858300559)) (node (lf 132507057627309) (lf 7010609502809062080526) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1269907) (lf 3195253) (lf 1269907) (lf 1269907)) (node (lf 34638710399027) (lf 15033794656) (lf 34638710399027) (lf 34638710399027)) (node (lf 1777875) (lf 950360688256548912) (lf 1777875) (lf 1777875)) (node (lf 132507057856721) (lf 8781587017975575740452) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 3288653833) (lf 1116998271643877440) (lf 3288653833) (lf 3288653833)) (node (lf 105015911309471) (lf 9150449853951027707962) (lf 105015911309471) (lf 105015911309471)) (node (lf 1810645) (lf 1153037517043269712) (lf 1810645) (lf 1810645)) (node (lf 141303956299961) (lf 8560226092389193351210) (lf 141303956299961) (lf 141303956299961)))) (node (node (node (lf 13221568645) (lf 3350935) (lf 8781587031169715273788) (lf 13221568645)) (node (lf 105015105904807) (lf 1008911876090232856) (lf 105015105904807) (lf 105015105904807)) (node (lf 128106595147913) (lf 138553498501216) (lf 128106595147913) (lf 128106595147913)) (node (lf 1908841) (lf 9445561702846107680776) (lf 1908841) (lf 1908841))) (node (node (lf 927837191354310794) (lf 3440973) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 16443220133) (lf 8264979101420431556638) (lf 16443220133) (lf 16443220133)) (node (lf 5436465225) (lf 1004417077119418404) (lf 5436465225) (lf 5436465225)) (node (lf 13503521126143398363182) (lf 6936714443421567451156) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 86441664369572064459407374) (lf 3416479) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 9224227824150620029082) (lf 102266258800686) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6510288981) (lf 1153044111965552688) (lf 6510288981) (lf 6510288981)) (node (lf 7852679219) (lf 9002803832771928522790) (lf 7852679219) (lf 7852679219))) (node (node (lf 1400875) (lf 15033172035) (lf 1400875) (lf 1400875)) (node (lf 70922862583865) (lf 9150503900445091135552) (lf 70922862583865) (lf 70922862583865)) (node (lf 1013431976714764496) (lf 6272532570977943535624) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 2056315) (lf 7674692308155511570480) (lf 2056315) (lf 2056315)))) (node (node (node (lf 13355835527) (lf 3490073) (lf 8707908142365311565886) (lf 13355835527)) (node (lf 1450033) (lf 1135019264605519896) (lf 1450033) (lf 1450033)) (node (lf 8560262142083443753096) (lf 950360685572194312) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1117024664621465800) (lf 8781532959386884407304) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 10134659219) (lf 3473751) (lf 10134659219) (lf 10134659219)) (node (lf 105015777091751) (lf 109961766567966) (lf 105015777091751) (lf 105015777091751)) (node (lf 123709085573321) (lf 1004407181648838694) (lf 123709085573321) (lf 123709085573321)) (node (lf 62129856946257) (lf 8781397866791225835556) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 6510092313) (lf 136350381572120) (lf 6510092313) (lf 6510092313)) (node (lf 139100906021037) (lf 113261375242286) (lf 139100906021037) (lf 139100906021037)) (node (lf 1117015867454554312) (lf 1004417078461595704) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 139104664576213) (lf 9002857875967457067046) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 8633913991695749628042) (lf 954849988058529816) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 106115691389105) (lf 9298239982621621616704) (lf 106115691389105) (lf 106115691389105)) (node (lf 1876131) (lf 6789140484234552836104) (lf 1876131) (lf 1876131)) (node (lf 114852675792889672658288700) (lf 8781695110963702595632) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 2885804043) (lf 3195179) (lf 9445831973799331790956) (lf 2885804043)) (node (lf 1080969475564880044) (lf 1135039055815114776) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 130306155323595) (lf 1153044109281198088) (lf 130306155323595) (lf 130306155323595)) (node (lf 1941613) (lf 7674584203072756809742) (lf 1941613) (lf 1941613))) (node (node (lf 3691192343) (lf 3178861) (lf 3691192343) (lf 3691192343)) (node (lf 1515577) (lf 136350046027806) (lf 1515577) (lf 1515577)) (node (lf 1728659) (lf 1004406082405629994) (lf 1728659) (lf 1728659)) (node (lf 62129454063665) (lf 8560118002699601379364) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 3691372583) (lf 11678277678) (lf 3691372583) (lf 3691372583)) (node (lf 35738356211759) (lf 9150449851752004452406) (lf 35738356211759) (lf 35738356211759)) (node (lf 2056395) (lf 1062972120223285308) (lf 2056395) (lf 2056395)) (node (lf 16712130743) (lf 8707664936990316838954) (lf 16712130743) (lf 16712130743))) (node (node (lf 8707709976289488486564) (lf 837765192095219736) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 46734412161093) (lf 9298276015816687157320) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047258149) (lf 9445480638052814864392) (lf 7047258149) (lf 7047258149)) (node (lf 70926889590849) (lf 8707908135768241799218) (lf 70926889590849) (lf 70926889590849)))))))
set_option maxRecDepth 524288 in
private def p33705 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f640768dd7055638b4191882f22120d22076c1d91c36440472283c5008643f40fe8af71cd6399c3ec81790c0207a4705866701da14042818e5b07ee104c23586890eaf241441c889b069903b60ec8e1b2202391402190fd03fa2bdc7358e670fb205e430081e91c16199c0b3891f036e06747328df722061a1447f8903106220dc43e884f124207143ab800300160c3c07651038c622bdc73591011c8a399c3ec86010cce059c0ec816b0db2420c32c87870eae2474418887d105e0714190807f1ca6372412690f8a1fb076470d816b21f944060ec8e1b02d60ac471a804303f643f60bd8613036e399257bcaf703d2440a87cc05d031d43ce0c5818d003217840ef50eb8c62399257bc61d02d643cc48f8e0b02ce076470d82bf1c8a2bdc417887d057220c471a8897078a0d1a57bce0b0646440248fce0b03b2386c57b8207123e01746e4491f9c16076470d816b04022bdc104818f0c6e39a244ac83f120d21de49c887290a720dc43b484d8cce070a41ac6a90cda19bc2c2482f8386199c0fe8e66862321d4152c93b10fd07660f8885303b2394c119816b062243ca0ecc85303b2247c1524311a1d6375c30e8e6b03e2214c86f861308b243f44268e351cca1e2c2fb85d721ce382c0ec8e5b006a0fd40b5818d031e013402e8dc900fe22541888e5305d238b406e873f001a1d4c41a882e912b0b3c8758dd70c3a39ac0f8885321be184c22c90fd109a38d4732878b0bee07641528e5305d22252873c16b045642140bd85d70bb2439a0ecc1f102d6059c0b48e0b1c5a08ac842817b0bae17640c6828f03b142160078011031e17840ed491f83e205ac18e83111c1608ac0ec81d70bb200440bd431186420ca418841d984560762188d0f91c590a968758dd703e2437c72d91051cd6140c303884d1c6a05ac021817b0c2618647328e670f16442c1888e45054a2256716873f221e1d4c444883592722472188cdd70a06181c71a83b30fb21d5c48f8835112a4214188510b8c32399c2eb91051cd6214c0f8884d1c6a05ac16782d103220634716805d040208ac1528dc91c16391403f83b30fb2442c1a4510f81ba0a1a5f9c21717e6382a886c839111d2fce100822504462fca881c61d2205442e0e09109a1e2225a883c16b02f5441630e81f1220705ac8795101855a38b287fc3f70096187c20750fd8a02140c72d90fb87ee012c30f841090a7214c6fb50f9854a3912429c1f1109a38d487b81a51cc920ee41d8852a1ef07c487ac16b0c2643ce021817aa1e324e443e50eb83e205ac02390eb1cce18640bd50ef90ea43b649d888aa1d7011c0f8884d1c6a05ac15e82ab058639147168e6b0fb205a439f860102f6175c2ec86131cca1e2c3a8891d106222240d28df721d60a2418e83231c1602240ee50eb859e0b440c682331ca543a60998e44a1cf063c00c81daa1cb1554871c59f0a25438649488aa909b05ac86f8e5b21c2004401580471bae0a7c15c82b11c5a39ac722816901ba1cfc28180ef109a20c4444828d063a0c8c18f8e0b1ca608b40eb50e1a1be396c0b5817b056e0a7c15c82b10bb217dc30c8dd71c5a39ac7228e6701ba140c0b4873f0fb21d5448e883111120a3418e8323063e382c729822d03b1437e0b5804b0c3e05ea86ec903204f24a443550178c0a00cc0ba4dc78cf602440ee4bf39b9239a4046867703b5218643e893911fd1ace2c985530b7d1abe35785d90d6503064a48860817f02fc00c80c097d3371c5f48bed097a2fca5f4c4cd09862fa250bc307061e285a707ce0f201a400c1dc90169c1f383c82083b320b9383e1df83c9204d38067228e6d079238d26e6c7fb0ffe2f826e3c4d3098e12fc6034c418f1231026e0c3f5006e10142008dc1084a140c6eb4dc19cd610947304c418dde1f4c6204dbf8e8a183c3bb4add95ba36fc70382071b8d36fe10882051b7d2b7670b8dc1043a380245cc08d0ce2077a421c8431172373410e8e0e917308a410f8dbe9087381c6e382211cad210631b866b0dad19863308add0c862b6a28dc933126a210442188b910be10c428d8116a1b7246445c4af79bee386c1018e0a8cc319143238af68cbf19842eb865ea1b316b427c85530a75435e0d081951bcd43562d6855b10361702869c5ad09b6118c25650d1823a0512867c5af2151433622384370a75432e33b86d0a19334ac694853aa18f19e40ed50c5875a32e2861d0bb0d9943061a190bf8f961f242fa509ba136053422fc1270051116622f852308b142f61fb850d0c36104a85cc201014242e285dc6750ce6161285cc9d1014a277285bc11f024200a285ac8eb216724fc46950b1927e23aa857c46108e942b623384b2919b210c46650ab8b5e105c23184d9095942a620b84b0a14f105c2d684df095942962d684e50b2a16f2851c7c70fe942866f78e13034a387236ac67703bd1b4e36a85e10da5233e0eb81db024619e433d8584867b22a449d88ce86770cf42c1833aa13f199c342509d8c4a19a435d509b820604940a65099849e064a84bc60f0cad1a8634886a10be9425634986a30be9424e0948146a12315441848792a11f1b9436f9042a11b423456a8bd702a6290a846d08721172bc40a88a76a11304740a3508782be05644f250859bae044471a50839cd2399c3708e1a810f021c0458584a103059c10f83210385) (ReplayFast.packedGroup 6 0x9fe0768de5228a00ac73380ed1bca0a8c735860900260c740b1817510d624a444c827f1c160cb41988e451ca61f641db834884ff21ac494890310ce24e443e802b1cce03b46f282a31cd61824009831d225605c40b1884d04020ccc72983df0656391413f87d90db2427a197d0f110cd00ae009832f024600aa199c21d042e20bc6e4805d1bed0cbe009912b01da37940b1866d065e0ce43e383331c8a382c72982a10546375c73580330c1205d4433886f1272239c43e88af210239a438781f901da379473586090d561abc30b860d08d6396c6e08e64805731ac6368bf30055249e47388ae882708bc0ed402ba25607e40b8802b0ce2104c04481da882719c489580ed1bca08ac6fb89270d5a1834209492781da3794390841383363992015d1410056003c7058013063a44ac0b8829d06820f7c209892710ce24e443e827f01da37940b182010476445c0e1492781da37940b189271cca183435685e10cb21ea4735860902e9104e0768de502c61c843878e651cd2249c3348867127221f40e182010436104a8a0c09b00fa382c009831d225603b46f2816322821abc390870f1cca39a433481c7110224a44358927228b00cc1508dd6924f03b44938de4a287058c0ba5141813631ac63685a5010d44fe1508138a27b05d46e3c86b125222641a54bf38906123c2c24923833637da417c201042e104e0c58df6804f43c40e2401381da37941518e6b0c120a846eb8033053a3914895817102c605d4433893910e621f4491801305360b3c16d82dd1ca637dc0138e0b03ca022489a81d717e619dc1178e691b9218a4072c0510301009e10b8321038607042e680090301004e0768de502c61824019817510da243c428817101b6039414880ef004e004c0108c6b18da14042818e5b082620bc705441383ca44d46e385d90cf2104c2458584905f140c72d80ed1bca058c304803302ea21ac4948899120620bc30886171cca399c3ec834b069a44b419083b11cd2394c11d83a6905f140c72d8501004e004c0768de50c12104c417846b1cce1f6489dc6670d1144de31685f4a26b07940ee512d8db644b2491d12b0542375c14e8e45054639ac89b8787052603b46f281630c1200cc0ba886b1252240c436890f124644d473287891cda0fa418d5139883600a289bc73d0bd2176c0768de502c61824019817510da243c49187510ea61f3c3ea87d90a0639b47338e5b0e4a123435451358e7a178c2ed80ed1bca182489a86590f0e1eb43a887d51cd944d60768de50c121b6438a87211cd2399c3ec912ca25705c40768de502c631ac6368e1b032a06b46fb8e6505ba18c40c8801b00c60184895829b05420a8c2ed87471bae39ac29d80330c1205d43d8886f0cba239c21090cd115e396c201c3f50a06100a895ce1b01da37940ca8df705ba05c40d68e650c62064402e8dc9003e06341008163063a0a5c15082a31bae39ac01986092266382c0ba81d510ce21ac2fa89391252183443e88992256399a899c16300fe0704440892910d605d2898c1710bc217a40c9912f80360a6a840c66921010a1630a80ed1bca00ac01b80331cb6375c1fb850d0509420e7338e69210644b63328684a2570c740768de502c621347058331065a394c72283b50fb20d22894c86b224f24a444c8346a24b1b6435451238aaa14ea890c7a91c69447e866865aa23b1c2432d511b8c6205b40768de502c631ac63681750bee1814304860b1cce39ac72d874507ee17d434786590cb61e6486682ef00c20642493c1630bfe05d247ec063032120fe02490bc8f7b20fc49347b58f6a14943de412d925223f2095c12d025600a2099c1331bad20c643e8831112e0d3288cc5a10fe1445e3348e68a22b0c741a783471c89440618e8346a1fb1d147354b238c321aaa57bc929113124962d287f48287050c05c413781120d6409b81311b8e077448fc6790b0922264948902905f14042818e5b0fef0fdc142c48d082507661fa86070a061012076c04301d905ee49c888881db03b471a91011c8a2bdc73581d91c3605ac3fb8dd7105e399c3ec82851cda1fbc37b829f1c5a05a439f80dd123e20c4444828d0646382c0bd861302f21cec591428595ee39ac0768e35050a1cfc492428581da38d41428925853e38b2142c82f15ee39ac8808e451cce1f6430087f71bae03b471a81d91c3605a414280dd123e20c4444828d05160c74191831f059e382c72983e1124a184c30f8e651cb61bcc1fa91151cd2091c1d34925a20239143fb8dd701ba05a4142891f1062222414683231c1605ac0bdc1e902f520ee3aa80ef1076249248fcaf71cd64404722882f1cce1f6430087f71bae23fc48e87550a02140c72d83f70c3e104c23590fd0d12199c705482f8fee375c0768e352202391457b8e6b02d618640bd81eb053e382c48f8e2d02ce0c8c39f80dd051a20bc44689291101445633286250d0a175447f893911e91fde07682b71c691fbe3f7856f0fed444e43e88312223225c1a3510b80be14ea881c3f7082543f61fb8af71cd644047228e670fb218040ec8e1b02d631ac63686890d16198c36c86f32106399431585f50cb2196c3bd84370e9615fc36786cd049212b2456c62b0cb5213e3158658907322b441bc90f124503b60ec8e1b220239141e28af71cd6010c87e81e903fa382c48f8e6702ce)) (q (ReplayFast.packedGroup 6 0xb5c03e8e69046208f47058dc90652014403f818110ea24ec43f81c080fb004c71680071ca604cc6fb82d70b9a174c331820101da37940b186690cca382c733816f045e079c1428dc900a2060443a893b1066078c18e831f03ba391403e800d01ba0b046eb41e3840203b46f28163026637dc2e680131c5a001c72982d70cd2382c1178dc900a2060443a893b111617441444133845608dc88b8e0a8003001c7298201002638b40768de502c6000409982d705a237dc71a822b046e08d47058e691b920ca4312807f1cca07243d48881229224a4733886b210504ce31180ed1bca04cc73482371bee189c732860f0e2a065c89086588267173c0038e530402004c71680ed1bca058c3148df7045608d47058dc9065201fc0e48881125204c64468288800304c47338133000239a2099c0071ca608040098e2d01da37940b18231046e08f47058df71b9204cc16b80511102214c0c040018262399c0038e530402004c71680ed1bca31ac6368001127621a443f888b0266382c0b783bf063e39140f18136877f004c71680071ca608ac6fb82d701da37941c7c163050e07de00281748267058c194884c81cb001c7298201002638b4168882f077e382c194838e800304c473382011216000473686dd0d71000643a80ed1bca04cc732860f0e561e8c0008e35032e45146fb40018f461cac30780071ca608040098e2d01da37940b186590c6237dc16b81810002039415a8e44826703b46f281331c6a0ad472280e500660aec6eb413381da06c46f2413181da379414281311cca039472281b1217904c6142802b1c8a03960098e2d01da37940038e53063e08040b1817510ce24e4439887d038604cc7058df7045e0b5c0728dc8805707dc39086150fda1aac33686af18d631b40988bf28013060400481c8800f00ac0038e0a805703b46f2822d047e386c0ca8df6800f03b46f28163000e24a444083e71c3606546fb824d049643f2003c0131c5a03b46f2816310d623dc0158907046608ec6fb8e69032e19a43148e35000e39ac84191151ccd001e0b1873f000e05d2841c0ed1bca058c89749078056223443580ed1bca058c70d81a9032a38d46fb824d049639a46e48dc1110e228448390e91cce420c8958e6b225f0aec80b8dd6a25703b46f281630fb2405c72282b31bad43a60098e2d01da37940b1912b1cd61cfc0ba800500660a346eb832321d144ae0768de502c644561428174805722340098e2d01da37940b185cb0c1239ac0158dd701ba0a341918e45222a386c0d490bca22b03b46f282331bee065c85ec2b51c6900ae0768de50c1239ac3028e670c16396c024848d2179001e00385d4802703b46f280131c6a00ac0d48e1a960f01040144af78ce202240f781dc93df18c48a543e78476445c0768de502c6080411c81c500fe3722196c00f013500ae01580131c6a03b46f28197036237dc8958e64855318dc38786ce854f18543f84133840208ac1998e0a805704cc147802a84ff2bdc435402b805604cc18e80131c6a05c40768de5032e06c46fb8e650c6206341158e0b13de21f449c889707624452015ce530056004c71a827f05520a9c1f342a981da37940158e5304fe0aa4735860902660c7400981631bae0b34019832d02ea382c433893910fa27be0098e3502e203b46f28163032e06c46fb8e650c6243ac0c68dc9040201fc0e042a9802638d415483e79c8a0ecc583830513dd09fe14781339ca600ac0098e3502e203b46f28163032e06c48a08df71cca382c8758dc9043a01fc0998e4507660c844f681c1060a21fc49d889f04fd04ce0098e3501da37940cb8df703623994318912f005604cc73391490e42183432d855d05521edc1f38282a25f05c43a382f1225e06428a0c02b002638d40b880ed1bca065c0d88df71cca18c48a0514b80ba064a8a4c721228f18348a2c6310cb104ce0768de50056004c71a817102c6065c6fb863121d637248a08e0b0cce01fc10e81c5110224a443590170265450611581d70032063a895c17105d218c4119818ca1fb39a46e48dc18cd2088403f81c4805745046fb802b046a01746e050eb846a18c487c4dc1802638d40b880ed1bca06c4875818e805745046fb81e51c163724015821d04423704729402b83ca382c03f802a9b8339a431b912a8057004c71a80ed1bca07d472291411bee00ac0f28e0b02e2058c0d88e650c6244ac72983b306420704440887d125224e443588971b820d2401b81f91cb6399c1fb86110fb243f42fa5141802638d407681971bc944f605c805b0a75226e487889aa23718ac367402b802638d40768de5223600aa898c07f0432071288dc0131c6a03b46f281f51c8a07e473386050cc617840f28e0b02c6446c0ba80032256394c1d983212226071a895c17104660ba40c6511b83ea391433180ed1bca058c433893910fa44ac0e3831d223544ae2f0817100fe372402e8235031d446e33180ed1bca058c0e381c50642080472982e9226137060098e3501da37940b181750bfe065c732911b1bed22be2c98512905f03b46f2822b0057065c6fb401380260a3c0154413811a104a1c6c5a50fe10cce0768de502c642040e08e6900fe08f46e4432b8b9a060213fc13d071900ae0158e6701da37941518e6b0c12004c18e912b02c609fc0fa8e450fb244f407691451bc9) (ReplayFast.packedGroup 6 0x12ba255c5af095512c62d784b0896716bc2594de581da379214dc1710535052e2d8814a828b16c40a241478b62051a455c55911552bde0b78af6a1d705b487550e783c2439a852c55921494536263914ca2f316642e0c5ad0ab217028bbc7f90bed45d62d6855b0b8145ce2cc85ad0ab213ac2df517180a601c400880baa2df047408483a3029b16c40a650898b624222289c5570b3e13e407c8512a2db106429d516b87fe10ba289c76d0a2505262d88148a2d300e403851678c1e1ddc8b2c5e30cb1457607f82d8a1fb167c27c80f921f925162d784170a7523ce21f853a915716b48ae4889911222aa461c94511e6230a46cc8d91289101e20a90af085e101c45e51638c26196a8b0c17f1ec1457e2cd842ca2bb165427285bea2b71da43db51598f8a1f0c2fa51578b061fd245bc931116d455634b9154a24f165c89351558d1a17d2854c6c9215124a62d68597102a1702446c9291119454e3bf8769062a1eda8a8c307229f1de43ca514d8c8e01b41ff84329167231445950a98b6202dc854450789ee141a8a5c5ad0b81451620a8430922b1c1c49789311229450630685f4a25f06ec6f5485da1b6217246cc8f311b144ae7388de9033637ea462c949118944a63e3835b0ed21fc2417c16f105d449e40a8e6a82eb13e40ba51218c8e15340368415097e10c248bc919122d44763be864b0f65445e0cc8e129ddb1dc43fa4e179c2e3cd40cc8eeca12716c484950a19e7606ec85050e989c2433a583d0e90f2523de0788b0681f703ec47b42f5859a0b7416542f385e614e417a490d921a1e3a88ac4f70e9e142287ec7730a250efe2d883bea1df129405f50e9a16624b2872c3650271438e27c90e4a19b13dc1ff8504a17b00e404d489192922242858c1231c59236e4a488db0a39420e27c90e29cd716b427585590b79228e45288a29ccf03a409c4e2d8b4a0dcc09c48cb9232232a6ebc8190b2e17026e4c54d0c821e520ead0bf03a931b61c8835307d531ae08e88588a8f151c26785b6927b13f42c241d5873a0cfc1a0829903a924d6318865a92431f0c3f845f78b5a156c2fb490d8a3210c246ac35511a923f62d888fc920f14c429c88fd872a424a457c4f9115d216e498885a8ef71df43bd85f491ef03cc01448f18b4a1f1c1b087f091ab1f1c3f848d39252248244fc60d0cb5223e1108fc4911713e4289487f8c1a1aaa287c4f90a1d01ee083841b0a7501e603c800f00f521f6315860d223921e63ae876b0be921ce147833a8fbf1f041a287de90d70c641f748698b4a1fca42fc28f067d21662d883990212051a419c55d0caa1eea2e5c5ad0ab6172a417c67103b5207e14782f68fdb0a3c18a82f683ab07542fa46b380e2116a16bc5ad05ad17de2cc85c08ba7105c22e45cf927e24f22e5c599103e17022e3c4330b37234c203c93f11690f9e49888d4877f0e7c08490928667234c49f885885af156c16b432ba16224f2188c7590eca17d216bc59710221702142c8f111e624d20fbc5ad0d65078e2ab87b682eb166c2038510826f18ec31c853a802719dc367400982da18ec47e40078bda178402b818e8003000470d80ed1bca001c0d68e64800f03b46f28163050a001c2fb861102ea00dc72d4007850a07dc71a800903c6375c00380131c5a03b46f2816305ae0a3400281750c1204da16bc0131c5a1cfc09bc2bb1cd5001e0008e1b000e394c09b8e45076a0024160d1271119078e0008e1b050a09b40f18df703ee38d431880090402004c71680ed1bca058c01980dd202e05d473385c70b92172c304828d1cd6223c3d4890f0cb2243438486b91cd10a160038e530002386c09b8e45076a002489441f78002386c07681a91bc907b6479885e826f000470d80ed1bca04dc0d48e34826f00240098e2d01da37940b182b51cd6182439f82b31bae00cc06e813683c7000470d80ed032a379209bc175051a04ce0bd88668263183432c40e58c1e196203ec611219a1972015c60d0d5900260038e53002638b41948e0b02de0c7c72281ed18d631b409b4001800e394c10080131c5a03b46f28163000239ac39f800906520c7c7058e45045e08ac1188dc91bee39a402882d70c52060443a893b11160a2c06e8dd7032e0acc71a4009802638b40008e6b0e7e03b46f286090402058c0158e0b001237dc11a81331b9201fc0e48881125221ac44681f7051900260158e0b002638b40008e6b0e7e03b46f280071ca608040b182d70512223c4878879110601f46e4823d1cd219a4314800880fb01fc028832b039100ae0098e2d000239ac39f80ed1bca001c729820102c608bc11582311b9237dc73482d700a218a414490ef030100060768de500fa00042fb860b0c0a17fc72d8e671cca1c8401581e70ce21234356402b80fa00040038e53002638b40768de51c160ca40728dc9046a37dc01582d7110224a4098402b800e394c0098e2d065203b46f2807d000217fc73286051cce0804199802b1c8904c62e58163026103960038e53002638b4705832903c603b46f2807d000217fc73286051cce08040b1809d00fe09740e4914910fe1ea43d1893b1c6a39b444f80e483c701f400085c7000e394c10080131c5a03b46f28163046208dc11e8e0b1bee372419482d700a201fc0c08311039101f60038e530402004c71680ed1bca058c2e681331bee))) (q (q (ReplayFast.packedGroup 6 0x13b4432c73b094a1cca431c59f0a1d20f62cf92508ac7219446588630b56028c20a883d0ac6125a93fd0950fe549f62b78571068149ee2338028a4f319bc23452778aaa11728e7c041239d117e935814b0292041c22f5275810a02f28fac4cd23e949ce08e85a3027149c61ca83f0a417169490587f0a4df04a40a4526d82ae2752935c1250206051a86bc12521ad49a608188fca4cf16941b69265823a04e2931c4a509e112662308498a4c31a743f9525f83960cea92ec7c7067d4536083914ca4b7150c2a68a4aa41b165490644318b52105421847e18f821a0c3f052598ab213ac2e25257816e052292ac5e90d59494e08f84690b09494609183530271493e0ae89e6a49b1de4583524b8ef22e6a924c5272295491e5d887fd17553a16108821304163a12922c0df0219490e53d9241829e2bd291fca3302a62b0a91cc549247148f634e81fea477012488152398a861544535443b889a10ec29d52378c5e18b429d4c2b898a171a2a5ca6f0a9630aa91aca75029e2bba919ca8102a62bea8fcc60f23f148c64038afa84ff09fc1a6522f8d361a7404d522d9442053c557522b957e053c51852298b620eba6dccdb90fb236f2913c3ff0a0d48960a78a72a4471e4c142c2850b4d48863bc8a26a43f1de45ca521da43a27940ab8a76a43b057490dc14f15e1431e19f90c7067548660a78b00a42f053c57951d387fe474a90ac4e30b8520be0f7882ea4270e4c908c1cb0681483e0e985f4960f150c3a7858f160d483627485c2a417160c09c52098a4616f2903d1ed08a948163b887eea3cf0c5c3bf91e6a4071d3c3c95201802201ca8ffc39707d90036458800ca3fb023401451fb8ed21ed28fcc60d0fdd47de05b84b2a3eb1a0c23c51f38baa229a591c671164547c604481da90af224442b51ef80ae45a28f6c03f220547ae1fd8584a3d318743bb51e7903a20ca8f2c3ff2065478e0c18028837b0c3c321826d00d206f240fc5270a4a0e4440f51e18cd617d2179c2f3058e439c19d46d1846e1b428efc1ab1f7147768a188b110e1476e3fc91d6a3b3185c2074127824e02b40a251d78b32452a8eac0a32309474e2c690af22f614128e8c7c111bd473e0228510a39b14d422e51cb882e12aa8d0c683234211ca8e4c0450819471e0a680ab815602c401451578b4a455a2dbc05d0b6d455e716837322ad471685b813886b71f1c1ad87f4a387187c88151c18ad604e28dfc457237b11748ddc6112373011488151b7882e13c28dac55321f946ce1b987f28b8f0ffc2c685c70a0d2c1e5838508a36303e428851af808a103a46cc8d90fb946b605990d0a357021404d51a989c246228d3c5590b7d469608490d0a34711e48d0c5650fb9467e15d82b50271467601f8072a333048c1b087c72331466e0298072a3331fcc3f885850c2a19bc35651978cfe11f28cac78105261d2a28ec087013510c628e90db086124fe2a9893ea32717d423286c1095546463e58412a31f04a40a6518d8bc61dda898c4330b37166c2824105820a44c28c5c0390136006403944a7a176129c234514f8612453a8c4c4170959461e8ac87f0a30b105424b5183807e1032486c641121946062ad881b0b8924ee085893aa2ff156c40d85bca2fb156c40885bca2f7230446b515f8a0e42cc47585a6923716341ff915f0a0d2336466891aa29b040c01451358d061c0a899c52721a144c614880e6a25b186c207510f88c612aa879c55b11b716642df44238ef2151427b874f0b1e4244495892d11b642cc2118504a16b161c3fe874f0b4e42d428450d78206039a862c51521fe0b32145c1330515426e308840ea10b42143c750998c8210ca842c5190859405e01d803f0a21285e02c853a929315bc287493f8b2616f249dc105005124e610391328a37153c28d49318b62426a467c16f119d24be2a0914c923316c4862407b8b6201ea488c16f21e5243e2fc912c921305bc89a416582ca44c2480c30d142d23d60cf90d682d305a4887484d82ce2132473c16f210922960b190168b6f05b484c428b82d20a2a144c16905110a360b4828c850f05a4143418182ca06020e2c167038907060b381c0838f059c0e341c382ce070a0e4c167039110061fa8400880b0fd420244978b52125a284c4f70a11141627b85048b4f169c2db413f8b5604fa24dc5a9093512662d4849890f7229443d48a9927622a2472c93b1201230648c88c090972464425483d926220f2471c931125d237649f88dc917b24fc45e48df9292237a450c8a1122122c645088b0908b239c4224851921e21422eac9390ba9238649c89088bab23d42ea456791ca159a46fc8e10acd237647185668a3b237c28e483d91ba1472006c83d0019009e33381670fae427c01388fe8a8f169c2a350918ef24242854c4e12151375e2d68dd683b300d40ec49ef82da27ba6e0c1671b81104e0b78412a1f305b487c50d18b62434245cc16f1171431e0b790c6a15b16bc85646d582de1b52205c3f7081510461fb84108e9713f43a540e789fe039a0c8c16d0321064e0b6819283af05bc0eb45c38b5a170a2dfc5ad0b7d16f62d685bc831f05b40c7418d82da06320c5c16d0315145627c85148a2313e4288446987f611a2206c3f70819103e1fb840e895b16bc25645c58b5a17120efc16f03bd07760b781dc83b705bc0ed44af8b5e) (ReplayFast.packedGroup 6 0xbe498081d326fe4b7a9c1d383037606bc661538398e206c4626538190022f6a9bfc16f0f9e15d429885ad0a4205e49ae82c3104e46549b587b8a5bf07946dc4d0f9a1e0f841f192df1aae36e497182c303fa4de66b687d91ac94b7e68783e107c64b7c0ce937926c233729bccd0f07c60f846dc937926fb0b0c9715379a5be06dc0da819d1a1e0f8c1f08db902f24de49bdc2ab25c54de60b585750a621d2c0fe8dad26e24dac0038c750fb231ea9b8cce90fb233ba9b5c631266d4d8e2d787110da536b66d287d91b594b7e68783e307c236e469292e3058634f43ec81fd1a6936e696a8db925be34840cb81af26c536e696a93711959343e687936b1b72097c96a92df26e332cc0ce81b5194a4d7c62652df832a06a40d58cd926be318a6dcd36b1a1e4dc46dc937925be07e4656537983f2348296fc197035e07e49b14c5b8b5a16c417482c526f2319c62d92df18a54d8e96a8cd526be315a6dccdb926c64dd69ba8ccca6c7065c0d7935705d20b149b1937980ae00ec0385363a6c6319a9bbc057031d4dc69bc81f926ee33349b88d6ea6f34b546568d210c7e065c0d7937319a94dde9ba93711b7336e46ab53718362065c0d79376a6d715dc2d8856906260ebc9b5919f26e14dde9b99356a6eb32dc3eb8cc4a6e706340c5863100ae31c29b8c1ef1b054dbe6668195035633c463f936d80ae062a9b5c5770aea4da61a1936785424b8a687c5770aea16c49ae8d0f06260a7c9b2c343075d343e6878d5703e234949b08d53833a3372687c1fd1a1d354669f8d6f036a06dc0ce8c7f1b624d7c6784d0fa6ba15dc2ba85ad0b62360c15683431a1e1f5c68c92df1aa5343e2d685b11aa2343a9aec1eb03c24d749ab8d8305724d849ad8db9036a06dc9b18057031e18c46d287d71b614d8e63a87d718fd4d866928d57036a06dc6338d7b26bf015c6dbc631031d360e6db8d831b0e1f4c6bf535da6ba34946c38d7f033a1f4c6ab82b91b054d769ad819d1b6e0ae46dccd650fae35ba6dbcdb90fae1f546db535b9a7e1f5c69a5359a6a234929abccdd19e21f5c6745355a6aa07fc97a92f926a54d562d7930710824d4e9a99355194a06b46725355834206546615353995a34c40cd8cd4a6a334fc3ea8d3ca69f15d42b49260a69b32941078cc6a697087c10e8c96a5a7085c969884119a94d262b4852105560ab444543bb876e0f0469243b3877634941d98d20a68f16c419883aaa68b4d14996d32d04264cba996d32d1a4d4d1664b8d97042234e29a1cd27079635c29a0c6090e7e1d4299fc5b1267e2dec1be8ab4a67f16c41bc8381158d4cf6552838116694cee2bb85750b620ea41d6933983960d0a99bc18f266b007c2fa533383120be296bc24125ad4cc61c38ba2a65f0804114822519124b5c66a532d840208541078c9125ae337a995c38915b14ca602b93278c6e063a992c21d00fe0712991c80d100630fa990c5b107060dec563531f8b5a4c7640587ff187d4c6e6b883cd1b354c662ba85ad0ad220a441587690fe945c62d785b122e1030e2d785b100a6030a1ddc3b50776355a98bc5af0b6202fa98ac05301794c4e02e808501854c462d68823063220a2987c7d71b354c062d8930107594c361e38d20a6170e1c59f530984ee208a983c62b0b5e19ac38486cca60b032c64053038b5a0f141e68cb3199a1eb438e882a83eb32a42d785b1017e320497b8207043a32b465c891903ea4c0697583aaa5ef16bc2d892f6967316bc2d88a9d01462ce234ac6950be94bfe34e882aa5fb021405d52fb884213b297cc5af0cee18dc36b52f7954a028c5af52f58b5e19dc31586d6a5e70c4c17d52f18e2e1b4a977c08d0da94bae2bb857525d54bb629885210f761edc3258878a5d70a3c1a152e9855a0bda973c05301754b960f481f119e94b8e2bb856906de04e2970c5770aea16b42d8856902720aac1a1922a9aa3354496fc32324554b761618138a5b718dc87c52d78b5e16c496b52d9840216bc2d882050422344c64b92d7811a017406152d5a5aa358469081ad19654b5696a8d31036232b296ac1a9036e330a969cd2719ea087c69c52d1a5a206c40d78e54a5a33c640dd8de2a59f34fc3c48d30a59b06b40d98e1280ef157403b52cb858e143416252c980c6017425644138ce2079c209515b9026456a0acc15302b228f2963c66b0d514b16362841d09554b0e2258611007e1042960c60d0c2a1eca95fc08903bd4af601f86110896103a919d23318714aee0ab89d2a57309dc13886cea56f08c40ed52b585360b2a959d2b31dfe3b740d18de6a5674acc0cb81af1bf14ace71b81991e954ac62ce85a122054abe2108656a55b185c30d87eea5234a440d681a103723762948d2910366066c6f75291a5223772955c67723e14aa616692a781c20a6a952c6190fdd4a8e0cd81a11dd54a863848130a53f1224278529d8c32441a002c5ff00094a6e7a9821d1d0100161918349000a226444b902721e2450c00181c6a53305b40c8801f212900162e885c906460d2444c9027111a450c002828ca52f22648139142a45748ac936c15d24d94a568fc8658a5270a143ca5291834e3b4a2dbc6370b6d4a3e2c9855322954a363168784a517132c26a8a5aa32304a419f833b23220522944c36d07e14a1e2c485a6a50b162426485a6a50702cc0568028a503)) (q (ReplayFast.packedGroup 6 0x68c9c841758f9e1484988831926b24d6c32f860f057604c42f085e30d5205d43bb4c5b8b5e343c64a86d3108205a462d93131aa23a1487692d726ba45c464c52d7a5ae06741078d68a5af33ac66c8209036a334462780c3811a030a876ce8502d2210462d931321da4b5c66c81b522e2313a96bc19d033e45c463150ed9aa2316c6878c950f9e4c44189831926ba43b49b74e859aa205a44208c5b2626320c0ce819519164d746404d5182d221046878c5b262616bc64a86d30aee15d46a892f325ae320c742819d032a4c2c6458c81053e0cfa979cd510b5e1b4c3e78cdf1b2e4d5c1079311063243b46cd52d782d221046878c5b262616bc64a86d32746316c0b48841262635442bb85750ad24c2c19f8341011a030c64c82ab24a13546298853325e5316e2d78d0f192a1b4c3e785ad10522d0462d938f270e36ec6cd8d19043e0ed45a64d0f908205a46478d251aa64e7c9c38d7125ae35446874d539a4a4d846a98d56a73f21046928169191e0c4c96b935d27124e6e02e818aa5af15dc2ba8d711aa24c2c19f834103a20a7c96b80c319313546105820519ba4b5c67f4c95908205a42bb8575192a4c4c9cd8d51190606740ca8c8b19020c4c14f935d19220cfc105930a9aa34e6c0b48841192a4c4c2bb85751aa24d4c8b8937506260a7c9ae833f272a4c2c1058c4f037233929aec29f062615dc2ba85b107c20ebc9ae8342a6cb15d429885b1232a1d2c14b83ae9aa345c49cd8169108232549898c99273e354438e936527424dc43ec819f18e94d9664c88410a6214cc15682f903d24d929d1c20b042633aa9b2c5770aea0d0c91483ea9aa305a442093130aee15d429885330b624d746a883ed0faa4e8415682f926c94e866b6819d19dd4e7e0b48841192a4c4c9cd8c99273b0adc971539b82d2210464a9313191233549cb939b18ae06640d18cad1a420ae49ac8d3d0e3a1f6469a539b908205a48b88c88a7330ae41f9539799aa34c40d39391a2e2315a989c5af0b624e449898c88a7234e449cb8c930c6206340c7831300ae322c0da8c48a72f06dc0dc8c8b18920c4c9b653918b5e16c49895375a7224dd4638539598d206e46c75393876a082c5a65391837206d46b0532f8aee15d41a08cd1265e337a9c7d2d318b61f3c2d692d7011a030c64c935d03d6209c9c79371189e1e940da8cd8a71f06740cf81a118c61eb463852d398b64e1c42087cf0b5a4b4c413938d25ae023466a80c318ae069c0d18d310f5a34829c6cd270aee15d467a8341265f0c84990cba307674c841d952d39082316c9c38d270b5e34fc9ad83b9169a4cbc9698cf4a65f21049ae932f26aa34e29c3c8410f9e14c42d685330b620eb41d59301268e074496b80c305f20c54413935d2703326466a8c57033232b264ccc99032a067c6264c99989e06ac6524c5b908205a462d4c95908205a42d785b1017e316e64483cb02d221042d885af017e322413185ad260521060b487cf0b5e14c42d685330b62210413b80bf191e316c64a87d90fae326464d88270e561e946498c8b037606c40d28c491902320c02b81e1055a062c98082f698b716c42d780bf191e09dc0f3870f2602321c648934b076e2d32420c1690b5e16c43698841050202fc6478c972702326c3eb8c9503e6079c6408c87043e086c6488c8307be322c0d881af26e64bac62d53818f9e16b41f183e910463244645934b190e07840f38c81192a06c43ec8c930f4632625a0c5ad16822f84987c80518712d062d68803270121062d88aa50b5a055c5b5416982d24bda108c0a3168105a60b493871ae208442d781e51a06088410c8d9719be1b4c4208719261e364a9c5c6650d0d4e1e10881690b5e4bdc114821d26fe09dc36981e51a254dfe2d8937f15b24c841bf885f15694dfe2d78383014e2f229a2c1e506810ece59f85b106fa2a92108c1690aee15d42988533268a0d0410883b31a4e4c2c6878db925d34dec17b43b382d24d1410885770aea0d04974930b1a1e0ecc1f58b4c9a1f1f3c2d68313062a209c687530b8b622a949858b34a5d305a43e78d7125d2337c0ce81950342356465c8d8f057236643ea87d91b36364c38e9310a5d305a49a28d031ae208443e785ad25d2365c6e08881110e2234450937f1b321f543ec8d9b1b264e1c414931107d54e1e36c871d0e46363c6c5909d892a42729bfd37f1b7232e415d82a3035a06ac6518d4526e6037419182cf050d4dfe298853305720ab417b9356a5d335c42d785310a664d5442086371b2606343ec8d9905724ba2108d37f0422081c681537f9a4e087467a534582d2027497b934525f24dfc66f821119a94dfe111820d1a4d4dd60db81b918c54d5e6938d59033a06d40db931ba6e6337a876c5ad16d61ff45b94d0f8626217c68790ed1a4e34fc69283b91699217e2bb857510bd43b62d685b121da4c0e54f8b4502a62802876c34526360f0c6c34d0f8b622cdc54e815113fd05a63e785ad0b62343c1d683ab26020b3c18e828f26fe0c5416f882726ba4d5c97a9387271205a466a8cf119d60f3410a8b4c82d305a40ca820d26ea4c0c5a6416980a2347469c9359044e18a415d8181194221d48768168a71332dc692819519b94e1e687938583ca4c029abd35303ce4d5c9ba819b1b6235ec3eb8da4a6ff343c97185b1075a0eac14785330a62) (q (ReplayFast.packedGroup 6 0x9c0fa825f01860f2c6a940c383ea030c053802704be15dc2ba829f05be0cfc1d9934283eb07d406182cf014e05e40bb816b004e097c0b485b11aa6217c1d59301268e0c740e881d306922264446891903124cdc9b2876117cd24660c785e50c6200a406d82871a8606dc6a6485f8a6214cc42f82f707660a4c6ac81b7036a363c634800726d507d69ce80a68187029c9ce85310a660bec17c93472601029e013825f1b724d54053938903ea0c4c0618195269a0f2c2d685b12605030e013825f1b7207d418980a719324e249aa8ceb01860f2c5a641f5804e097c053938926aa36e40b485b11232065467581f5075a337c1da8b3c83eb009c0538c991232065412f935519d6030c9c48db902d20ec40fa8b3c818708541048c830186334259ec5770aea337c109930b063a0cfc1a482a3054222646778c9d204e182401991429233009c053825f27124d546dc81690aee15d42b4934d198e329448c81f519724c2c5ba833f06820a8c0f787f492334e4c48c41f584be36e41f0936f16ea1bac9a78b3c814f029c0c6818b0c62015c0fa8cc3106306e462641f5835a06ac9b940a784be36e418982df10be0ecc65c81ad035620c2013c0a7004e316c98081f503ca34820fac0a718b64c040fa85330a62009c9a382f925f205bc2d883ab03a6074418e8169190e05dc0bc81e103d6347469c8d35191e4cdc9be9364991f0b3c2f28631031200a469880db121e0a1c4468902990f321c0538c5b260207d42998531004e4d1c17c92f902de16c41d581d303a20c7416781691b720b141638caf198e079c6628c8f1922179431881892706330c01d890f005223fc06d817b050d32460c7933700ae183c9c14c8f8b5a1d843ae882716723332643c027014e316c980817325bd320614381332285316e0fa8027014e14c4299885f18b60bec1d98d59197206c40d788319b1e4d7c63441f5804e029c2bb85750b620eb40fa8c5b1062356465c8197036206bc98d4c5b83e207d601380a71a4a36e40f4938c804f029c2bb85750b62009c69281f5075a349c9c683b3067e0a7c9aa8d39265a4cf45a641f5814e009c0b485750b5a15a418a81f51056209c36c869d0fea34d415c82bb26aa32b46508d390c0a22943328bd990e2225434241f5862a029c01381690aee15d42b48d3f1672467c3f8402782d216bc2ba85b10ad2009c369870f0e2a1c6438d87f303ea0eb4980831505be078459c8db119e2066c6664b3997ce4c7c62341f58b5a07d442f83b3167107d62d885af017e15dc2ba884117b20ecc0fa833f1926320c14f819b19012f662d68b399ae2366c6c583cf0b6a2f620fad37f16e9009e2d785b1017e009c64b81f51b2e4dfc97b41f5804e2ce40fa872b1b5216c41d6930105be0784675819b198d07d62d885af017e009c64b8dbb270a36046cb83b926fe2d32013c5b10b5e2ce405f86d90aee15d462d81f103ca07e40fa930106820ecc6b88d9b1b26340c648860500fe08840134c5b8b6216bc59c80bf0db205a4392872b03ca15dc2ba930106820ecc6c98d031b1e32442fc8c53a13e21864308dc0967315dc2ba85ad270a2ce498c882b03e6079c18a87ad06820ecc6b88cb91b1e066c0d9932f26da31a259cc5750ad22ce4624c1f90fe52e9e884834a96732ce40b48ba716ea2f9c62285af0b5a1adc4068c20974f4e142bb85751062366a59cd3850aee15d46cb8831a68a0ece2d883b3264205d69958b4c814f16bc2bb85750b62029c0ba8831174e09dc1ef80bf0da6365c64b81e51a260d04190934b16712e9e41880a702ea0c4c0b485af0aee15d469c86d326aa0a7c68e884119aa2e9c1f088171a4e0cfc18f8bb0974f4d3c5cd817f16e9210631b818c9063029c18983191062210259ec5ad0b6248ca420c5af0b6202fc64492f7044e33540c58057018a315a418c5af0b5a16c413b83df07d202fc4188c9b243a490c403923290634bdc114822103ca340a0bac5af0b62349413b83df017e1b4c6b88c8f1b0208a497b40a78b5e4c5c0538c8f1a4a09dc3698d8103ca316c67f40a7a62e0ec40b48175106232246dc8d21014e34e459e8d310376315c02b818b108233d40f587571a692cf641880a71a7236e498b8c8902ea0ec40b48631031a4b94420cdc11106226c1a483210646349c1748d1c814f20c46909317191205d40b485af0b621b4c97c863719ea06340c792eb00ae315c0dd8d3126c64d3c1f682e91a3a0c8c5d38b3d014e2b12418c175262e16bc13b86d3189220c40f88cc68eaf1d5c487483182d20ec498b817503ca31240f88ca910622102624c16903ca16bc13b86d3076205cc4208c4918a6321c0d88c5b1a15321e67d883190623702629c5af04ee1b4c6248631031e015c62981af18b633ea629cc5318b7088497b4c499ad206c40d78da926be31da420cc8b190206c40d78c9326be31220bad31702ea16bc13b86d310824bdc6458c83032e07c4640484183ca210464b8ceb0432344a420c841044e086c6434841990608846684175a62e32246908cd5034a34c40ba8227043234e497a8cf482eb348466a81a51a6205d469c936307e505d698b8c8919aa01446908db9076205a431481751b820b560f48cf482eb22044418853113606041a482cf05aa0c749148d2682d305a44208d0f192a316c64492d3262633549cb81751a42) (ReplayFast.packedGroup 6 0x81407382ad06de0a4442f85750aee009c0fa92130b5a16c4915921d02ee350c1918cfa82ef16b42d8830f060e4aec91640e78d160fdc2488205055a14cc2bb82c301ce05dc0b58027039a08fc121896900511a2e1b781f502f21244297852107e647bc9ba86310cb21974394845689230dbc0bc81f5004e0d2467f81e922e2095c31586590e220fca1a4c349033a067c631434999b206d4627420586de0a4442f817902d607d401385750a6215a429084910a024d24287874b07ee0d2410287550d161ae66b2819d19d108162ba85690fea217c2bb92130ae616b41f688230d7217d40e782048eab15d42b9823f049a19f48f785f50c624dd2345ccff27422b2430087bd1a86336439f819f0eaa318c41b844b257a241432f846b0db21a2a3dec1b5033a313c2258078869314842b4850f07ee14c42ba874b111614041b787f510be15dc01381f524260ec41008d211a7a34d468e87d90c021cfc49c87551a4e24743de8877113a0d241918cf5039e073411f85f501f63354311804d05a60602248c5750ad20dbc3fa829110be009c0fa85730b5a0fac1f988230db226246908d3d1a6a1f643008bb119aa068c0d28c571a624b0c3948d2b092234b42378b89060e305a5d8c23f0496093467a8c8918a634e24c4c5ad1046262462d8c8717622b243ec823f032235b464781b518f5321e126871119fd316e6b281b5033a31d40b48ce8931326245d8c5ad1762055c61f4bb18b622c025d7d247175d2b269d093710fb206746b2496980ba07a412c46b98db2080431186c70d7225a449c898993121f646b281b7033a36b43188ce8931335b49d081b70c6236b249cc939176125a66ac8cef033a18c466f49398b622e6c1c38b008d7334f469a8d390fb21804332868511fe238435c485f9a4a355c0db81b5033a35ec63381c519b90a461b7802703ea082e1cb83ea840b1b0c33e41f586de009c1488cbb040a32440fa8d270416324c9be8c930b620ea469285ad25aa084c3078185047e0ba432c8cf503fe347438e869d064634fc9238b9e841732ec2d8829103ea349c1d4836f1a4a0814648802712d2084c11f82e919ea34741918ba283eb081465d829103ea082c4b489888417082c1488cbb040a07d41b78c91004e16b456492d50426061411f824b05d207fc16282c702621c7c34f871d0d3a20fc42f8939199a32fc59c8d130b6a2f5a564c291197608140fa836f1922009c2d68c5b03064b8c1618ac9104e0b0c0b5836f01e2321c0fe8d831345082e1488cbb040a07d4298853305ee4dec10541f58b620ea40fa8cee92d30dbc1028c910a6214cc62d896925d1316e1028d0325c525a60bc816b004e15d429885ad0b6214840c2823f049a4df43db919518b626644b4815312a1316e2ba85730b5a17d433e868f212a20a24c4c36f040a324465d8291004e4b5410981f502da082c11f824b049a0ba40ff82c70c2a1e8c3b68989058a01043fb893910bd26261b78cb7195e33346638ca90dd60c8c5f089890d1e4bb249cc1a90c1600dc6ab8cfb1916350c1918938841735640d48cb8840b32ec148836f0b62342c97182b70576082c18a83a9040a32e2105c5ad1592209c62d820b16722f94689c5ad1a1f1ff45ed420b8b62366c66683a905be082a62dc5ad104e0eec62d4d0b99760a441b785b11a4e0ea418a8b3d19272b246494d038a6214cc10982ab05f107d62d883a91a4e35640ce81b503e933fe67f8cd90342358267fc19d036e3392677cd59036e363a65dc36f004e15dc2ba81cb06864dec65d857506de15dc01381cb06860a5c0b892eb0a6216b429092d503fe084c30686312532064400f85f50d1e20a432c87b719a30abc9714cbb8aea0dbc2bb802703964da2651c5e5030e00a2650ccad18ae06cc6984c9d80ae01c264bc6310321325629785210c621c7c22b865c992716b44138d3f26b22ce2648cc9107964c32648cd2507a2355a647c05700a6095a62dc3cb1b0d0eee2d6931f1672201461e429186de009c2bb857506ee48441b783bb06620ddc01385310a66269c62d82fb05ee05b40c18291190f4b8c07a80930051316e01385310a664b8c15080f501e2024c17e816d23c52cf62bb8569233d2b262ba85ad0ad21fc497f87f492332b3c1ff8ac890bf14bc29885330a4232ec86481a91ab90cc62d8933f06620ece9988ad886634cfc5c0432f9b820cbc8a1421384263484656819719a9084e1098ca503523362109c19d032a32ca105c19519e108160d681950356363c0faccdf18d20716318816980ae0642061c6670389029e3029142804f0dbc053939d02d2030c013825f03ea4d5c109820b040a0cc466c8ceb19a206dc97a8ce48663084c42092d883eb030c914831d014e07a49704169818605a491480a70aee15d40fa81e9068507d605380c302d248a418e833125c105a60b48027014e030c0fa825f0aee15d42b4935726162dd419f8341055a07ac3fa41f5876615dc2ba85690a420a7c15c82b7111607d419f930b19be36646518d45033e068439f80dd18d2363c9618d89006a140c303883a83eb16c40fa43b38b6206340c5863100ae4dd414f82b9076607d61d685750ad20f843f881f4876715dc2ba833f26164e520fac5ad0b622da455181531421030e01380c303ea097c065931283eb030c18980a70a6614c49bd82f88187))))) (q (q (q (ReplayFast.packedGroup 6 0x3bcc0cc8f3a96070dcc3f749938ff217d44c98b03100220344e68b3d134d30de1b9838c967b17d44e483190ed21ed41b388f1186e25b49338c6b254e0fcc1638b3d21e930de0a989669763167c2884b41905e0d0a4b5c96b12b92cf63b482c7167307cc3f74b03938217d2564c39307e1264e40389c092d7053c4b5490993260ffc4ca48d981122422284c58f11b21422549c4cd226927de156833a93a7164c28849898c5619cc2fa49698146028458149398a9242d248ec91d004e16b40ab814f13ed247601385ad0b62273c0ae8a92905f0224417839315ed05de0bb8d24920b003c43bc01901351fde02286170fed217e36386c30be920de0ae89d2906316bc2d6929e8f7b05744f4475582ba278a3a8c089105d1ae639282828cfb05c40b78342851b19f42fa413382660a32345c68b194a330c0d38c4c8d171a2c627819b18e11a2e0cc81b319c9180614783ac8aef18046504531856e04e2248c04325390f5633481c287930b7c1ddc63103190bee39f828c8583184c149c03d220d084e2f086ac81cf1c944144027804e0dbc073827304e20b0401380e7042608ec119822d047209c4139836f040216c414982fb0d16361c68c8c9b1b7633c46e0862900a22204441885311360604167910107510bee149802701ce084c11c827306de16bc2bb85ad0ad204e404c84f105f6326c0668da085f7084c01380e704e20dbc1ea83bb079e355c150831526750a4e073836f0aea15a46244213804e039c138827306de15d42b48213052635646b884911b360f2435c4293804e0dbc073827104e60b0429985310426009c073827106de1ef419882fb02da061417b829304e616bc2ba852f0b5a15a429087510fe61a9c8a99295212a13c41fb89a708aa2fa470747518a6614c4109802701ce09c41b787bd06620bec3aa87508f7b15dc2ba92108eab084c01380e704e20dbc2bb85750a6214cc11583410662334417b475186de009c073827304e214c42d685b10a421edc84687511b9a360c6b78dbd03e61e2c6668db1032e452467847518b620dbc01380e704e216b48468b391b0e35bc1db830f1489084e9b3856906de12442ba87550fe61d4401380e704e215dc2988533067e0cc4109822b05f91d560fc80e68ea3124401380e704e209cc1b785750ad235c46cd83cf0d733124345cb4117cd124601380e704e209cc1b782c183f24c62109c02701ce09c4139836f06620c5410985ad0b62361c68c83212455084e5a08b3882ef319c0d58cb681cf039c59e817683eb0b04146417781ce0dbc0fa85750aee009c90983130632084c0bb8491273a315c69e8d25076232b465081990c1200bc66a914310da226c34583e126b20d32345cd250eaa349c1a4935912711a260e781cd19461a22248c177042607d407383130aea15dc1b7802724261a2c9ce84908d134cd40c84491993207fc11f86890356319c6348c7b092231d2344ccb70d1232e2345c21303ea039c18c83130aea14c42b4852103fa32640b686010c6218340c88659001e007c64a868f0d3e17d4881874b0542222a300c68b18e206ac6614177842607d4073831906de009c2ba85690fe21fd41f081ef03fa05dc65086010d1706b44184601842618040d58c70869318c416a421383ea039c18c83130aea15dc1b78027242615a410983491a7a1ae43a887f10fea205c34983e10b5e45c40f7868b04a618dc36647518b5a16c449c8d2707c245c490e807919124b3c22880cd1a591ae610983491a7a0dbc69281f501ce009c3e793510fb20f849888d350e161a2a1a4c36f0ad20d24073857702720adc8b893048d1315d42b481e903de33243fa8491198918060fa80e7062615d42bb836f004e484c6618d7b1b1e07f43444349869205cc300468ba2e207bc12c46898aea15a46d687f5127118068f79352869307d40738313032a07148b880cb1905084e07382bb25c5039e07382131a4234c40d281bb19aa47bc62b421399fe47bc9ba40e7842605ac0fa85310a42039c8ad836f004e15d42b9868b072e217c1a48631047e09340c8801f00ae18040fe8c5b0cfa21e43db881d0d1206d46b493790dc220da344c5ad0b6231dc63d86e10fb21ef2300c349004e07d434583970c62064400f824b049a08fc1b7885f042605e40b580e719ea34e46448dc11102234c0fe87870aea15cc69a867d10f217d469e873d0fb218043a8434986de009c0fa868b072e217c109817901ce0d2435c8cd510ee1e8c40e8d3d03fa07a48b892e51a6a095c64486670fb2180431581650cb6221c228844b112a34b4695846f0d1121de1b783f303e91ae610981fd06de009c0fa868b072e217c07386b910ee1f5c56487a3120921de35c836f03ea084c0bc85310a42039c8ad887707e524166b7819d19e121de1a4881d106e1be43708905033a35a443b8d5e920b338c675887788a222b241bc5ad0b621ef657c8157186d1d566938d3d092234d21a4c3491a42315c0d18cd48d170dbc1f581f489231f6449c421383ea0dbc109802681cf07d41b7802701ce084e96a82130c620a4402b820b03210b5638e813085230a4416a8cad035e315a16ac1b503523132148cd21196606ac63140e783fa039a102c45100e905de983871d228e0952073c36f0522217c01381f50762080410282ad01ce34d468e82d50cce0c8c88981c281cf) (ReplayFast.packedGroup 6 0x49443c3809b001e010c01c82cb0536176c2f18659032235c41f488f49d6f014c0384b0b86ca1a0c166846b0f9e03041768b0b03e2330c737c74f2449330e1368fe496170b34021859902720484235809a8f2329cc1ff8a5485db07f435741f5943e1664928883d01821f3c23587870e9a230c1b28139023207d418982b90546459c17686830b5635c41f483e10b3204e409092510f2207fc95f86431e463f7482f813d032a3adc1208f6e8f2307746b28b0a8b5717642f4877685db0bfc66185ab05da27fc3c9892d0f2230ba661c5430aa229b24ffc779172d07d650f8787107a1f3c1b2846b0182230c0fa9167220a330c69e85d70bb21a0c4ff83e31ae3190c83c49ff86ca166492888d90d0604e4090846b142a35c413892b9061e190c821905f1f4e41dc190821f13fd35c604d80390c863c8c0d78e6e942b190c80c49f9a0323c040d98e388e7b053c4fc41f58b321e1c3e783650272048408f85810afa11ac06088c324a20ec41f983eb1a7a1a0c8b390c902d60ab430e8043220e1ddc0f485e30bd217bc39e8741216e07d46b88643061e0c1c7ff90431f4e0c8c50a4d718b5a0e5c49d86cf05f243e4031853b096615642dd8be920e232443738fd683eb3b1c8038fef1ae203740fa50c98f9e1e1c66182c50bae17642ed829b072e1b3c7da86431e4606a47ee501f83e61aba7dacfb520321b9c80f4a6b829e29aa862c0391d93079485a4d978c3646e2461c9f520d120f650f855303ee22bc4e9883d096a1d341fe8d3d0d06230c3e08d83829e28d269ec0c11993053c54048c38b2211f446187dc85db1f045d642eb85da0bac29d4a498b3e0ae46cb4a1f82763fca50ec1f90d5d148629085849433185430b851493eb176c2f486a8818304ec7f98599104245cc90a928f06ca04e408c8d3d05fe28640a789f504ee0fc41bb80c10e9e29ca060c1010ef233242c88793125624b406090b3027e028c52449f582763fcc8b98821251e0d9469e82ff1432053c6648a1d0e9e27d250ec7790f2624cc86d8b0f125e2c6a50cc13b1fe620848b985990b864a3c1b28d3d0626332425a9215029e360c50f8a1923a6287269ec46b07e609dc8c589fd061e3b240878e3e94c716ac69e4a4994c6433452450b58112026a846cbab07122daa6cbd0e31b2d41a630a87769ff7107c2594ff39b9a490a7dcc59f0b093e660a78a7a9f0f072c12a4f7f816a00a27b8c06b17053c9649d89449d0b1a3c2fa4e71823e0412707c15d13bd37360ab87bc9b7b09d41f8483782ae20da6c5c3731b1536ce6d98c389b7346ac8684db382ba2a026d6cc6b172d33c608e9089029202146784da988b646dc22c4d9980ae01d23c8c5cf216616442a1874f0a0a36643c84d9b895e12cc20b84f49b3311b43ee4d97a1fe14526c9c16b0589363e2aa90fc9b17169407c87732189362604b836f23892dee1c0837d16f533be6778ac69b071d343a7888b143d1c0e35b8499119a1c0a6c0c4cd0d6e12644668a9289331adc24c4915801e004405c45d38ab2137c2e94795922a1e526bdc37502461f1c99c4d71a00e3e1c1918fee9adf34cc6d186e71b6535b656b814f148935a6091835d242135966b28f991ff60c8c8154d659aca3e3c18f8f7e9acb0ca41908ff29ac30fe427d853a9abf008427f92529abb04c430682129ab317642f0865c9aaf0ffc32390689aa705c40b682f887830f041e383d11f910f067dc83cb20150ef61e083c7077a0f447dd43c187823ebc1e5900087830f041db8fac99df0df46774d5188ba115c6a6c611220535160298797807201d23c8c4f70b1a23722cdc499119a1c12216c54d0b220ffc3a7859b0859145e3c885170f2d350e26286410b8d34f608d91d08a13150c2844d39859a0b143a2829a9a6b04e41b7809a9a6302bc8564d2da32e455a693c3a1212534860a4814b0ae24922219c4c5086523de47b8e2c92e7173c45e874f12e534762cf8d1982460d64689c0f9027110ce2c683ff0aa23724320892d126642cc86d8507021e10ca685c55909be16fa445c5991115340e0aa89e69117154c07c888a99ff04241d1908899f705544e74cf58b1a489a678c10701be00a2677c379156933ae0aa816113c133a60b6933699cb05b49b54c2b8a8230aa253c56d094d171e2a085c69237150448d4ca382da328a671c1b12599040e08181448a9748e42a54cdf86a2484a66cc551229d32b61b38cac99ab18ac9504cd18cee4ada664c55124b5207e189881e93a7154c4e94cc78b2e45f22a3c4b1095e107c93d44cf8a8e133c47789170e0d331627c9122894f023c2534cc3859a0b143a28776997f04a40a24cbb87ee32e62cf91b08fc30d143f04cb790324a3a657c2510d9d32b64098ca98ed21fba4bac81d07e525be4b7897492e716448d1496f92de1a0c4b94ca58ab2137c46d4ca18aa6164c2874c9b8aa6164c8d84b3d967a44ac0d381b31dbd32663e68584992b1aac04c86a88a131d3c2844c938b5e316a648d06b1faa1b848364c8b8d9e12ca644c14f12cd321e2c187f29907467c3f74b3d9ce23dc40cc8f2491eb4a4459e88f51dba06ac6fc4c7b8ed20db43f7831918ef07e41f94335866a161263ac82f07e131c695f81fe98d31f1c3f94c6784ee0fca62dc5a507f613ec629c123189f1f1c2c24c4d934e202c4e44c49896e479259ed2911c3a)) (q (ReplayFast.packedGroup 6 0x2c32164d1e30591025609180950132431a919c80f106548ae5e98805186946666018805177533d65f28805188d33be00e80230171126625d849896f72dec67747e190061f82253c581094d04962a08cf48207049408144798cf611e2344c16d0d11158e2d29198884703fc21144bf897e158a898c5412261101e25b84068fc316443f0522980f200028ffc64f0f65416e18b91fea0b3416c82c86db20ad489e19f8343048a0eb2267c645099d489603686451ce5488e3b488f0a4272f8c4008bdca40f2f9c4008be0a3d742ac11e84d8a3a3311c4008c429a5334a42c2481d803e00941fc80b909590e7640e831907d907561ce91d103a93bb60228eec8ca7194c8f5509987fe4262901c04321690e261c48b76a3d719342fa51e989f647aa8f1d1e90589364e0b88d9288c7118c25751d589fe13f414d4f7f80f2197c47a40af815e3dfa8e8c18504b539c60788e70921b01ac48644d988c613648e5510f8b5e4b142fa90bf1279137626e910ea39f0dcc3b980f914321fba8e2ce651e3a06647b551c3883a14ea8a8d2370cb13af6321915088673af42194eeda2063bb4595c617220519f6091867c87030e045954ce98c6e33a28dcc1991df546de1be8ba4a36305c40b7833a885f105425b842ea35701740c851458c2e185428747058d6e1c1242ec11710ba45128d3c763232920b6395882c8a33131428c51a380a600a28d0c543240542163a79084a32f16448d050a78ada429a595c3831655462e2ca84e90b7d45f60e88342a2b7182c8a1427b846e09ea8a7c5991ffd021e0438468a293017405c435786ae497a8a3ca2d096e28a26b8c58f1ae11f7e2c787dea273190c3238beca26b136c2df48cd8a92488a382c705119a126a842c4c5210944b61e58d1ea10b16341ff8641210944ae230902086bb0d7409c51238f0645b285ac1e921693ffe1ac8ffea10b15348425101a022116a060c0c12201444e0509112a22b1dc43b085f4a203055488051138146281a884c46101464082880c14f148d43f68e49066916b03a43a688b4a1db166440a9214a19b156426f85bca10b141446b90b321b624b484250c98cf611a284dc4bd215d41961fe8c9a9227244c3835021897a125a80cc4c708c2475280bc559082e137c22b501187f244e2804c81524c1246e45e85cf23451c0e26682690e0514662c68641244e246c8598519125a37227ffc123027122be07c85990aa6473c4574d2d89be105c2ac92070ba522d645a88bd1a593fbe049893a9fcb1b2439a47938d061f72181c77906061e4a3bac0f90ee918061a1860106811dd63ba90829197232c2b34fa7826e06427ccc5dd0bca19620fac5d703e932662f785eb07f63262645c5e507f217ac1fd8c8a9edf01b42638f238c8e171a497c5df0bce196241ec0850ac115966a284e10175158602980b8818303042b28a1f125e053c2b0846b06da20646eb855908161b643c3865f1079158606085609e0b01b472e4f018096470a763c67103bd3af608881151a8524be0a7892f06da375c40c855908d6102c03c879114aa01b4731492f8b3229fc538882122e648542e18a5314ce12d423080a3082a125c46488b7125d102e956840a9d3b0db440c83f29cdf17642f086589b0709a45b54d5788a2197a69ec11f0535332695482c69987021405c4c6d8bb2176c3e64a198b3e14548718a19235d15960608565143d28560c5818d00c204da4b4c0f9115f154c457912d13a515962a98dd70ac3053c5434509888a405c207447d825e161223dc61b235d11e604881de88ef176c92a42f388ee158423e413d8a4a149c17c40c18182330c73741218886426a060c0c102421a0c2358cc31f3215941798479008211ec83f83e907c23f94832813d1d763adc0688e7488f70d4c09186d901d21f3c35781ef08f61efc664447b85420d0a23cc50902410bce2b281210d0603a41b28969204211ec2cc80e905e611e24b4c46b02421b64341856506ca166407487cf07621abc23d831d0fee28740fe8c6d08f240248088f05068e00dc30592968acb166409086830db203a43e7846b0f0e230c8b3836501ea0abc15d85090aca0e4423c8a148acb0fac764833a8a1303a423d44798b2211e223dc6831a7911e66ab8543222a142446b90b30aca2304496847b08f20ffc25a91a712d135c62a191149aaf29cc1848b909a7b360c3e08cc98a124892661c0f901812c2e24f858492d32e148488a54903f183432b81f58bc21aa2090c1f501f2048417f80e90626207a090c0f9024204ec7f9882122e625a413b8e6f00f239e40688fea92d304ec7f9882122e603e403c812108d639bc73c80f5018a46ac75e41f592d207d2105c271041525a609d8ff306d2332439ec82118cd07d60fa873c85e70e44636828f05e507d6090813b1fe6166441092150b860d941f982750e4e1cb40fa89690f1641243ec907892d304ec05f89691d7904860908cc8903f27fc5838c2e82431e1c3e780f9057603d41b285ab02763fcc2cc8821242a452c1f9851f04ea09dc090881f03ea0c3c18389ea907b29cc6ab8a5483eb04ec05f89691d39048623587cf02421d0c3e641218b3216b428e40c1907a287c0fa8d3d08d61f3c060859924a20d9409c811f16160c4c34181211ae239bc83f83e9198535c64fa81fd256904863e786af0626166409c8121023e) (q (ReplayFast.packedGroup 6 0x105454c87f9223216648a5852722ee1e1c84490d1013a125c24d846127de4fc4582839b27694fc635b8b24a7df44643fc920d16254ed69da8b0ca2ef45dc59344bf8ff2452a08dc4bf02352a2e54a8a970c822a2a8bbd177223147b630d91eca7db01ac9ab53eb88a213d29f4c77d0c961eea9f3c39726ed4f969f28fb11e92065477e53e5a7ca3bc40ce8edaa7cb065c0d48f38a7c7384c6f881951bbd057e0af8b0ca2334f4c58f44778f86446423b529d86ce4a722fec0310bf94f8671d8e030442370a9efcf4b035a3cc29eed3631be53cbe7998e8904323dd2794cf291e660c8c79753db849a21029ecc2df10814f5e92c8b24a7ab041c868535985464d629e9c15d13f94f468589267075d4f3e4fe814f15314f360c6939b03161794007845e959309d456453cb89c2472a080c9eb0202273a9e4c60f0eee4f1e2f1865ca78b2a2c5478647086136e608e8db92787010409c53c187fe101a9dfd26701ea36e29dec3ff1cb94d5e2c69356a7774ec458653b986262c32199c333022d4ede25a93b2a76b2c944048b26a76716642e1415f82be27f29d8c15b13f94ebe335870f0d594eb694880bea757121c09053a98c2246ba993c237264d4e9e29d82e71f4d4e9647086ba880700d420153a18e2a4e829d1c05500e14e8697a825c85f7037417d539f8b5a20aa871c045081e438c881402b8e4200aa9cec5350f654e5e2108072825b04b444053958a0600d441dc0dd0e7e20ea998c69d26614e4e0ad8a60a72308d48a4538fa29a14ea6d3c6e10de6369a69dcd230fb234ea9c6c05322d1473e3e191948a2b16943b980f90a2a0dcc8e7848d0fdd4e1e3fc928ea253165c89453859032170a9c1c59d0b09474e2a6874f23a54dfe1ff842ea6fb03e4841537b8ab620929bcc67508d14dd62ae8944a69304741a983952691491e2ae845ca2a3184c8a845fd8bfa491a297c52f0a4614dc2949237087e196a7cecf8d1eb20864752417382e63b6c0d391c482e705cc0d991c49c173e742148e0aa6e718343545371a09e3e4c10d8f60a6df02ac122926aa6d70174120818aa427484c3fe880717bd0bce1ff82f29f9f007401180bc9f9b163434191a10e9e246c4964705814a1c1254ec26b16190d76091835c9537031470f438187022a74553837b15352a761bc837f1539304e7e68fd10db63f3a1c7c329071d2fbe89c8c130c8a2fba1c0c37d0701021e0438584966f137c05d4b2d82da05bc12b4387966e2a7c1c38b2c96170504585508fa6d6423c81d86db20794dae81f90450de2412a9b4c30500d2045a9b3d00b1e2e065c7b0536581d2499a9b1c1af03463b5a9b0cf57032e3c329aec03726b74774200535988260fa43f75357898e48161ff913099031a5c902488d8d82472a1c7c38f1102071c001800b19010e3e813888d071d4d5610786baa6a30c5c3bf82f696331a0c58c53498b324d2289ac59522694d3e1ca83eea69b208492c4dbd873636f29a5c82124194d2609c8cf181ea33c29a3c39b07d54d0e31586cf0bb2196299fc69d101e0dc299ec59921a94cee25a85c28fdb1dfc3f6533980c6063a99bc10921112fce3e3812317e54cd63f887b50f6e18b48ac4bf397e6496a998c7c706be1fca997c76b0c1a1ed20edc1db07260772996c23d0b93129436941c188a201e2099c1c10386000c00585c90ba204cc8a1532b84a21b4a992c2410c6243e2146c4fb09fa15e42bd828ca40f481c5ed532180d201b4525531f8c22104298dc66726494c66237842708014c5e878884c90731c840fc848d1ab91d4e281840310721d4a95cc72d0876197a95bc52705ca4c2a95ad2b9256a4adc4038bdaa627199c0e353118c624c2a986c45311e54c2e004819100c214ea982c72102614c0e86e9142a5eb08e411d92f496934c0c5a48b670ffe2d125a4c8050ffa2d22981cb7116d2202c5a5530187be0a0297fc6eb0e021bdc83852018032480297ac2e30f420c6c97992f50f4218b40988721105e095a97cc7fd150d004600c801100e14bde302914310ce43c43338164a5eb0b8c3d092f506360b8c3d0862d25ee4a3422885db0cb94bde17187a10c5a0f8439b928d0bb6196297ac2e30f420f7c18d4ecb8dbe4e2a75fcebf006600dc7654ebf9d7e00d478552f385ce0712976c45300f14bae3d8844d0cbd4ba62ac85bca4af208490a50218736495a463c05324e904fe23084152042231c45e813e83f707ec87a52e58e42197a67dc15b19f54b8e06e80eaa5c306640d58f40a5bf36a427a4ceb99d6275c0ab8a3ea5b3106422d52d7804a005c04d52d58046005404d52d38aba156c27a52cf88ca12ca5a3c26b04da2d1a966c01b004202f295dc6e70de641f295ccbe51886203461e52b797c24ad6404880b187107d60fa8130a4930e4c92452ad83fe1fd485187c503bd4a4e2a49292a55328540c686310aed4a9e04681dea543201c57c529f8ffa1fec61c447588ea3f843728fda88eb1bb4373906e827f0ffc23a411b823604041c3813e81db01b426380eca1cb04742cf80f921c92d061b68123168147a62d8811d23d14a761cc831307dd4a5e2ad85c4a52312ac257841f017149ee7748eff03423b52930c11d0291496e2d292558f8e0d843f9525384e6217c399524984e20d441f5437186e232a23c8c79114c1491e2148400a3c701fc0e050c782b6) (ReplayFast.packedGroup 6 0x37c479881b91e9525564aa8959033e068471b495992aa384c0d38fb292ab06740d281a31c3925464aa895124f606740d28ef292ab25549ef81a903623cea4aaced51da606dc76e4951832a066c863494d9c7e38e436e8e3a92974a2c53a84cd14b124e612492ee92132ba4579874f15e122ee56b8acf0e9e2b52431c5db22c917ae10486690646070a288c9c10ffa273225cc9b11375108e2cb87c706be40221cec5970b85046e64488bb131a0e7408d89c087ef098c712439d92da0efc4b6812912e20e743c384b90a4e0fdc2cc91d719761fe4412925101d227344c389670ef20c2458389b287ef2c844d7839d12da12e4293812912e216a48c5878707ee17bc2ee801f23ae2c2465d87f91042263c3bb899512a2268c4c189090f2e1d3c2118e608a1f274c15d8ca0897325b4012801f1a4e02f465f411b92da2c5445d811b12990d3e28782c30a21046e1ca926f077e046c012801f017a005c03985b3073a1e1c4d785e50bba0d3c13a823504e219744d484f30982441c8e2434f802e007c03987870bca17741a783eb0322197447a829f06ae441a08dc15d02362cbc1ce85b10bd625643a78c5b12c5046e5828b2f072a046c2d8839d135e005c635835318b605744b189591296162c3bc886312aa12e449c88cd01d20bfc92883eb1d9249f2431c5b118b6258c93980e9098224e22f5c74d07ee218a08dc39d0f0e313445d898d073a1ff43fc811b13990e762f5839d12d917ae0aa89a70bd6172c4e449718b5a0fec27d8597189d17ae5a8896b073b2c844e4839d0b96269a1cecb5113322d4445d898b072a04a4012801f029202f44b88025003e22ec5a8898b072a04a40a480bd139217ac2f286cd047a0e724b8c395077e25c42f2801f04e206447c34b5d836e06c46ee439d869e0e725adc55d08b52d4e035937e965f22ec4a6c15d12992a564d38805139926c63a789b09177322445d49a98c8e190c4d448bb965e0c7427d801f117616b42cc896d023a32646eb852715292d460ae896690c715544314b0987ee005c1fc801f0ab213ac5844b4f82b6269a597c9a71643056c4b34b1582c2269a584c07108ad2c162aa8cba952f274c1618ca094c7093c05e436386c6319a45dc96702ba2702239c59109ee0ffc2a08a631176234423987d30a092a5684490d1073649d2548c7e90d512a3e2bd85750a752a2e2b88c868d7f0d4c19d46bd97921adc5a645cd8d7a173435f4a0d941a33d461e4a8986fa2eb2506d31d1a1e2f9a2dec5950b79281e34c8e84940708d487c49ed9142221a2fdc5fb0852100a26dc1e105250f765b2815d141904fe09f89ec86cf204c1b3851c827f0e6c1ee85591bae2dd4872813f07362dbc50187c1140e136c1cc839b0ff62cd45b18b590a86163c3a786830fba2504504c8e31d790f761ee839b16a5281e1cd80991609136e1cd84da87bb0e6c1ee84db8b962dca1eec39b027e2dbc50383dd16b210c45ba8a1300d64d946a144318ff642121eec39b142616541cc839b166a1de409f8b6f0c82134c503854109ee03fc035830908622d7c26d85c30b7e1fe41ee852319b2434c28d81411ccd281e872839b16c5280e1ca839b167d04fe4f6813f0b32495a4f9c1ff0e1223d209fc11d13da208409f81450a4e475a42ec2b90f6514f670a83db8196371209fc9ed10424edc501839b013a27b441083db05fe4a3c90692590732172c2cc91d7027204fc29e80e916b227cc5038a09165e2d3c5ad80ff0c8e2172504cf2316a5281e5a88b6116ba150424b4a0393da2084906859923ae149c39e83651b710cb6042832d24e91cf61b4873c892f10541ff8461085e22cc24b413f940628145048a070b1a04fa4f9c06900da280a4f6c39b16d60e6c0ae8a1293d7201c5b749cf96e61ff45ba493385724a9488348b59bc2067c76b478f8ff62dba28ec31907e504460888ec5022a3752088c111021e38ba219d39b21a10db61a79270823704a43e3839506aa05241f7833f06824d6493841019652040440c93ba82032ca4080811b05ae4ec45868dd70a4e0db490693be86db375c29393bf0866165c2e184db096a375c29e85270a4a148c28f8a990b5a126c1b6811d24ce4344844809d073601042449275160a1b4c7e7851d0fde007c02e87c50e9a467c88a8e9d0c7a097c31f88b50f1e2c8458a84150e0922d6499884b01b201ac4fe44338ef22c9a08dd17716110406594917719f62c3440c91d70a7a147c2cb85c305ae2a642d6843313f6273c4f581010ef222d426d8bf313e627b4051811a8867170c25a91d70a7a4a3c54c842100d6053c54b8a9115121de427b80ff0866495c9e2443389ee2a5c25a842109362a54545843308622a3426d8a8ea2ef4ec45868c6b279d44c603591198b1a4f02863c1971f6514762c284810a3942663b091ce961f155c8414a9993fa431c58788ab16262a642ac8dd70b3245cc2df84b516522c942e58b2718d6126c4fe8b090ef20c248728fcd16352a6654c88ab029e22d62d9849b13e2172c06089fa8937446445a859709361fe42e08b0e916b126c8bb91190ff22ca458787fb27ad126e88c87f9251e126c8bb854d0b32170c25a89fd16362c5c26d84e316262c9403583ff0b1a1fec3208d4321322ca445a913089374cec24d89fca67744642cc87f92675126e0a791770936232445b91208937)))) (q (q (ReplayFast.packedGroup 6 0x5bc0b8839306753c8e7278f170366412277fc3110fdd3bce08481449dbb3e0c10c8e989da748ac5e54ec596d6202c5b94e858ef24a4a3c2c7410f09399e2ed93c69cc33e4410a8e869bf31f1c1a14db981c604326d5c6312355363e6c78f071dee06d46f54d8f9b1e38fc0d48e249b1f06bc8ef4d8b87f20fec255811a9b03148c9ce4c69863247ea1aac35518d1349e39b862b0e75217e364811b10bd345e8468af49a2b08347954d118c2618644324d0f89f24e0a686c0ab08bd13163bd87b685e713141794d098a92169a683c66b0e12446a682c64b06210bde296852b05ed34062eb918c99fb13543834cfb815a42b267cc1230f8e4d12675c1f924b52a463918a9095532aa40d781b51de52aa67d981ab1dfd0e2e2df937b0b850e1e675838702ba0e260a78ad0870f056c675438187020e1c1c4838507162ada1c4c38915510c36186830b0602288a67bc5a506b533ce08483a3238d333e08e914d235a23da660c52b21761dea653c4e32301327e1248053094a327a650c6db2715327e04680bc9933129427742138bae084a649c5570821322e2cb8d0a85c30b8429d414380b6050a644c55d08ad152e2a592390a7e151453b4c8583fe126a637ce4d1c9e1f4c7244c4ba062312c7fa4c5182da05bc12a4c4b86523e4a3c5c78b1be50cae19587dc8f171e2c7ac45b78b6e3d825d7c21904423d724dfce15034e3f023c5c1b31dad1ae6649811a8d031814981868689f711148c142bf82de13f427d82be8c1732d40d68d7887cb0f940d681ab18dd0f9662581b919810ed63ec8daa857f19c48a042bd85d2044a0fdc4a50e2e4caa0c9c6092285058e16f824b2735044e31b824d0325043e3ec8c6481cf039c6538113021e33cc0b58c8a82270ed40738ca702260ac467c411383f6342462880e7194e0ed417f82bd193e044c28f84f90a560afc68a87b90f1629bc2818d0502c643ea0fdc0e7194e07ec1dac0e7194e0acc15b83b519f10bb636c82ec876b043c67980e7194e05ac0db819d036a34246678c51190e33ec642416389f214a428f845b08ba121c780410f81ce329c0f880e7194e44140b18d15021e039c653804718a20adc8838cf90c2606ec684410f81ce329c08790f51a11043e64f80e7194e437c68285030a52147c0b1863f08b63144682842909f2043c525416381ce329c0f8816319f2039c65382c11a1206948f78cce82c7039c65382b91a2a0adc64f81630526437c30c82b1053e34146868cfd19ee1f64303416381ce07c465340e782c6039c68491ef0336333a1b9c7230d510ad601f8b2a81cf058c6508cf909f24b0c68280370c16039c64f8373056a34548a1886f124e0a2c20140e782c613e49618d050c1600dc073803b00f201c4210845100ae450c6838ccf10de249c200846f1a1a07e40ca8cf286e703a4159c57d23810a2e210807884f71eb416a4163991231440d981991a12333c8758c9882bf18ac68740e7876a0a2c14180e707ca0a2c2b5851f0e5e16fa073c0e707ca0ed4159874d051615ec2b5815f0d721fd20afc37301cf0ed40af828b076a0f940738ca119f20a2c1da83e5175e342413d82b31a1a2ca43ec8cfd1a0226fc34081631a2d09ee3138625199e344438c827a8d031a043328d110e322c724dfc73f1a4d058e159860902c626fc2ea4d178f0e328467c828b076a0f945d78d090566182447c819b0366333c62880571316344436d8649084220a43978d07084a46746824d01876a209c1f24baf8f5a20b21f2c49b1a2d0ed6159874d0516328467c857d0af615ac28f83df07d20f9468083411a2e1fc48a58cfd0faa13f427f831306320a6c67b831f175d0ace68a8ca119f20a762be856b233d0a2e6508cf919e60ed414582b51a290a2e6798609076a328467c829d056606b40ca81ab19ee327c6848ccf18a21cfc01980dd038a450c167828a9a4f0a7467b43b5876a06b468443b5876a065466743b599fa328467c81ab18a2071416f8d01076a4ee2687c4fd09f618348f04cfb818e033c6288d07040b00e402b820499eb09dc24d4cbb88a21e5a650c197199e47bc0d78c50993303146424c8b990e032c6424c8998a203446794c87807213ec27f80852345148628f852098b74e4c5e14c4f8bae17643674bed89a213545f640b989f23ee2012c01f004a02e25f5cc431006311a5e8c4cd09aa2faa5d6c3ff18612d862638e5a96bf2ee41ff8bd0866b0cdc19a4b2f905620a43d187f496471e0489b4b2196423f7c3778fe296431b743718fdc84ff09fc8a14b158e422872531c085094a01745314b098e36498a582c539256d0e1e1c083868b3709a42cd46078c0e4e521a9c353269d29263019318939b181489d49bb8dfa4aea4d9cd8f1b1526c60f58b22935f2044894488d849a4f62232c4651119100e3038402903b0fec40e49a99916046a253c579094d12460fe84908123024486441d5965a0752486c54d121914662a185188b3702946c044bb8976166a381c0a50e05269e27d8c98903b207408d49a38b2e40224cac0f91491263e31893e7038926362d1859f2205262e02b9326930f0e9c09f83ae930701143fb848d24ee4762127c24f25b525c6103807f018525b647f890321e2409c06180032285258e77f81a71da925660cf819d27c51d4e303875292ab25544ac90a1036e06d46fc495992aa) (ReplayFast.packedGroup 6 0x41222dbc0d11f91044e08a811319fe044c08a86790b6e3f241358dbd17b516de1398275042a2ca44ed8a212062402c1198f610b6e1d4e64c807900d2393a2dbc78708421954824819b1e2e437c15c82b7053e40e48288ecf1fea1cfc3a94215947e01a4727820f802242f2106c053007249d4270919a8227045433c8af1022631ac5ed411393b208347e483f1027e16dc7c98113117224e4399904f13de083a089cead02264342106c9d904ee2c7a089c107042a083482781131ec1326603c8a051c9d083e1078f6095432df45a2939b22c1277e2ac91648cf304546c2811d13be475c9d985990a4e156409c9089028a01048cd91b71932393c05b8b0b0cf2345c0688aa09b0739c40144d1798d604fc9cd93708cf319e495349df93be04525f7cbd502b629d2594cbab06f30de45ca49df93be2f6c578c15b14f527661d389d895430a047e44a4d98421adc5b549df82a230e408e902118d6360c40f8fc920620f7c952900a93b340c440fcbab172a0e145b5415189e241040a889df181905462668db2822b054408a881e842301a403689d8814329340508210949b2b340528a9e93b70c3418d900a903f0e1c2cc9173251e43548e49039103e4aec48c481fa51e472481c815502b6276a2b2c0cb01a23ab46a28e4e822b05442b2881f022a172c68b9031075e479c5264115822a207e13a851c822b172c68b9031075e0c5c8f383f3022a27822b2c1510aca16648bc92151542207c13a8b28903f02fc756814f103d2a868bc91d70aa647245f7456582a22a8413a8fc901ae032c06890411d5a393c02980850ac92a8694e8d1715e22a8481882631f920f7c805830f13c1293603c8e4f029e28160368a4c903f42e4502411587be01e480581151c9d05460a8881f070e0b5c0a8881f070e473c0aa92bb829e283a8e7c597251e17042058befa56e40e2507ca390182290a40fc15124860b5c0a89243103e053c8bc91d70aa6472481c865f20922fbc0608a6f07fe2942502ca050182283a40fd17923ae154c8e49039211a207c80589db022a473a95bcae515da0ffc56f481fa3ae45e4975881ea54b29ec1828b94872f0e5c18b83ee8b6f080c10382090b6d4a7694e80c12439431e86383f296231abc588904ca53b053c52c49df89e23014261904093b7276c4ef83ff13b14a2e0ad89daa3c3053c51c51b797d213bc8204b9f973e2bb280fcacb0d062b5a58ccb19203e01a48f0501f80d2275a58cca89236e01bc8f04a8980d2291a4f8cafb15122f8240fc6612091054680f924313e23f242cc91790b86452c2ad81511632207c82486e725152c662cc9179253a170a0a8cb1915f603045ee815114f94a768268fc90dc24a2e8278c9901963ab24f8d24313e2287482649f18b32452c2ad85270a4a4a3c8bc91c92072170c4f881f11b0a361c03c92b91e45407e9219271209a407c7e491790b96207c03c90490372393a80fd01f22f2172c40f80791e4549c69479179239240e44f8891f165301e4546cfc901a2393a4f8c9f1151a2c6652d814f15c52a3658c83ff153127c6080868313e2053c546491fa2f2172c03c865f03e23c8a23cc479123d2c768058f1726ce06bc4c58e4e96232ca458e868316212e7e9388afe923324645654b9d973a2e7c3a78ba0a4f7067c7704c6786d6205c6335277814a4612939c4e303ed25d613b8974a4e32c0457d8ae508622b7a2dbd04f0b6e3ab2931ce151f7e109c7de5259a3f63d4a91cc199195548ae32f8fc08e0b130c3208704a40f18a49aa4753806a1d4a2a3cd8b0a8d32862fc8ca0a13b1b9484e4b058a5a2c12352c6a5240d46ae1fc91aa949300c45244573808a4eaa232c4e108c9129e2b984a69f9b1fec7e65211a5e64e82906c71b265924ce8d88cf0921b134c48642b1856224ca585c5af16152d063e38b40a3f705b49e6447788ee1fba84ec221213905ce0338172a3ef12dc8e951a782de4dba8c9c78323251f263e491a6a3c328d41be89e8a32714d43c09192a38716bc3c191c28947128c29d518588c246128d5c5dd0bde46aa88dc3f907f6446a8efd1591345461625b918494430c2c5104b1996322ca28ecc2430dad473e03c8e4ea28b13e48a28834a38348ac6164b87a57e32125aacb5502fe2e1a8d6c4ad0235125e2a084b7092d074e0e981d10bea00a43c1933287a70f4c80051ab90be0fec8fb811aa34705fc7a3519d972a05fc5b5518da0763c340cd8f56a317149c29c87b2a3072a1c4028a7aa2fb05fc853cd1f142a3cc25bcd0a7219904de29d813726712cee09483a124212cce308865a8217042c49d812b22f91a96991930f18891a56352869486ff2ccc5bc837f16752cce1bd83791665223e744888f1ee928861808a20a28f451c51550dda1ba27328c0c57d0289428e7ac86ef1eb5049e09380b30051108e3e7842302010d7e1af90a28e0b10543825177832a3c32863c3ef04e20eba851d0c72145459626f85c49a430e6c05b8d209b37366c2784253839616c48c7825904a6149c29c86c7261545062bf8581067d44ee2b6857f0fe144de6ac81dc8e0b09a438251298c2618743dc511b8966046a864c0791c7d431e15681fe90172f4c4058c32a15b07e413e50a190264a72846c5972709421612590f8a013066c6f84fb981220cd21a7d0ff069d3e1e61486b716e93e0e04885849e77)) (q (ReplayFast.packedGroup 6 0x2a4006872110aa3d840ec81991c9e136c9b34855a1d63ab42449041019247bc7274753815208ac3a844db84fa0a0c9c683df04b9076605480070e4202540068d851b0e19c40ec887e89b3409c8ad41d997e62bda04ac00703f202a2017c1a520160adc14f80951d9d001e827904d01520034235802f2092328447f890321e2438400384d91c9e00f442a8f610ea6136c30e861f20a240e40d281d920160adc7674855807a439c3a9cf931b823adc75644d9800e413c006846b1942240c87085fd207202a40f890de800f413c006846b194223fc87880a91e2e06cc72780071f263704756832f090708d4029927509b23512003cf17000e0cbe0cd8f60800f3c5c0d98e4f015208ac00381d783ca47c2017c0a921ee00ba04acff503b21cfc8f9402fa09a413c054800d005e393c78b860508d602547c981d71d5a370444388951d96070482041d78c0a014c6a28cbb0842112c82090391d9600dc4448400812b3c5c302866508d636146c381e50112168c4678201045e08ac7568f610c52070482086df1d9612549d288fe805f3c5c82780a9012a3e4c0eb802f0c0a43ac1978eac812b02540ebc1991ec1025604480a903ca003411581d7077606bc80582df05ba025210ac48f09062bdc19a87510072075475b825a83ab18340b7875100ae0714992803915ee04ac0ea40dd807a3ada054c0a901ba2a3410a9048865b187442f42159f9204540d08f60822b00f464e40a9951a037405482c0805b114401640dd9f9203747e48f17151a0cb478b8fc9040a06547b040a981320032016c71304290036054800d005a07e41078114805b124408a8f171f920cb401c8d851b0e00b421f8453035206548058f6125e64e8c29d402d80720654016432d835a4122149c71f27d5045624881152082034c7274115822a16cc19641158526010c0fe81151f910a4e7278fc903563c5a006c0a9001a00e4149875303e22136008809a8ea7413478b87532092066c8f78f608ea716cc78b87532082181495e9039006e11bc426842126b5213695e903908de00e47648f930cce013c6a286d90e2a3ab43438861209d1d4e01c8d851b0e16dc82481b103361d4a422c2e70a7516de39693ea8527003482680a90b663f2414980dd007236146c390b51f2616dc82481a1036e1d4e7b0900b00ae17ee9d18075087a113c9d345b78cce114465d84f509da351402b86d90e26124c7568f61209e25c44f6920685273f240068d851b0e3c5c0d481ad032a402c8248f6100ae071497982e5261a1e5a06ec0d72081013e2658bec805b36647b0400d9c9e0a4c021802d03e243dc82481a70376441486f91071ec2402c82890390bae439c14f82b707ea00c45018f931fea3b3c756816700fe03742fd804f001900b61498e4f1f9206e40da90492016184c15b829f05723b3c7fa905121c600b406e90390a0603bc03688551162100a2b2d28109e9158e0b5805d1b0636aa149ce4f015216dc149904c86af011476442938b660a4c820832d9e2e393c6c28d871e4606640d7872d1ec2402c27884f50c624bac58284170a761e84173886325190a4e78b8e4f1b0a361c25a8293207201147918199035e4ea43088447086e3d848058d510c622c1466287a105ce196450a8fa704e621da149cf170c0a393c01791dd1491094e30c81f30525085631591628393185c8d741139c9e3c5c79181990c1a24d47b040a98152166408982151cd601e47278253065a07247e481ab03723c5c87a90488393072439393b283930cb410085991cd601e4727831d209a0d5c7b08235046608dc1158ead0676413c7c9807f0cca072444388950ac6437c4fb9039152e4144990850305563b3a2b1c6d91e2e3c8c302872d27521a1c820846f20710d5e0cc81a71e2e43dc824432d84e60d5a129c0a90b32044c10a8e6b00f2393c129832d0ac63f22196c5991cd601e4727827924ae0cb40628eac8ac736146c381ab033e06d40dc8f171ec2402c82483bb0c62184c17282e70cba156c09b4253822602a410a825306ad0f262cc8e6b09c6219468892971a4e19721abcfc90b3239ac2b242538b3239ac03c81e503e2393c78b8f23033206bc7b0900b07760f2443942159b0a361c10a82530ac61abc826896f06ae0a0c54e8fc886af3cec9a4927084a7094c10a81cb04020c740fc8f93209a2134440902722f201e472781f11e2e18140179142842b36146c3821504fa158c7e486af153a41341b69270842b0854129cfc922f2159210ac91f0501054627180ba822b393c04d80c7010a3ab2054d24302260efc05492430226361408a8dbd15e2085413983a1236246ac1ab8295012e02ac12941158152490c0898115072a0d4c1b6926104ee1d4c8c882a11ffe15b493e832d010a33449e54115815204545be8b4515423ab40bf80a50ea63d845e2884121d104564ed8d851b0e1d4c2ae8a1513b102a6089924313de04540a88a21092604ec18e8201074202dc0e5918f1d5a3e4c08391e300fe025c44288450152013c0388e4e94430a0433c8fc893df0454635839506da49bc138939b13b346747b048b9977a2f2c1ff8bb28cf309ac1368bd4822b36146c385631621044e33c8115023a044c8eb93b30b3245cc29384e30272422486880412336393c45c82390b6d22e609c80412336393c93a805d1ec216dc727872d034e) (q (ReplayFast.packedGroup 6 0x1d2664285030e9225c445a474981121d224b8cc850396126a45ac263139d20ee091919e8e931b542cac24707e10cbe19788b48a0728342cc8e6b00f200c4458433986721d2414d43718cee18dc8ec40318e264eca006c50310761654003800d00620dc48ba8a21214a3f0c7e286dd0b9a48aa41dc371000e25c441d49d399521a9241dc50306e200c4003800d10761fbc30e80430132441a41dcfc3256a0fcc58e8fc1188220ea281c00706e2140c2fb897199520f223c6c1bb034a385408a8f3287931a9418c83c88a070dc40188fc3000e3f1436e800d0a063f044b885cd13b63eb474e878c8b9b31047e393990b9a1e363c68bdd061629f24b8cfc3256a180c311c9db07e5180e62093991f8d173615c8fac8a070dc428191790cbd140e0188371001a184c0038fc30a0600d615b80350572438c7de456392760be2281c3f325690dc60068733163a1ccc281800d0e6e00c47e180070c063eb499e83f306e1155e2ab8bc286e31ccc39b8fc3008643d41b8809303d23dd432a84ed092601e470a8fc503463ccc2e68e890ac601a454a895c8b9b1b741108dc1110e22842e646038ae6180a281c00d0e662c7400687330e6e00c47e180070a06188c221860290770ae47e34623800e43fc301cfbd006b0adc01a8ec28a070fcc399800d163a003439b8031000e188c15b8ec313b62c4427590ff00f23ef44e982b91c2a4c842818fc6806b180c01a82b9053e3f1c41d8fa88c471ccc30987371f5a188c275865d00f218c470a88e183463cca311c7330c261cdc7e18fc50cca1b740b58a0d0f9e16943f990f50ae61f0c3e281e91f7a25c42768f750c061974249909f0c4618c447f8f3311c2086c35d402f941a00bc4f7cc4d13811ace29a86b28063001c3688030817702ec4f7910a9653012c2898410963b026487a4b11941a001a4cac9951e012a865f08beb0ffe311226cc08d09b127c68cc8bb28aaf30444028c1a87a7155c2cf834e8787151489840a987860f4a018c9f10062003400387330152010c85a8a9700e23adc647820907b92a5e8bc807893d72db44f58b64951b0c443bd87bb0a4618f24f8c031001a001c16080430152024c0e0873713e22a2c3f785a5058634d24f8c9f10a3a197c8bc89d893e327c494b86a493e3197c22985c504d627c2510ca8b0fde27de1618e2c93e3484c5ea43c987e61a92018c3c90062048472381a11be504860dc819f1eb100c6003800d0792010c05480311e02048428a85130e6e24fc4ec49ef80b602ea018c0311be6390c0ce8e2f05720adc14f89ed919e39346ea86071c5100c60cf81b51eb63d547a280310c060ae415b829f1ebe3b047a1883b8a061f4c41d49db85721fba4e7c9cf16d52766621929f188925c6270811b0ca50f26006800707921d4a1edc29f12de031c1ed496f9d4e3a8473d8eab1d2e25ae3e98606919f39243e98e4c8b47060c6c143c9808642d4042809b119e058c13583f10152010c04283c90e660ae43f7816300ba05ac4ce8bdf0052168c078829f21ae0cec4f843c980ba325c18983c8919f02a41f983c9110b221472381b5200922160dc81b71c5d0f2631890f90ac6046c05b83c904d626721e4c11b07f6184c1e493cb0cba4cfc54a896a8ea703441ed45a3a05e1f4c81542099cc208241038ea8801b001c642800d1dd61d4c46788851e664a8c0cb8fc11f5a168c7df938d126b033474445a39a46349404c85a2919f00344678fbf000e1d4c7e18fc50dba199477588851e664a8c7e092bd1f7a247e01b846f0d01233e3a9800d110a3ccc95181c11f8122168f78753801a3854003800d190a3bac0cc8f3303663f0499282fa8b47022401c87530b464e8c97684811976114402c80530a76096c3d08335226d003600688cf123e3b5c9518f0f110a39f40e080cf1e1922160298cbb1109247e8f7800c919f06b40ca938d23de3a047ac81c1019e3d5a2fdc057007217ea45acdc5019e3912458c8b11bc206e478748b1835a06ac723400d916222d40068de0916b22c40d583da9163229c0038c850112090426c936b00ba063c08485e103be0e7c84948a7916a06ac0ca8df291131084277488581ae3c3243bc4cb16c921a692d8a0c90c318943148f5890ab032c75347538b46233a200c4011f7d1b4604c849a8bfb108420744d98482452206ac0d52079120e2378fbc88030324744432f81aa031c75142fb818a3a22054c6f70dd6412a04ad1f9005f4564434400d818e39f2003c02f0922001c054802f0e1e00346c28d871e2e2c7404a8e4f13163d840cd90490c1a14bc43e8cd508a61e840ecc53b022700e49d140959e2e19ac387806703323c8c0898f610c5643ac85586d0805f001c054800d209a025482485f908d6075c7c981670cce076478b81f1220a437c828903907ea0bec727898b1ec2189c01742fba1be40e40d381bb0bfa3d8480588a7111a0adc14f817b1d9e3fd462582fa83b306cc727898b065d025600380a9012a3d843158715209a43dc78b81d71f26199c0cc8e4f271a3ab40b2888103b200dc26c41d9a072112c59941d7846219dc0eb4095800e02a438a800d046e026413e4007800e124478b809520920cbc827809520923c5c2ff80070152003423581d91f2612242469041207200dc2128401114e238484e8ead09063c8a0ecc753000d025678b8095000e) (ReplayFast.packedGroup 6 0x1d6449c8efe83bb321410382431e66091c7e1867713261b1c364811b1dfe4a8c7e083f10d92046c3638247011219dc32887130caa17d47df836d081e02640ee440f824642fc14b833e86db155c9d48482840f081c64280130c5618dc14ccb471f81081e64292ab0132025c19680890cee3f0c4c9840f06da081c7e083f3062e21045a342078c5619443898655040e3efc40e85f5053221047998b5509a22fc2207cc852556026404b832d24b63f0c2ab82071f822d1c31b824f26ee3a240628e14840f194438986551f7e103c241402f8142001c006802f040e4ad43118207256a3f0c59486031f81081e95a8c850b2a081a432c1991c29081e6428fc3065a496c00989d90c561bbc7e0402f800e264c00688650d8e1b0c364811b014200bc1038a211f8622344fb8fc0944344543f749f7926a0ae44fb8fc6926b3eb41f6824d16652236003800d014200bc4328207006b3f0c01a800690cb001c00680a1005e24d443248698f121f4c5b880a5184921967e088691a4634945b28865111a2a2c3f785a50fe61f0c4ed861d21763eb40d28ce91e6522367448f75139e3cbc10e863726ee3eec70a888d03763eb2432cfc110ca28825b2c50310d124d6050800d000e00bc4348fc3006b0fcc58e8613006921a6642832d1dd621a47e0873b126a13841b88b47a5463cca49ac1b300f23852434c36d0e263efc49a883d01a63852017c0071326003443486c7005e320450648698142003443480069443093c4638f33034e3852434ca211f8221a46918d25132627bc5068a8b0fde16944ed90bb1f5a445431b8b33834a3cca510c869132618ac309802e90d321a419649f78f121f4c61d899d82ba2a124c9c16b02de3212196cc850cee2e1a0f1c75b03c502860068007065a028249cc99313890cb651085a50fe619cc92d8c85170e091c1f887ef13ee1d942d2925b190a1fcc3398b870486091c49c816f065a1f0c5a286730c5622b44c487a90d9a02a45bc8993133927de2d287f30ce6496c5c38c850486091c49c832d0fde0fc495a8b450c561b345bc9096865b16943f987c30fde27dc1968b32968b2d140ca81a11e1d2d1676b81ad1eb10cb60b5832c966727dc364811b0d8e16943f986730fde32140b7911493ef1fbc2d287f30ce6496c5c38a8b13ed26667628b4c92e343d488383190ed61ed21edc263168d0f267ab846f1ea9028600380a107b617dc1e4485d90ba1eea1edc0a1001a001c1ed8999165225c455083f104a2276454b87529653184c4274999990a19dc12182471332166454a897107e22a8254ac62b0cbe4334366499993b21bdc78881951eb525be1f886a48caf45e432b43db989e25bc281884f12e22a844ec83f307e24ecc15b888d06260f6c8a78203130d25be64280130c5625bc54b88b092e31bdc37e904292df276413489ce8143001c36880a09077187c59443d78aba20ea088c5131e010286050851d02210b060b5887885330e4449d829926a10446050800d000e0444160873b0caa001c94b85570c2646bc1e983d70d673b4c4f884c723c915966be8d7508de35ca160c00d05821c4c00380a10222010c2b2855d12de026c00c90df220e187435987b292df157408886c902361b0c363871302d621e43d981790ef50b060068007014204442b2849b0aba13843898043012620ec36b85d90a26440c45a883310820b02419c77f062a20ca45ac04302d64b344639100907720ec9f4485f8b624e3a2b2c0a1267a159241dc2b922391596003800d01421c4c2b2849b0a620444021816b012618ce1c3860ba29a4342298ca951381140e0f492aa82230444281873b0caa321412485308a070444642824904861c4c160411182221cec69386550a0614c603c832e8a0743e46a288a68223321495580970cee4afc38981110a0613842ae86d7223a175c3198635107615a42b5898d0a764e8c96c414da29a0532281c7130a6216642b285028a6314c486a84ec8a631c4c6428677257e16bc432849d09c614c493783868a63182c19a4111990a19dc088883309c218cc36b41118a6204d41eb8a4700f20442298cc850cee217c24e85af0e264afc0918531066e0cd4290852b0f7514c6642867710be138c36287130f6a05bc054853110f1217e36b84ed0ab64fa2298ca951331028605086d1000d140e03c8752840f165464240a1814214c4103800d07e60fc444682c181963a940d08e80840f14c400680070a060284103816b0e26184c3a4885f09fa0cbc01e92bd08a64e8c160843f004e14ec3a38741000e0fcc15b80cb12dd14c6003800d0a06028417e8207840e1cec1ed92030ea62a5c4e7932904050f6e8778c6b06da0fc41318986840f1d248bc88b48407081c74382031d010bf612883f0840f081c68a40a18a0600340038a0d0b3239ac03c87490e76138c08d80a105fa001c03c90ff110a0ae415b83da85fb05ac12782510086021404d8885063624ec0bc829f05fa1e0442f40a1800e283400685030b3239ac3a4873b09c600343a48007141a01e487f853112e2221418d82b9056e0a7c4b791a504d602824b8c043023616640b5824f010a43bc08e91d7229a04e42929089056e0aac17c83a68a6328342cc81230a6222123a4c62b0c261972281c00d000e321404485030e9219dc2d6859923ae147c92b83f126f2091c0ed833518e1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19cc2ba857b151626044bf8cc11dfe18d42ca87ab03b1165691980788acb496c54583a71de60eaa28ec99907a63e74281811303363cac740821d1ea605141d545039dc63b5c10c8e7c8907120c1b6420d8c6e1b5c964818e828716943f986730fde09e496b92d50d8e4452009c00d00261fbc882800d000e33d4009800d000e050c398849b04e616943f987c524b61fbc46c809701261da410643d787ae3c3c6f081bb1df10f5e28e81af0362391a106c9ef133208340b691ef07ae140a28ed005036638ba281c9990a060fd48228f8d04423a92281c16d13de182c1d5420d87a608340504143801a001c009849b04e616943f987c30f8a15fc92d87ef151647e4672872d1b1609cc2d288d9012e024c0a187671a0a19543cc87a9263e140c7e78cef095614dc6a983a7028d140e25780a10a05050e4cc80a1043e0e9c0a18139055e14748cf82f88a3b362c29a8b2309563f3a281c97712f625f4624897889db0314066800089d31fbc545919e89a345a41e94483834a066c77c42c1831a062c2eb800f220d004e009800d000e07c40218ec9120a026c04282c104ea441c4b885d7031e02844e742c18026003487b8731000e283402181f10136022c04290f721be004416085230a6a2172207c4d113da103c0d39043208e3b344b58ff0881f3d6c7af8ec112d63d0a1fac3f50366392c6e282291c810fd67898e7d04523c221e9c3d30f15004e003800d02ce004a1e9c4830336069c6f04013800e004c24d43878ada1604103d3c3013503268cc8bfa8027001c00680130e6203248218f1103663924106838703363d6a064c00d04ee032400383d3040e0e1c0508402870f024c04b827702da446c319435d80da01a48cc8a04869f381472582211b89081e0098731041a1e1c049809704ee1b6429883f5081e081c21084e10aba49d402f845b167a218441983a7090617e432488fb11ca0d3c1c3883f1b2e167c1ae44839e1e391c0cc8f58870f1f4c4678f150366411a103c1430a620e1c26885570906081c28980628907144c24144d1a06a390c0d38f548907120c57888b913e201b47214483900a10fe0ae8a46881f087c201cb4d16d620145ba421f8806087c7ae82171f21100e7c4902d04363d4a1fac16d07af4e6c02e8d8287a7003413b8b10870f46bc276840d0bbe167c1c38127023a03cc09c436d9eb23b5c0d88f44843f089410f8f2a869f1994342890f0c0a3c3a160c4b316b613b2064c00d0582001a031c3ff238100c60a583868027004c8258f110062018c13b8275120a36dc7ad819922d23922031cf8f1afe35f40318273120a03247ad834f0332065c7249007007201d421f84530226484429d434fa71a091e0cc8e4881931cb481e90eb1d4e283432a80c90f2e3922031c72d207a018c7ad821b169219540cc80791c91018e875863126ee3a9c0648e488063004c78881e51d9200e4724803104ea239c01ac1991eb500c6724872d207a091c11780c91d4d004e67a816704f20b0404b80930e5a28342ab864b0caa4ea42b28013079200c42378f0b033201e4721403180f200d2009ca0d1b1605b450183bb26ee063c3bf893b00c600c45068d77044e14ec5a687b100250cb67ab8df301923a02160c1e50935091e0f28278814302847ae8f2b04423a02113d03f1f16088410d8ea321d63d5a050c0a1175e086c75441dda6c2400a0b3c273093502867c882271d0d00d672281991e1900c62378ea10192390a009ce011e1a06bc801400d800e0034050802f002600c401a412d8f8647e44c44035825a3f042cb87ef15164b742cb87f30f8e00d2096c5971a4a348c54590bb0fde18ac36690cd05ae425a018c013005e0284003800d1326165c3f980310e76138c08d8fc1224e1f1c3f780350c3a456431b89db00f2255201ac1670659004e0178599006a0284006800722ea3f0c009812d1f821bbc2e6412d8c56184c32b40139f863214009812d1f81004e3778c4115423f1c94783f11a02091c009412d8cee166454a4035805e166486a802f006a1cec27484eb01423f047e1800d000e04b40b390ff1f7a4a3c0ee8fc705721e347d641dd8f121f4c1608bad182d059e6428243168d04b62cc84e909c613ac7e1812d21fe3ef403c8e15085207740b382c18f121f4c5ff41dd8aa60d3a0b3cfc70b56340436b412d9f8632147758677251e1b5c6808fc70f121f4c43481b3182e2ffc6188497184900d60068031005f00bc28e836d025a001c00680a1005e07747e189930d8e1b2436180350e76046c16080071f8e1f4c3da80431f8217e408d86d90f0e348c69283d30842157427387b3216a14d43bd8f750c3e059c3338fbd08b60fd42fd8f330c4e192447c88fb0baa22a439f84031f520a8476143d390763ef415b829f1d86181c7d4412d805e1474096836d800e274c017412d805e1474003800d014200bc01a8ca903ba1cec7e186d10a063dd433380431f8217e436c878706da10842ae83d709c21b5c2ec9107012620cc28988411e023ccc45a86271d121924096816486db155c298883b09da0f4c7de86c50d820b048e08fc707fe1f4c103d19917f100d6003800d014200bc0ee8207014200d2103c0a1001a1c4c7df8fc3005e001c0ee865510763ef42378ca9163a155a0eec993190a19dc1038243048e3ccc0ee92a31f8218ac4b787ef0eca) (ReplayFast.packedGroup 6 0x35140e480c9114e498a2cac69d093514f60fc82788a3b13346084503a56a270c60a84c70b4a2fdc32784f38622461a226c47b089a0034390938d07a513465b78b4d101a2daa226c44d08f504de306852f026d11fe3d487f088f700340fc8282826f16dc228847f026d113600687210803100410ec21d1d01100600687210e4e03348c643f58c624a52104c209111d0f764428fc11f5a06ec70a43c991623bac70a81b31f810cbe19784011c2901de03b885c870f283492380c8869f16d410641db83b60fc217dc53d0ea60bea194c42109e90bc6069903c85cf18ac25290ca85b7015450b420384063cba168c65500f1091e3cc87a7048d0a7e3d087b12746091e4798078844f26fc0d0819f1c8d081e0368bb8831f065c0ca8fac82cf229c4328eea826f12cc27940a185a20ca45bb40138026276204dc7bb0aba01e2017ca7f14ea1ff453e40138026474461e4013900e1fec61f400d800e1b4404d8013005e07c4006827c813700bc00980a1220a1fbc11b8235008607c4006800701360a0c045897113b2366c1e440a18026010c01781f121ee003400391050fde2414141897113b245a4851829f014206940d18e468143401c37790048027003412380a1002618dc017898b044e13c42d7847b1082063c030816725a60c5c3bf834f026d059e006802f131618dc4208c4f0cb2025618983d68027091c04a802f044e003427885af09ea11ec050816d000e09f4049809705b6366c88d856d0af215fc3f991ef00264b4c50a893b0efe04da009c59502ce0f5c980801282cf18c46db83bb089a0394030813705ce0bc41634095801a091c05080950c6e059c017898b044e13c427a847b1082063c030820725a60c5c3bf8945069f32d463281af1aa90256123802f044e003427885af09ea11ec050816d04fa024c04b82db1b36446c2bc809525a628543bf8f24848f00bc113800d09e213d420b847b014209c411b82351b3634c41c3422788f602840068007005e173411383c907ea43ac2684227805e001c00680a108f61734113898b048e093c42084d1062e0f5a123c00d005e001c050847b0b9a089c31b816713b1089e0178007001a028423d85cd04fa024c0f282db23de00bc0068227048e2dba113cb6f069e089c034894a812b0034017827d01260b6c8f7800d000e02544ec42dba73631ac9c84095801a001c01789eb012a091e00983df07ad02560b686310129059e2d2851c81430034017847b0142180c0b3824709ea11442ff886a848f001c18c81dd0dea3c447ad8197200d059e301847b014200340b384f508a20b020b3c60308f600bc12381e5012e175400682db07ba3adc0b342db83ca025c1ef81dd0c0e3adc0ee82db0a06065c0668e808c0f21dc5ab460388f604b4050451d8fe619cc36744d18c561b4c3678c4f0cea462445642478baa003413e802e825b0c6424140a188f60034003802f0142134430185cd0b2a04b413e85b703ca091c584851d02cd180e00384d10baa0f241fa800d268507660ec8e448b2b16545b3880116e1165640387fb16d114761ef848289a30284103c00d13b2001a096c27d03ca1472050c007001a1694050812d0fde2a2c103919f0451081e0068007005e16dc8fc884f048d04b61e483f50c564a52050c02f24b616943f987c511b215fc2ba857b15161fbc23d800d000e028409689eb09e213d420b827d0a3a024c04b844d23f224bc0728f99109e18b42ca8d9a825b09c448284d104e24b5c96a84f109ea105c2d2812d1a62081a050c02f24b616943f987c511b211ec00680070baa27ac050851d84fa025c2ff851d02cd17fe1ef8228814315fc8fc865f109e472c10f80a107be231c24145d5805e11ec00385cd84e2126a2cac85f227915962698bd088f7003400386a5195211ea241c48327ba3d12241c48303324d8c77c44839bc2065c717447b801a4ad40034247881e1b7478882471eb5103e7ae8f130332392a1fac3f5207a1bbc81d43f58dea1bec82143c9879240fc36e903c87931ba437a904a86db00dc97b42c1863208a61b68483200a065c78742239df206647a241d99e1a06647ab400d800e1b44006401387ea4114752822920510036006800719ea004a0a1c143206a10ac721416783b216520a1c425084e391a009c167000e003400981430e2a07c4111823705824414506832d862a1ed216dcedd1e89088e0038167001a004c0a18222853f437c15b829f081d088e00681f10086437c8828715000e241450687b5056e0a7c038840e82cf001c0068cf5000e00340b38012843b3a940cd8e7c841b40ec78681b31c89059e0a18715141a059c4c5823710820c541eb4167828628343c381d70e2a1c6c36c816708060f4c01c820d0f6a3adc7ce850303b217fc0cd85951e563d6c7408f5f00fe1f4c84f88ff120643c4469931326820c747a182db074d08361e980391d6e100c50685571f3a140c106848303361eac3cd811319ba3d6c66d83c90a7610e423d420d8a063e7419681b31b8a0864702414395161fbc2d292dd028507660ec8e81042e3a1a0ecc223043a3caa0a1ccf50b4a1fcc339857f0e36050c139820d0286025c38a81d90a3b3adc1e941d9828609cc0eb85a524b62a2c38a851d0aca07622cace9f1ea608647c441d983ae1c541e981d91f3a140c0cd929b1e5507663f787650fe6)) (q (ReplayFast.packedGroup 6 0x82411b911b02420a0c3528693025a42543bd81dd09e613f416e81e682430034015863102620854006820904e2083c357802b0c6204c4306865b02421234644839700110486006820904e2083c0904215872e0712107c02b041208dc318800d04e205b488d8131053e1a844828397192d0826006802b0c6204c40b68209041e1a9410a91ef065d085688d8489043e366c3498214841f18c4098860d0cb615740b6866b02be4c1c36684770ef61a944a28b0503b90826006802b0c6204c482d81c5065e00ac006860d0c6204c482d82270412122410786a8841318c4098905b044e325c00f848908fe24141048258844f325c00f86310262183432d855d02da19ac0af93070ef64c2a10ec20d069e0a9c0a18bf6842b0c4489d42098d261a8c0b686310cb60fd40ee909509e615743bd82df09fa079e2b4930a83bb05b431880778cb6157403b41d9801a185c0ec8143070d076e3a88208825b1dec188812c83b3148c29a92c0831f169408f85848243122435740778622131201ec6a5127213ca015c1db001a00ac33581dd03ce00f40c7821503b20484029807706321df465783ec8243003401581e7007a063c0ec8120842b063c01e81e7005600340ec8298840740ec72284292065076617e8d06831f00f40f381dd03b6003420186a502ce014c2ea412da2b21d2c84a403d801a076401e818f03ce07740ed802b063231a409689b104060b420ecc03d03ce0a6201ec00d005619ac0ee81e7260e18ac0ed86cd10fa105c855860d0d520bec3068293007a12b42b685790afe13cc3f880152746091a0c7c1e7001a07640068491001a00ac33581db0c561b3443e90ab0c1a079c0ee8167052600f42e6821500721c040c7403f8aba00fc22a41e7801a00ac33581db03ba079c10e82c10c3207cc63486aa843b076c23d41e783b60034015866b0c1a341c315887d0d9a47ac0fc93ae83bb00340158cd503b6076466a81f904fa08f424883d300720874066918d091221320edc00d00561c2438781d989220a62096c40f126a3f0201ec3f907f646b2015c00d025a07bc0ee802b001a04b4338803d011a076a01ec82f04b61d42015c02b03ba089c0ec800d025a19c40b792b50d4a271422686a5001a0a6409081eb007a0ac20eec12d001a079c0ec86710a06077400984db0d550776201800d025a079c0ec827d082600ac3388af708021224231822d07a6463408982a703ba463c91a4503825a00340f381d905051136997844c88031ab430a88f083b30034248802b001a076420084890e711006015840083b300ac0ec829889b70c6499741d9801a04b40f3802b03b1123e2d28c52889b2a343da4401825a0034209840083b3136c1e9402b801a1244006812d005631d40ec402b889a0764096800d03ce19c4015860d0d562bdc41785a111aa048c8cf83ee889b00340ec848f02590afe188838c83b300340ec81ef0259085660a86a50996140a0ecc2bf0a5e0764006860d025a11342f285b52712183433886ad153a348c10a45b585060afe29781d9001a04b40f785b5001a1c849c486710c1a1ac432582bf0e421c7c6c582148b6b0034338816f0c1a1c7c6c585b68a5f076400692b5141a1a7434d812d09b7022485e447f8c1a19c457b81ef105e1f1c35683ed0b4211fa23bc5ef12710e368ac838c889b1a94338816f0d5a0a7c49c86a083b3059c096800d0ce21c840ec81e70c1a1aac01585a109061ea43f887c711b107660b384770026003409681e70ce200ac2d0844d15ee122424688d501ca197c31781d8891f2bdc564875088ef0034390844d18ea04b2226c00d256a1c840b34227889a11da03bc03d00ed01d632a80748243089c0908f3288ef3f143718fc0889b1bac37e90448243089c0908df2881f103c7ac81b71e89103e0ce81a1200904b6096840389220032168cb6f16d620045ba42a78df61ba4822421f9b36087c2b6857f054d0a7e3ac8476843f1ab4107c66f1b3504b6096816700720a649c4821f001a4e8c168820f031e0a7c66d81951969083e14c8167271224bc6ab820f0b9a321c64680cf1a450b46201812d07e5083e098865f08a648da0eec4c1184504de5428807150104b610f8403001a07e42268137162a21fc24485e1260a0b440964137801a087c0fc844d0c1a100c207812d09b64e34297911b026e12c40ee85b5041e123c34880790aba193c2ff89b5098626b22ffc3112669083e0fc820e889b0f4c26d8228881f07e46ae92e5026220e4244841903b20b4626d938d03ba03347408e7d032e3a620ecc1d90906103c22b83df0dd2149c2da90892469087e10f829902ce0b44201821f02ce00342ff844d0c06273a2ffc0391d6e095a10fc00d043e100a226c69b0d1a1a7434b821f2712059c14c92d525ae241401c85a5216e01d4917864d0ca6022c8ac893c843f1c843938275045246341ef821f0b6a2daa201c44d0806059c2ff86a5001a175495a45ff80a6323c10184d08bab0a640b38039197617340c78679153a1c0426586a71829063e14c81672712348c7998eeb053e063a2dbc5a50ba9100e22685b70bfe100c301c2631e663dd410d8fc48bff165400645d58c9634148c345b7889a003414c871f0b6e17367df91771ead0a665a282988b6f113424d8257001a1a7c2ca84b50b6e1ce20b3c167114e3cca2dbca0d0caa) (ReplayFast.packedGroup 6 0x140414185ff144d19462ac8d508c6b181c6f581951bfd186670a87d51c45181e71292e11ded12e62d68d0b1f050e1e1a88619072a46c4934926f070e025c0554387863218646358395070e23f430390e50c06025c2ee85ef130a25744dc898109721ddc0bf93a300d237f2319ca7713c2030452c462d8c86188e34184cd0f29186630392428bab175447a93530c1b4e8c50b80708c0f05746e689670c07025c47e85370a5a149c4838351072a46c4049885e8c03055c4f345f390022a02142c58b0ffa0a142f945ff94e6493454245f39d7a36ca2ead36d255117360ab922c83b316cc11381d924961de44ff8ab505fa2e2a0ecc14f15ca2c045528afb0b36079c0ec45c795f62bfc3fd8b008b6f20841f84025804a26a22dac7c719bd16869188afe8b2b278c40389e486cf1354571427d8ed232b418c82cd06ce07cc13e456984c645f22abd2a115f9150641590748a7b41741908fa48a63190c3238bb48a5f1eb447a451b82e205ac1634509870a468a281c29b059107761cd81dc89ef08d48fd44f382860b0c59c44db8db63f62262c5b12736460450a44b782e2177c0b585f10eee0b1a24bc77d22d911fe97c8a8488f70e1451a427584ea4d1a23bc58d240911ce0a18cc88617050c69c42e78a1213ea0edc30903b50856185821484930924173418f89fe063a17ac14305e905f612f817c88c718144b6444d82864b2a209c81318d1103e0a18872880714cc5824401828632021fdc14313450b2e0a182ca859b050c16642c782860b1a162c14305890fe62f991aa87eb050c6c941d382de074a1f6c1430c010ece0a191de8593050c164435986b224ca1cbc1431dd905f60be8958815702dc08d80aa871b09a467e4387a736062c083918e86df050c1f583f10632208a006c00d1f910d963fc800c86bb0dc4399434f8eba4652197c87b126d0c5e0ad8a78862313dc2c788dc85fb1fec06042e582b62942170c06d092d0b461ff8a368583150488c42bf833637fa149ca43052629f2158c461096e11ca14cc80905310aa627193b2854f4a3c5e9429f8a9e01ac263916a85331fec5f3428385062a12149c809150905de5bd817685072a1c3fd8a80825b163c09642798c8a171a10fc21f1505096e0a78aec80b3015402c90d8803f096c00f879684b71e5c900800f003a014c30542539482206c5214247948a2044521422793d20304530421f93ce030452f421d829e2bfa10ac901060a2dfa109d14d2111083e54d8e8e841b08fc1209260824304845f2420998be034468f4203a3c22b2a0bbc3b31701050e1b2814302ed079e269864100d6146c6e441e38ef246820eed26b1a19076e3bc915c8323064445741d995be342c57341c985c60b820c8cc9b090e07da0bbc36f1619050e1b793b0825b1644605412195b203045e140c9941e275a054c15b1a0502562cc90890a4e16fa047c599226616fa031c15b02aa279201ec03d096100fe5db84c7177d00f625785230ada16fa018c06900da2942015c4210cb9001e003800d801a00ac018805d007a43ac11a806326ee18ec047827905021c9c34e803e811f00ac01e8063006208d49bb863b26da00344c580950e4e023c46380a9258902560158031007a018c11a93770c764db44c58095011e231c25580a98b022162047c235017e4e4404784aa812b00ac018803d00c608d403a8013001a09f4353805d26da02a49bb825321d613c427a844f23860c4c04a40a98212245403840959af232d40d88d5480c700ac01e8031001a08d429e8403006200f4015823521d602549cd403d807a4e34018403d805600c402e803d1b6e100c1e4403d8936003401881210056092c2488143007a283435283c90caa032438f877f0a6206140b6869f140e155c0e4926301520b743d487b100c625243a540a9941a02a40f186b2807b00ac0a18185001a04840b6803d256a27bc096403d8056050c0c2800d02da00f434d869d0d1a1a5c96b82be807b050c3bf802b030a0034248816d079205dc306865b0aba00f417287a91ac20e3201ec02b02860614006849102420f24306865b0aba1dfc0b687b70eb21fac01e86930935050e0068491005600c402e8c970791018e1ae80631c8504b684c9154824300ac01883f302c60fc2031c0630aad026e0a18202807f283403c803f00e101d69bb863900ae36dc9b68317013500c601591ef001a00c403a87210e4e124410680d3019a3712018c00d00620cbc38f8120806306440968031001a076c168419180560bec018800d0cd60aa2096c00d0b2a01d6018800d215a0bea018c02b23de07741048a0d001a04b40f384910e4e01d40ee8209041a00c4246845902860322018c0750412003409681e709221c9c0ee802b046608340ec83d703f21ac448285e103220b940184209801a04b40f384910e4e0774015823700ea1a6c62d820d098e12f42658bfb21d230820f3c00d025a07e414181dd805647bc0968275005608dc03a800d09220774246848908b208720eec12d00ea0034248827507ae09c40158313042624140c841d585ca2112096c02b23de0bea090c4910791018e03180c880eb0034090812d00ea16545064075824200ac0ea8057007201d20eac121001a1c7c390832e825b0034090870922361c7c390802b065e07544c7825882430034306802b0c6205b432d81310aba))) (q (q (ReplayFast.packedGroup 6 0x2a5c034826308fd0fc6635806907e10fde09f85b716610fc65ca8b3510422a5c1fb41ed802e0da40178277044e025c15881dd07260b8408e83f90ff20fc409f81ed00d2098c61e87f90b322a5c23fd19f0c3107b6113802f04ee0da400b8c6b012e0ac40ee839305c20fe43fc83f1027e05fc23f80ff023a0bfc2a881db112607b40348263022e03a409c80930b3214444de860b1d6e4e6c6f743f988fe31ac197813f07f111fe1bb838507f30fc44108b6a85c331ac5138c6b023a0b8453d87f90b32452c1f8919f0a4e04fc868817f04c64e6c2ea439398d6057423f8a2705c30b841c941dd84ee0da41fc839b03ba49840b6816b02de314475b89f28727284c197c17f0726098c19742e1870a2594509896703b90ac6635811d146a0ac42cc882122962a5c09c919f1b7a0fc429382b7130e43449cd825b00d2098c30c42b1946a05745d542278632089c5808227005e0ac43fc814f08fe29ec2cc9257269a4d2c9478a6714a6297c53880a305c10ac611382b0885b057454342b1829e055c10f4227844e00bc04c842d0a3a2bfc0178227013210b43fc851d0bfe155c2cc9257269a4a3c300814f14ca29441588a6e8c03053c52e45ff82ba11fa28ec7f90ffa14745728af50b32495c9a685c3251e2b9c56f84b523a62bb228ec7fd0ff2053c53d8a610b32495c9a6928f14d229541588a72885b00bc04c842d0f7a2bd49a68821152e4a3c10891c9256e398a216c15707bf053c32b43519c4a032c6e84227805e005c1ef87f9085a089c1a887f9044e147455f8069269a4d2c9478ab915762af4323874f26ad14763fc814f044f28cc518859924ae4d349a5928f145a28a48a38226885b1ff491f43df802e49b41ef814f158d0f7e51989d5146203049a58a2a844f28ac20a8647085a28ba017c31906d2005c11385b10132047401785990272269c04b82b70b3231ac1ef402f805e2a14189c15d187900be113811d013216c41b48017005e0c4c2cc8139134e025c0788599025a4ecc8a591790a4e13bc86889cb024d0c4e0098db3044e026401780970c86439463582ff04da208c28e8069062613542668c0e8a3b289453c8a711296161c742402f844e047404c8c6b0b620da400b802f0b3204e44d38097056e0f7e09693b3229645e429384ef2112434469083df27363dfa096c2b707c20fa49308cf11d6e05b449788f4805f36cc01782270132025c3fd864300d209b4411831309aa1472017cdb3044e31ac04c90e5129600bc09682ff0c8648849498a7a86270c4c1ef926121123adc293852d0a6e14e47368e7309e23e6449780ad10bd0c4e7ed8fe11aae3892113c313044d00be3fd802e8b9b17340ae92168b9b180453c4227844e08745424351829e2b0a113c2270b3e0d445cb85cd0aa64a3c0fb83e9144e326c3ba864304da01a404c91af08860b9c70e45cd86a2173441b8aae8b9b17341a8c22706a207dc25a85ff0c47053c94787f91936222c04c83fd0e9a2c04848892d0b9e22f457d919715c917fe113928f0ff216cc2cac0990cad0d461a885950bfe2bcc57787fb0aa21de417f864304da02643118ae08bff053c1a8459582ba0d4617f85ff13c2278c4f3859509aa190c1a845ff8132055c53c8a750ff618ca2c7c14f1561089e113858f15fd17760a78a7c8b1f089c0a78a848aaf486c53b4227844e155c5cb87fb144a053c5594557844e1fe42ab80170b1e17fc5798ac515f2279c2cc914b0b862a5c034826d0c864bac70e83df04e2177472a45ff8ff21fec5758aef13c601a43a785990b8645e425a866115b611dc04c8ae28b1f089c28bc14f0505089e00b82ff044e2e5c2ff8ab3154e2ab43e086430e9e163c28b892d0132173c3c98aaa8bff089c2ab80c1029e026450d42278aae17fc303822701322c0457d812d0aa21de417f86350c5a302a31ac7c10ef20bfc3a791a1125a173c3ee868315c9181e0a78226843f026410f42278132089a2ffc779002e0bfc2ff8ac1158a2af404c8abb099a3f322ffc0c1029e005c04c8a2a8aaf155c2d9921c8aaf0bfc2d985ff0ffa201c017814f0aad17fe41b85ff02ae493a2ffc1570eaa383c2c587790e9e1354466436789960d9a16ccb95103e467416c432f87c20cba2f2cffd06463e6a2eec3851545175679f87d51e6516d63eb8e748727098c0bf8390865f0cbc7a043919e6a2444420939b070f3ddc7e882211d150cbe488884127360e1c7bd41bd865e06f21c3cfe904423a521a8c58b1d09005e00b81230b6a0e1c1a8839107c24f4492d82af16810d4600b83510f8e0e1c09182a3067d0e1e09180170f8e0d4467b88f107c207bc1a04137826e29ea12dc6350c0e4b8493d401786a2005c1c981cb067649f4091913e802f0e1c1a8825b077e04a41ca91b1120e23f4293852d0b964d242cc85ff0272475c2ee85e5002e0adc41086590ba917fe1a88599024604e41ef81e505421afa12dc351070e1664091813901d2026412d92190b9616cc10f8a5f15061fe48bc928f14a63dbc538425b8bfe096c339462d84da18b212dcd1d04b519ce2ff8d1d14e517fe18985ff06a20e1c2cc8123027203a404c85cb05fe19cc8b9814f15fe2b947b78ade8ce7053c57f8ab50b8e49322ffc3130bfd195e1138a848bff0d441c38599024604e407480990b960bfc2ff9173150a29847b78a548bff) (ReplayFast.packedGroup 6 0x3dc45c48d43171d07665c28b8b08622e4208dc00500261cf42cc800d00de02641838b971a162e6c5c58b350b362e32037c00500261cf40068b970b96077403787f922f22a5c32f858f0ff60c3c3218f711c6d01be0ee8013001a172c2c78013001a16cc04c8ab501822e2a006c00500261cf42e585ad06d2003418381d9150e046c3fc93b323ae45e41a983f307de2a5c28f85250a4e4ae40f881f9060a01a41bb813f13f238dc03786ef17f9046e00981d90b96311c00280130e7a00342cc836903b22a1c08e813901d21de418482650236300c0f38c4482370da42cc811d02720c1c002873d0ab2342c2df92f10236272c6228b7519e209a47c3821c83b300341838013000a1cf42e581d90ff2088c8eb8a970506149c0bf830500d243449cd8df083b30da40098599001a047409c83070132001439e85cb03b2087c13a801f21ca47241328c011832310c4e389c916e630cc0358cf104d20ffc1f18e1884eb087c2cc83070132001439e85cb1a1630646218b730b36309a10fc3690b32047409c80e9000a1cf43bc8309160e087c8728bf503ce30ba10fc3690b32047409c877906120c1c04c80050e7a45e42ac8d0b0b7e4bc40748b07043e09d48728c2e84eb439460e859b16c5087e08d8c09182a26ac5ac8cf104d21adc10ec3e31f6d076600985cb150a0da40098599001a047409c8097060e026404980050e7a087452a8a6112ca259c54081d908624534305812701e629ca10ec599060e0264002873d1a1607665308a811426166c534400d800a004c39e85cb0b5a0da400687f92766475c8bc83f3152e147c292852725720764141400d843a003490c421d801a004c2e585b3043d003600280130e7a172c2d6836903ba00343fc93b323ae45e41f98a970a3e149429392b903b30c1403ac0691c6e053c330400d8026077400685cb04390036006801303ba001439e85cb0612053c32f80790cc201a471b400d802607742e5821d03ba0c2400980990b66076400680e9249a09d2006c5990ab216fc25a8d0b02360da404980050e7a172c09c811f012e0fd41858d89202207c40f4800d0c460c2c780807483b3077418480130132001439e85992492494407481d884eb03e460580c115d90996002917904e9077600280130e7a172c14180130132172c0edc5b30cad01d628185e30bd2218c3668c8f08b5009e6218c19186609e4600401794fa00c41f8401380262e54009815d144d004e00b8c3f04ca025c1b48005002625d418380990b62077400b89c118722dac60886030d062eac0ed881f187230442668b6b060a009c034817f07c601d40378bfa80eb157403a8f491e9a37c4278843d265e1aa49638eb7259d09de7a8936d1c7d076e002926106de13dc0ed40ff81fe4da2132c0172485077653d801782ba2a1c0ae8016804f0c14132817f1f624b4c853401786d200140098dcd12ea0c1c04c85130b1629cc4b3894b14c2284c2f98a810a7e180c943868308f609a43818a3511d623bc53487c10b9e245c3ee838d15261d3431f86b50f6a009c1f191fb02fe005a013c74d012e009c31f8a1304d2259c4b2817f099e29542ae84170f7215a467d85390376182c26281dc80df0c14037817f00f238c46f8891127b64e6c9f04275860a01a48644013802643947f94013800a09d43fc8363002509d613a8c3d04ea09dc5ca830706d20a1453d82d9187d0c1e1b4800504e24d1a16cc0ff0612487c61691a11256224416c4285800a0e54195835284ef09d492080990c6509d64ce8dcd02ba289c5438099004e152c1b48005050a09dc13a83eb027e0c1c0bf82630ad23cc42938432850b252c142432ba6120faa18cc68306564a12170c47903bd01d603a8c5f1429088e3c78b728423088c71741db860a1422096c0790ac22de208bc55d092d00be793901d035e39ca00bcf471ec649647b381b10fb23b640f98f64801b050c1d783ea800b0c64017821106d2169408e8005102e1a746414005805e084493380e906d2025c0498c6b002e0bfc00290e505760a8415b800d0fde07e457b928906ee04fc1cd81171bae423454b852725d643449cd88f4822f152c53d8263022e2ea45c989b9136e05fc305939b1e51045e0348b9501fe05fc08b885703b50036108802f012e169493383e123d204b2002c15d0b66084463590e50a9600bc93382b705420aec1b4809701321f3c00b82ff0762252c09b82e107c21fbc33f81f915ee4a241bb813f073600141978a22800b48846d982690f2a00347d58ef7000a3dea1f0c02f24ce0adc07882bb06d2025c2d2809307c20fa43f29261255a07fc0b780aa85c3499c15d85a523d204b43f8421186d200bc2d28211102e1a74274421186320842113c693212a1dec8ff4211805e0da404c822705c232dc6eb908d103215649758a970816198410892b71cb90b861138af50f7a089e04c802f044e32dc6eb908d103215649758a9706d200bc20582e1006217741fbc14f07e329745378a510c8a4ef2170c2e1029e0e4e52d8a6d149e01b432393bc85c3190c0a782b18f223c1452a42278132055c94e81ed829e04da017c319005d077675b8dee805f0774113802f013243942168a87183630d461f80690b32495c8b98c290582300a0eec01706d200bc13b822718d6025c158811d03ba0e4c17081ed07ee0fc43fc8b950b32)) (q (ReplayFast.packedGroup 6 0x4a0a23cc2650b4511d6132856288bf099442f443d84ca182a0a6c265029910ce1329192876709941d941d384ca074a218c2650d29042e132810a824f0994093442d84ca3412209c265199d102e132877a87f3099467943f784ca471a1f9c26516450fc61328a0687df09948aa43eb84ca44521f4c26522990f8e13291a686b309941ac43e184ca494a1d8c2650ca50ebe132910e8737099467840fb84ca03ea1ccc26511ed0e561328d888727099449d438d84ca2622095c26502550e0e132845e86fb09948ac437584ca21e21b9c265216d0dbe13290be86d70994498436984ca43021b3c26521290d8e13285f480530994014402f805e0d8c0d881b31c7d0d8e8978f0686ab15dc98543538842196a109c26504250d361a9834d097a130460643538986133426a8c04869b307c2658c06865f050c7c6432b8efe0e9a18cc69d02010c4e91e8100859b0d84166430982b62592183c7a5104d0c1629085be85b317b42ef85bf229612241b941ff83fe0402166c7c70cf9024e0498100856335a408042858b32050c932428384ca05bc8fe427d9bf63d3c0d78ede84f309943f7932f0b2e156c99a4277823a07ca13ac69f0201026604c810084e34cfc080426592ce00145a74223884a3952002c0050201087e1ba810084230f3c1b2420b967e2b1c1c18ba283fb0df41bd8aa482034f4c08041f38b3e050c68941918a7e161c18c4101963e07f40c88101041603a46b888d721b607cc9d88b0d153216641088b252696495c4fe8b1316a62c5a108cb1f03fa0644080820b01d235c4859892d11ae436c3a78a99093624344fe420b963e16640a18139023a4f3a0fecb1f27622c342e58b2683e72c7c9d88b0d1532172c2a6854f13f507b6297825a83232c6c54c84210321009e12f8027006104fe0b7920e826f39cc0cc8f7282371b6c36f906e814f33346d881b318fd01de23a8fe920f61bfc83a407580ea3f547ee86df1fbd01d603a86f10dca3f8a03ac4db1fad00c664886ed0df241da013c6e70dfe41c2012c6eb0dee41da006c173238a248c6f24005800a01dc3fc8c7b0019005e16681fd0fdd001603b87f9000a0d8c00680a7002e01dc3fc8515276645e404c84b50062009493380e9004d0096006836b00ee1fe405380051d3a08743b8876122f2197c03c91d70a4e149429180970b2e024c13893b3041601d40128e711aa600a4096818900ca43bc31e40a780ee1fe40028363002e01dc189813680eb01dc3fc800d06d60014863401780ee1fe4002836300ee1fe4006836b0f9e00141d88515014e4ecc8eb91791d3a0fbc04c85272392197c03c8271002e0c3c03a8c6b027e43440fc81f1273617244fc8b3d04221b741a68b97113a05fc44a890f1e9501d6187865f00e9029e00680770ff214542d281ed04160dac3e7800507620d940f9834d18d6026444c83f3012e046c0fc81f11b2e409c09b830f00d2029c0388eb727a9029e6ef8e331c7200dc053411b82361fba0f6c0770ff20034002813b03da14548bc80992392197c03c8017061e01d20f6c1ed00ed005e03c865f002e0e4c32182b0843b07e43f7420b80ee1fe400685a506aa0dac0028c7683e7168457a411b83e6046a0eec57b0aea48dc8ac41bd85d20b1a096d15924fd046e490847280ef00341b58005023604b416b881307de06f403b839915e901de002800d06d604b440983f304e20b5c0de8b6b023601dc4f08aaf00d20c140bf8276837b04b40ee8077801a0dac002881307de0e5485083f304e2319c3b48cad04fa104c28d84f30d461a4c23985e30bde01da096c005001a04b42d281bd187a16b474e8dd7211a20642e0851f0a4a149c95c8079006238fc73981b103e237aa0dec00d0b4a001463381bd1b6616b474e8dd7211a206465b85c10a3e149429392b9013201e48e4839304ca0c3c6d68074837b00342d28005037a16b474e8dd7211a20642e0851f0a4a149c95c80790c8607c401741bd823604b457a8c6b060e190c5ca8a7b233a06f466c412d801a0dac0028c67023604b4105830701320d9c55a8ae515f62bfc2c485490b4e2824476412d83ba2674635800d24ce04b410f85b3000a319c10e8db2843f26044bf898719e1087604c800d012e024c5a8815d0a922594530860b250a027447488c50932333c53441dd82361ef2096c6b90c05046e006811b05ae287a08dc005001a319c0ee85dd001a0dac0028c670236082c0ee85a5012604ec04c821d211a206465b85c109de102c096865f00620fda10ec13b243907760ab813b0c0d046e09d800d06d6001408d8e9d103209c41f78ceb075d046e0ab8c3d001a16940028c6706d6046c2d98e9d10321704060827101320fbc32f807922724f44279802e8237055c09d80992539013e027811a801b00140068c6b03ba172c39e8223043e0034635821d1601087e002800d03ba1cf42e58c6b043e088e28b85c6843f00140ee873d001a0da41058c6b0b96025c10e80990b322bec5528ae50b362b9c6858969173d08760a781dd001a172c2d98c6b0b29077650f800d18d6077457a41e780d248a20eec15d143e003463589e883b3048c1a0411b8aca2fdc2638c0c80df025c7f7401395ca055c608400d8026172c0068b99000a004c39e83690b3200340378099023a04e451381d922f21fe408d41d981d22e5c87281d91706) (q (ReplayFast.packedGroup 6 0xacc16181430af615ac24887f4808f07c415982ab056e14ac296804705ee0be405080e703d608fc6998d63036e06d46d1935f18e5028615982b70556011c16781f1000a0b0c0a1816b0afa15ec0df8343077602846aa8d6b1ac6350439f83230b6e0a240af910d1ace220c2f543bb892234ca050c2b30556050c02380a1092235f2169c1b71af1028616780a10922353a050c3c5064605ec888404783e205e400282b305560b0c15b814302d615f42bd84f9008e039c1a184911afa36d46998d631a9e0f1419180a1036e2e745d08b771b22368c32782d3051a4f6c2ab404783e205e415982b7008e07ac6998d630776067467343bb89fa13fc294851f09b60eec9b6845a8b6f35ac27c852b0a3e1ee41e58b9c8b6b024c01445a784d609b45e642b382860aca2d1ccb3196216122d0c1bb16b916560a181fe883b12b4257841d0e321b3a2c7c581093e05222b1c4b5069a433c027454385b645a229cc39b050912de0d98cca84ef1fc413b87ee885b169440783190fde1fcc3b287590f8a10b41f042f3812249e40ff4125824a45ec179421d843e08720c8c801032109e64088278892f4afc0ff4479a5fe14e208dc6dd02350fbe01b915a87cf05b42b1426582de0992186c143092d09263898248861305c43a2836285cb05b423c42c181a20b02153c8d711820ffc2c6909a84ef1f0c1f7425386fa1fca01fc2530b3243548b98277000a0b9401f42778612094c13b82a70ff2001401f91730b1e0a14074874f1ae2150c85983e7125a250418187df174a0efc5c2425384a60c261538005007e20540ad8a8684a7001401f8285008202642ca8253012603c4184843d008211ec9c991f70619094e2ca8277054e001401f8253050a03c4020859921aa138c047847b02b6257a129c093050a205402080e90b32435404c84b7013a094c62d44b7a1a210f4084831b096d1656002803f02b604740f98a72854f001401f928f054e056c539458f82b6292a153c005007e0a9c8b983c382b62952153c5992296149c14290d1013a4854002803f01d20a9c09288d1118a4614186c15b14d10a9e04c939284a7049446888c5230a056c532403f8b3243548b982a7176e094c01f8be284a702645df881521da4a3c5218bc707862f3a01fc59921aa0a9c08e803f03e62f3a01fc59921aa02641538bbf0b2245cc5db899f007e0a1402080e90db2140409283ff081a235c46090af01262f1c21e84e3242a02cc129879700d6396a153c09917860a1402082a7061a024c4d28bc9024f0fa421e80f1024d0c36186917323ee2eea186c11d03e62f4a153c30d17ce2054153430da2e62eec5f3809921da291c5e483c317850856480830d042915e60cd8df4844b394c6fb82251cd1085610a8a428aeb42e488989d089b30c3448084d88aaf339c67687d919b50ed62bd85790aae0ed46bc456198de15842da8e788ac31f543ec8e76898f2f0c2638bba89b3085412944d78e22170a103cbb917822d7c1038b60838f135c0468575016a138c24980990b1e129c2b084d903ca1d449018735194a4ea436c85b304d6071c7108e1b1c3e377470c8665123d071e2ca81991e7a3ce40e38f368b2b3bc477a81c71ddd16262c48b728b1f07942c74287850e12aa2c7c4e3016a135c0468599013215d441e920309b24a4490a871111e9162e271803c89af135c291c52309c6236a2c4caa501824e4a26bc4e309ae1fe4256856d22fe434c2ba85b302b6195a26bc4e309ae12b22bac4e3011e0a140598282816b138c36480b5007915a607a80f100510cf6738831a838f071c19e8a488acb138c38e93b2816b02d42cc8564850703c407a82828acb05bc04b839501e20a0a26bc56d24290a1e29188da838f11bc21384d682f743c40bd82870512002c2e881c68ac7021402e8028825704ac1a145579b4a368c2c2454d98ae31542c2454b9a5634a2132c62b04c9127624e93788a7314e437686f920f914e683986e120e914be7d986db1f6d119e2b080bf08ce4f2c90041a98352387228ec17504150d86554836103663ba207dc0fb04b1145e1d482548a2b18ac318825486c306e455440ab815610f207dc2df04ad03de07b84f901f610f402f845e865714e41959088842f1f1c1b081d880eb3f2c79c82171ef100c61f48144804f01d401386f30061103e894876b058d074620781d10725089e21e80f10155001e0a180068203089c080421d843a0402288ccf90201005e00b8100827f04fc080406f80de0402284d25f02010ece1d981008a074cc408041d383a60402218c4310201042e085810089ef2cec080435f86be04021f8c3f102010f861f0810089e74ab408043fb87f60402274cd7b02010e561ca810089b71a2408044cfa53204021b3c3670201132e349810083d307a408041f183e204020fcc1f9020107be0f78100812f025c08041eb83d604020f0c1e1020107960f28100839f073c08041cd839a0402262c68f020109ce139810089831a64080417982f204020e5c1cb020107460e88100844f1f0c3f38226825b04b408044bd800a2fba113c6a3044d126e0a181388933048c85883610f8e0d0492e8751055e33da24bc5970fe91226142817688ff0d94826447d826a11f2132c67706c5077613281dc825b0994096413f84ca04fa037c26500dd089e1328226815f0994057447b84ca) (ReplayFast.packedGroup 6 0x3eb2102c1431c5d07fe0a1900083f7050c74441d9828641020e0c143209106e68b4938d003a10f2012c0250c45067e0a181d882cf49ac0b683e70705054686e88a4822b1c6411d86d28227448c1be4103820608e493540dd807e054206ac0c51d29033e1be8826818f050c9518fc1032a3c3a033c14302cd00d60028824805b050c0338fc310aa050c01a904b018e019c01681ff14c6092464f83d2805b050c06380352096033c23f806714c63d6c04281fb094a0bdc01682891c9218cc0ce402d8286031c01a904b00ce3f0c0168220819f050c0338fc310aa050c06380671f860bdc01a904b094a033c142839b01a209444638e48819f050c0638035209612940338fc3010a4b9c11040c782860814033c0050286019c7ad80352096031c72480cf207a03347538053047a49d406a87191a8a277c23f40d58286019c7ad80352096031c72480cf207a0334753823d0501033e0a181f103823c42063c143006a412c06980c5207a48347534067828600d4825898b1c92031c5318066818f050c01a904b13160bc47244067818a3a9a01ac03503e2050c0338ea71f86031c0a180351f86019c753811500f23d6c0d0904308a2033a033c143006a019c724814301aa07c47e140d58286010c0dc819f20863d6c02e8c971ce20f9a033c0dd006b050c7888067006a03547248053028635f46bf8cbb2086066c0d881131eb503560a181b30356066406a422181a239220a0c08d02820cd417042058c0240f206acfc3208643ac7ad40358286019c01a938d1c9100d60a18f11006a050c0d99042806b050c06a8fc300ce3c44875803481ab050c06a40c7818e3922089c5fb200d033e067903c80cf050c03388551f85019e0a18f111afa35fc0338e49022640f40e08f5b040a17ec82181b1200d07060a1819b0382410a089c1431d4e07947c78dc1110e2284110866900ce392424a909d2086044c36c82730d764d7c3148f5a8227050c0338e4903ca3e3c7538dc1110e228484e90431102409c00280391e220a0433e86e9209a044c6cc844b07de40da089c1430d6a35f46bf8f5b04ba065c803811325da162497a88f28cfb050c753849503ca3e3c6e088871142088433486bb0c5247bc7ad406780ce050c75380c51c9119d630783088b5343fc78085a9198919ce3a883ec860b04bc182465397ae057452143c1828600145974211828608441e045478286151a2e8c14312490b460a1821082b3246445c815305a205620bec1ab02fa3b520ddc1bb0ca50d861b085d08cc33bec7a3819b201d194e95986532012377a329c1b312c518d61f48cbe833b00e4042819c8c6749ac973402596421bf401246238c4641ec83c86e11fc118b68c18a468903120424e462393763f9c36d86f31fd118662ef85ed0d520bda305d05d076e41022d4c5252399094e0a1859704a5109e2d4912b08c2232a1c6c60f0719088e1118e5320a610a482b42238446394421590548447109c11146079ade369c69786db1a6d180e3af876f06c5180606b8fc28bff17fc7078ae88bff055c53545f58e3a23d22f9c05d198517be78088ab21f517760348a048b97304c2e586f30dc241822e5c5cb20bd128e2d784a28bab03cc58741bba56606c40dd45d19c6e338c6ef45cb8dce418a2e4c47b0879171e0cc8e3a8b83184488f45898e561eb432f4479908e03621fbc3e907ed0f8e1f18102878b11e47f38fe90dbe3f6a14cc3ad078904063f781010fe10a4e33687cc803f1b6414c82930532007c0ad8099177d007e0ad86d9256a0a643fc917917761fe49478bcf07fe16648a5852708d645e48e493b30db2053c03584ef15aa0a1400f90d101d2129461586e31cbd0a6636c87f90f0e0a6440492b50b2e162432085c11775162604c878718b620242e38bd30db24ad43fc8a4722f216245dd874d27d9171e36c8787270e4ad22c4c8090db21e1c95a87f9148e050c14c917924162eec074806b18550dee105817506f616222dbcf951c0e10a47cb45799b1a365436d8d9085ef05ac0b781fe85a70bdc1694557815e3fec014418f831e11ea2a3c8150fdd14ae036806914a910b6057854687f304741fc43d18fc61f321b2c3b906c90f16157812f067d0eee3ff80a8876b0dd43da4357834e3b421a1c48706ad0be617c8f2d0332383217cc1b3033637b217bc2f71ec6066472a42f7836615e2169cf191db2069c6f142b380f22a24000428d9e4e3b840d38dea837706940dd8dd88513069c82142619dd2445c798424d9c2a23847d6421f892e07ae33b866b03fd04e608e85a5073604e20e2c093012e104a0dad38d08790676029802882f715f416d837282bf087c216410f82861fd2050c80b1859011e02384f901323c02023c57d0af6050c15982b705860aac00281f10142011c0f5810f1a46346c69d81e901ce0d0c1918ba106960c040bd8896821f050c15982b705860aac0f880a1008e07ac33f817902d615f427e856b02be06dc0da819d076a155c3188363021e4ddc0e281cf0519043e0878c78838b18c40e29377049a0bda0afc09902860acc15b82c3055607c4050804703d607a40738005036e06d41e88bc104c2057c6a38d4b18b211bc2288d4884c335cc1698c6508de11446ba41eb9aaa347c6b58d410fb2057c0f480e682bf00142be857b037e0c8c1a18ba10696098498b88968143))))) (q (q (q (ReplayFast.packedGroup 6 0x91a064c00501911cf6002901e8cf3001433c43db800a0f6a39bc00511751c8600291e08c5b0014316438b800a0e2a1c0c00507011c760028c5a8e1f00149cf470b800a20b2367c0050d9d0fb600283ec866300141984703800a2682380c00513351bfe00289968503001414046fd800a253a37dc00517011be60028aca8def00145df46eb800a2ef2373c00513211b160028bc68d4b00145e4465d800a28ea317c0051599184e0028bd28bbb001451e45c3800a2f8a2dac0051781162e0028a388b070014521456f800a29122b2c005147d15060028a468a7f00144134525800a20a2291c0051055147600289a48a2f00145f343ab800a0eaa1d3c005074d14560028b4a8a1300145a144f5800a280226cc00515a9135e0028ad089a3001456944af800a2b3a256c005156d119e0028a9e88cb001456b4433800a2b6220fc00513ad0eb600283ac874b00141d243a9800a0ea220ec00517c90dee0028bdc86d300145eb42c9800a2d320f0c00517c104ae0028bda820b00145d140ed800a008403984e302561cd436286c10d9204140b5809901da105c2ac91a908aa3c0430f83630f920a5c1d686e681db00140e984e3013201e40768c5a82570414271827302560784002808f02460fb215bc815236504ae2bf87cb095a10749044105820a138c2c587190b850416010807309c61cd4364917f0132342c87f81d309c602642d9808f00f20ee2010c4e322fe342c01086130cba1d2431784b08043138c26b84e3004201cc04c8043240643dc0428737007e119c9d6857f0b0200143fc803f02d6138c8bf8d0b06d2008404c85b30db216fc24d852507da0adc15583ab06f614ac23a84d91c610086002861302d6138c2d682730d9202d4021842d003613fc0108465076243a420b8559279642a4219857f025636ac28b4021816a1b2413984e322fe05ac010836904ad00860398273016a1b24271816b008610b439b881522fe02dc0fb8005023e008400d861302d61974733833d0a2a15a408282c9052a0ea2039c56500e50ee6002809b07560ee4111407389c601cc9d943b986f60ee428e408d811a12ba095c297025501ce039870b0e4a138c248841f010a134429184ab0ada160424d856900ba23d2219c06f086614ea268c16d11e9107e271870b007901ce2718039083e1c2c03984c10132138c0fb8d2c883f1304268407380e6466c20f84b089a3138c49f80991a5a01e221fc005169a2dd43ff8b72881f1dcc58143f78aba324a1bfc00506fe2f921e1c53f22bd0e7e22c81d2867f1fe400b83190db90a3e00280170da61502094c129073e0a3c19f43699ab2399c318861306c50d3e72a867d0642383219bc09305e5074e1e183f683a31a0c0164189816210f2085c77f051e0c542078123093603c40208093062a0a3c3bf81230712042c23a818906d1042e0e8828f062a0cdc1a7810b03a507460e887ec84f31da428d827887ef00145dd43e387421b341d081230a120a5404b809307ed0e2604b85b4870f06841c141ad818e188c0d686b28637001418d4365824634f21aac3e301550cb60368560829b04740a6424384861652112c12306d1087600285990715079e27e85e306aa23d208bc093016e025c21e401781320b4400b4101808210f200bc01700eb001421f4017800a01d400b92b5132e15bc3fc811d0b4a126c02085b10aba040404987650ece1d646cb83e9087a04b408b8c870c9e36a203ac005071228fa00bc005256a1fe42b79223000a4ad42b787f90dd6087402784f500ea227c3188005256a1fe43b486eb03ce0c548a9801727ca0aac09e41e7800a01e443e81e709a20e9c13182251f960d945444075800a13d4027821d0ade1fe495a8769186e1f0c375832d23162bdc0f384d1074e098c03a8005074e01e4267863727362b740a58b19070d079e002807903cd0ace26d8910843b00142b787f9256a1da410e41e783ce0acc0008a81101a17722b7c0050d49050e2b785830935023604693ac8137050c04d460b8286182a30cc1430c310d960a183648dd7050c65442f782860bda1e9c14307a5087e0a1821e849b050c12641018286040209cc143027107ae0a181ea8533050c14c4229828608a22b0c1430ac10bce0a182f28257050c0954277828609da374c14324b913de0a184f6802f050c00b431382860c4a1ebc14307ad09e60a182788a23050c288412d828604b2241c143090514260a1850887bb050c1ee43c982860f2217dc14305f5042e0a1810a8dcf050c8a046e5828637e2371c14318951b760a18a8a8daf050c75f46d18286423a279c14309e51b3e0a192268d9b050c8d846bf828635921dec1430779125e0a184968d73050c93e46b5828647e21b4c14306d11ace0a18ed68d63050c66d46af828635e2356c1431eb11aae0a18f0e8d4f050c7a946a382864092350c1431c851a7e0a18ea28d3b050c81f469b82863f1234cc1431c951a5e0a18ea88d2b050c65a469382863b8a348c1431a451a3e0a18c648d1b050c6aa434182860d0219fc143067d1a260a18e408cff050c81d467d8286391a334c1431f8118ce0a190048c47050c799460182863efa2fdc1431e1916260a18e44892b050c7a1447f82863d121c1c1431be50cee0a18e14866b050c75242f1828639f2144c143067509460a18f2a8493050c6e242218286) (ReplayFast.packedGroup 6 0xa0408180aa809b1cf4268404780ce00b400e88110f0e0044540826d049e1eb4126863101320134023841f0e421a0c123404d82aa2a0402389e70d064a2a023c093012e14e4842843c803b3fcc0088067005a011c0ae8a8104da0072023cff30022019c01684bd0cf2007612787ad049a18c400e8c97031a003c00c8188803b3fcc0e390f9052d00460fd8039271a45a4008807900ae06e47f985ad0ab2007402681f1008e0adc30681b70f3e0882026c2290f3e183435786b103361a5200ec079007200440dc8ff30ab216642df84450b5a45a402b8055009a00749c6806703f600b415980c704520a040f2831b04020b3c08982bb0546467c36b857d02f600d4891808d07d6198c0b283350d5a0cbc97b86aa82cb17e4128819b02ca0bc2128c6b3092a09441c786a682cb189c0cd81810d2621d41528164822715642cc85bf088a16b402a801d0c4200d4186857b02250ace8b48057271a019c0fd81f1056604bc15b81b704420ae48ab8034856f19a40658334836f06dc0d28622844318cc11081a108fd0ace01c801103723fcc2d680790ab2011c455859922d2015400e806709360b0c0bc8035061a044c04841fb83f601e2155c8ab03ee46fa126c24d21ee120a14bc2fb22de0a02127c26d05560bec33486db052e093c34d42ab850207c41e98235046e0a6436d8699018a1a5a14cc67d018a0cd214bc6f30676069c311406780ce07e417d81f9092245a403c8057018e07ee2288453035b004401c81b911b63fca063c0c7035a1ab2033c1f9010a07ec248938d0792019c02e8c97069218c46db81c7113e33fc59b90f284ff1804069833a83ff035c068858883f707ec39281ff01ae034c9c6833a83ff07ec39287230c0203449c6858883f71c9439181fb01ae032c34f41fb8c0203340fd40c98a4a417204dc4590136074a05dc69d078e4052057c1f70bdd024604980af05ae16646458091050a122424d83a9023e025c05d83e725ce0c6c10a8e311e8e03447d781f1237102ee14283a909120b5c05d831b042a082205dc5990936047c2ac85bf05ae114405d83f50712015c10a8e9b01963ebc0f8866081230b5c05d8215012102ee16b831a8123024405787cf019207c40fc81ff055e20fc05d80e71a8232c43468d5b0646371c1f740bba2f202bc06481f103f207fc3f18091025e01042cc85591916024c16b85ad010e17842f687850ad209fc05d82db075205dc104ce9b018a38c20ffc4730f860c32064c091025e322c8bc8093015e16642d680c90b2a07743f491d5058d032616180c883bb165417982088193010407880930a3640448da80910ab245e405782d7055605e424885ef019206e418683e903ba116a064c7f90b660ea40bb8f85077a07fc7f680c90646053c256427f812604e421e83a704720cdc2ca82098fca1612048c0af2406079457b812f008245e416b80f101221f143e183d10672063e18d82c68123322c04882d70b3212e42e88771233e13f410a82b30b46347c0ca8cd6815f0b5c2cc85ad02460b343e390b1008202bc6458093031e13a437286e9075a07bc0f284b90c6a0d6c463919f042a08220c7c09321621f1c09187cf055e33dc265849124f2021c68787f7054208541dc85a30d1a35ac6ad8609006e09fa057c093216216640c780af056e0c1427482af19ee49e414c829700790c161d68498852f1f1c16681cb056213a4365823b06be0a5c1b34299812642c40208123093a0a6467b81ef03f21b9410b80e1075a095c14b8ca3099d0ade2cc90b1031e02bc21187c7059a048c2d6847d060a14a427e84ef053212cc67b83670d9619ca057c42300821f1c16681230b321b3c07082af19ee07bc0fc8491042e0eb405784ef066e0c120c7c423012642c402087c7059a16b431a82b709de127c0c742b78b32024c85887c702460c1415b927901220ebc1ad42b781260b3415b90b08533024c09185a5093601043e382cd055e13a4209829887731f1c26581ef03f2021c37282a1225a1a321d7c2af0dc90ade02084128217156c2cc810a85530c546a94219874214e2103c41703a5071e67f8ff282b34dd40e940ed8ab2074a061d2e903a502d6035858a811b0b8c3cf831a80e70864061405ba026065c7b54021804245cc0e94021884201e401081c700e6074c653805b0c8e107202dc05b00e600840e384e30132074c2a0806b098e399202dc05b09c61c449d94073a4e6138c04c84170ab246f480b405b994e16649398021016a071c03984e3013200fc046857f056e016c8668731275214ac9e48561040d016e010803f194e071c04c85b30ff20482010c4e303ee138c04c80212392011420b86508043008403985950552206c3958719202e074c01080730b2a09cc27180990b66024c01f9291077215fc2c083ec804316640b5807309c602642d685b322fe0084076815903e21cd401f86c1094e12a4661883d00b6174c2d481d30772048c0bc83ae82b309cc7f240ed807e03b2002c00502b1194e00286528407001410140cf800a033a339c0050ce5169e00285a6803f001400f4299800a0a62183c005060d028600280a0898f00142634215800a0852103c005040d0cf6002833c8e7f00146b64489800a1222195c005065505d60028174841700141054531800a14c20bbc00502ed1af600286bc824300140904247800a)) (q (ReplayFast.packedGroup 6 0xaa610384b0849f074c6a6824e83c32a040ad81e0852f156c16b859905b20a0417b421984320e8436642958ff203b48eb41798b22246a0b9c17902e505061228140812317b4048428d81260e62143c5870785087601f821c82f701140bd427f8e860e3213ec77f055109de18c854684e310842af42618842104212cc4210819095e210865e83a711740e9425188aa074a127c45703a5093627081d28497110c0e94249888a074a123c44703a508a621c81d2844b10dc0e94223886a074a110c65503a5082e32681d283ff10240e941fd8c9e074a0fdc44b03a507ae22081d2839f113c0e941c78892074a0e1c55503a506f620d81d2837310640e941b78aba074a0d1c201072105f60be8e6c826f0a3409b81b3057d065e13e81971bd2068c7814197832e171a0d7c4eb03a506b627281d28357160424d41a99f6a14bc37086f3203501e603c8445089206b20d3c5e30ec209da0d0ce0b084a10ac704419d9e0226544d94195890a2caa0bed06f0852419a0bdc487220505e60bc8edb1e42068c3d68efc82f306bc0cc8f6d0f5a3d220a9c4df03a5051e0e780048273053c0ad84d90df2119431791f7095d04b600b852300ed03567fb8e2b08523fe205cc5450666141a05ac0b501a2031474940b59b9e032c71140a181a2035200bc0a1016a09c400b40a1816a005c3fc80a10b4a140a050c2d10a3a02d419f85a5093603a432980170ff20c648d980990e3a1f0c3e280b90762074c2078f6f014102e63fc80b5002e0c64581833f0b4a024c8d987c3028e04b41f08ff30b4a126c1578139074e1e0c24d804107d202e48cf8474828f02d400b87f9080104c626c81530b0503860ae86fc8173051424d805d010a15a205ac0b501710326049845e81730b4409540b582ba18b2048c5e9098a0f82027c17909821652002c5e1009e00140b481eb000a024412a83a90192051c2f085ed0bd216541f881eb009e02e43368c8f071213fc33780050996024421880b50b0a166400b80b7069a13c47ed8f21032a3db2064c5ed03d6013c05c85950cda323c1c484ff0cde001426580910bc217a41f88431016a16142cc8524816b16c42d68831066245c400b856307520322027c5ed0bc217a42ca843107e2132c2ec80b5025e04d40a3804f09fe04c42d88834809f03840a385ed0bc217a42ca8431012e024c1f8866f03d6155c1f3834d09e2013a070c1470b2a19bc33680b50bda02440028097012607ac2d6847d09fe02ac0704147812200142f68097012607ac12c843d075102d62f685e10bd2165421883f10cde07ac05a8599028e366c2b1800109da03447464147816a05ec2f085ed0bd216541f885990ae2025c049843107d202dc0a3834d09e2092c027417b816a16647f94131803613fc97e85af106902d624d811f023a025c048800503d602d4070c3e70752095205cc039191e0dca05ac091000a07ac1d48258812302642ca85d90bc217b411284cb0cde07ac2f483f1012602442cc8525052a005c04b83890aae323c278834d1cda005c278834d01a23f6a048c097012617842f685e90b2a0fc409180990bb2089418e866d0cde07ac33182011ffe148415780e10712155c48e937d191e11f43fb852901ce070c4408883204e226c04884f109de45e400a8347017202d40688caa81730f2c2a640b587de06ac2a540918a4235440e98be900da0002002c09903d6024c04b817b0bda0014738819c800b05f42ca80970262132c2f6866d0cde07ac67f8005071210b41f3805f009e2fa41a685590555013e00080d11de2066479c40058036047c97e85af050e472c05c80170a4a02440e9804f21fa3f6c73683cb000a02d20c6c09701260b92098c17d02620626136826b03c105f62628594826316540f585ed1062024c04b806f05ca04c46479168826317842ec88f50262196c3bf843b19a648e462a417b85ca095a0b2c3610b422aa40d48de682c705f4130413d831a0b7c0de411384460e7a06ec0dd02ea082a06ec1fd041503365ad81d28117022c24040c788b6074a048c525000d01ee27381d280cf0c6c23940578ab604f410a405583ba20d2026c52707264c4200ac011012e024c00a8079037245cc7f940158022019c0498097002a1cbc139872b03e20f5c1e9804d0b12033412483e70be64e6c16f926a809b034c2fd81b30cfd005600a81ff04fd005617d82f70e520054068867d009a3fcc1f4908907ba06840b18382809b034406e805d070d005617b833b002a13ac29540158cd20cec17d8ff307d242241ee81a702c6188a008c099002a004401a401d9502162c341856e8023004400a801d0e1e019c026805702b60554540826f00f627a414280410cbe15647378093012201541f48cff077e1a448a8849680f7005429140578a82078400a8011003a057403487f904da0cec04b809300aa0482026c05700ce00b4008804d02ba053c00a801d049e01a425e84d106f61a3c33e82850a720c3c2988041040a174c2ac833d0636023403d91a507f249d202bc01100ce00b40ad804d849e2a0200ec16d02d624bc1e940158022019c016801d0bbe005428980992206011c16b87690a361eb43d792df0135011e023815b1502254c3418960808f1c0437386830e0500760088067003a2044023815b029e01a404c802d012e024c026828500aa0cec11383da80ab) (q (ReplayFast.packedGroup 6 0x8471f872f0231008606b8e39022a377c30282050cce06fc04880170dde1f5c0f0868504e61c6c01088ff007e43c405f8094810705c406b8e391c6600dc2378e350116024439681e10106253413f81d70476021a041c7a30312326c38540379c66035c08a8e3902a2377c01b8605040a199c048825f18c2389c191868107de4d74433886d10de134c878889b124e04cc989834b080a020404f80830fa20c4442480d882a304546ef8e33006e035c71c8605040a199c04582af0d020fbc6e986d910de054449387d7080a38fc280811903131e8c6df41199c6e02440f082810db638ec11b81ba822b07c404840d783f20242043c1bf040a021c718408b812207e404881f11c72035c71b8ddf01ca380c04c818902321b6436d86f11c7638d4045819f0ed204520cfcc6318be123c08241158122318c1028c5f063a0c841918e311c4e0454291823b074e12842dd82ea8233035c71b85f90f9e02440f0909f0e5e240c08c9027107e22946e9418981ca380c6ef80d71c6e38e42fc87cf040a38fc00b86ef0b2e427c92a8903020a409c19188a5020e389a072c1e50121035e06b80171c7e1e8c04880171c7e1cac29140d781ca035a083c2af1ba5035e71f80d703120782072c0e5020e035c2cb85b318c6317c3fc87a30fc6095c7378153035a024c2348585023a0482072c0d701ca067c3d18256833f08141e78e3e81cb035c0f080e51c7e062613c801e81cb024406b8281020e092c71982050f461fa40728e390c620edc6f88e31045a08e48828e031b860db46ef414983ca380a083c0d703c2165c71a84d305bd035e048872b0e5a0e72048c2051c2602440a48e3b01ae38d40c482f71c721b840f08729020e38fc00b83cd0fae067c35a82530c96008404c803f04c609ae32e814f0c5d098e20a824f0b16160c20f912111664422127c14f0865062606b8e350122384c38f818881af035c70940918122384c06b8e34823338d471b8e33084a0e7a048c165092205940b58e371c26081462e8e390de60784131826b12aa093c0d780990042191c152861d058602443eb87d10fb638fc40d85b90d8a1bdc24d84150196046421340918122206c40a85c281231ccc31b83b30a2a170c04883b4854b081471e82770fb2170c40d87b4849f384c1358e390de6078410280171c7e1c5c71d824f0eae189471c85f90de608143e787d91c7a0a943c3864911f243c415982ad1c4d0ace10285eb03d2380a152c0170a7e38fa127ce391c261bcc0f080171c7e1c5c71d86650c4a098c2fc809925f6124c35d890b11ca1a1471c82050fb238f415282ad03d2389c2f58e02833f00fc39f4135840a377c701862b0292093c33a8135033e075c6e18201047638c419091e31102409c1f785731c6504d609a814885070814438889503f238e43ec89cc849f380c0a482051c4e0c8c08282890476075e0a487150501067e90681499c26052438981888293384c0c48e351c2618ac10287090e220bdc71c8e3f002e1f5c1e6893f013246ec719846f0b6a1ad41d941359c6a43dc38a81e1099a38f40fc8e390dea38fc10287d91bbe075c70189cd08c6080415941078e5206bc00b8e3e813706bc0f040959b86380c6e08e3a810f067c17840478d1210a435140238506008c8448107021214b4293811d0b6203a41ac8105010e00848eb80950a7201040a4913502a6127c25285df0bda02dc9cb847d01f2011c3f28c94808f14e40b885e70bbe1fe40f081050d7e011c16b87e3255e146c17f809b00d6255c4a9851912bd026e082834f0db619041bf8e56810f005c0438023211214dc08e80f90736052405b813505ee0a04395809a808f0264023409b8bbe05c4397871909ba48ec04d4135873603d40b3811d0292005c04381350bda05ac2ef938d013207e42fa86a8826b03e43fb839b02e204740a48017010e008c844852d0b620c643f287e908fa146c291858f0f5a026e9c6809a810f0cf41cd406783421b8a011c023050602648448107021214dc2968527023a16c4020839b026a05240b8816b0bda17c4366927501f2021c08281f904e61afc9c68047049e0b5c8eb87e300cd093e278835b00da093a011c28301324224083852d023a16c4020839b026a05240b3802302d617b42f886cd017a021c12a831f06261f3218fc5e721850a0e8448107050649820d0c33f05b1044e37e816112b5026e1cf811301360c8418f81a11ef90d7e28d87a303750d6e1a684f1000105060a0839e867f0cfc2f2433d82e205bc36681050dc60cf419fc321063e3e0219ec17102de1b3408285e50dc50986076855304c10cee75a8eb10db63aca19cc3a507021b542e54337925207820bcc74f0ff61a0c0bc8912866b26bc082430f90360c3a199c215063605dc1d4900c866300840f041a78b2e0c640d3840107c10cbe1df8104861f09cc2ad81af04421cec39c866b0d8e0dd43d98d81061e102a122c65d0d6e13d20bec1b903a50506269817c827f09142ce810f0ebe180c09f867b02820eaa012c0250e660782187c61704a10c16246859485e30c8408241938c0a1f645ec819285cb166416fc0ed0b7d009e013873503c10b66144810485a300848d28cff0212128c1408c54835715b40d540c3835e030a15fc25100f2074a082c10502b628d215bc5c50b7e165c01a42b38e560a02155c0990bf9) (ReplayFast.packedGroup 6 0x1af40508049015e0a147ff80bf01ba029a057c599107e008c27980bf00fe029e75780c51cad02862cc84f90af60e5a024c087005e06bc0a986d303d616648a5809303c206b42d6824900660a0413682f705e6165471084f3091e077c062861b0fc602042f0813f1d21007604f808703d600bc2cc914b0126054c0d781ad0b5a092c1118033003a0a1401180490da600d414b83e9014214ec1958fb905021652050c1e10502181a00ec09f002a021c0178153035e06b405f81e10da6012c050814f222600741228eb8813f005404381eb005e16648a58093035e07840a981ad0b5a16cc0199279013e3b1c0fc806700aa04bc84187e9023a012c050851307bd028623386f90b3618ba02ac4f903ba451200ac08703d600bc2cc914b0126054c0d781ad0b5a0924019801524f2027c0fc8054813f048c3fb84f9091e451202ac617020a3b1c03384f900aa047409780bf21060bec3f483450095005604381eb005e16648a58093035e07840a981ad0b5a092c1118033013e165400a86d30c0e0f1c1db81a90b9607247dc8339023a0b8204fc087005e06bc1404095868a074203fc3770a220372039d2450595019e3fb8594805f005c043824b049200cc03388f5026e0f4c3978281005e08c411d807b05a60c8408282170a4900be043824b049200cc03388f5002e04dc397828107a600bc039822f04720b4c03d8321020a1ae47ff407b85f2376c1ab8ee680e7021c12582490066019c017822311ea005c09b872f00e5019e0338033010e07ac12482230496005c0508237046a09cc0178073813213c40d584b280cf021c12582490066032c019808703d60924111824b00e609342bb816503aa019c18d851302f61fdc1ae804e80cf00cc04381eb0492088c125802f00cd01ce01980870492092c0178017044607ac0f0826d017201cc0338ef680e700cc04381eb0446092412581e104da02e4017801700e6019c71240738066021c0f582490446092c01781e104da02e400b81b31fc2019e2bb816503aa025418d87a50f3e0b2c29d81e701c60a6c03083e3021900be043824b044609240f58033015e01cc0f0826d005e0a040b2857701720252017c073015e005c043824b04460924019807b046a08dc1158233013220fc27884b30afe0ac40fc85d1020a149401782a100cd01ee03980af0092005c043824b049200cc24381650aee024c41f807b02da012404381eb26fa06342b4819506360184053407b80fe03c41f34073815e012400b80870496088c12481eb006601ec41f809f04e605941e4807301f20652039c27302da1654120820d016a01cc0af818d0635027e04f872f02ca15dc04a80cb87ca02e66978cab03663152053c79f014d02be04c8087049600cc00b8249026e1a2c47a872f037607e407c80490576148c3cf80a701fa0bfc07484b507fa48ec04985df07d2004c2ff82870b1a02bc4f081550ac902be03480b8814f021c11181eb0a762a3c2b5810f0a490286140872f013f00bc05380951b5e12dc63e409583aa2852043c08b0b3e346404f808701324bec0508033012602542ec85df0982125c02286c903e6160408f8556813f022c04f80a10516167c06581050e5e021c00b80af04e600cc02283430126025403385db01f20cf4109849b06ca037417a8f1b1ed2066472c40cb9a3a022a057c08701421cbc3968273002e00cc04a85d70c3604f414581368153048c08e83aa8143021c04c8328813f186c04ac0450555022e022809904b1021e243804504b217f430d888a8107495436e82e080ff02841a840738b9a01cc06580d10fb2372a039c20f0fb2012e054873e806f368469f86ed1b7500ce04c811101323c0430f804b0bfa070c0ce898d006600dc0d78035229500de057803381323c0430f804b1fe6047407c898d093500863dc82250a75002e205853e800702440f88091000607e471c400381ca380c048802104e61b64102800b1c7a377c30487d90cce427c0c988ff08c6000c8789313063a0c8471880331be206ec10d87151c7500ce16382e9027a178c2394021812205240f080d71c72008471d86df1c6a1b6c71b800b1c7a08143ec8ddf0122097c62e8c610ae638cc1f7886710da0a0c878889b08e211b46e0834b01b20c9c192884b0acd008604880211c6208ec140402181ae38e40488281001638f410287d9012208c411e8e031b860c845d3931a803709cc0f0400b80160394701400b81ae38e404581bf0cce04546ef86050042186c0058881110e409c44a88a51ba6143441f817b08d638d43438ecb0dea1bc471d8e3f1c6e1e8c2d58134801700dc08a80d71c7206fc019886d0016027403f8073263602549898df11c620af418e82e900360abc185403381ae38e408a8ddf114a041a005c1151b8602143a28171004201146ef820518c6317c428800b063a0c841578e311ba600cc04085010a1603bc06d829b0052017c1754081808a186c04c91028017035c71c93130006002c44d8851040a0d1c0ad80eb020d00de01080d71c7204546ef8605040a389c19193130006450c436885111360d1c0ad92e31ba6026441f402181ae04546ef8e39040a024412f8c5d18c238cc01b846f08e211b40108e2706460fbc433886d21e2226c09993130696020404f87d111be11e2010c0d71c7238cc01b846f1c6a045404880831c6e)))) (q (q (ReplayFast.packedGroup 6 0x14019800d1cfe012478e864309b2028c3624037801208b4010800b040200140198037001a3c7c73f8edb1dca18a40288dc11102214c0c082cf06020c6c77e404984ae07ec276400d8042002c0048273000a003412b81fb000206642768e82801b00cc00280090016008411685ad04e6078400680490c8a06c40cd80ed045233847a481c9063501260058005004208048368f6b1d62016c7cf862900a23704440885303020b3c18d40378066001400480450016008401585ad04e60784017c55b02e60004017803700e2012402a805b1b3a013202ac1b1033633847a4804d8f3e0b6a024cf1d197a3b6c0d282db011a3bf201bc1fb25861e7402c9396805f24fc7908f6d20ea16f4961819b02360ad4835402b8ff24a5c139801f03c1008600482730041002e0048235000a09cc0f0800b09a60aa4008802183c2134c00ac00505c9004604c834c801747bc00481f9045608cc13981e1000a002c08280210c2218c41a98005001209cc0f08233045607e400581050042091c11a804500220052010c6d120b20c847d08f9f0db63e8a00ac005008a0024139816d046608ac0fc800b020a012400a80210a4a0264958837d22061d9c0874021802e14f40034015802e078432c85230a7a1b42008c16d030e06140178527036e0dac199400b81320024002800100da08cc0b680450016440c0e1802f0029002e0048235000a07e413981e10c2213b419d4009808a01e400280110042002c0138033028e059447a816d0fee07bc4c1863b00120d8c07d875b0baa0f9a010c0050016009c010802b0c76260c0058021005624740c38037272e071a01bc0050016004401085e3006600ac0c280370c72061c31d85e70a760e2406f80e306360b1201bc03309fe13e426d8066805700cc4a8802b0f060c6a015c005004e004431e81b9091a17f2010c00b006600844a8831b0066002c01088f5000a00440a3802b09fa00cc005895111ea4d4c0028027002212343fb81ef0bfa09540e18229039100ae1b1938d16590086002800b004e0044019814702da0d8c01085350f0205a44c14021806600140058021123a0784008814702da0d8c27e802700560984985801f00ee00d41be87e900f21d2c16e8164805704b40f04021800a002c01382750022440c39c831903ee14fa005c005002200cc0a3802b002e01140108099257a440c2fe84f9006e002c0b6836300aa01842998403009a363c0e683490b29018627c891d00f901561f987470e82063a005c225048e005c01981472702096c16a82f70b2a0d8c06781cd00aa14ec00587412562043a02ac393042a0c6c001c163000500de0228005002202642fe92bd004200ac00b80330c62082c291825a80430264022800500220fdc01580170066051c95e91030bfa13e40fe822100aa05b420583630eb600840f087ad080600dc2e0402182da00cc14880210126013202ac045000a00442fe8221220613e495e83f70056005c019938104b607b43ce87a306be4f940108b0f01be10b41a6402b808a001400882ab000a004401581f7220500ae112802b0ab600cc0a380050022015420585ad03fa0d8c27e853b061e07840fd83050b7a07340e587ad08be01341c9819727ca0ea40bb86ed1c2d00ae04c802b000a0044030820b008a17f2030c00504ae091c15b402b800a00440158247008a012602485be80ab05c42f3816f05ee019c49f827b089901262458593220500be318817c802b0dbc15840118c2e18440134005800a0054043824b049200cc008802f020a015447a823b0091015611b8242809323d41e982d304620c8403d402f8022021c01780550b72001400a824b049200cc0e58595046e08ec03081ba8023021c00a820104960924019801111ea0f4c59e804905a608b403d8065063a0e841ea888311360d1c037c15b02aa27a2032c033000a021c1258249002223d400a804905a6011411c802f00aa0f4c0d6822303d60414032834502b601bc29684f90af615f40a28d97061a012a037c3d3020a0d140dd808d0b5a072418d88110752258406440658066021c125824900220124169804500aa06ec046802f0b5a088c0f580650392147406483a880cb00cc04382490496004447a801500920b4c11c82230a5a13fc27c806502f6177c1c44049810e0924125802f00aa00cc0088377037616e400a80490396018614482a11ffd01261e988f5020a0c840f2807a802300bc0028015010e06bc0f085ad0496088c12481eb006600442ca860702ca072c11f820d03aa05dc2e54011805e01540028015010e06bc0f0824b046608ac024857b0afa15e40738341020a0c840084049805e015400a8233006601140b38235010e16b41258223049207ac03792d10412075418d87a50f3e14ec030804900e501be00a804500de08cc0b3818d0a2205da037c02f00aa00541198033045601140b38087035e16b41258223049207ac01a806f02ee0a24024853b0f3e0284053c24f0a8102861db83d680df05b4043802f0b5a088c0f5877f00de14ea04fd25b02090156043802f03d6475a002c087005e06b42cc8617002a054c0d785ad03d600cc3fb81ef03f2024c947800500aa2a440979082809301841778db8802b021c0178599002a07ac25f401da4b60eaa00ac02f0b32021c0d781e102a606b412480330126005404f801d0da6) (ReplayFast.packedGroup 6 0x1410380cc800748940014095812a000a088c3c50005043e0bc8002820b47d400140998132041400140fd8006026407e40ef80060264077410d8132431207dc141000503ae07580028027026400940e381c6000a06bc0030132035a069c0d3000503ce0928002803f007c00140d98322000a06ac0990cad034617e8002819f1af400140c581320482046c08d0005030e526800281831c140014087810e000a03ec07d000502fe04c871c80f7000c04c807a80f3026403c800280e7000c04c8072816f026417340678132019c00140b581322862032c09900ca000a057c00301320bb2030c09900c2000a04fc59b0005026e04c8d5e812312ec001405980b2000a045c7e10005020e6158002809b0134001407f8c86000a03bc26d000501c6137800280db1a0c00140638132449400140578992000a028c4cd0005013e3208002808f200c00140458d6e000a01fc267000500f6134800280230044001400d801a000a005c00b000500de3838002806b2024001403383862ec2015c0f30b91007604c91ec800700740ae802b000604aa017c15d021500ae0ad801c804b0a2c0e1401d8a8205840018a7a803705544f040038132000c2d9803f0b32006c02886570132166400d8051007e16cc00183df0b32006c028803f02b613642a8802b004a166400d8051007e03b42a9801c8057166400d85be804b00fc1988ae7029e02642cc801b00a200fc19885b30006277452b80c114c9006e012803f13d2056c00d402582aa006e04c803f040600fc198826b0056026404d8025203200fc93b84670036107c0358003008a144c25782c107fe389427d8fd28057026c0129019007e107c2a7801d0aa601ac19b84650b2241942034025919222dc04d8415007e009420f854f00d60a7c2179065095d009604c803f0006053c06881da803b026437c84af0b1a0ffc15385050e9a036439b40038ff2005c2cc80c3007e0cc49d9928f0bee022c0128003007a00dc00d80bf051600bc14c807f003a011a001c025012e005c2cc80930ff2030c947808b229600ac01980b7015e036436e80771c5a0bdc157919f06fa0b0c07880028067005c3fc85f7251e1664061803f066200be04c828b0272018c036858b0bba0ffc350402b804a005c2cc87f9018600fc19880bf05160bea012c0d50ff2005c2cc80c327660a2c012802b0922059401787f9002e4ecc012849100561664061828b01aa17dc18d818d11e900be04c80170b32024c198802524f207bc3fc93b3006a02dc061828b01aa4a3c8a5851f0bee00fc2d680bf00961f5405a90690e8611f4038402581aa025c00b859901261fe48a5851f018600fc19885ad05ee009431f802f015e036435a814306fa0abc16180f10576165404180038516328c02b8002805f02643fc8017276612d42fb928f009604e41e7806d0faa162c23b85dc804b035417b87f9002e1664061828b229617dc01f8025013e00cc01780c5019e1654027832d0095013e1458599009e0c2416182b900da0e5404882150306015a067c28b066207a41b888f4818b1fe417b80fb002d027e3fc8025002e1664061828b007e0cc408680c5015e027c0a182c3019d03563fc80170b32030c947808b276600fc198803d006e079400d828b018a0434057801d00fe027c0a185b706460abc06a410d8132005c14580bf0ff217dc947804b0fae01b46e581390ae9031600b8331007e02fc3fc80d900961f5c3ea8561018a3aea038c7f9002e1664061828b066200fc05f85f700e200240368843087d018e1dd80628217135c04c80170dd603041b44107837a031a082c6d9065103f636c888881f7069c0f040ef8db213c2075c6d904ad030e06181e081cf086408240e582160412027c04f03c1038e36c828e81bf04a408240dd87c6041206dc31d05c1036613b81e081af1b6430c40d38db2169a068d33d03c1033e18e821e81970c74149403f807e0782064c4f7020902e618e832a816f0c640f040af87f60782051c2cd0209028618e81a2811b1b6414040878db20e2a03ec6d9109d01ee36c883480f31b649b9407788020782039c6d903e901c68a7810480cf1b644fa40658db2230a030c6d91439016e18e8c6c80b31b648b340559a3a0412028d17f03c1013636c86d280931f1c08240459036078201ec72d03c100de39381e0806b1c340f040338d860782017c6c703c100ae38f81e0802b048c08240118db200d2006c6d90a49002e36c852280130c741d54007863a0e9a000c09900020114002800703ee0962003c01500030024006827303c2000426984cd09aa001c0ff834d0dd602dc0aa8ae0800f0014004827303c200042698045000e02641a69103040e070c15f40078016002413981e10002134c0fd800d045e08e4022898d0562041400381f90781001e00b800701a638441908e588017002413981e10002134c11280050afe12ac0084001802e00ac004800b04e60014019852300f205cc000402b801200341178239000a076483a905d0a7a3e9484088831136182c1a3400d80f20032010cf211eda066c837400d80160014019800d0002031474181991cfd0036006800904e6078400284d3099a130c26a82a901323012006c005007a0014047800b001200340f2825c801b00842d6800b008a002413981e1000a00cc015802f006e0024010827303c2)) (q (ReplayFast.packedGroup 6 0x13c019400580ee284c0028a688027000c8d2811d016600364b2828c8017000c00581130389002e005832f021200ac077800d0746038c00480c2801b000c01581d91b3e01dc7ed811d0b6216940a5853d010a08bc06d4005808a00b2001c003002e166400980150036003400b82850082024c0934003802a007c0018017003200d4002401f8006005c00a811d050a039c01c80930076035c0188053005e00da002c2850126231c0804003804a000c00d801e8007006c012803d002e01dc07680190052003401080a5008a0a1401682e50126040431f8005000500f614a8016804b009401c80148043003c01040398206024c04b80ab006b006c0064025805e005c07680d7028e024c01c802500f2165404b8034807300bc0de8017006e039c00a40378032005c2d68599028e035c1c4809b012e024c02d80630b2a00d61aa8014805f05ac00b80150086024c05580f10509000605d8000805b024405f400d801a2582015c051017d00a60068a66804300344f3401f801a284200dc15b000100660088153002f00040068161062d0046000800f0022005c663801902b600042d989e5006a035200cc001002e056c4b281c4802f00040068011002a0a14047815b01ea03c405980ad12c200a200ac00d00950046000800d02c2056c7f9895b038a29e2007c15500010036000806f000200240ad8a7b017e000404b809302b6011c2c8806d001a29a4230809f020a284c46080e71286022a006c965050a003c0158a7280130584000c0010042156c8ed80bf0002008400480190a2e01b4164851d0ab6005404f86a5001a10cc14280b9001e024c07b8612801f004414240098a8200240ae812a8013002428e8093001a10cc081828501ea02aa006c14f0a810026000800905ae0082004c0bf001e145c036801f001a002403b8fe6801302fc00f812b001a145c00780090402000400d932f002e018a00fc0bf0a2e01b400f85410a3a01dc0348e1f029e00e404981b50865007e2a080150b3216b428e800900ce032c00b8093049e045c04b809b0155005e0578146801f00043fc81188013005400b8009017e0004007877f00ee0b2403a812b0ab60b5c10e91a50a82007428b938d00d2027c16886a480330b5c0004017814e4cdc007c01f002a001c00a801702da062c02e800f003201dc0a682c902ea028200fc2c902fe1bea00bc0150592001c37d803d070a3cd2008c0bf01d203cc0084015817e01d409580010a26184c2a08545002e145c2c8806d0b32147400a849b01ca03a437d80f300221a942308105117e216c07f401780ea000419a812a800300040ab8001027600b2000c037000200bc20f4001817e005c0008517007e071400f403f81c21bfa01bc0bf003e16cc016841d0a3a150414280e900820044027806b0106184c049802a803f008400f8037050a0104049851d044d00de01085b3005900ce0768024803f00842d9802d017e024c01082850082107428e801f0d4a0b24067843d0182029401e9315017a017c07680910c7e0092016c01f0189009e04c815901dd00960e98005018d00763fc8115002d004e07e80868023054c1724003820e02f2000c0030256000403687cf0a7e08440309023078e00b2001c157002200743de80030026164402b8d0911d6173c03687dd0f7e152447688e301920b2418180df1669004e3de800300ae007400887cf0a7e01b43a6874f02c2037400985088007164402b801d1a1223ac2e787cf00da1f043ee874f0e9a14fc68488ef122e004c06980028023004400ec1610ca5004603680570b2234244778917007a000e03f80368003009c0b08033004e1f3c001803f0022007400a80010a7e01b406881f312120092019c7cf004e004400e908b004e1f3c008801d210d009e3e78011003a042c02a80270c26164402b8d0911d601b44b940278f9e004400e8131021500463e7802105fe004200ec07700da14fc08e81f3003a009c0b08c3d0e9e30b2013c001004b41fc0308fea803b04ac08e805103e6164400e88ed11c6184c17f802501b21efc06f86fb03c61072012c74f0839004e07c8013016a41ca010c075025500766848652803701d4001c2ff000600461a28095011605844a388a300220de403883d88023003418a8073038201fc61e400382c2056c50580dd00350006001860f01020044075805900fa070c65c800101190046001860f0102247415d82b90546008400b853f004a1d8c2cf802700f207bc00881470039009e00b85950026099408840258006020402c40218006020402c80030a1e15cc0fb401d8152046a009c099000a00ca008c61500ca13e403d400381020044040801d002616648a580ed003e000a00ec2b90026020400b853f06360074046818d026d007629f8077002e38947f081b31ded004e04082a30022020418d80810042033400f82e302361e0c3a0853523ae0a2c00f833d004a007412884b5067a00e49c68089029a487400985cd0bfe01dc03f810e804b1dd465c859f06c602dc08686770ce2009a010c2b90102047c01280fb0a4e09c40e78017007232749c6802121a20144009411f860e03ee14580ec819b247401c829d0c1902063d281190eda1e943d480fb010217dc066411b83421b8c16c40fb853a24743cd87ab0a85033607d8099019904662fb8016822b17dc00f40cd81de) (q (ReplayFast.packedGroup 2 0x400380a302020274002800301260a1405181010092025c01185a50022172427f8b0a8013002453d400199fe000c00582d70efe04240008011004e13fc13e811d012e024c23d80308003002c001804d05ae03bc0158009062a030c000400b801633fc8d28093013a004c002c8c7017a017c002863f150a) (ReplayFast.packedGroup 1 0x1b001e27a400e8097012600044b2843c8003000c000811d01620032000c00300120a14011809305ae)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33705 : (runProg 6 (evenMask 217) (s33705,get4 s33705 0) p33705).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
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
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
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
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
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
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1551 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1555 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1562 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1564 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2070 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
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
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 27] [40] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 57] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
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
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 30, 33] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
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
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h20 h22 h63 h70 h76 h78 h84 h90 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s33705 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3278,Z7733,(R u1 Z3 1)⟩,⟨Z1148,(R Z4969 u76 76),Z1148,Z1148⟩,⟨Z1754,(R (R Z5815 u63 63) u127 127),Z1754,Z1754⟩,⟨(R u49 Z2527 49),Z6806,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u1 Z211 1),Z3521,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R (R Z1252 u72 72) u84 84),(R (R (R Z5053 u63 63) u76 76) u127 127),(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨(R u70 Z1973 70),Z6112,(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨Z2736,Z7086,Z2736,Z2736⟩⟩,⟨⟨(R u43 Z531 43),Z3811,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u20 Z1418 20),(R (R Z5312 u63 63) u127 127),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨Z2155,Z6418,Z2155,Z2155⟩,⟨Z2860,Z7449,Z2860,Z2860⟩⟩,⟨⟨Z962,(R (R Z4420 u63 63) u127 127),Z962,Z962⟩,⟨Z1578,(R (R Z5671 u63 63) u127 127),Z1578,Z1578⟩,⟨(R u109 Z2326 109),Z6592,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u107 Z3041 107),Z7587,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3310,Z7764,(R u65 Z28 65)⟩,⟨Z1164,(R Z4997 u76 76),Z1164,Z1164⟩,⟨Z1837,(R (R Z5846 u63 63) u127 127),Z1837,Z1837⟩,⟨Z2574,Z6826,Z2574,Z2574⟩⟩,⟨⟨(R u8 Z308 8),Z3613,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u90 Z1336 90),Z5230,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2028,Z6188,Z2028,Z2028⟩,⟨Z2777,Z7138,Z2777,Z2777⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z3845,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1468,(R Z5503 u22 22),Z1468,Z1468⟩,⟨(R u107 Z2227 107),Z6456,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2879,Z7478,Z2879,Z2879⟩⟩,⟨⟨(R u20 Z996 20),Z4582,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1612,Z5715,Z1612,Z1612⟩,⟨(R u109 Z2363 109),Z6672,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3087,Z7619,Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3335,Z7786,(R u70 (R u65 Z66 65) 70)⟩,⟨Z1186,(R Z5017 u76 76),Z1186,Z1186⟩,⟨Z1874,Z5869,Z1874,Z1874⟩,⟨Z2645,Z6848,Z2645,Z2645⟩⟩,⟨⟨(R Z351 u72 72),Z3675,(R Z351 u72 72),(R Z351 u72 72)⟩,⟨(R u90 Z1352 90),Z5264,(R u90 Z1352 90),(R u90 Z1352 90)⟩,⟨(R u8 Z2058 8),Z6330,(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2816,Z7206,Z2816,Z2816⟩⟩,⟨⟨Z764,Z3876,Z764,Z764⟩,⟨Z1516,Z5544,Z1516,Z1516⟩,⟨(R u43 Z2244 43),Z6494,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u113 Z2921 113),Z7511,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z1063 u22 22),(R (R Z4708 u63 63) u127 127),(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨(R u16 Z1633 16),Z5766,(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R Z2484 u80 80),Z6736,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨(R u45 Z3115 45),Z7655,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3460,Z7809,(R u65 Z128 65)⟩,⟨(R u20 Z1206 20),(R (R (R Z5035 u63 63) u76 76) u127 127),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R u45 Z1892 45),Z5991,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R Z2680 u84 84),Z6867,(R Z2680 u84 84),(R Z2680 u84 84)⟩⟩,⟨⟨(R u65 Z440 65),Z3733,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1392,Z5287,Z1392,Z1392⟩,⟨Z2081,Z6378,Z2081,Z2081⟩,⟨Z2844,Z7410,Z2844,Z2844⟩⟩,⟨⟨(R u16 (R u8 Z797 8) 16),(R Z4114 u76 76),(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,⟨(R u78 Z1555 78),Z5574,(R u78 Z1555 78),(R u78 Z1555 78)⟩,⟨(R u45 Z2299 45),Z6552,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u90 Z2979 90),Z7538,(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨Z1122,(R Z4932 u76 76),Z1122,Z1122⟩,⟨Z1658,(R (R Z5785 u63 63) u127 127),Z1658,Z1658⟩,⟨(R u113 Z2511 113),Z6784,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3182,Z7681,Z3182,Z3182⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3282,Z7739,(R u1 Z8 1)⟩,⟨Z1152,(R Z4973 u76 76),Z1152,Z1152⟩,⟨Z1769,(R (R Z5822 u63 63) u127 127),Z1769,Z1769⟩,⟨(R u49 Z2531 49),Z6811,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3553,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨(R Z1276 u26 26),(R Z5210 u22 22),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u70 Z1985 70),Z6124,(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨(R Z2759 u22 22),Z7109,(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨(R u107 Z557 107),Z3818,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1423,(R (R (R Z5453 u22 22) u63 63) u127 127),Z1423,Z1423⟩,⟨Z2178,Z6430,Z2178,Z2178⟩,⟨Z2867,Z7453,Z2867,Z2867⟩⟩,⟨⟨Z982,Z4516,Z982,Z982⟩,⟨Z1586,Z5685,Z1586,Z1586⟩,⟨(R u45 Z2331 45),Z6604,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3063,Z7597,Z3063,Z3063⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3314 u127 127),Z7771,(R u65 Z34 65)⟩,⟨Z1168,(R Z5003 u76 76),Z1168,Z1168⟩,⟨Z1853,(R (R Z5852 u63 63) u127 127),Z1853,Z1853⟩,⟨(R u49 Z2588 49),Z6830,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z326,Z3633,Z326,Z326⟩,⟨(R u90 Z1340 90),Z5248,(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨Z2041,Z6300,Z2041,Z2041⟩,⟨Z2781,Z7142,Z2781,Z2781⟩⟩,⟨⟨(R u109 Z660 109),Z3854,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1477,(R (R (R Z5508 u22 22) u63 63) u127 127),Z1477,Z1477⟩,⟨(R u107 Z2232 107),Z6466,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2883,Z7489,Z2883,Z2883⟩⟩,⟨⟨(R u20 Z1000 20),Z4608,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R Z1621 u127 127),Z5744,(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6680,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3093,Z7634,Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3393,Z7790,(R u65 Z70 65)⟩,⟨Z1190,(R Z5022 u76 76),Z1190,Z1190⟩,⟨Z1878,Z5960,Z1878,Z1878⟩,⟨Z2649,Z6852,Z2649,Z2649⟩⟩,⟨⟨(R u8 Z360 8),Z3683,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u90 Z1356 90),Z5268,(R u90 Z1356 90),(R u90 Z1356 90)⟩,⟨Z2063,Z6344,Z2063,Z2063⟩,⟨Z2823,Z7256,Z2823,Z2823⟩⟩,⟨⟨(R Z774 u80 80),Z3881,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R Z1541 u22 22) u26 26),Z5548,(R (R Z1541 u22 22) u26 26),(R (R Z1541 u22 22) u26 26)⟩,⟨(R u43 Z2248 43),Z6510,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u113 Z2937 113),Z7525,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z1068,(R (R Z4728 u63 63) u127 127),Z1068,Z1068⟩,⟨Z1638,(R (R Z5773 u63 63) u127 127),Z1638,Z1638⟩,⟨(R u49 Z2491 49),Z6742,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R u109 Z3150 109),Z7659,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u20 (R u8 Z158 8) 20),Z3489,Z7826,(R u20 (R u8 Z158 8) 20)⟩,⟨(R u8 Z1211 8),(R (R (R Z5041 u63 63) u76 76) u127 127),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z1939,Z6000,Z1939,Z1939⟩,⟨(R u49 Z2694 49),Z6871,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z459,Z3758,Z459,Z459⟩,⟨Z1397,Z5298,Z1397,Z1397⟩,⟨Z2089,Z6388,Z2089,Z2089⟩,⟨Z2848,Z7424,Z2848,Z2848⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4216,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u78 Z1559 78),Z5579,(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u109 Z2313 109),Z6560,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u90 Z2985 90),Z7545,(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩,⟨⟨(R u70 Z1127 70),(R (R (R Z4936 u63 63) u76 76) u127 127),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z1669,Z5789,Z1669,Z1669⟩,⟨(R u113 Z2515 113),Z6790,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3195,Z7686,Z3195,Z3195⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3302,Z7752,(R u65 Z20 65)⟩,⟨Z1156,(R Z4977 u76 76),Z1156,Z1156⟩,⟨Z1781,(R (R Z5831 u63 63) u127 127),Z1781,Z1781⟩,⟨(R u113 Z2551 113),Z6817,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3572,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u90 Z1283 90),(R Z5216 u22 22),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z1990,Z6140,Z1990,Z1990⟩,⟨Z2768,Z7115,Z2768,Z2768⟩⟩,⟨⟨(R u16 Z577 16),Z3825,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R Z1436 u26 26),(R Z5483 u22 22),(R Z1436 u26 26),(R Z1436 u26 26)⟩,⟨Z2203,Z6438,Z2203,Z2203⟩,⟨Z2871,Z7457,Z2871,Z2871⟩⟩,⟨⟨(R Z986 u84 84),Z4558,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1599,(R (R Z5697 u63 63) u127 127),Z1599,Z1599⟩,⟨(R u45 Z2337 45),Z6614,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3074,Z7602,Z3074,Z3074⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3318,Z7775,(R u1 Z39 1)⟩,⟨Z1178,(R Z5007 u76 76),Z1178,Z1178⟩,⟨Z1862,Z5860,Z1862,Z1862⟩,⟨(R u113 Z2605 113),Z6840,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z343,Z3641,Z343,Z343⟩,⟨(R u90 Z1344 90),Z5255,(R u90 Z1344 90),(R u90 Z1344 90)⟩,⟨Z2047,Z6310,Z2047,Z2047⟩,⟨Z2785,Z7158,Z2785,Z2785⟩⟩,⟨⟨(R u78 (R u70 Z705 70) 78),Z3861,(R u78 (R u70 Z705 70) 78),(R u78 (R u70 Z705 70) 78)⟩,⟨Z1503,Z5527,Z1503,Z1503⟩,⟨(R u107 Z2236 107),Z6476,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2887,Z7502,Z2887,Z2887⟩⟩,⟨⟨(R u20 Z1004 20),Z4676,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1625,(R (R Z5752 u63 63) u127 127),Z1625,Z1625⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6688,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3098,Z7646,Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3417,Z7796,(R u1 Z100 1)⟩,⟨Z1194,(R Z5026 u76 76),Z1194,Z1194⟩,⟨Z1882,Z5978,Z1882,Z1882⟩,⟨Z2665,Z6856,Z2665,Z2665⟩⟩,⟨⟨(R u16 (R u8 Z370 8) 16),Z3707,(R u16 (R u8 Z370 8) 16),(R u16 (R u8 Z370 8) 16)⟩,⟨Z1361,Z5272,Z1361,Z1361⟩,⟨(R u8 Z2067 8),Z6352,(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨Z2836,Z7398,Z2836,Z2836⟩⟩,⟨⟨(R u16 Z783 16),(R Z4084 u76 76),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1547,Z5556,Z1547,Z1547⟩,⟨(R u43 Z2252 43),Z6520,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R Z2968 u26 26),Z7530,(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨Z1076,(R Z4923 u76 76),Z1076,Z1076⟩,⟨(R u16 Z1642 16),Z5777,(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R u49 Z2499 49),Z6747,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3167,Z7664,Z3167,Z3167⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3496,Z7837,(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1229,(R Z5045 u76 76),Z1229,Z1229⟩,⟨Z1960,Z6012,Z1960,Z1960⟩,⟨(R u113 Z2714 113),Z6875,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z3762,(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1401,Z5304,Z1401,Z1401⟩,⟨(R Z2099 u72 72),Z6400,(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨Z2852,Z7428,Z2852,Z2852⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4352 u22 22),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u90 Z1563 90),Z5584,(R u90 Z1563 90),(R u90 Z1563 90)⟩,⟨(R u109 Z2317 109),Z6572,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u90 Z2990 90),Z7558,(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨(R u70 Z1133 70),(R (R Z4958 u22 22) u76 76),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨(R Z1675 u80 80),(R (R Z5795 u63 63) u127 127),(R Z1675 u80 80),(R Z1675 u80 80)⟩,⟨(R u113 Z2519 113),Z6796,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3207,Z7700,Z3207,Z3207⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3306,Z7759,(R u65 Z24 65)⟩,⟨Z1160,(R Z4993 u76 76),Z1160,Z1160⟩,⟨(R u107 Z1818 107),(R (R Z5836 u63 63) u127 127),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2555 113),Z6822,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),Z3601,(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨Z1293,(R (R (R Z5221 u22 22) u63 63) u127 127),Z1293,Z1293⟩,⟨Z2020,Z6164,Z2020,Z2020⟩,⟨Z2773,Z7128,Z2773,Z2773⟩⟩,⟨⟨Z618,Z3830,Z618,Z618⟩,⟨(R u90 Z1452 90),(R Z5495 u22 22),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u43 Z2222 43),Z6448,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2875,Z7463,Z2875,Z2875⟩⟩,⟨⟨(R u20 Z992 20),Z4572,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1604,(R (R Z5706 u63 63) u127 127),Z1604,Z1604⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6624,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3080,Z7608,Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3324,Z7781,(R u70 (R u65 Z62 65) 70)⟩,⟨Z1182,(R Z5013 u76 76),Z1182,Z1182⟩,⟨Z1867,(R (R Z5865 u63 63) u127 127),Z1867,Z1867⟩,⟨(R u113 Z2616 113),Z6844,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z347 u72 72),Z3656,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u90 Z1348 90),Z5259,(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2051,Z6320,Z2051,Z2051⟩,⟨(R Z2809 u63 63),Z7167,(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩,⟨⟨(R (R u78 Z720 78) u80 80),Z3866,(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨Z1510,Z5535,Z1510,Z1510⟩,⟨(R u107 Z2240 107),Z6484,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2891,Z7506,Z2891,Z2891⟩⟩,⟨⟨(R u20 Z1008 20),Z4700,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1629,Z5759,Z1629,Z1629⟩,⟨Z2475,Z6700,Z2475,Z2475⟩,⟨Z3102,Z7651,Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3433,Z7804,(R u65 Z118 65)⟩,⟨Z1198,(R Z5031 u76 76),Z1198,Z1198⟩,⟨Z1886,Z5986,Z1886,Z1886⟩,⟨(R Z2676 u84 84),Z6862,(R Z2676 u84 84),(R Z2676 u84 84)⟩⟩,⟨⟨(R u8 (R Z376 u6 6) 8),Z3713,(R u8 (R Z376 u6 6) 8),(R u8 (R Z376 u6 6) 8)⟩,⟨Z1385,(R (R Z5276 u63 63) u127 127),Z1385,Z1385⟩,⟨Z2076,Z6364,Z2076,Z2076⟩,⟨Z2840,Z7403,Z2840,Z2840⟩⟩,⟨⟨(R u16 Z787 16),(R Z4100 u76 76),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u90 (R u78 Z1551 78) 90),(R (R Z5565 u63 63) u127 127),(R u90 (R u78 Z1551 78) 90),(R u90 (R u78 Z1551 78) 90)⟩,⟨(R u107 Z2273 107),Z6540,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z2973,Z7534,Z2973,Z2973⟩⟩,⟨⟨Z1090,(R Z4928 u76 76),Z1090,Z1090⟩,⟨Z1647,Z5781,Z1647,Z1647⟩,⟨(R u113 Z2507 113),Z6779,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3176,Z7675,Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z3503,Z7845,(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨(R (R Z1248 u72 72) u84 84),(R Z5049 u76 76),(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨(R Z1967 u6 6),Z6022,(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨(R u113 Z2725 113),Z6883,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z3793,(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1410,Z5308,Z1410,Z1410⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6410,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2856,Z7444,Z2856,Z2856⟩⟩,⟨⟨(R u90 Z927 90),Z4390,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1573,Z5660,Z1573,Z1573⟩,⟨(R u109 Z2322 109),Z6582,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u43 Z3009 43),Z7572,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u70 Z1137 70),(R (R Z4962 u22 22) u76 76),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5809,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2523 49),Z6801,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3264,Z7707,Z3264,Z3264⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3279,Z7735,(R u1 Z4 1)⟩,⟨Z1149,(R Z4970 u76 76),Z1149,Z1149⟩,⟨Z1755,(R (R Z5816 u63 63) u127 127),Z1755,Z1755⟩,⟨(R u49 Z2528 49),Z6808,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3522,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R Z1253 u72 72) u84 84),(R Z5054 u76 76),(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨(R u70 Z1979 70),Z6116,(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨Z2748,Z7089,Z2748,Z2748⟩⟩,⟨⟨(R u107 Z551 107),Z3813,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1420,(R Z5424 u22 22),Z1420,Z1420⟩,⟨Z2175,Z6420,Z2175,Z2175⟩,⟨Z2864,Z7450,Z2864,Z2864⟩⟩,⟨⟨Z979,Z4476,Z979,Z979⟩,⟨Z1580,Z5678,Z1580,Z1580⟩,⟨(R u109 Z2327 109),Z6596,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u107 Z3045 107),Z7588,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3311 u127 127),Z7765,(R u65 Z29 65)⟩,⟨Z1165,(R Z4999 u76 76),Z1165,Z1165⟩,⟨Z1841,(R (R Z5849 u63 63) u127 127),Z1841,Z1841⟩,⟨Z2575,Z6827,Z2575,Z2575⟩⟩,⟨⟨(R u8 Z309 8),Z3619,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R u90 Z1337 90),Z5233,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2029,Z6204,Z2029,Z2029⟩,⟨Z2778,Z7139,Z2778,Z2778⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z3847,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1471,(R Z5504 u22 22),Z1471,Z1471⟩,⟨(R u107 Z2228 107),Z6458,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2880,Z7479,Z2880,Z2880⟩⟩,⟨⟨(R u20 Z997 20),Z4584,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1615,(R (R Z5716 u63 63) u127 127),Z1615,Z1615⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6674,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3089,Z7620,Z3089,Z3089⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3337,Z7787,(R u70 (R u65 Z67 65) 70)⟩,⟨Z1187,(R Z5018 u76 76),Z1187,Z1187⟩,⟨Z1875,(R (R Z5870 u63 63) u127 127),Z1875,Z1875⟩,⟨(R u20 Z2646 20),Z6849,(R u20 Z2646 20),(R u20 Z2646 20)⟩⟩,⟨⟨Z352,Z3677,Z352,Z352⟩,⟨(R u90 Z1353 90),Z5265,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u8 Z2059 8),Z6332,(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2817,Z7229,Z2817,Z2817⟩⟩,⟨⟨Z767,Z3877,Z767,Z767⟩,⟨Z1517,Z5545,Z1517,Z1517⟩,⟨(R u43 Z2245 43),Z6496,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u113 Z2924 113),Z7513,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z1064 u22 22),(R (R Z4718 u63 63) u127 127),(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨Z1634,(R (R Z5767 u63 63) u127 127),Z1634,Z1634⟩,⟨(R Z2485 u80 80),Z6738,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨(R u109 Z3137 109),Z7656,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3463,Z7812,(R u65 Z130 65)⟩,⟨(R u20 (R u8 Z1207 8) 20),(R Z5036 u76 76),(R u20 (R u8 Z1207 8) 20),(R u20 (R u8 Z1207 8) 20)⟩,⟨(R u109 Z1918 109),Z5992,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2681,Z6868,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z446 65),Z3735,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1393,Z5288,Z1393,Z1393⟩,⟨Z2083,Z6380,Z2083,Z2083⟩,⟨Z2845,Z7414,Z2845,Z2845⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4116 u76 76),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u90 Z1556 90),(R (R Z5576 u63 63) u127 127),(R u90 Z1556 90),(R u90 Z1556 90)⟩,⟨(R u45 Z2306 45),Z6554,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u90 Z2982 90),Z7541,(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨Z1123,(R Z4933 u76 76),Z1123,Z1123⟩,⟨Z1660,Z5786,Z1660,Z1660⟩,⟨(R u113 Z2512 113),Z6785,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3185,Z7682,Z3185,Z3185⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3283,Z7740,(R u1 Z12 1)⟩,⟨Z1153,(R Z4974 u76 76),Z1153,Z1153⟩,⟨Z1778,(R (R Z5827 u63 63) u127 127),Z1778,Z1778⟩,⟨(R u49 Z2532 49),Z6812,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3555,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨(R Z1278 u26 26),(R Z5213 u22 22),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u70 Z1987 70),Z6132,(R u70 Z1987 70),(R u70 Z1987 70)⟩,⟨(R Z2760 u22 22),Z7110,(R Z2760 u22 22),(R Z2760 u22 22)⟩⟩,⟨⟨(R u107 Z558 107),Z3820,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u20 Z1430 20),(R (R (R Z5463 u22 22) u63 63) u127 127),(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨Z2195,Z6432,Z2195,Z2195⟩,⟨Z2868,Z7454,Z2868,Z2868⟩⟩,⟨⟨(R Z983 u84 84),Z4536,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1589,(R (R Z5686 u63 63) u127 127),Z1589,Z1589⟩,⟨(R u45 Z2332 45),Z6608,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3067,Z7599,Z3067,Z3067⟩⟩⟩,⟨⟨⟨Z35,(R Z3315 u127 127),Z7772,Z35⟩,⟨Z1175,(R Z5004 u76 76),Z1175,Z1175⟩,⟨Z1856,Z5854,Z1856,Z1856⟩,⟨(R u113 Z2602 113),Z6831,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z340,Z3635,Z340,Z340⟩,⟨(R u90 Z1341 90),Z5250,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2043,Z6302,Z2043,Z2043⟩,⟨Z2782,Z7143,Z2782,Z2782⟩⟩,⟨⟨(R u109 Z663 109),Z3858,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1493,Z5521,Z1493,Z1493⟩,⟨(R u107 Z2233 107),Z6468,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2884,Z7492,Z2884,Z2884⟩⟩,⟨⟨(R u20 Z1001 20),(R (R Z4646 u63 63) u127 127),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R Z1622 u127 127),(R (R Z5746 u63 63) u127 127),(R Z1622 u127 127),(R Z1622 u127 127)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6682,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3094,Z7642,Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3395,Z7791,(R u65 Z71 65)⟩,⟨Z1191,(R Z5023 u76 76),Z1191,Z1191⟩,⟨Z1879,Z5970,Z1879,Z1879⟩,⟨Z2659,Z6853,Z2659,Z2659⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),Z3684,(R u16 (R u8 Z361 8) 16),(R u16 (R u8 Z361 8) 16)⟩,⟨(R u90 Z1358 90),Z5269,(R u90 Z1358 90),(R u90 Z1358 90)⟩,⟨(R u8 Z2064 8),Z6346,(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨Z2832,Z7258,Z2832,Z2832⟩⟩,⟨⟨(R Z775 u80 80),(R Z4076 u76 76),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R (R (R Z1544 u14 14) u22 22) u26 26),Z5549,(R (R (R Z1544 u14 14) u22 22) u26 26),(R (R (R Z1544 u14 14) u22 22) u26 26)⟩,⟨(R u43 Z2249 43),Z6514,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z2942,Z7526,Z2942,Z2942⟩⟩,⟨⟨Z1070,(R (R Z4730 u63 63) u127 127),Z1070,Z1070⟩,⟨(R u16 Z1639 16),Z5774,(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R u49 Z2492 49),Z6744,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R u109 Z3151 109),Z7661,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3491,Z7833,(R u8 Z159 8)⟩,⟨(R u20 (R u8 Z1218 8) 20),(R Z5042 u76 76),(R u20 (R u8 Z1218 8) 20),(R u20 (R u8 Z1218 8) 20)⟩,⟨Z1943,Z6006,Z1943,Z1943⟩,⟨(R u113 Z2708 113),Z6872,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z3759,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1398,Z5299,Z1398,Z1398⟩,⟨Z2092,Z6392,Z2092,Z2092⟩,⟨Z2849,Z7425,Z2849,Z2849⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4236,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1560,(R (R Z5580 u63 63) u127 127),Z1560,Z1560⟩,⟨(R u109 Z2314 109),Z6562,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u90 Z2987 90),Z7552,(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨Z1128,(R (R Z4954 u22 22) u76 76),Z1128,Z1128⟩,⟨(R Z1672 u80 80),Z5791,(R Z1672 u80 80),(R Z1672 u80 80)⟩,⟨(R u113 Z2516 113),Z6792,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3201,Z7687,Z3201,Z3201⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3303,Z7754,(R u65 Z21 65)⟩,⟨Z1157,(R (R (R Z4978 u63 63) u76 76) u127 127),Z1157,Z1157⟩,⟨Z1782,Z5832,Z1782,Z1782⟩,⟨(R u113 Z2552 113),Z6819,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),Z3578,(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨(R u90 Z1284 90),(R Z5217 u22 22),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z1996,Z6152,Z1996,Z1996⟩,⟨Z2769,Z7116,Z2769,Z2769⟩⟩,⟨⟨Z579,Z3827,Z579,Z579⟩,⟨(R u90 Z1440 90),(R (R (R Z5487 u22 22) u63 63) u127 127),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨Z2204,Z6440,Z2204,Z2204⟩,⟨Z2872,Z7458,Z2872,Z2872⟩⟩,⟨⟨Z988,Z4560,Z988,Z988⟩,⟨Z1600,Z5699,Z1600,Z1600⟩,⟨(R u109 Z2356 109),Z6616,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3075,Z7604,Z3075,Z3075⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3319,Z7776,(R u1 Z43 1)⟩,⟨Z1179,(R Z5009 u76 76),Z1179,Z1179⟩,⟨Z1863,(R (R Z5861 u63 63) u127 127),Z1863,Z1863⟩,⟨(R u113 Z2612 113),Z6841,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z344,Z3652,Z344,Z344⟩,⟨(R u90 Z1345 90),Z5256,(R u90 Z1345 90),(R u90 Z1345 90)⟩,⟨Z2048,Z6312,Z2048,Z2048⟩,⟨Z2786,Z7159,Z2786,Z2786⟩⟩,⟨⟨(R u78 (R u70 Z714 70) 78),Z3862,(R u78 (R u70 Z714 70) 78),(R u78 (R u70 Z714 70) 78)⟩,⟨Z1505,Z5529,Z1505,Z1505⟩,⟨(R u107 Z2237 107),Z6478,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2888,Z7503,Z2888,Z2888⟩⟩,⟨⟨(R u20 Z1005 20),(R (R Z4692 u63 63) u127 127),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1626,Z5756,Z1626,Z1626⟩,⟨Z2435,Z6690,Z2435,Z2435⟩,⟨Z3099,Z7647,Z3099,Z3099⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3418,Z7797,(R u65 Z115 65)⟩,⟨Z1195,(R Z5027 u76 76),Z1195,Z1195⟩,⟨Z1883,Z5980,Z1883,Z1883⟩,⟨Z2666,Z6857,Z2666,Z2666⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),Z3708,(R u16 (R u8 Z371 8) 16),(R u16 (R u8 Z371 8) 16)⟩,⟨Z1362,Z5273,Z1362,Z1362⟩,⟨(R u8 Z2068 8),Z6354,(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨(R Z2837 u127 127),Z7399,(R Z2837 u127 127),(R Z2837 u127 127)⟩⟩,⟨⟨(R u16 Z784 16),(R Z4090 u76 76),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u78 Z1548 78),(R (R Z5558 u63 63) u127 127),(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u107 Z2269 107),Z6532,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R Z2970 u26 26),Z7531,(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨Z1077,(R Z4925 u76 76),Z1077,Z1077⟩,⟨Z1643,(R (R Z5778 u63 63) u127 127),Z1643,Z1643⟩,⟨(R u49 Z2500 49),Z6754,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3169,Z7672,Z3169,Z3169⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z3498,Z7839,(R (R Z189 u72 72) u76 76)⟩,⟨Z1231,(R (R (R Z5046 u63 63) u76 76) u127 127),Z1231,Z1231⟩,⟨Z1964,Z6014,Z1964,Z1964⟩,⟨(R u113 Z2718 113),Z6877,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u78 Z492 78),Z3763,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1407,Z5305,Z1407,Z1407⟩,⟨(R Z2100 u72 72),Z6402,(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2853,Z7429,Z2853,Z2853⟩⟩,⟨⟨Z883,(R Z4356 u22 22),Z883,Z883⟩,⟨(R u90 (R u78 Z1564 78) 90),(R (R Z5585 u63 63) u127 127),(R u90 (R u78 Z1564 78) 90),(R u90 (R u78 Z1564 78) 90)⟩,⟨(R u109 Z2319 109),Z6574,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u90 Z2991 90),Z7560,(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨Z1134,(R (R Z4959 u22 22) u76 76),Z1134,Z1134⟩,⟨(R Z1677 u80 80),Z5798,(R Z1677 u80 80),(R Z1677 u80 80)⟩,⟨(R u113 Z2520 113),Z6797,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3208,Z7701,Z3208,Z3208⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3307,Z7760,(R u65 Z25 65)⟩,⟨Z1161,(R Z4994 u76 76),Z1161,Z1161⟩,⟨(R u107 Z1819 107),(R (R Z5837 u63 63) u127 127),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2556 113),Z6823,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R (R u70 Z296 70) u72 72),Z3602,(R (R u70 Z296 70) u72 72),(R (R u70 Z296 70) u72 72)⟩,⟨Z1306,Z5223,Z1306,Z1306⟩,⟨Z2021,Z6168,Z2021,Z2021⟩,⟨Z2774,Z7129,Z2774,Z2774⟩⟩,⟨⟨(R u45 Z634 45),Z3831,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R (R Z1464 u76 76) u84 84),(R (R (R Z5498 u22 22) u63 63) u127 127),(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨(R u43 Z2223 43),Z6450,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2876,Z7467,Z2876,Z2876⟩⟩,⟨⟨(R u20 Z993 20),Z4574,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1606,(R (R Z5707 u63 63) u127 127),Z1606,Z1606⟩,⟨(R u109 Z2360 109),Z6628,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3082,Z7611,Z3082,Z3082⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3326,Z7782,(R u65 Z63 65)⟩,⟨Z1183,(R Z5014 u76 76),Z1183,Z1183⟩,⟨Z1869,Z5866,Z1869,Z1869⟩,⟨(R u113 Z2617 113),Z6845,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z348 u72 72),Z3671,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u90 Z1349 90),Z5260,(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z2052,Z6324,Z2052,Z2052⟩,⟨Z2810,Z7168,Z2810,Z2810⟩⟩,⟨⟨Z724,Z3868,Z724,Z724⟩,⟨Z1513,Z5539,Z1513,Z1513⟩,⟨(R u107 Z2241 107),Z6486,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2892,Z7507,Z2892,Z2892⟩⟩,⟨⟨(R u20 Z1009 20),Z4704,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1630,(R (R Z5760 u63 63) u127 127),Z1630,Z1630⟩,⟨Z2478,Z6708,Z2478,Z2478⟩,⟨Z3103,Z7652,Z3103,Z3103⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3434,Z7805,(R u65 Z125 65)⟩,⟨Z1199,(R Z5032 u76 76),Z1199,Z1199⟩,⟨Z1887,Z5988,Z1887,Z1887⟩,⟨(R Z2677 u84 84),Z6863,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z406,Z3716,Z406,Z406⟩,⟨Z1387,Z5281,Z1387,Z1387⟩,⟨Z2077,Z6366,Z2077,Z2077⟩,⟨Z2841,Z7405,Z2841,Z2841⟩⟩,⟨⟨(R u16 (R u8 Z794 8) 16),(R Z4102 u76 76),(R u16 (R u8 Z794 8) 16),(R u16 (R u8 Z794 8) 16)⟩,⟨(R u90 Z1552 90),Z5566,(R u90 Z1552 90),(R u90 Z1552 90)⟩,⟨(R u107 Z2274 107),Z6542,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z2975,Z7535,Z2975,Z2975⟩⟩,⟨⟨Z1091,(R Z4929 u76 76),Z1091,Z1091⟩,⟨Z1652,(R (R Z5782 u63 63) u127 127),Z1652,Z1652⟩,⟨(R u113 Z2508 113),Z6780,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3178,Z7677,Z3178,Z3178⟩⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z3515,Z7847,(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨(R Z1249 u84 84),(R (R (R Z5050 u63 63) u76 76) u127 127),(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨(R Z1968 u6 6),Z6024,(R Z1968 u6 6),(R Z1968 u6 6)⟩,⟨(R u113 Z2726 113),Z7044,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u90 Z505 90),Z3794,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1411,(R (R Z5309 u63 63) u127 127),Z1411,Z1411⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6412,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2857,Z7445,Z2857,Z2857⟩⟩,⟨⟨(R Z932 u84 84),Z4394,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1574,(R (R Z5662 u63 63) u127 127),Z1574,Z1574⟩,⟨(R u109 Z2323 109),Z6584,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u107 Z3028 107),Z7577,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u70 Z1138 70),(R (R Z4963 u22 22) u76 76),(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5810 u63 63) u127 127),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2524 49),Z6803,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3275,Z7708,Z3275,Z3275⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3280,Z7736,(R u1 Z5 1)⟩,⟨Z1150,(R Z4971 u76 76),Z1150,Z1150⟩,⟨Z1756,Z5818,Z1756,Z1756⟩,⟨(R u49 Z2529 49),Z6809,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3524,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1254,(R (R (R Z5055 u63 63) u76 76) u127 127),Z1254,Z1254⟩,⟨Z1981,Z6118,Z1981,Z1981⟩,⟨(R Z2756 u22 22),Z7092,(R Z2756 u22 22),(R Z2756 u22 22)⟩⟩,⟨⟨(R u107 Z554 107),Z3814,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u20 Z1421 20),(R (R (R Z5430 u22 22) u63 63) u127 127),(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨Z2176,Z6422,Z2176,Z2176⟩,⟨Z2865,Z7451,Z2865,Z2865⟩⟩,⟨⟨Z980,Z4496,Z980,Z980⟩,⟨Z1583,(R (R Z5679 u63 63) u127 127),Z1583,Z1583⟩,⟨(R u109 Z2328 109),Z6598,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3047 u127 127),Z7589,(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3312 u127 127),Z7769,(R u65 Z30 65)⟩,⟨Z1166,(R Z5000 u76 76),Z1166,Z1166⟩,⟨Z1849,Z5850,Z1849,Z1849⟩,⟨(R u49 Z2576 49),Z6828,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u8 Z310 8),Z3620,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R u90 Z1338 90),(R (R Z5234 u63 63) u127 127),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨Z2032,Z6296,Z2032,Z2032⟩,⟨Z2779,Z7140,Z2779,Z2779⟩⟩,⟨⟨(R u109 Z657 109),Z3848,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1474,(R (R (R Z5505 u22 22) u63 63) u127 127),Z1474,Z1474⟩,⟨(R u107 Z2229 107),Z6460,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2881,Z7480,Z2881,Z2881⟩⟩,⟨⟨(R u20 Z998 20),(R (R Z4586 u63 63) u127 127),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1619,(R (R Z5724 u63 63) u127 127),Z1619,Z1619⟩,⟨(R u109 (R u78 Z2365 78) 109),Z6676,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨Z3091,Z7622,Z3091,Z3091⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3388,Z7788,(R u70 (R u65 Z68 65) 70)⟩,⟨Z1188,(R Z5019 u76 76),Z1188,Z1188⟩,⟨Z1876,(R (R Z5871 u63 63) u127 127),Z1876,Z1876⟩,⟨(R u20 Z2647 20),Z6850,(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z3680,(R u16 (R u8 Z358 8) 16),(R u16 (R u8 Z358 8) 16)⟩,⟨(R u90 Z1354 90),Z5266,(R u90 Z1354 90),(R u90 Z1354 90)⟩,⟨Z2061,Z6336,Z2061,Z2061⟩,⟨Z2819,Z7248,Z2819,Z2819⟩⟩,⟨⟨(R Z772 u80 80),Z3878,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1523,Z5546,Z1523,Z1523⟩,⟨(R u43 Z2246 43),Z6504,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u113 Z2928 113),Z7522,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z1065 u22 22),(R (R Z4720 u63 63) u127 127),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1636,Z5769,Z1636,Z1636⟩,⟨(R Z2486 u80 80),Z6739,(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨(R u109 Z3139 109),Z7657,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨Z139,Z3464,Z7813,Z139⟩,⟨(R u20 Z1208 20),(R Z5039 u76 76),(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨(R u109 Z1930 109),Z5994,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u49 Z2682 49),Z6869,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z449 65),Z3738,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1394,(R (R Z5291 u63 63) u127 127),Z1394,Z1394⟩,⟨Z2086,Z6384,Z2086,Z2086⟩,⟨Z2846,Z7417,Z2846,Z2846⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4118 u63 63) u76 76) u127 127),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u90 (R u78 Z1557 78) 90),Z5577,(R u90 (R u78 Z1557 78) 90),(R u90 (R u78 Z1557 78) 90)⟩,⟨(R u45 Z2309 45),Z6556,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z2983,Z7542,Z2983,Z2983⟩⟩,⟨⟨(R u70 Z1124 70),(R Z4934 u76 76),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z1662,(R (R Z5787 u63 63) u127 127),Z1662,Z1662⟩,⟨(R u113 Z2513 113),Z6787,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3186,Z7683,Z3186,Z3186⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3284,Z7742,(R u1 Z18 1)⟩,⟨Z1154,(R Z4975 u76 76),Z1154,Z1154⟩,⟨Z1779,Z5828,Z1779,Z1779⟩,⟨(R u113 Z2549 113),Z6813,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3557,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1279 u26 26),(R Z5214 u22 22),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u70 Z1988 70),Z6134,(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨Z2762,Z7112,Z2762,Z2762⟩⟩,⟨⟨(R Z559 u76 76),Z3822,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u20 Z1431 20),(R (R (R Z5472 u22 22) u63 63) u127 127),(R u20 Z1431 20),(R u20 Z1431 20)⟩,⟨Z2201,Z6434,Z2201,Z2201⟩,⟨Z2869,Z7455,Z2869,Z2869⟩⟩,⟨⟨(R Z984 u84 84),(R (R Z4552 u63 63) u127 127),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1593,(R (R Z5692 u63 63) u127 127),Z1593,Z1593⟩,⟨(R u45 Z2334 45),Z6610,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3070,Z7600,Z3070,Z3070⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3316,Z7773,(R u1 Z37 1)⟩,⟨Z1176,(R Z5005 u76 76),Z1176,Z1176⟩,⟨Z1858,(R (R Z5856 u63 63) u127 127),Z1858,Z1858⟩,⟨(R u113 Z2603 113),Z6833,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z341,Z3637,Z341,Z341⟩,⟨(R u90 Z1342 90),Z5252,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2044,Z6304,Z2044,Z2044⟩,⟨Z2783,Z7144,Z2783,Z2783⟩⟩,⟨⟨(R u109 Z664 109),Z3859,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1497,Z5522,Z1497,Z1497⟩,⟨(R u107 Z2234 107),Z6472,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2885,Z7496,Z2885,Z2885⟩⟩,⟨⟨(R u20 Z1002 20),Z4654,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R Z1623 u127 127),(R (R Z5749 u63 63) u127 127),(R Z1623 u127 127),(R Z1623 u127 127)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6684,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3096,Z7643,Z3096,Z3096⟩⟩⟩,⟨⟨⟨Z88,Z3412,Z7793,Z88⟩,⟨Z1192,(R Z5024 u76 76),Z1192,Z1192⟩,⟨Z1880,Z5972,Z1880,Z1880⟩,⟨Z2660,Z6854,Z2660,Z2660⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),Z3686,(R u16 (R u8 Z362 8) 16),(R u16 (R u8 Z362 8) 16)⟩,⟨(R u90 Z1359 90),Z5270,(R u90 Z1359 90),(R u90 Z1359 90)⟩,⟨(R u8 Z2065 8),Z6348,(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨(R Z2834 u127 127),Z7260,(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨Z776,(R Z4080 u76 76),Z776,Z776⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R Z5550 u63 63) u127 127),(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,⟨(R u43 Z2250 43),Z6516,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2946,Z7527,Z2946,Z2946⟩⟩,⟨⟨Z1071,(R (R Z4732 u63 63) u127 127),Z1071,Z1071⟩,⟨Z1640,Z5775,Z1640,Z1640⟩,⟨(R u49 Z2495 49),Z6745,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R Z3153 u127 127),Z7662,(R Z3153 u127 127),(R Z3153 u127 127)⟩⟩⟩,⟨⟨⟨(R u20 (R u8 Z160 8) 20),Z3493,Z7834,(R u20 (R u8 Z160 8) 20)⟩,⟨(R u20 (R u8 Z1220 8) 20),(R Z5043 u76 76),(R u20 (R u8 Z1220 8) 20),(R u20 (R u8 Z1220 8) 20)⟩,⟨Z1949,Z6008,Z1949,Z1949⟩,⟨(R u113 Z2712 113),Z6873,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z483 u26 26),Z3760,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1399,(R (R Z5302 u63 63) u127 127),Z1399,Z1399⟩,⟨(R Z2097 u72 72),Z6394,(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2850,Z7426,Z2850,Z2850⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4252 u63 63) u127 127),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u78 Z1561 78),Z5581,(R u78 Z1561 78),(R u78 Z1561 78)⟩,⟨(R u109 Z2315 109),Z6564,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u90 Z2988 90),Z7556,(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨(R u70 Z1129 70),(R (R Z4955 u22 22) u76 76),(R u70 Z1129 70),(R u70 Z1129 70)⟩,⟨Z1673,Z5792,Z1673,Z1673⟩,⟨(R u113 Z2517 113),Z6793,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3202,Z7689,Z3202,Z3202⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3304,Z7756,(R u65 Z22 65)⟩,⟨Z1158,(R Z4991 u76 76),Z1158,Z1158⟩,⟨(R u43 Z1789 43),(R (R Z5834 u63 63) u127 127),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2553 113),Z6820,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),Z3582,(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨(R u90 Z1286 90),(R Z5218 u22 22),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2006,Z6156,Z2006,Z2006⟩,⟨Z2770,Z7117,Z2770,Z2770⟩⟩,⟨⟨(R u16 Z582 16),Z3828,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u90 Z1443 90),(R Z5491 u22 22),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨Z2206,Z6442,Z2206,Z2206⟩,⟨Z2873,Z7459,Z2873,Z2873⟩⟩,⟨⟨(R u20 Z990 20),Z4568,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1601,(R (R Z5701 u63 63) u127 127),Z1601,Z1601⟩,⟨(R u109 Z2357 109),Z6618,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3077,Z7605,Z3077,Z3077⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3320,Z7777,(R u1 Z44 1)⟩,⟨Z1180,(R (R (R Z5011 u63 63) u76 76) u127 127),Z1180,Z1180⟩,⟨Z1864,(R (R Z5862 u63 63) u127 127),Z1864,Z1864⟩,⟨(R u113 Z2613 113),Z6842,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z345,Z3653,Z345,Z345⟩,⟨(R u90 Z1346 90),(R (R Z5257 u63 63) u127 127),(R u90 Z1346 90),(R u90 Z1346 90)⟩,⟨Z2049,Z6314,Z2049,Z2049⟩,⟨Z2787,Z7160,Z2787,Z2787⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),Z3863,(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨Z1506,(R (R Z5531 u63 63) u127 127),Z1506,Z1506⟩,⟨(R u107 Z2238 107),Z6480,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2889,Z7504,Z2889,Z2889⟩⟩,⟨⟨(R u20 Z1006 20),Z4694,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1627,Z5757,Z1627,Z1627⟩,⟨(R u16 Z2455 16),Z6694,(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3100,Z7648,Z3100,Z3100⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3420,Z7798,(R u65 Z116 65)⟩,⟨Z1196,(R (R (R Z5028 u63 63) u76 76) u127 127),Z1196,Z1196⟩,⟨Z1884,Z5982,Z1884,Z1884⟩,⟨Z2671,Z6858,Z2671,Z2671⟩⟩,⟨⟨(R u8 Z372 8),Z3710,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1365,Z5274,Z1365,Z1365⟩,⟨(R u8 Z2069 8),Z6356,(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨(R Z2838 u127 127),Z7401,(R Z2838 u127 127),(R Z2838 u127 127)⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),(R Z4092 u76 76),(R u16 (R u8 Z785 8) 16),(R u16 (R u8 Z785 8) 16)⟩,⟨Z1549,Z5561,Z1549,Z1549⟩,⟨(R u107 Z2270 107),Z6534,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R Z2971 u26 26),Z7532,(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨Z1083,(R Z4926 u76 76),Z1083,Z1083⟩,⟨(R u16 Z1644 16),Z5779,(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨(R u49 Z2505 49),Z6755,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3171,Z7673,Z3171,Z3171⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z3500,Z7841,(R (R Z190 u72 72) u84 84)⟩,⟨Z1236,(R Z5047 u76 76),Z1236,Z1236⟩,⟨(R Z1965 u6 6),Z6016,(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨(R u113 Z2719 113),Z6879,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z3765,(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1408,(R (R Z5306 u63 63) u127 127),Z1408,Z1408⟩,⟨(R Z2101 u72 72),Z6404,(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2854,Z7430,Z2854,Z2854⟩⟩,⟨⟨(R (R Z908 u22 22) u26 26),(R Z4364 u22 22),(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨(R u78 Z1565 78),(R (R Z5586 u63 63) u127 127),(R u78 Z1565 78),(R u78 Z1565 78)⟩,⟨(R u109 Z2320 109),Z6578,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u90 Z2992 90),Z7569,(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨(R u70 Z1135 70),(R (R Z4960 u22 22) u76 76),(R u70 Z1135 70),(R u70 Z1135 70)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5806 u63 63) u127 127),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2521 113),Z6798,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3209,Z7704,Z3209,Z3209⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3308,Z7762,(R u65 Z26 65)⟩,⟨Z1162,(R Z4995 u76 76),Z1162,Z1162⟩,⟨(R u107 Z1827 107),(R (R Z5842 u63 63) u127 127),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2557 113),Z6824,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z300,Z3604,Z300,Z300⟩,⟨(R u90 Z1334 90),Z5224,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2025,Z6180,Z2025,Z2025⟩,⟨Z2775,Z7136,Z2775,Z2775⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z3842,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1466,(R Z5499 u22 22),Z1466,Z1466⟩,⟨(R u43 Z2225 43),Z6452,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2877,Z7474,Z2877,Z2877⟩⟩,⟨⟨(R u20 Z994 20),Z4576,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1609,Z5711,Z1609,Z1609⟩,⟨(R u109 Z2361 109),Z6654,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3083,Z7612,Z3083,Z3083⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3327,Z7783,(R u65 Z64 65)⟩,⟨Z1184,(R Z5015 u76 76),Z1184,Z1184⟩,⟨Z1870,(R (R Z5867 u63 63) u127 127),Z1870,Z1870⟩,⟨Z2626,Z6846,Z2626,Z2626⟩⟩,⟨⟨(R Z349 u72 72),Z3672,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R u90 Z1350 90),Z5262,(R u90 Z1350 90),(R u90 Z1350 90)⟩,⟨(R u8 Z2053 8),Z6326,(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨(R Z2811 u63 63),Z7172,(R Z2811 u63 63),(R Z2811 u63 63)⟩⟩,⟨⟨(R u16 Z732 16),Z3874,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1514,Z5540,Z1514,Z1514⟩,⟨Z2242,Z6488,Z2242,Z2242⟩,⟨Z2893,Z7508,Z2893,Z2893⟩⟩,⟨⟨(R u20 Z1014 20),(R (R Z4706 u63 63) u127 127),(R u20 Z1014 20),(R u20 Z1014 20)⟩,⟨(R u16 Z1631 16),Z5763,(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨Z2482,Z6712,Z2482,Z2482⟩,⟨Z3104,Z7653,Z3104,Z3104⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3436,Z7807,(R u65 Z126 65)⟩,⟨Z1200,(R Z5033 u76 76),Z1200,Z1200⟩,⟨Z1888,Z5989,Z1888,Z1888⟩,⟨(R Z2678 u84 84),Z6864,(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨(R u1 Z414 1),Z3719,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1388,Z5282,Z1388,Z1388⟩,⟨Z2078,Z6368,Z2078,Z2078⟩,⟨Z2842,Z7406,Z2842,Z2842⟩⟩,⟨⟨(R u16 (R u8 Z795 8) 16),(R Z4104 u76 76),(R u16 (R u8 Z795 8) 16),(R u16 (R u8 Z795 8) 16)⟩,⟨(R u78 Z1553 78),Z5569,(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u107 Z2276 107),Z6544,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u90 Z2976 90),Z7536,(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨Z1093,(R Z4930 u76 76),Z1093,Z1093⟩,⟨Z1655,Z5783,Z1655,Z1655⟩,⟨(R u113 Z2509 113),Z6781,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3179,Z7678,Z3179,Z3179⟩⟩⟩,⟨⟨⟨Z194,Z3517,Z7850,Z194⟩,⟨(R (R Z1250 u72 72) u84 84),(R Z5051 u76 76),(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨(R Z1969 u6 6),Z6026,(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨Z2731,Z7073,Z2731,Z2731⟩⟩,⟨⟨Z512,Z3795,Z512,Z512⟩,⟨Z1412,Z5310,Z1412,Z1412⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6414,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2858,Z7447,Z2858,Z2858⟩⟩,⟨⟨Z936,Z4398,Z936,Z936⟩,⟨Z1575,Z5667,Z1575,Z1575⟩,⟨(R u109 Z2324 109),Z6586,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u107 Z3033 107),Z7583,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u70 Z1140 70),(R (R (R (R Z4965 u22 22) u63 63) u76 76) u127 127),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z1731,Z5812,Z1731,Z1731⟩,⟨(R u49 Z2525 49),Z6804,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3276,Z7711,Z3276,Z3276⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3281,Z7737,(R u1 Z7 1)⟩,⟨Z1151,(R Z4972 u76 76),Z1151,Z1151⟩,⟨Z1768,Z5819,Z1768,Z1768⟩,⟨(R u49 Z2530 49),Z6810,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3525,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨(R Z1275 u26 26),(R (R (R Z5056 u63 63) u76 76) u127 127),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u70 Z1982 70),Z6120,(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨(R Z2757 u22 22),Z7098,(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨(R u107 Z556 107),Z3817,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u20 Z1422 20),(R Z5444 u22 22),(R u20 Z1422 20),(R u20 Z1422 20)⟩,⟨Z2177,Z6426,Z2177,Z2177⟩,⟨Z2866,Z7452,Z2866,Z2866⟩⟩,⟨⟨Z981,(R (R Z4512 u63 63) u127 127),Z981,Z981⟩,⟨Z1584,Z5682,Z1584,Z1584⟩,⟨(R u45 Z2330 45),Z6600,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3052,Z7593,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3313 u127 127),Z7770,(R u65 Z32 65)⟩,⟨Z1167,(R (R (R Z5001 u63 63) u76 76) u127 127),Z1167,Z1167⟩,⟨Z1850,(R (R Z5851 u63 63) u127 127),Z1850,Z1850⟩,⟨(R u49 Z2579 49),Z6829,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z320,Z3632,Z320,Z320⟩,⟨(R u90 Z1339 90),Z5247,(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨Z2038,Z6298,Z2038,Z2038⟩,⟨Z2780,Z7141,Z2780,Z2780⟩⟩,⟨⟨(R u109 Z659 109),Z3849,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1475,(R (R (R Z5507 u22 22) u63 63) u127 127),Z1475,Z1475⟩,⟨(R u107 Z2230 107),Z6464,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2882,Z7482,Z2882,Z2882⟩⟩,⟨⟨(R u20 Z999 20),(R (R Z4588 u63 63) u127 127),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R Z1620 u127 127),Z5736,(R Z1620 u127 127),(R Z1620 u127 127)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6678,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3092,Z7623,Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3392,Z7789,(R u65 Z69 65)⟩,⟨Z1189,(R (R (R Z5020 u63 63) u76 76) u127 127),Z1189,Z1189⟩,⟨Z1877,(R (R Z5872 u63 63) u127 127),Z1877,Z1877⟩,⟨(R u20 Z2648 20),Z6851,(R u20 Z2648 20),(R u20 Z2648 20)⟩⟩,⟨⟨(R u8 Z359 8),Z3682,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R u90 Z1355 90),(R (R Z5267 u63 63) u127 127),(R u90 Z1355 90),(R u90 Z1355 90)⟩,⟨(R u8 Z2062 8),Z6340,(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨Z2820,Z7253,Z2820,Z2820⟩⟩,⟨⟨(R Z773 u80 80),Z3879,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R (R Z1540 u14 14) u22 22) u26 26),Z5547,(R (R (R Z1540 u14 14) u22 22) u26 26),(R (R (R Z1540 u14 14) u22 22) u26 26)⟩,⟨(R u43 Z2247 43),Z6506,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u113 Z2934 113),Z7523,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z1067 u22 22),(R (R Z4726 u63 63) u127 127),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨(R u16 Z1637 16),Z5771,(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u49 Z2490 49),Z6740,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u109 Z3141 109),Z7658,(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩⟩,⟨⟨⟨Z141,Z3488,Z7822,Z141⟩,⟨Z1210,(R Z5040 u76 76),Z1210,Z1210⟩,⟨(R u109 Z1931 109),Z5996,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u49 Z2688 49),Z6870,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z455,Z3756,Z455,Z455⟩,⟨Z1395,(R (R Z5297 u63 63) u127 127),Z1395,Z1395⟩,⟨Z2087,Z6386,Z2087,Z2087⟩,⟨Z2847,Z7418,Z2847,Z2847⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z4120 u63 63) u76 76) u127 127),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u90 Z1558 90),Z5578,(R u90 Z1558 90),(R u90 Z1558 90)⟩,⟨(R u45 Z2312 45),Z6558,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2984,Z7544,Z2984,Z2984⟩⟩,⟨⟨Z1125,(R Z4935 u76 76),Z1125,Z1125⟩,⟨Z1666,(R (R Z5788 u63 63) u127 127),Z1666,Z1666⟩,⟨(R u113 Z2514 113),Z6788,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3189,Z7684,Z3189,Z3189⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3301,Z7743,(R u65 Z19 65)⟩,⟨Z1155,(R Z4976 u76 76),Z1155,Z1155⟩,⟨Z1780,Z5830,Z1780,Z1780⟩,⟨(R u113 Z2550 113),Z6815,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3559,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u90 Z1281 90),(R Z5215 u22 22),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R u70 Z1989 70),Z6136,(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨Z2764,Z7114,Z2764,Z2764⟩⟩,⟨⟨(R u16 Z576 16),Z3823,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u20 Z1433 20),(R (R (R Z5480 u22 22) u63 63) u127 127),(R u20 Z1433 20),(R u20 Z1433 20)⟩,⟨Z2202,Z6436,Z2202,Z2202⟩,⟨Z2870,Z7456,Z2870,Z2870⟩⟩,⟨⟨(R Z985 u84 84),Z4556,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R Z1594 u63 63),Z5696,(R Z1594 u63 63),(R Z1594 u63 63)⟩,⟨(R u45 Z2335 45),Z6612,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3073,Z7601,Z3073,Z3073⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3317,Z7774,(R u1 Z38 1)⟩,⟨Z1177,(R Z5006 u76 76),Z1177,Z1177⟩,⟨Z1859,(R (R Z5859 u63 63) u127 127),Z1859,Z1859⟩,⟨(R u113 Z2604 113),Z6839,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z342,Z3639,Z342,Z342⟩,⟨(R u90 Z1343 90),Z5253,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z2046,Z6308,Z2046,Z2046⟩,⟨Z2784,Z7149,Z2784,Z2784⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),Z3860,(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1499,Z5526,Z1499,Z1499⟩,⟨(R u107 Z2235 107),Z6474,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2886,Z7501,Z2886,Z2886⟩⟩,⟨⟨(R u20 Z1003 20),(R (R Z4672 u63 63) u127 127),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R Z1624 u127 127),Z5750,(R Z1624 u127 127),(R Z1624 u127 127)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6686,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3097,Z7644,Z3097,Z3097⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3415,Z7795,(R u1 Z89 1)⟩,⟨Z1193,(R Z5025 u76 76),Z1193,Z1193⟩,⟨Z1881,Z5976,Z1881,Z1881⟩,⟨Z2662,Z6855,Z2662,Z2662⟩⟩,⟨⟨(R u8 Z363 8),Z3690,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1360,Z5271,Z1360,Z1360⟩,⟨Z2066,Z6350,Z2066,Z2066⟩,⟨(R Z2835 u127 127),Z7264,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R u16 (R u8 Z782 8) 16),(R Z4082 u76 76),(R u16 (R u8 Z782 8) 16),(R u16 (R u8 Z782 8) 16)⟩,⟨(R u90 Z1546 90),Z5553,(R u90 Z1546 90),(R u90 Z1546 90)⟩,⟨(R u43 Z2251 43),Z6518,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z2958,Z7528,Z2958,Z2958⟩⟩,⟨⟨Z1072,(R (R Z4922 u22 22) u76 76),Z1072,Z1072⟩,⟨(R u16 Z1641 16),Z5776,(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨(R u49 Z2496 49),Z6746,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3158,Z7663,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3495,Z7836,(R u20 Z161 20)⟩,⟨(R u8 Z1221 8),(R Z5044 u76 76),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z1955,Z6010,Z1955,Z1955⟩,⟨(R u113 Z2713 113),Z6874,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z3761,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1400,Z5303,Z1400,Z1400⟩,⟨(R Z2098 u72 72),Z6396,(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z2851,Z7427,Z2851,Z2851⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4340 u22 22),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u90 (R u78 Z1562 78) 90),(R (R Z5583 u63 63) u127 127),(R u90 (R u78 Z1562 78) 90),(R u90 (R u78 Z1562 78) 90)⟩,⟨(R u109 Z2316 109),Z6568,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2989,Z7557,Z2989,Z2989⟩⟩,⟨⟨(R u70 Z1131 70),(R (R Z4956 u22 22) u76 76),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨(R Z1674 u80 80),Z5793,(R Z1674 u80 80),(R Z1674 u80 80)⟩,⟨(R u113 Z2518 113),Z6794,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3206,Z7693,Z3206,Z3206⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3305,Z7758,(R u65 Z23 65)⟩,⟨Z1159,(R Z4992 u76 76),Z1159,Z1159⟩,⟨(R u107 Z1815 107),Z5835,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2554 113),Z6821,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),Z3598,(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨(R u90 Z1287 90),(R Z5219 u22 22),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2018,Z6160,Z2018,Z2018⟩,⟨Z2771,Z7119,Z2771,Z2771⟩⟩,⟨⟨Z589,Z3829,Z589,Z589⟩,⟨Z1446,(R (R (R Z5493 u22 22) u63 63) u127 127),Z1446,Z1446⟩,⟨(R u43 Z2213 43),Z6446,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2874,Z7460,Z2874,Z2874⟩⟩,⟨⟨(R u20 Z991 20),Z4570,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1603,(R (R Z5704 u63 63) u127 127),Z1603,Z1603⟩,⟨(R u109 Z2358 109),Z6620,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3078,Z7607,Z3078,Z3078⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3322,Z7778,(R u1 Z45 1)⟩,⟨Z1181,(R Z5012 u76 76),Z1181,Z1181⟩,⟨Z1866,Z5864,Z1866,Z1866⟩,⟨(R u113 Z2614 113),Z6843,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z346,Z3654,Z346,Z346⟩,⟨(R u90 Z1347 90),Z5258,(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z2050,Z6316,Z2050,Z2050⟩,⟨Z2797,Z7163,Z2797,Z2797⟩⟩,⟨⟨(R u78 (R u70 Z717 70) 78),Z3864,(R u78 (R u70 Z717 70) 78),(R u78 (R u70 Z717 70) 78)⟩,⟨Z1507,Z5532,Z1507,Z1507⟩,⟨(R u107 Z2239 107),Z6482,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2890,Z7505,Z2890,Z2890⟩⟩,⟨⟨(R u20 Z1007 20),Z4698,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R u16 Z1628 16),Z5758,(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨Z2456,Z6696,Z2456,Z2456⟩,⟨Z3101,Z7649,Z3101,Z3101⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3432,Z7803,(R u65 Z117 65)⟩,⟨Z1197,(R Z5029 u76 76),Z1197,Z1197⟩,⟨Z1885,Z5984,Z1885,Z1885⟩,⟨Z2675,Z6860,Z2675,Z2675⟩⟩,⟨⟨(R u16 (R u8 Z373 8) 16),Z3712,(R u16 (R u8 Z373 8) 16),(R u16 (R u8 Z373 8) 16)⟩,⟨Z1371,Z5275,Z1371,Z1371⟩,⟨Z2070,Z6362,Z2070,Z2070⟩,⟨(R Z2839 u127 127),Z7402,(R Z2839 u127 127),(R Z2839 u127 127)⟩⟩,⟨⟨(R u16 (R u8 Z786 8) 16),(R Z4098 u76 76),(R u16 (R u8 Z786 8) 16),(R u16 (R u8 Z786 8) 16)⟩,⟨(R u90 Z1550 90),Z5562,(R u90 Z1550 90),(R u90 Z1550 90)⟩,⟨(R u107 Z2271 107),Z6536,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R Z2972 u26 26),Z7533,(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨Z1089,(R Z4927 u76 76),Z1089,Z1089⟩,⟨(R u16 Z1645 16),Z5780,(R u16 Z1645 16),(R u16 Z1645 16)⟩,⟨(R u113 Z2506 113),Z6758,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3173,Z7674,Z3173,Z3173⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3501,Z7843,(R (R Z191 u76 76) u84 84)⟩,⟨Z1242,(R Z5048 u76 76),Z1242,Z1242⟩,⟨(R Z1966 u6 6),Z6020,(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨(R u113 Z2720 113),Z6880,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u78 Z503 78),Z3769,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1409,Z5307,Z1409,Z1409⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6406,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2855,Z7433,Z2855,Z2855⟩⟩,⟨⟨(R u90 Z926 90),Z4386,(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1572,Z5653,Z1572,Z1572⟩,⟨(R u109 Z2321 109),Z6580,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z2993,Z7570,Z2993,Z2993⟩⟩,⟨⟨Z1136,(R (R Z4961 u22 22) u76 76),Z1136,Z1136⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5807,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2522,Z6800,Z2522,Z2522⟩,⟨Z3210,Z7705,Z3210,Z3210⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3309,Z7763,(R u65 Z27 65)⟩,⟨Z1163,(R Z4996 u76 76),Z1163,Z1163⟩,⟨(R u107 Z1828 107),Z5843,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2558 113),Z6825,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u8 Z303 8),Z3608,(R u8 Z303 8),(R u8 Z303 8)⟩,⟨(R u90 Z1335 90),Z5225,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2026,Z6182,Z2026,Z2026⟩,⟨Z2776,Z7137,Z2776,Z2776⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z3843,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1467,(R (R (R Z5502 u22 22) u63 63) u127 127),Z1467,Z1467⟩,⟨(R u107 Z2226 107),Z6454,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2878,Z7476,Z2878,Z2878⟩⟩,⟨⟨(R u20 Z995 20),Z4578,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1610,Z5714,Z1610,Z1610⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6670,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3085,Z7618,Z3085,Z3085⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3328,Z7784,(R u65 Z65 65)⟩,⟨Z1185,(R Z5016 u76 76),Z1185,Z1185⟩,⟨Z1873,(R (R Z5868 u63 63) u127 127),Z1873,Z1873⟩,⟨Z2628,Z6847,Z2628,Z2628⟩⟩,⟨⟨(R Z350 u72 72),Z3674,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R u90 Z1351 90),Z5263,(R u90 Z1351 90),(R u90 Z1351 90)⟩,⟨(R u8 Z2056 8),Z6328,(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨(R Z2812 u63 63),Z7193,(R Z2812 u63 63),(R Z2812 u63 63)⟩⟩,⟨⟨Z750,Z3875,Z750,Z750⟩,⟨Z1515,(R (R Z5541 u63 63) u127 127),Z1515,Z1515⟩,⟨(R u43 Z2243 43),Z6492,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u49 Z2902 49),Z7510,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z1042,(R (R Z4707 u63 63) u127 127),Z1042,Z1042⟩,⟨Z1632,Z5765,Z1632,Z1632⟩,⟨(R Z2483 u80 80),Z6735,(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3105,Z7654,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3437,Z7808,(R u65 Z127 65)⟩,⟨Z1201,(R Z5034 u76 76),Z1201,Z1201⟩,⟨Z1889,Z5990,Z1889,Z1889⟩,⟨(R Z2679 u84 84),Z6866,(R Z2679 u84 84),(R Z2679 u84 84)⟩⟩,⟨⟨(R u65 Z434 65),Z3721,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1391,(R (R Z5284 u63 63) u127 127),Z1391,Z1391⟩,⟨Z2080,Z6372,Z2080,Z2080⟩,⟨Z2843,Z7408,Z2843,Z2843⟩⟩,⟨⟨(R u16 Z796 16),(R Z4110 u76 76),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1554,(R (R Z5571 u63 63) u127 127),Z1554,Z1554⟩,⟨(R Z2294 u76 76),Z6548,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z2978,Z7537,Z2978,Z2978⟩⟩,⟨⟨Z1094,(R Z4931 u76 76),Z1094,Z1094⟩,⟨Z1656,Z5784,Z1656,Z1656⟩,⟨(R u113 Z2510 113),Z6783,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3181,Z7679,Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3519,Z7851,(R u1 Z206 1)⟩,⟨(R Z1251 u72 72),(R Z5052 u76 76),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z1972,Z6028,Z1972,Z1972⟩,⟨Z2734,Z7076,Z2734,Z2734⟩⟩,⟨⟨(R u43 Z522 43),Z3810,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1413,(R (R Z5311 u63 63) u127 127),Z1413,Z1413⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6416,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2859,Z7448,Z2859,Z2859⟩⟩,⟨⟨(R u20 Z941 20),(R (R Z4418 u63 63) u127 127),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1577,Z5669,Z1577,Z1577⟩,⟨(R u109 Z2325 109),Z6588,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u107 Z3035 107),Z7584,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z1143,(R Z4968 u76 76),Z1143,Z1143⟩,⟨Z1742,Z5814,Z1742,Z1742⟩,⟨(R u49 Z2526 49),Z6805,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3277,Z7723,Z3277,Z3277⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33705 ok33705)
