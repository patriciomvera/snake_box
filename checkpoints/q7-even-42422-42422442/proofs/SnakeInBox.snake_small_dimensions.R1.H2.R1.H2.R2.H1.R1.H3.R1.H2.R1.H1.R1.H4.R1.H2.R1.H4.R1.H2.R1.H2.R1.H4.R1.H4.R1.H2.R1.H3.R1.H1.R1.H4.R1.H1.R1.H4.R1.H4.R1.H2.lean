import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H4_R1_H4_R1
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
private def s22598 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16107724912) (lf 57349) (lf 57349)) (node (lf 1053944578863022218) (lf 8265069188806141919290) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 794697) (lf 1044926383753330726) (lf 794697) (lf 794697)) (lf 7852679219)) (node (node (lf 1400971) (lf 92369177608216) (lf 1400971) (lf 1400971)) (node (lf 65425170161703) (lf 9371954912317672259668) (lf 65425170161703) (lf 65425170161703)) (node (lf 2056415) (lf 828752495416639524) (lf 2056415) (lf 2056415)) (lf 2072701)) (node (node (lf 101715094446217) (lf 8855355976573503766558) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953575607) (lf 1098994318964588586) (lf 12953575607) (lf 12953575607)) (node (lf 7852630117) (lf 855780690384879664) (lf 7852630117) (lf 7852630117)) (lf 3440927)) (node (node (lf 125355399856260) (lf 123158993305676) (lf 125355399856260) (lf 125355399856260)) (node (lf 13893181639) (lf 7231916385199915925512) (lf 13893181639) (lf 13893181639)) (lf 7584194637) (lf 3391859))) (node (node (node (lf 7158066364012550996100) (lf 864793393975787578) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11879637135) (lf 9371846814931498893376) (lf 11879637135) (lf 11879637135)) (node (lf 974937) (lf 96767761154096) (lf 974937) (lf 974937)) (lf 1135041812513980628)) (node (node (lf 401423) (lf 7379535382582227583000) (lf 401423) (lf 401423)) (node (lf 1405154423445192728) (lf 950360685974847502) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 15101305037) (lf 8781695104366632828964) (lf 15101305037) (lf 15101305037)) (lf 1139548161054703836)) (node (node (lf 10671579283) (lf 7600878305864728363048) (lf 10671579283) (lf 10671579283)) (node (lf 9371810785588751548574) (lf 1071979318672736304) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 7449944167) (lf 9003074054247129382960) (lf 7449944167) (lf 7449944167)) (lf 3359031)) (node (node (lf 1384489) (lf 138554572243056) (lf 1384489) (lf 1384489)) (node (lf 128106595131529) (lf 8707908112678497615880) (lf 128106595131529) (lf 128106595131529)) (lf 1957999) (lf 3506559))) (node (node (node (lf 1105927) (lf 927851487487967304) (lf 1105927) (lf 1105927)) (node (lf 1450033) (lf 9371954901322555981888) (lf 1450033) (lf 1450033)) (node (lf 2023647) (lf 127554087092284) (lf 2023647) (lf 2023647)) (lf 17249001705)) (node (node (lf 117108257235091) (lf 9372026936926361485336) (lf 117108257235091) (lf 117108257235091)) (node (lf 105015911276715) (lf 116011631378500) (lf 105015911276715) (lf 105015911276715)) (node (lf 1826975) (lf 140748628918310) (lf 1826975) (lf 1826975)) (lf 141304359002337)) (node (node (lf 10551960982613777367054) (lf 112162400469046) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 141300197744801) (lf 17181597756) (lf 141300197744801) (lf 141300197744801)) (node (lf 13282160193960214593576) (lf 1071964470836232252) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3260741)) (node (node (lf 57727112224777) (lf 9371810780636921724982) (lf 57727112224777) (lf 57727112224777)) (node (lf 5167996997) (lf 140747018305550) (lf 5167996997) (lf 5167996997)) (lf 140203773452495) (lf 864780749256523806))) (node (node (node (lf 4899151881) (lf 1080977173353726030) (lf 4899151881) (lf 4899151881)) (node (lf 1466419) (lf 9372026963314640552008) (lf 1466419) (lf 1466419)) (node (lf 15101272265) (lf 6789167521225479897124) (lf 15101272265) (lf 15101272265)) (lf 1153055660596461752)) (node (node (lf 12282159251) (lf 139648580960286) (lf 12282159251) (lf 12282159251)) (node (lf 8389140541) (lf 140751649669156) (lf 8389140541) (lf 8389140541)) (node (lf 1876131) (lf 1071950177185005610) (lf 1876131) (lf 1876131)) (lf 9482770506746634698944)) (node (node (lf 1008911880453079192) (lf 112163071557696) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 97926681079912863791333380) (lf 6493992579054663139336) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449976939) (lf 1153052362329145452) (lf 7449976939) (lf 7449976939)) (lf 3514795)) (node (node (lf 128104984289445) (lf 7822284280641524072506) (lf 128104984289445) (lf 128104984289445)) (node (lf 6510207053) (lf 140747420958740) (lf 6510207053) (lf 6510207053)) (lf 132507192107241) (lf 12215148598)))) (node (node (node (node (lf 1138821) (lf 17047249022) (lf 1138821) (lf 1138821)) (node (lf 4093992997) (lf 8855392020763685584954) (lf 4093992997) (lf 4093992997)) (node (lf 1745107) (lf 801734202898137130) (lf 1745107) (lf 1745107)) (lf 9224480056519836713138)) (node (node (lf 1679499) (lf 102264782405656) (lf 1679499) (lf 1679499)) (node (lf 101717107957927) (lf 9298240000213807661152) (lf 101717107957927) (lf 101717107957927)) (node (lf 1728667) (lf 1153022670682914852) (lf 1728667) (lf 1728667)) (lf 14020088513050675216444)) (node (node (lf 7969714099905612644488) (lf 100066832859176) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 17114341567) (lf 950360688256548912) (lf 17114341567) (lf 17114341567)) (node (lf 7852564517) (lf 1071953475719888944) (lf 7852564517) (lf 7852564517)) (lf 3195173)) (node (node (lf 10847144904496058220550) (lf 116562057658446) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 13893165191) (lf 828737102253850632) (lf 13893165191) (lf 13893165191)) (lf 132507057873101) (lf 3252619))) (node (node (node (lf 2483200005) (lf 1080971125435793466) (lf 2483200005) (lf 2483200005)) (node (lf 16040468623) (lf 9371864829330008408128) (lf 16040468623) (lf 16040468623)) (node (lf 778263) (lf 1062946279820984368) (lf 778263) (lf 778263)) (lf 8523800631)) (node (node (lf 3422724115) (lf 8265006119719660945432) (lf 3422724115) (lf 3422724115)) (node (lf 12416639145) (lf 116008409333780) (lf 12416639145) (lf 12416639145)) (node (lf 16980353237) (lf 1153052357497307172) (lf 16980353237) (lf 16980353237)) (lf 14093884496544365527102)) (node (node (lf 12550627467) (lf 8265006128515753967656) (lf 12550627467) (lf 12550627467)) (node (lf 35738356228145) (lf 116010825252920) (lf 35738356228145) (lf 35738356228145)) (node (lf 16040927463) (lf 140749434224690) (lf 16040927463) (lf 16040927463)) (lf 3391803)) (node (node (lf 57727112241189) (lf 7379535399074901999670) (lf 57727112241189) (lf 57727112241189)) (node (lf 1044945627757707400) (lf 1071944681774759950) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 140203907735787) (lf 10939990040))) (node (node (node (lf 9597689991) (lf 1135017068199903304) (lf 9597689991) (lf 9597689991)) (node (lf 532529) (lf 7600977402648716738632) (lf 532529) (lf 532529)) (node (lf 2023575) (lf 1062953976402378814) (lf 2023575) (lf 2023575)) (lf 17248985273)) (node (node (lf 117108257235077) (lf 7600815249972386922526) (lf 117108257235077) (lf 117108257235077)) (node (lf 138001528610987) (lf 130856044986478) (lf 138001528610987) (lf 138001528610987)) (node (lf 141302345441441) (lf 7231916403891613597738) (lf 141302345441441) (lf 141302345441441)) (lf 17249067201)) (node (node (lf 8191210140627843104910) (lf 131953610063926) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 141300197630113) (lf 1062965523690389572) (lf 141300197630113) (lf 141300197630113)) (node (lf 15638257833) (lf 140753058463804) (lf 15638257833) (lf 15638257833)) (lf 3391829)) (node (node (lf 57728185999369) (lf 8265060179407863906358) (lf 57728185999369) (lf 57728185999369)) (node (lf 14832738501) (lf 765699907515662356) (lf 14832738501) (lf 14832738501)) (lf 9372026984762366017742) (lf 1008913529518686238))) (node (node (node (lf 110512261111943) (lf 1135023665269669972) (lf 110512261111943) (lf 110512261111943)) (node (lf 133602945163411) (lf 8855446073854818779212) (lf 133602945163411) (lf 133602945163411)) (node (lf 14564270233) (lf 8707628904894762926116) (lf 14564270233) (lf 14564270233)) (lf 8389615675)) (node (node (lf 6715326495144419672198) (lf 7084387480700872769566) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 69823350956091) (lf 116009617293350) (lf 69823350956091) (lf 69823350956091)) (node (lf 1892515) (lf 8560172049193664806954) (lf 1892515) (lf 1892515)) (lf 3318163)) (node (node (lf 352291) (lf 131954281152576) (lf 352291) (lf 352291)) (node (lf 125907840344261) (lf 8707601867903835865096) (lf 125907840344261) (lf 125907840344261)) (lf 16846266603) (lf 3178857)) (node (node (lf 101716705222793) (lf 9371810782835944980538) (lf 101716705222793) (lf 101716705222793)) (node (lf 7583948873) (lf 828752502127525924) (lf 7583948873) (lf 7583948873)) (lf 132507192074417) (lf 13087752250)))) (node (node (node (node (lf 1138823) (lf 918841538581725238) (lf 1138823) (lf 1138823)) (node (lf 7315267621) (lf 9298239979323086733370) (lf 7315267621) (lf 7315267621)) (node (lf 1744981) (lf 882798996190953514) (lf 1744981) (lf 1744981)) (lf 13724936101522781798484)) (node (node (lf 5301854223) (lf 113259898847256) (lf 5301854223) (lf 5301854223)) (node (lf 9076626847213796245654) (lf 950356287525617672) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9224371956932425629850) (lf 1062939679261163556) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 141304224768237)) (node (node (lf 7969822190145161560200) (lf 112161460944936) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 140200551866551) (lf 1004407182319927344) (lf 140200551866551) (lf 140200551866551)) (node (lf 15638241477) (lf 1153025970023153712) (lf 15638241477) (lf 15638241477)) (lf 3162407)) (node (node (lf 11342766215) (lf 139651802185806) (lf 11342766215) (lf 11342766215)) (node (lf 4899528773) (lf 882780298319200264) (lf 4899528773) (lf 4899528773)) (lf 139104396091597) (lf 3375485))) (node (node (node (lf 10000343173) (lf 927848738507571264) (lf 10000343173) (lf 10000343173)) (node (lf 16040583339) (lf 9298086860234290741312) (lf 16040583339) (lf 16040583339)) (node (lf 1827033) (lf 97867272781874) (lf 1827033) (lf 1827033)) (lf 2023607)) (node (node (lf 7748434236364146507923) (lf 9371846792941266337816) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12416524441) (lf 116009886548010) (lf 12416524441) (lf 12416524441)) (node (lf 2072797) (lf 8560081975002093977638) (lf 2072797) (lf 2072797)) (lf 140204310388927)) (node (node (lf 1319061) (lf 8855355982071061905448) (lf 1319061) (lf 1319061)) (node (lf 1441187619047702576) (lf 122608297689148) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16040911047) (lf 1071957873766400056) (lf 16040911047) (lf 16040911047)) (lf 3440961)) (node (node (lf 31338833174537) (lf 9297996782744185028662) (lf 31338833174537) (lf 31338833174537)) (node (lf 5302231115) (lf 8781388847497343172622) (lf 5302231115) (lf 5302231115)) (lf 132507192058063) (lf 1080971123154092056))) (node (node (node (lf 10134610055) (lf 1008918477656555596) (lf 10134610055) (lf 10134610055)) (node (lf 62126769446953) (lf 8855365006862502707272) (lf 62126769446953) (lf 62126769446953)) (node (lf 5973385241) (lf 140753327358060) (lf 5973385241) (lf 5973385241)) (lf 17248886969)) (node (node (lf 2080579607) (lf 105563719991326) (lf 2080579607) (lf 2080579607)) (node (lf 1126004372998078634) (lf 1004396186398179364) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1153045214564941984) (lf 9002803834970951778346) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 17249050817)) (node (node (lf 12953329823) (lf 109963645616186) (lf 12953329823) (lf 12953329823)) (node (lf 1153027620231053472) (lf 738678308946083848) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 15638241449) (lf 140753461166140) (lf 15638241449) (lf 15638241449)) (lf 3424599)) (node (node (lf 128104447402149) (lf 8265096208204882935862) (lf 128104447402149) (lf 128104447402149)) (node (lf 7449731087) (lf 6494019607249497178132) (lf 7449731087) (lf 7449731087)) (lf 62129856946225) (lf 11275624488))) (node (node (node (lf 756688309476966532) (lf 1135030264486920288) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1089973376418857106) (lf 8855392031758801862734) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1007643) (lf 792723698397610020) (lf 1007643) (lf 1007643)) (lf 16980599019)) (node (node (lf 10330573011789929414664) (lf 7527136360068471586846) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 34638576148511) (lf 950360687853895722) (lf 34638576148511) (lf 34638576148511)) (node (lf 1990851) (lf 1153051258388316202) (lf 1990851) (lf 1990851)) (lf 3457297)) (node (node (lf 1400995) (lf 113263120072776) (lf 1400995) (lf 1400995)) (node (lf 125908377247941) (lf 8560036922513145774088) (lf 125908377247941) (lf 125908377247941)) (lf 16040943819) (lf 3342697)) (node (node (lf 8560118009301034123428) (lf 8855337977568157040698) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 925775) (lf 1062939682751217700) (lf 925775) (lf 925775)) (lf 141303419347121) (lf 13691543628)))) (node (node (node (node (lf 1204363) (lf 1080963977066709046) (lf 1204363) (lf 1204363)) (node (lf 12819243179) (lf 7822320312737077985344) (lf 12819243179) (lf 12819243179)) (node (lf 9003002018649834406084) (lf 1098971778305130538) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 16980549861)) (node (node (lf 13892706439) (lf 138548666662936) (lf 13892706439) (lf 13892706439)) (node (lf 35737953558569) (lf 1062965519663857672) (lf 35737953558569) (lf 35737953558569)) (node (lf 6241820749) (lf 8707718976887310499876) (lf 6241820749) (lf 6241820749)) (lf 9445872513900345131228)) (node (node (lf 1302683) (lf 131952670539816) (lf 1302683) (lf 1302683)) (node (lf 12819292319) (lf 1044957720908464176) (lf 12819292319) (lf 12819292319)) (node (lf 15906676901) (lf 8707908134668730171440) (lf 15906676901) (lf 15906676901)) (lf 3326247)) (node (node (lf 12282290311) (lf 139652204838996) (lf 12282290311) (lf 12282290311)) (node (lf 7047028745) (lf 140746615652360) (lf 7047028745) (lf 7047028745)) (lf 1080994218402152652) (lf 3359103))) (node (node (node (lf 1351813) (lf 1080971125838446656) (lf 1351813) (lf 1351813)) (node (lf 855780697633505422) (lf 9298113881832055013440) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 1728711) (lf 1044936279357980728) (lf 1728711) (lf 1728711)) (lf 17114783927)) (node (node (lf 10182981044251920580612) (lf 8855392002071987912728) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 34638710399019) (lf 122607895838776) (lf 34638710399019) (lf 34638710399019)) (node (lf 778271) (lf 1153022670817132582) (lf 778271) (lf 778271)) (lf 9445881518900173848766)) (node (node (lf 1302559) (lf 9371954888128416448552) (lf 1302559) (lf 1302559)) (node (lf 106115691389089) (lf 129756532932668) (lf 106115691389089) (lf 106115691389089)) (node (lf 13282160193960349040680) (lf 1062953972912341052) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3547567)) (node (node (lf 26940786647049) (lf 7822284278442500816950) (lf 26940786647049) (lf 26940786647049)) (node (lf 15772278987) (lf 792711603769704462) (lf 15772278987) (lf 15772278987)) (lf 16175194319) (lf 13087522846))) (node (node (node (lf 13356032135) (lf 1144026468625399884) (lf 13356032135) (lf 13356032135)) (node (lf 16174686377) (lf 9298113886230101524552) (lf 16174686377) (lf 16174686377)) (node (lf 15101272277) (lf 747687702123823140) (lf 15101272277) (lf 15101272277)) (lf 1153056760913526968)) (node (node (lf 10671562903) (lf 116558836432926) (lf 10671562903) (lf 10671562903)) (node (lf 9224227823600260169882) (lf 122606552842276) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1892581) (lf 855777391849996330) (lf 1892581) (lf 1892581)) (lf 17248952545)) (node (node (lf 12953329817) (lf 131953878499386) (lf 12953329817) (lf 12953329817)) (node (lf 1630403) (lf 1062937482117349384) (lf 1630403) (lf 1630403)) (node (lf 132506789159081) (lf 8707908145663846449220) (lf 132506789159081) (lf 132506789159081)) (lf 3375457)) (node (node (lf 101716168335497) (lf 9372080996614564446262) (lf 101716168335497) (lf 101716168335497)) (node (lf 999912930287337614) (lf 8707655917696434176020) (lf 999912930287337614) (lf 999912930287337614)) (lf 7584194665) (lf 1080971124227833896))) (node (node (node (lf 900812294652502148) (lf 1144052856904466556) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 31339772796967) (lf 9298167932724164952142) (lf 31339772796967) (lf 31339772796967)) (node (lf 1810635) (lf 8707655926492527198244) (lf 1810635) (lf 1810635)) (lf 17114816699)) (node (node (lf 84122774184073) (lf 9298023791147809767454) (lf 84122774184073) (lf 84122774184073)) (node (lf 106115691405495) (lf 950367284923760682) (lf 106115691405495) (lf 106115691405495)) (node (lf 7315726437) (lf 7010591507102250238000) (lf 7315726437) (lf 7315726437)) (lf 3424537)) (node (node (lf 92370051022980) (lf 138551887888456) (lf 92370051022980) (lf 92370051022980)) (node (lf 8412634141899923931268) (lf 7231889363602151653384) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 9224444023324234301610) (lf 3244399)) (node (node (lf 1400875) (lf 8855355991966666555450) (lf 1400875) (lf 1400875)) (node (lf 7584096333) (lf 765703206855852070) (lf 7584096333) (lf 7584096333)) (lf 1085498367919587504) (lf 14228676692))))) (node (node (node (node (node (lf 155655) (lf 16912769148) (lf 155655) (lf 155655)) (node (lf 3288686629) (lf 8855364999165921312826) (lf 3288686629) (lf 3288686629)) (node (lf 925769) (lf 1062940782262845478) (lf 925769) (lf 925769)) (lf 111830139851395719213236274)) (node (node (lf 1663115) (lf 7822176175558769311768) (lf 1663115) (lf 1663115)) (node (lf 93696104730989123407855638) (lf 9298239993616737894484) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1826971) (lf 7010591500505180471332) (lf 1826971) (lf 1826971)) (lf 68727329366077)) (node (node (lf 101715631349897) (lf 9298077834343338311710) (lf 101715631349897) (lf 101715631349897)) (node (lf 106115691372703) (lf 140751649718314) (lf 106115691372703) (lf 106115691372703)) (node (lf 7315693637) (lf 882802288551755824) (lf 7315693637) (lf 7315693637)) (lf 3490079)) (node (node (lf 1368103) (lf 131955086458956) (lf 1368103) (lf 1368103)) (node (lf 15503794375) (lf 8560081958509419560968) (lf 15503794375) (lf 15503794375)) (lf 8389501005) (lf 3178869))) (node (node (node (lf 1409359877) (lf 918841538850160698) (lf 1409359877) (lf 1409359877)) (node (lf 16040468647) (lf 8265060184905422045248) (lf 16040468647) (lf 16040468647)) (node (lf 729111) (lf 855780696961564720) (lf 729111) (lf 729111)) (lf 2023543)) (node (node (lf 401417) (lf 7600896311467144855576) (lf 401417) (lf 401417)) (node (lf 106115288719513) (lf 122605076447246) (lf 106115288719513) (lf 106115288719513)) (node (lf 16980386013) (lf 8781713118765142343716) (lf 16980386013) (lf 16980386013)) (lf 1153060609204256988)) (node (node (lf 10671579275) (lf 8264961092519480180776) (lf 10671579275) (lf 10671579275)) (node (lf 1581121) (lf 1098994319367241776) (lf 1581121) (lf 1581121)) (node (lf 7047274535) (lf 1153051258790969392) (lf 7047274535) (lf 7047274535)) (lf 3424567)) (node (node (lf 26940786663461) (lf 139654083887216) (lf 26940786663461) (lf 26940786663461)) (node (lf 128107668906121) (lf 8781695088973470040072) (lf 128107668906121) (lf 128107668906121)) (lf 69826572574799) (lf 3539327))) (node (node (node (lf 2617319431) (lf 954873083104755784) (lf 2617319431) (lf 2617319431)) (node (lf 4362477609) (lf 9298239982621621616704) (lf 4362477609) (lf 4362477609)) (node (lf 1826967) (lf 129753110380604) (lf 1826967) (lf 1826967)) (lf 16577798329)) (node (node (lf 14295408787) (lf 92369580261406) (lf 14295408787) (lf 14295408787)) (node (lf 105015911276699) (lf 127557510103144) (lf 105015911276699) (lf 105015911276699)) (node (lf 1843297) (lf 6789194546121779052586) (lf 1843297) (lf 1843297)) (lf 141304359002305)) (node (node (lf 105014166282383) (lf 113261912113206) (lf 105014166282383) (lf 105014166282383)) (node (lf 106115288670369) (lf 17180647484) (lf 106115288670369) (lf 106115288670369)) (node (lf 16175145191) (lf 140750642249788) (lf 16175145191) (lf 16175145191)) (lf 3293509)) (node (node (lf 31339370061833) (lf 7822320307239519846454) (lf 31339370061833) (lf 31339370061833)) (node (lf 7315497029) (lf 1153025967741452302) (lf 7315497029) (lf 7315497029)) (lf 17114718439) (lf 900827138461597726))) (node (node (node (lf 4899282953) (lf 1135020368882270286) (lf 4899282953) (lf 4899282953)) (node (lf 11289920813158002606098) (lf 9372081006510169096264) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1843417) (lf 765702100633337892) (lf 1843417) (lf 1843417)) (lf 2056315)) (node (node (lf 10671546503) (lf 6863008537417445982238) (lf 10671546503) (lf 10671546503)) (node (lf 1564735) (lf 140752454975524) (lf 1564735) (lf 1564735)) (node (lf 1925351) (lf 1098971775351881770) (lf 1925351) (lf 1925351)) (lf 3252619)) (node (node (lf 1335331) (lf 113262583201856) (lf 1335331) (lf 1335331)) (node (lf 97926681115941660810297348) (lf 738665109706276872) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 7315742763) (lf 3539297)) (node (node (lf 101716168319113) (lf 8265006138411358617658) (lf 101716168319113) (lf 101716168319113)) (node (lf 7583948877) (lf 747687708834709540) (lf 7583948877) (lf 7583948877)) (lf 141303419363565) (lf 12214362166)))) (node (node (node (node (lf 1204357) (lf 837769597188259894) (lf 1204357) (lf 1204357)) (node (lf 7315218469) (lf 9371900854828492554298) (lf 7315218469) (lf 7315218469)) (node (lf 1728707) (lf 828755800662409258) (lf 1728707) (lf 1728707)) (lf 2007157)) (node (node (lf 1679493) (lf 105563317338136) (lf 1679493) (lf 1679493)) (node (lf 7010591510958326464662) (lf 9372026976508780085344) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2056395) (lf 855774093315112996) (lf 2056395) (lf 2056395)) (lf 14020088513050138345532)) (node (node (lf 7969822190145161576596) (lf 102265856147496) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 140200686117023) (lf 1004403883784994864) (lf 140200686117023) (lf 140200686117023)) (node (lf 6778560549) (lf 1098975073886765104) (lf 6778560549) (lf 6778560549)) (lf 3260709)) (node (node (lf 88859811120682653817520134) (lf 123159127523406) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15503777927) (lf 7010591485112017682440) (lf 15503777927) (lf 15503777927)) (lf 139104127639757) (lf 3449251))) (node (node (node (lf 4630683653) (lf 1135014320964337722) (lf 4630683653) (lf 4630683653)) (node (lf 11476983951) (lf 7822347334334842257472) (lf 11476983951) (lf 11476983951)) (node (lf 974871) (lf 1071953479075741744) (lf 974871) (lf 974871)) (lf 2023667)) (node (node (lf 10134659219) (lf 7822320290746845429784) (lf 10134659219) (lf 10134659219)) (node (lf 12416639129) (lf 1062965520469164052) (lf 12416639129) (lf 12416639129)) (node (lf 1810645) (lf 765703200144965670) (lf 1810645) (lf 1810645)) (lf 14093884494345342271550)) (node (node (lf 10805797013) (lf 8855301938875533361192) (lf 10805797013) (lf 10805797013)) (node (lf 35738222010417) (lf 122607895019576) (lf 35738222010417) (lf 35738222010417)) (node (lf 16577798375) (lf 855785088431390776) (lf 16577798375) (lf 16577798375)) (lf 3350935)) (node (node (lf 31339370061863) (lf 7822257256844736544822) (lf 31339370061863) (lf 31339370061863)) (node (lf 8560262138234951729288) (lf 6272631653468280750094) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 132507192090831) (lf 13087473688))) (node (node (node (lf 10134560903) (lf 1135017070347386952) (lf 10134560903) (lf 10134560903)) (node (lf 7583834161) (lf 8265060189303468556360) (lf 7583834161) (lf 7583834161)) (node (lf 9076798002143725928598) (lf 140750643003460) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 16443580601)) (node (node (lf 14295408773) (lf 9371702681051725103134) (lf 14295408773) (lf 14295408773)) (node (lf 102816351084699) (lf 17181597856) (lf 102816351084699) (lf 102816351084699)) (node (lf 1153045214564942040) (lf 8560081977201117233194) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 141304358904033)) (node (node (lf 8191210140627843072142) (lf 138550679928886) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 869299194036617376) (lf 1062977069569114216) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 128108608430249) (lf 1071986461069115452) (lf 128108608430249) (lf 128108608430249)) (lf 3424597)) (node (node (lf 97318121824421) (lf 7822347328837284118582) (lf 97318121824421) (lf 97318121824421)) (node (lf 15906480325) (lf 792721505279934484) (lf 15906480325) (lf 15906480325)) (lf 1974385) (lf 1080971123556745246))) (node (node (node (lf 110511187370117) (lf 1135023667417153620) (lf 110511187370117) (lf 110511187370117)) (node (lf 837769598262853778) (lf 9298167931624653324364) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1777817) (lf 8781415881189735350308) (lf 1777817) (lf 1777817)) (lf 8523833403)) (node (node (lf 1253401) (lf 8855274911780210950174) (lf 1253401) (lf 1253401)) (node (lf 35738356211743) (lf 950356289807319082) (lf 35738356211743) (lf 35738356211743)) (node (lf 1990891) (lf 8707908131370195288106) (lf 1990891) (lf 1990891)) (lf 3547567)) (node (node (lf 417827) (lf 138551351017536) (lf 417827) (lf 417827)) (node (lf 112713432342661) (lf 1153011673687425032) (lf 112713432342661) (lf 112713432342661)) (lf 15906726091) (lf 3211625)) (node (node (lf 128105521225897) (lf 7600959380553625829434) (lf 128105521225897) (lf 128105521225897)) (node (lf 647241) (lf 90170691387428) (lf 647241) (lf 647241)) (lf 141303419363505) (lf 12886237248)))) (node (node (node (node (lf 1204359) (lf 954863187500105782) (lf 1204359) (lf 1204359)) (node (lf 7315365937) (lf 9372026955618059157562) (lf 7315365937) (lf 7315365937)) (node (lf 64327135043605) (lf 1044928582776586282) (lf 64327135043605) (lf 64327135043605)) (lf 1675407238955302996)) (node (node (lf 10671480971) (lf 116558433779736) (lf 10671480971) (lf 10671480971)) (node (lf 9076653869361651826838) (lf 1004399483054063624) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510321749) (lf 1071946878650122276) (lf 6510321749) (lf 6510321749)) (lf 139105067245805)) (node (node (lf 1269787) (lf 113260972589096) (lf 1269787) (lf 1269787)) (node (lf 12819325087) (lf 950367285326413872) (lf 12819325087) (lf 12819325087)) (node (lf 15638241445) (lf 8560172052492199690288) (lf 15638241445) (lf 15638241445)) (lf 3211559)) (node (node (lf 15503532199) (lf 123159530176596) (lf 15503532199) (lf 15503532199)) (node (lf 7047028805) (lf 1044909887320457224) (lf 7047028805) (lf 7047028805)) (lf 139104127590605) (lf 3391869))) (node (node (node (lf 11074084997) (lf 954868685058244672) (lf 11074084997) (lf 11074084997)) (node (lf 16040419471) (lf 9371873836529263165504) (lf 16040419471) (lf 16040419471)) (node (lf 1777863) (lf 855781796473192498) (lf 1777863) (lf 1777863)) (lf 17114783987)) (node (node (lf 1220629) (lf 8855355973274968883224) (lf 1220629) (lf 1220629)) (node (lf 864792845495894168) (lf 116010289201200) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 794719) (lf 1153018272770555942) (lf 794719) (lf 794719)) (lf 9445881521099734106334)) (node (node (lf 1810593) (lf 8265069178910537269288) (lf 1810593) (lf 1810593)) (node (lf 1441187619047669808) (lf 116011630624828) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 16577781927) (lf 140749836877880) (lf 16577781927) (lf 16577781927)) (lf 3473729)) (node (node (lf 57728185999399) (lf 9371783759039157452854) (lf 57728185999399) (lf 57728185999399)) (node (lf 13893214411) (lf 747675607495917582) (lf 13893214411) (lf 13893214411)) (lf 16175194343) (lf 1144021517937393688))) (node (node (node (lf 11208351879) (lf 1008918479804039244) (lf 11208351879) (lf 11208351879)) (node (lf 7583703081) (lf 9298086864632337252424) (lf 7583703081) (lf 7583703081)) (node (lf 6510288969) (lf 140753461575790) (lf 6510288969) (lf 6510288969)) (lf 17248755897)) (node (node (lf 3691192343) (lf 109961766567966) (lf 3691192343) (lf 3691192343)) (node (lf 1126004372998078618) (lf 950356289404665892) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 843877) (lf 1153018273038991402) (lf 843877) (lf 843877)) (lf 141304224686305)) (node (node (lf 15100813471) (lf 113262180548666) (lf 15100813471) (lf 15100813471)) (node (lf 1153027619828400288) (lf 765699906710355976) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 128108474212521) (lf 140753863868476) (lf 128108474212521) (lf 128108474212521)) (lf 3359067)) (node (node (lf 101716705222823) (lf 8855392018564662329398) (lf 101716705222823) (lf 101716705222823)) (node (lf 131405532717199) (lf 765693304540315668) (lf 131405532717199) (lf 131405532717199)) (lf 7584211049) (lf 918841537642201128))) (node (node (node (lf 900803497552822404) (lf 1144037463741677664) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 8929061901273685835922) (lf 9298113889528636407886) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 104576584825608356753915930) (lf 7010555471708161441828) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 16980598971)) (node (node (lf 10330573028832560988180) (lf 7600923336363444011038) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 69823216705591) (lf 116009885728810) (lf 69823216705591) (lf 69823216705591)) (node (lf 1990819) (lf 6789203556619568693296) (lf 1990819) (lf 1990819)) (lf 3277077)) (node (node (lf 1466531) (lf 116561655005256) (lf 1466531) (lf 1466531)) (node (lf 117111747289221) (lf 1153012773199069192) (lf 117111747289221) (lf 117111747289221)) (lf 16040943787) (lf 3195245)) (node (node (lf 8560118005452542083208) (lf 9298059835337991585850) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 6510190665) (lf 1071946882005975076) (lf 6510190665) (lf 6510190665)) (lf 141303419314353) (lf 13825761358)))) (node (node (node (node (lf 1335435) (lf 1080971125167358006) (lf 1335435) (lf 1335435)) (node (lf 11879669903) (lf 8265042170506912530496) (lf 11879669903) (lf 11879669903)) (node (lf 8117540287063797563540) (lf 140748898172970) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 16980549845)) (node (node (lf 13892837519) (lf 139648178307096) (lf 13892837519) (lf 13892837519)) (node (lf 35737953558553) (lf 950352989393338382) (lf 35737953558553) (lf 35737953558553)) (node (lf 8389369941) (lf 1153025969217847332) (lf 8389369941) (lf 8389369941)) (lf 1153060609606975724)) (node (node (lf 1269907) (lf 138549740404776) (lf 1269907) (lf 1269907)) (node (lf 17114325175) (lf 1062965522348212272) (lf 17114325175) (lf 17114325175)) (node (lf 16443547845) (lf 8781695110963702595632) (lf 16443547845) (lf 16443547845)) (lf 3195179)) (node (node (lf 15503646887) (lf 131956428636256) (lf 15503646887) (lf 15503646887)) (node (lf 110514274869385) (lf 7231979435594699227144) (lf 110514274869385) (lf 110514274869385)) (lf 1135039063399416012) (lf 3383707))) (node (node (node (lf 1613957) (lf 1144019869408149568) (lf 1613957) (lf 1613957)) (node (lf 1071953479747289230) (lf 9371900858127027437632) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 2023635) (lf 1062950677867495480) (lf 2023635) (lf 2023635)) (lf 16577781943)) (node (node (lf 1243039678052057092) (lf 9371900836136794882072) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 33539064487979) (lf 14161281084) (lf 33539064487979) (lf 33539064487979)) (node (lf 1843423) (lf 882796790993616934) (lf 1843423) (lf 1843423)) (lf 9408965512754617893054)) (node (node (lf 10551960965571011592206) (lf 102266795671606) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 141300197744825) (lf 129757338239036) (lf 141300197744825) (lf 141300197744825)) (node (lf 108807456308923179341512744) (lf 140750239547452) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3178821)) (node (node (lf 57727649128485) (lf 8265006136212335362102) (lf 57727649128485) (lf 57727649128485)) (node (lf 13893197963) (lf 882783596854083598) (lf 13893197963) (lf 13893197963)) (lf 140203773485263) (lf 819744752982736926))) (node (node (node (lf 7305658333200028598407) (lf 954876381639639118) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 16174817457) (lf 8855446071655795523656) (lf 16174817457) (lf 16174817457)) (node (lf 14564368585) (lf 8560036937906308562980) (lf 14564368585) (lf 14564368585)) (lf 1153056760913395896)) (node (node (lf 10268893319) (lf 123155906297886) (lf 10268893319) (lf 10268893319)) (node (lf 4362575931) (lf 1004407181514620964) (lf 4362575931) (lf 4362575931)) (node (lf 1925349) (lf 882798990016872490) (lf 1925349) (lf 1925349)) (lf 17248952513)) (node (node (lf 15100813465) (lf 138550948364346) (lf 15100813465) (lf 15100813465)) (node (lf 1663171) (lf 1071944681372106760) (lf 1663171) (lf 1663171)) (node (lf 15638012073) (lf 8781713156148537688168) (lf 15638012073) (lf 15638012073)) (lf 3408225)) (node (node (lf 128104447402121) (lf 7379562422871689527354) (lf 128104447402121) (lf 128104447402121)) (node (lf 1071978770998050958) (lf 1153018271562596372) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 62129722695729) (lf 1135014319756378152))) (node (node (node (lf 2885804043) (lf 6198817661073102192664) (lf 2885804043) (lf 2885804043)) (node (lf 34638441930791) (lf 9298239990318203011150) (lf 34638441930791) (lf 34638441930791)) (node (lf 2056413) (lf 8781442902787499622436) (lf 2056413) (lf 2056413)) (lf 16846315707)) (node (node (lf 88520954929289) (lf 9371810767442782191646) (lf 88520954929289) (lf 88520954929289)) (node (lf 12953575611) (lf 1044951123436044330) (lf 12953575611) (lf 12953575611)) (node (lf 7852597349) (lf 8560118009296671146032) (lf 7852597349) (lf 7852597349)) (lf 3522841)) (node (node (lf 125355601207458) (lf 139651399532616) (lf 125355601207458) (lf 125355601207458)) (node (lf 8412670170696942895236) (lf 8560054936911655288840) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1941613) (lf 3285391)) (node (node (lf 10994736881380117200906) (lf 9298077849736501100602) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 794701) (lf 792724804620124198) (lf 794701) (lf 794701)) (lf 1153054011731804336) (lf 15033720928))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 16913031292) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 4094042155) (lf 9298086856935755857978) (lf 4094042155) (lf 4094042155)) (node (lf 925793) (lf 140748629737510) (lf 925793) (lf 925793)) (lf 16443662515)) (node (node (lf 11476885643) (lf 8264898033328603856920) (lf 11476885643) (lf 11476885643)) (node (lf 93696104730989123407757334) (lf 9372026969911710318676) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1728715) (lf 8560118002699601379364) (lf 1728715) (lf 1728715)) (lf 14020088513050675347548)) (node (node (lf 119307817394313) (lf 8855446048566051340318) (lf 119307817394313) (lf 119307817394313)) (node (lf 140200686117047) (lf 140752455024682) (lf 140200686117047) (lf 140200686117047)) (node (lf 7315693605) (lf 1044931877553012784) (lf 7315693605) (lf 7315693605)) (lf 3522847)) (node (node (lf 10846928731713944436742) (lf 138552156323916) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 13490512007) (lf 8707655911099364409352) (lf 13490512007) (lf 13490512007)) (lf 110016824881924623630630988) (lf 3277173))) (node (node (node (lf 2483101701) (lf 1008913531397734458) (lf 2483101701) (lf 2483101701)) (node (lf 12819243151) (lf 8855355995265201438784) (lf 12819243151) (lf 12819243151)) (node (lf 974931) (lf 882802294725836848) (lf 974931) (lf 974931)) (lf 8523800691)) (node (node (lf 149536802717704) (lf 7822257240352062128152) (lf 149536802717704) (lf 149536802717704)) (node (lf 12953526455) (lf 950352989795991572) (lf 12953526455) (lf 12953526455)) (node (lf 1843421) (lf 9003074047650059616292) (lf 1843421) (lf 1843421)) (lf 2089087)) (node (node (lf 12550660251) (lf 8264979106917989695528) (lf 12550660251) (lf 12550660251)) (node (lf 35738356260921) (lf 140751649767472) (lf 35738356260921) (lf 35738356260921)) (node (lf 7449927719) (lf 1153052358302613552) (lf 7449927719) (lf 7449927719)) (lf 3506487)) (node (node (lf 31338833174565) (lf 139654889193596) (lf 31338833174565) (lf 31338833174565)) (node (lf 1044953874296258756) (lf 8781713103371979554824) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 13503584177088541573222) (lf 1335363))) (node (node (node (lf 2617368583) (lf 954873085252239432) (lf 2617368583) (lf 2617368583)) (node (lf 401449) (lf 9372026958916594040896) (lf 401449) (lf 401449)) (node (lf 2023623) (lf 130852622024764) (lf 2023623) (lf 2023623)) (lf 17248985321)) (node (node (lf 10268876933) (lf 7084306415907579953182) (lf 10268876933) (lf 10268876933)) (node (lf 138001528610995) (lf 129756533358700) (lf 138001528610995) (lf 138001528610995)) (node (lf 6510321753) (lf 792726996932493354) (lf 6510321753) (lf 6510321753)) (lf 17249067249)) (node (node (lf 8191075032088930599054) (lf 116560447045686) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 141300197695665) (lf 17181696060) (lf 141300197695665) (lf 141300197695665)) (node (lf 132506789404841) (lf 1062977062656868412) (lf 132506789404841) (lf 132506789404841)) (lf 3342661)) (node (node (lf 57728186064937) (lf 8265042165009354391606) (lf 57728186064937) (lf 57728186064937)) (node (lf 13758980293) (lf 8707908115977032499214) (lf 13758980293) (lf 13758980293)) (lf 16040911055) (lf 918841536971112478))) (node (node (node (lf 79791760605869319544422404) (lf 1008922877850550356) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 102816619585683) (lf 8265069198701746569292) (lf 102816619585683) (lf 102816619585683)) (node (lf 15101272217) (lf 7010528450110397169700) (lf 15101272217) (lf 15101272217)) (lf 8523849851)) (node (node (lf 12282224791) (lf 7084369466302363254814) (lf 12282224791) (lf 12282224791)) (node (lf 35738356244535) (lf 950352991003951142) (lf 35738356244535) (lf 35738356244535)) (node (lf 1990887) (lf 140748897353770) (lf 1990887) (lf 1990887)) (lf 3285391)) (node (node (lf 303139) (lf 116561118134336) (lf 303139) (lf 303139)) (node (lf 97926681115943859833552900) (lf 7231862342004387381256) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 7449960491) (lf 3162467)) (node (node (lf 128105521160357) (lf 8855301948771138011194) (lf 128105521160357) (lf 128105521160357)) (node (lf 647245) (lf 765702107344224292) (lf 647245) (lf 647245)) (lf 132507192107185) (lf 13087719478)))) (node (node (node (node (lf 1335429) (lf 864791194952532022) (lf 1335429) (lf 1335429)) (node (lf 7315365931) (lf 8855446063959214129210) (lf 7315365931) (lf 7315365931)) (node (lf 1990867) (lf 93469226270762) (lf 1990867) (lf 1990867)) (lf 68727329415253)) (node (node (lf 13691338884) (lf 109961363914776) (lf 13691338884) (lf 13691338884)) (node (lf 9076653869361651925158) (lf 9372081028500401651824) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1663131) (lf 882795691481989156) (lf 1663131) (lf 1663131)) (lf 14020088509751603462204)) (node (node (lf 7969822186296669536392) (lf 105564391079976) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12819325111) (lf 116010288382000) (lf 12819325111) (lf 12819325111)) (node (lf 15906709733) (lf 140749300006960) (lf 15906709733) (lf 15906709733)) (lf 3309861)) (node (node (lf 10847144912192639614982) (lf 131955220676686) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8486430125394151096454) (lf 1153022668803866632) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 139104396091621) (lf 3187075))) (node (node (node (lf 4630814725) (lf 1144021520219095098) (lf 4630814725) (lf 4630814725)) (node (lf 16040419495) (lf 8265069192104676802624) (lf 16040419495) (lf 16040419495)) (node (lf 103367511432038938879508502) (lf 1098975076840013872) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 2089207)) (node (node (lf 12013707411) (lf 8265042148516679974936) (lf 12013707411) (lf 12013707411)) (node (lf 12953526441) (lf 116009483894820) (lf 12953526441) (lf 12953526441)) (node (lf 16980353229) (lf 6789194543922755797030) (lf 16980353229) (lf 16980353229)) (lf 141304358985975)) (node (node (lf 1319067) (lf 8265042157312772997160) (lf 1319067) (lf 1319067)) (node (lf 11806208975238779568176) (lf 1004407182856798264) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15638257863) (lf 882806686598266936) (lf 15638257863) (lf 15638257863)) (lf 3375425)) (node (node (lf 26940786663433) (lf 8264979114614571089974) (lf 26940786663433) (lf 26940786663433)) (node (lf 1044953874296258696) (lf 738668408241160206) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 16175194347) (lf 918841536568459288))) (node (node (node (lf 11208302727) (lf 1144024269602144328) (lf 11208302727) (lf 11208302727)) (node (lf 925745) (lf 8855355999663247949896) (lf 925745) (lf 925745)) (node (lf 6510288981) (lf 1062977066146562152) (lf 6510288981) (lf 6510288981)) (lf 16443449529)) (node (node (lf 954846693886673028) (lf 100066161770526) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 138001260109995) (lf 17181696160) (lf 138001260109995) (lf 138001260109995)) (node (lf 1013431976714764448) (lf 8707655929791062081578) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 17249050865)) (node (node (lf 8191210140077751713934) (lf 139650191573046) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1153027620231119024) (lf 1099008065611399276) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 16175145189) (lf 1099008059235991612) (lf 16175145189) (lf 16175145189)) (lf 3490133)) (node (node (lf 101716168335525) (lf 8855364996966898057270) (lf 101716168335525) (lf 101716168335525)) (node (lf 15906611405) (lf 738671706776043540) (lf 15906611405) (lf 15906611405)) (lf 62129856946281) (lf 1135014319085289502))) (node (node (node (lf 110512261111941) (lf 1144030864524427348) (lf 110512261111941) (lf 110512261111941)) (node (lf 1089973376620322978) (lf 9371954907919625748556) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1007709) (lf 1153014974101405732) (lf 1007709) (lf 1007709)) (lf 17114833147)) (node (node (lf 31337759285257) (lf 9297996769550045495326) (lf 31337759285257) (lf 31337759285257)) (node (lf 69823350956087) (lf 1004399485335765034) (lf 69823350956087) (lf 69823350956087)) (node (lf 1925315) (lf 8781713122063677227050) (lf 1925315) (lf 1925315)) (lf 3178761)) (node (node (lf 1351843) (lf 139650862661696) (lf 1351843) (lf 1351843)) (node (lf 125908377215173) (lf 6494001586253917896712) (lf 125908377215173) (lf 125908377215173)) (lf 15906726059) (lf 3228009)) (node (node (lf 128104984289417) (lf 7822320309438543102010) (lf 128104984289417) (lf 128104984289417)) (node (lf 7584096335) (lf 855774099891798052) (lf 7584096335) (lf 7584096335)) (lf 141303419347177) (lf 13087801408)))) (node (node (node (node (lf 1335431) (lf 954870335600754742) (lf 1335431) (lf 1335431)) (node (lf 7315365925) (lf 9372080998813587701818) (lf 7315365925) (lf 7315365925)) (node (lf 102762974726248130400632900) (lf 1062942981286101034) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 16980549875)) (node (node (lf 13892706443) (lf 123155503644696) (lf 13892706443) (lf 13892706443)) (node (lf 9076653868811560468630) (lf 116007604027400) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510321741) (lf 1098968476816998436) (lf 6510321741) (lf 6510321741)) (lf 141304224719085)) (node (node (lf 2080595979) (lf 116559507521576) (lf 2080595979) (lf 2080595979)) (node (lf 17114325179) (lf 1004410480854859824) (lf 17114325179) (lf 17114325179)) (node (lf 16443613413) (lf 8707746005082144538672) (lf 16443613413) (lf 16443613413)) (lf 3227943)) (node (node (lf 100616656707719) (lf 131955623329876) (lf 100616656707719) (lf 100616656707719)) (node (lf 4899512329) (lf 1062924286098374664) (lf 4899512329) (lf 4899512329)) (lf 9298240007368016167116) (lf 3416479))) (node (node (node (lf 13221568645) (lf 954870336271843392) (lf 13221568645) (lf 13221568645)) (node (lf 16040386703) (lf 8265096213702441074752) (lf 16040386703) (lf 16040386703)) (node (lf 2023641) (lf 101165807665208) (lf 2023641) (lf 2023641)) (lf 16577880247)) (node (node (lf 46730922074131) (lf 9298077831044803428376) (lf 46730922074131) (lf 46730922074131)) (node (lf 1531963) (lf 122607358967856) (lf 1531963) (lf 1531963)) (node (lf 778319) (lf 828753594928267302) (lf 778319) (lf 778319)) (lf 9445881521099733975230)) (node (node (lf 1810581) (lf 8855364989270316662824) (lf 1810581) (lf 1810581)) (node (lf 1441187618913452080) (lf 127557509644348) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 15503777959) (lf 8707908139066776682552) (lf 15503777959) (lf 15503777959)) (lf 3506497)) (node (node (lf 57727112241161) (lf 7379562420672666271798) (lf 57727112241161) (lf 57727112241161)) (node (lf 15772262603) (lf 765690006005432334) (lf 15772262603) (lf 15772262603)) (lf 140203907735759) (lf 878294296917508126))) (node (node (node (lf 13355835527) (lf 1080976073842098252) (lf 13355835527) (lf 13355835527)) (node (lf 7583834161) (lf 9371873840927309676616) (lf 7583834161) (lf 7583834161)) (node (lf 6510288921) (lf 6494001601647080685604) (lf 6510288921) (lf 6510288921)) (lf 15638143161)) (node (node (lf 3691241495) (lf 112160789856286) (lf 3691241495) (lf 3691241495)) (node (lf 1126004372998013082) (lf 1004399484933111844) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 942183) (lf 828755793951522858) (lf 942183) (lf 942183)) (lf 141304224686273)) (node (node (lf 106113677910169) (lf 116560715481146) (lf 106113677910169) (lf 106113677910169)) (node (lf 565315) (lf 792721504474628104) (lf 565315) (lf 565315)) (node (lf 16175145161) (lf 8560172060188781084734) (lf 16175145161) (lf 16175145161)) (lf 3391835)) (node (node (lf 97318121824393) (lf 9298113876334496874550) (lf 97318121824393) (lf 97318121824393)) (node (lf 131405532684431) (lf 8707628896098669903892) (lf 131405532684431) (lf 131405532684431)) (lf 62129856913457) (lf 954870334661230632))) (node (node (node (lf 900812293645844612) (lf 1135039060579942512) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1499191) (lf 9371900865823608832078) (lf 1499191) (lf 1499191)) (node (lf 1827037) (lf 7231916400593078714404) (lf 1827037) (lf 1827037)) (lf 17114816755)) (node (node (lf 10330573028832560988168) (lf 8265006123018195828766) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 69823216705567) (lf 122606955495466) (lf 69823216705567) (lf 69823216705567)) (node (lf 1597603) (lf 1153019372953288752) (lf 1597603) (lf 1597603)) (lf 3293461)) (node (node (lf 2751766533) (lf 123158724870216) (lf 2751766533) (lf 2751766533)) (node (lf 8412670172896167502018) (lf 6494019600652427411464) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 16846250155) (lf 3162479)) (node (node (lf 8560118009301034123400) (lf 9371846811632964010042) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 7583932489) (lf 1098968479770247204) (lf 7583932489) (lf 7583932489)) (lf 1153054011731837160) (lf 13826023502)))) (node (node (node (node (lf 1597579) (lf 1135014320695902262) (lf 1597579) (lf 1597579)) (node (lf 16040468651) (lf 8855337980866691924032) (lf 16040468651) (lf 16040468651)) (node (lf 9003002018649834406036) (lf 801737501433020464) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 16443547861)) (node (node (lf 927828394254614662) (lf 7379517368183718068248) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 31339772715033) (lf 950356287928270862) (lf 31339772715033) (lf 31339772715033)) (node (lf 8389369933) (lf 8560172045895129923620) (lf 8389369933) (lf 8389369933)) (lf 1153060609606975708)) (node (node (lf 1269899) (lf 139649252048936) (lf 1269899) (lf 1269899)) (node (lf 140200551833759) (lf 1062972119417978928) (lf 140200551833759) (lf 140200551833759)) (node (lf 16443547813) (lf 1153049059767681072) (lf 16443547813) (lf 16443547813)) (lf 3326251)) (node (node (lf 127005875298439) (lf 138553498501216) (lf 127005875298439) (lf 127005875298439)) (node (lf 128106595147913) (lf 8560145008904202862600) (lf 128106595147913) (lf 128106595147913)) (lf 1135037413930598604) (lf 3408255))) (node (node (node (lf 11074183301) (lf 1144021520621748288) (lf 11074183301) (lf 11074183301)) (node (lf 1071961176731336846) (lf 8855446067257749012544) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 1728663) (lf 104464342564924) (lf 1728663) (lf 1728663)) (lf 17249001717)) (node (node (lf 1243039678253408260) (lf 9371954879332323426328) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 34638576115755) (lf 14966587452) (lf 34638576115755) (lf 34638576115755)) (node (lf 1827023) (lf 1044926379994873894) (lf 1827023) (lf 1827023)) (lf 17249067261)) (node (node (lf 10551960982613777399830) (lf 105565330604086) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 106115691323553) (lf 134154579509308) (lf 106115691323553) (lf 106115691323553)) (node (lf 13282128667113555558440) (lf 1044942872669356092) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3195205)) (node (node (lf 31338833158153) (lf 8855301946572114755638) (lf 31338833158153) (lf 31338833158153)) (node (lf 8634004080183119200394) (lf 1062927584633257998) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 17114718443) (lf 878301993499017246))) (node (node (node (lf 1122313) (lf 954876383787122766) (lf 1122313) (lf 1122313)) (node (lf 132504104607913) (lf 9371954905720602493000) (lf 132504104607913) (lf 132504104607913)) (node (lf 1777877) (lf 1153012775078117412) (lf 1777877) (lf 1777877)) (lf 1108019664322756792)) (node (node (lf 12282175639) (lf 131951999451166) (lf 12282175639) (lf 12282175639)) (node (lf 68723839311931) (lf 1062965521542905892) (lf 68723839311931) (lf 68723839311931)) (node (lf 1990885) (lf 1044928579018129450) (lf 1990885) (lf 1990885)) (lf 17248821441)) (node (node (lf 15101075617) (lf 139650460008506) (lf 15101075617) (lf 15101075617)) (node (lf 1613893) (lf 6125057697579801018376) (lf 1613893) (lf 1613893)) (node (lf 8855486620552901755048) (lf 1153051262549065832) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3440993)) (node (node (lf 101716705222821) (lf 7527136375461634375738) (lf 101716705222821) (lf 101716705222821)) (node (lf 1071978770998018190) (lf 882786895388966932) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 7584194609) (lf 1144021519011135528))) (node (node (node (lf 1171595) (lf 86871619387416) (lf 1171595) (lf 1171595)) (node (lf 34638307680295) (lf 9372026966613175435342) (lf 34638307680295) (lf 34638307680295)) (node (lf 1810587) (lf 9002803831672416895012) (lf 1810587) (lf 1810587)) (lf 16846250171)) (node (node (lf 101715094462601) (lf 8855337962174994251806) (lf 101715094462601) (lf 101715094462601)) (node (lf 106115691405471) (lf 1062965521945559082) (lf 106115691405471) (lf 106115691405471)) (node (lf 7047258181) (lf 8707691961886615994416) (lf 7047258181) (lf 7047258181)) (lf 3359007)) (node (node (lf 1026913085091496068) (lf 113263388508236) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8412670172895966150788) (lf 8707628889501600137224) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 68727060930637) (lf 3342703)) (node (node (lf 12550758539) (lf 9371864826031473524794) (lf 12550758539) (lf 12550758539)) (node (lf 925773) (lf 828753601639153702) (lf 925773) (lf 925773)) (lf 1153054011597586608) (lf 15033983072))))) (node (node (node (node (node (lf 1106053) (lf 17046986878) (lf 1106053) (lf 1106053)) (node (lf 7315267627) (lf 9371873833230728282170) (lf 7315267627) (lf 7315267627)) (node (lf 696403) (lf 792727003643379754) (lf 696403) (lf 696403)) (lf 16846315699)) (node (node (lf 13624500363) (lf 100065759117336) (lf 13624500363) (lf 13624500363)) (node (lf 105015777091763) (lf 9372081013107238862932) (lf 105015777091763) (lf 105015777091763)) (node (lf 2056403) (lf 8707691955289546227748) (lf 2056403) (lf 2056403)) (lf 14020088513050675347516)) (node (node (lf 6789122479188201341064) (lf 9372026940224896368670) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12953575583) (lf 950357389721616432) (lf 12953575583) (lf 12953575583)) (node (lf 7852564549) (lf 1062946276330930224) (lf 7852564549) (lf 7852564549)) (lf 3178789)) (node (node (lf 10847144912192706764834) (lf 139651667968076) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 15503843527) (lf 1153018270757289992) (lf 15503843527) (lf 15503843527)) (lf 139104396091627) (lf 3309941))) (node (node (node (lf 4630585349) (lf 1080966176089964602) (lf 4630585349) (lf 4630585349)) (node (lf 16040583345) (lf 9298077853035035983936) (lf 16040583345) (lf 16040583345)) (node (lf 679959) (lf 1044931881311469616) (lf 679959) (lf 679959)) (lf 8523800679)) (node (node (lf 1204243) (lf 8855274908481676066840) (lf 1204243) (lf 1204243)) (node (lf 101717107875993) (lf 950356288330924052) (lf 101717107875993) (lf 101717107875993)) (node (lf 14832804045) (lf 1153051257985663012) (lf 14832804045) (lf 14832804045)) (lf 14093884496544902398014)) (node (node (lf 12550627475) (lf 7600923341861002149928) (lf 12550627475) (lf 12550627475)) (node (lf 35738356260913) (lf 140752455073840) (lf 35738356260913) (lf 35738356260913)) (node (lf 6912794663) (lf 1153055656837546032) (lf 6912794663) (lf 6912794663)) (lf 3277113)) (node (node (lf 22542605918217) (lf 7084387493895012302902) (lf 22542605918217) (lf 22542605918217)) (node (lf 972888033719779464) (lf 87970460172302) (lf 972888033719779464) (lf 972888033719779464)) (lf 13503521126143666995278) (lf 878288798956634136))) (node (node (node (lf 4765048839) (lf 1008916280780783688) (lf 4765048839) (lf 4765048839)) (node (lf 7583703081) (lf 9372081002112122585152) (lf 7583703081) (lf 7583703081)) (node (lf 1630359) (lf 17181179964) (lf 1630359) (lf 1630359)) (lf 17248985305)) (node (node (lf 14295441557) (lf 7379454321087469649950) (lf 14295441557) (lf 14295441557)) (node (lf 105015911211163) (lf 129757338665068) (lf 105015911211163) (lf 105015911211163)) (node (lf 1585320401457348696) (lf 7010555475006696325162) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 17249067233)) (node (node (lf 8191210140627843104918) (lf 123157516910646) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 141300197695649) (lf 140752455188542) (lf 141300197695649) (lf 141300197695649)) (node (lf 15638257865) (lf 1071984262045827132) (lf 15638257865) (lf 15638257865)) (lf 3375445)) (node (node (lf 57727649128457) (lf 8855337975369133785142) (lf 57727649128457) (lf 57727649128457)) (node (lf 15906480331) (lf 8781713106670514438158) (lf 15906480331) (lf 15906480331)) (lf 17114718415) (lf 954870333990141982))) (node (node (node (lf 110511187370119) (lf 1080980471888609364) (lf 110511187370119) (lf 110511187370119)) (node (lf 133603213631667) (lf 8855365009061525962828) (lf 133603213631667) (lf 133603213631667)) (node (lf 1777865) (lf 8560054952304818077732) (lf 1777865) (lf 1777865)) (lf 8389615731)) (node (node (lf 12282159239) (lf 9371765731446508404766) (lf 12282159239) (lf 12282159239)) (node (lf 35738356244511) (lf 950356289538883622) (lf 35738356244511) (lf 35738356244511)) (node (lf 1892547) (lf 8707718980185845383210) (lf 1892547) (lf 1892547)) (lf 3293443)) (node (node (lf 319523) (lf 123158187999296) (lf 319523) (lf 319523)) (node (lf 117111747322053) (lf 8560027915313891016712) (lf 117111747322053) (lf 117111747322053)) (lf 16040960235) (lf 3195235)) (node (node (lf 128104447385737) (lf 9298023806540972556346) (lf 128104447385737) (lf 128104447385737)) (node (lf 6510207049) (lf 792723705108496420) (lf 6510207049) (lf 6510207049)) (lf 141303419363561) (lf 12483584058)))) (node (node (node (node (lf 1597573) (lf 878307492667850806) (lf 1597573) (lf 1597573)) (node (lf 4094042149) (lf 9371954898024021098554) (lf 4094042149) (lf 4094042149)) (node (lf 1728659) (lf 855777398426681386) (lf 1728659) (lf 1728659)) (lf 1675403390463279188)) (node (node (lf 1171471) (lf 112160387203096) (lf 1171471) (lf 1171471)) (node (lf 9076653869361651925142) (lf 950352988990685192) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2056347) (lf 1044925280483246116) (lf 2056347) (lf 2056347)) (lf 141304224768245)) (node (node (lf 7969822190145161576584) (lf 109962437656616) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 105015911309471) (lf 122607358148656) (lf 105015911309471) (lf 105015911309471)) (node (lf 16443580645) (lf 8707718983484380266544) (lf 16443580645) (lf 16443580645)) (lf 3326245)) (node (node (lf 12282306727) (lf 138552290541646) (lf 12282306727) (lf 12282306727)) (node (lf 1646665) (lf 855758700152324104) (lf 1646665) (lf 1646665)) (lf 132507057823949) (lf 3219847))) (node (node (node (lf 1122437) (lf 900827140743299136) (lf 1122437) (lf 1122437)) (node (lf 12819193999) (lf 8855365002464456196160) (lf 12819193999) (lf 12819193999)) (node (lf 1777875) (lf 140749300826160) (lf 1777875) (lf 1777875)) (lf 2023655)) (node (node (lf 12013723795) (lf 9298059816646293913624) (lf 12013723795) (lf 12013723795)) (node (lf 12953526425) (lf 122606553661476) (lf 12953526425) (lf 12953526425)) (node (lf 1810637) (lf 792724797909237798) (lf 1810637) (lf 1810637)) (lf 141304358985967)) (node (node (lf 1269909) (lf 8265060171711282511912) (lf 1269909) (lf 1269909)) (node (lf 1441187619047702584) (lf 1062965522885083192) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15638257831) (lf 1062950674377441336) (lf 15638257831) (lf 15638257831)) (lf 3408193)) (node (node (lf 57727649128487) (lf 8855274924974350483510) (lf 57727649128487) (lf 57727649128487)) (node (lf 1044953874296242312) (lf 8707601871202370748430) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 140203907735783) (lf 1008913529116033048))) (node (node (node (lf 13355786375) (lf 927853686511222860) (lf 13355786375) (lf 13355786375)) (node (lf 4362477609) (lf 7822347338732888768584) (lf 4362477609) (lf 4362477609)) (node (lf 5973385289) (lf 140753058922600) (lf 5973385289) (lf 5973385289)) (lf 17248887001)) (node (node (lf 1237015) (lf 102265185058846) (lf 1237015) (lf 1237015)) (node (lf 855786745484361882) (lf 950352990869733412) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 9445746397716005191840) (lf 8781442906086034505770) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 17249050849)) (node (node (lf 10805829785) (lf 105565599039546) (lf 10805829785) (lf 10805829785)) (node (lf 1153027620231119008) (lf 639585917903945736) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15638241481) (lf 140753326932028) (lf 15638241481) (lf 15638241481)) (lf 3408215)) (node (node (lf 92919941079177) (lf 9298086854736732602422) (lf 92919941079177) (lf 92919941079177)) (node (lf 1062970472097464516) (lf 8707601874500905631764) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 7584211053) (lf 1144021518340046878))) (node (node (node (lf 110512261243017) (lf 1144030866671910996) (lf 110512261243017) (lf 110512261243017)) (node (lf 1089971177395601554) (lf 9372026965513663807564) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 761883) (lf 6789194542823244169252) (lf 761883) (lf 761883)) (lf 16980599027)) (node (node (lf 10330428896601853558792) (lf 9371783745845017919518) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 69823350956063) (lf 950357389318963242) (lf 69823350956063) (lf 69823350956063)) (node (lf 1925283) (lf 9003074050948594499626) (lf 1925283) (lf 1925283)) (lf 3293449)) (node (node (lf 1368227) (lf 112163608428616) (lf 1368227) (lf 1368227)) (node (lf 117111478853765) (lf 747672308961034248) (lf 117111478853765) (lf 117111478853765)) (lf 16846282987) (lf 3309929)) (node (node (lf 6789194545579406164104) (lf 8265042167208377647162) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 794703) (lf 1044925284241702948) (lf 794703) (lf 794703)) (lf 132507057856689) (lf 13423108168)))) (node (node (node (node (lf 1597575) (lf 1008913531129298998) (lf 1597575) (lf 1597575)) (node (lf 11879669927) (lf 7600959383852160712768) (lf 11879669927) (lf 11879669927)) (node (lf 102762974726248130400632852) (lf 1071950180540858410) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 139104664576213)) (node (node (lf 10671480967) (lf 131951596797976) (lf 10671480967) (lf 10671480967)) (node (lf 1515577) (lf 122604673794056) (lf 1515577) (lf 1515577)) (node (lf 8389402717) (lf 140748494700580) (lf 8389402717) (lf 8389402717)) (lf 141304224653533)) (node (node (lf 3959676955) (lf 123156577386536) (lf 3959676955) (lf 3959676955)) (node (lf 140200551866527) (lf 1044951123838697520) (lf 140200551866527) (lf 140200551866527)) (node (lf 15906676933) (lf 1153029268558086192) (lf 15906676933) (lf 15906676933)) (lf 3309863)) (node (node (lf 127005875314855) (lf 138552693194836) (lf 127005875314855) (lf 127005875314855)) (node (lf 57729259970569) (lf 1071931485487333384) (lf 57729259970569) (lf 57729259970569)) (lf 1135039063399416036) (lf 3506557))) (node (node (node (lf 1220741) (lf 1008913531800387648) (lf 1220741) (lf 1220741)) (node (lf 16040583311) (lf 8855392024062220468288) (lf 16040583311) (lf 16040583311)) (node (lf 1777815) (lf 855785095008075832) (lf 1777815) (lf 1777815)) (lf 17114783975)) (node (node (lf 46730922074117) (lf 7822347312344609701912) (lf 46730922074117) (lf 46730922074117)) (node (lf 34638710399027) (lf 116010826072120) (lf 34638710399027) (lf 34638710399027)) (node (lf 1040479) (lf 8560118003799113007142) (lf 1040479) (lf 1040479)) (lf 9445881521099197104318)) (node (node (lf 120957017735316) (lf 9371873823335123632168) (lf 120957017735316) (lf 120957017735316)) (node (lf 106115691389105) (lf 127558314950716) (lf 106115691389105) (lf 106115691389105)) (node (lf 9076870068535266164902) (lf 882809985133166652) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3522881)) (node (node (lf 31339370061861) (lf 7600923349557583544374) (lf 31339370061861) (lf 31339370061861)) (node (lf 13758980235) (lf 8707628892800135020558) (lf 13758980235) (lf 13758980235)) (lf 17114734831) (lf 10940039198))) (node (node (node (lf 11208417415) (lf 1135019269370642508) (lf 11208417415) (lf 11208417415)) (node (lf 12953460905) (lf 8855392028460266979400) (lf 12953460905) (lf 12953460905)) (node (lf 5973286937) (lf 6789149506826970382372) (lf 5973286937) (lf 5973286937)) (lf 1153056760913527000)) (node (node (lf 10268893331) (lf 113260301500446) (lf 10268893331) (lf 10268893331)) (node (lf 1126002723126591642) (lf 116009483075620) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 106994141370981130044981282) (lf 8707691958588081111082) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 141304224555201)) (node (node (lf 123705863954585) (lf 123157785346106) (lf 123705863954585) (lf 123705863954585)) (node (lf 1614019) (lf 87970057519112) (lf 1614019) (lf 1614019)) (node (lf 16175145129) (lf 1153051259730493502) (lf 16175145129) (lf 16175145129)) (lf 3318163)) (node (node (lf 128104984289447) (lf 9371954895824997842998) (lf 128104984289447) (lf 128104984289447)) (node (lf 1071978770998051014) (lf 792714902304587796) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 7584210993) (lf 1008913530189774888))) (node (node (node (lf 900812294652502150) (lf 1144046259834699888) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 34638441930803) (lf 8855446074954330406990) (lf 34638441930803) (lf 34638441930803)) (node (lf 1810643) (lf 8560081973902582349860) (lf 1810643) (lf 1810643)) (lf 17114816747)) (node (node (lf 10330573028832560971784) (lf 8855301933377975222302) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 69823216672799) (lf 950363986388828202) (lf 69823216672799) (lf 69823216672799)) (node (lf 8929278100447367282850) (lf 828759092486406192) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3375385)) (node (node (lf 10773348921001831055364) (lf 131954818023496) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 7822338331541218279556) (lf 765686707470549000) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 15772246187) (lf 3211631)) (node (node (lf 8560118009301034107016) (lf 8265060181606887161914) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 630857) (lf 140748495519780) (lf 630857) (lf 630857)) (lf 9445818464107210014896) (lf 14228414548)))) (node (node (node (node (lf 1597587) (lf 1144021519950659638) (lf 1597587) (lf 1597587)) (node (lf 12819243175) (lf 9298059838636526469184) (lf 12819243175) (lf 12819243175)) (node (lf 9003002017000365523092) (lf 828759099197292592) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 139104664461525)) (node (node (lf 122889) (lf 8264961083723387158552) (lf 122889) (lf 122889)) (node (lf 35737953443865) (lf 1004399483456716814) (lf 35737953443865) (lf 35737953443865)) (node (lf 15101305045) (lf 8707908128071660404772) (lf 15101305045) (lf 15101305045)) (lf 1153060609606910172)) (node (node (lf 1532059) (lf 6863008542915004121128) (lf 1532059) (lf 1532059)) (node (lf 17114325151) (lf 1071972721602969648) (lf 17114325151) (lf 17114325151)) (node (lf 15369543845) (lf 8781713125362212110384) (lf 15369543845) (lf 15369543845)) (lf 3162419)) (node (node (lf 8486322021408760414342) (lf 139653010145376) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 119310502109321) (lf 8707745983091911983112) (lf 119310502109321) (lf 119310502109321)) (lf 1135039063399366860) (lf 3441023))) (node (node (node (lf 13221798021) (lf 918844288233209928) (lf 13221798021) (lf 13221798021)) (node (lf 1071961176328683662) (lf 9298167925027583557696) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 1827015) (lf 107762877497404) (lf 1827015) (lf 1827015)) (lf 16577896633)) (node (node (lf 10268876947) (lf 9298239960631389061144) (lf 10268876947) (lf 10268876947)) (node (lf 94905178124558541550600218) (lf 122608298491966) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 2089183) (lf 1062940778772791334) (lf 2089183) (lf 2089183)) (lf 141304359002353)) (node (node (lf 10551960982613777399822) (lf 109963377180726) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 141300197744817) (lf 17180549180) (lf 141300197744817) (lf 141300197744817)) (node (lf 13282160193960348811304) (lf 1062957271447273532) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3227973)) (node (node (lf 57728185999397) (lf 9298023804341949300790) (lf 57728185999397) (lf 57728185999397)) (node (lf 1679437) (lf 1071934784022216718) (lf 1679437) (lf 1679437)) (lf 16040943823) (lf 837759151492251678))) (node (node (node (lf 2751668233) (lf 1080977171206242382) (lf 2751668233) (lf 2751668233)) (node (lf 131954281685160) (lf 9298239987019668127816) (lf 131954281685160) (lf 131954281685160)) (node (lf 14564368537) (lf 6494019616045590200356) (lf 14564368537) (lf 14564368537)) (lf 1153056760108089528)) (node (node (lf 10671546515) (lf 138549069316126) (lf 10671546515) (lf 10671546515)) (node (lf 8389107771) (lf 1062972118612672548) (lf 8389107771) (lf 8389107771)) (node (lf 1876163) (lf 1062942977796046890) (lf 1876163) (lf 1876163)) (lf 141303419248833)) (node (node (lf 123708011454617) (lf 109964048269376) (lf 123708011454617) (lf 123708011454617)) (node (lf 46734412161093) (lf 6272631650169745866760) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925227) (lf 1153052362060709992) (lf 1925227) (lf 1925227)) (lf 3490145)) (node (node (lf 97318121808009) (lf 7600923351756606799930) (lf 97318121808009) (lf 97318121808009)) (node (lf 8781650092016033906830) (lf 1062930883168141332) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 7584161841) (lf 12214255651))) (node (node (node (lf 1269899) (lf 7379409281792660979736) (lf 1269899) (lf 1269899)) (node (lf 34638307581975) (lf 9372081009808703979598) (lf 34638307581975) (lf 34638307581975)) (node (lf 1827019) (lf 1153018272636338212) (lf 1827019) (lf 1827019)) (lf 9372081034555501134010)) (node (node (lf 88520954912905) (lf 8265060166213724373022) (lf 88520954912905) (lf 88520954912905)) (node (lf 140200686117051) (lf 1071972721200316458) (lf 140200686117051) (lf 140200686117051)) (node (lf 7047258149) (lf 1153022671488221232) (lf 7047258149) (lf 7047258149)) (lf 3408159)) (node (node (lf 1026913085091496068) (lf 116561923440716) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1630279) (lf 792708305234821128) (lf 1630279) (lf 1630279)) (lf 8389533805) (lf 3482023)) (node (node (lf 15772115115) (lf 7822347331036307374138) (lf 15772115115) (lf 15772115115)) (node (lf 7584096329) (lf 91270203015206) (lf 7584096329) (lf 7584096329)) (lf 1990771) (lf 16107462768))))))
set_option maxRecDepth 524288 in
private def p22598 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18dc27b46fd85d61bf473c4db7881236da718c4711c81107622f841c8e7312ec23084ca8dfb1bf416e8e308e6f1ce439b4ea98cda1ad2744c4b905ee3a22753c6a71ca6131a74ec4bb02a63a7271fc3af1c7d3a9617c834a9cbf046472f4ea3881a124271fc30d05a60b541338e3e9d4314bc2ae4e9f80fe008274ec0e5063235a274dc66f0d393a66318865a9d2f19947204e958a9a13dc2c386710d3135be2608d6e9d1319947448d669adf0bf46b74e6f895210723afc72d0e6a1e6c3b086fd0ebe39bc09e4e379c6e03443b1813d0e0b1ce43824e93861a0a3a748c48f0d391c8e3c587229d1f1d7437cc78b0df13a36317862b09ed3a2e2528e7a9c431e6c7104e8982223902743c4b11d093846708813c8f271e543c9868a9d0b19cc34e42838f360494339872105060c4c13082d29d071cb439a879b0ec21bf43af813d08de131a719c79b0e420a0a706c2ed1c6639223ccce0d0f313a0625f830b028e123c35a4e619cc21bf273fc6770cea13da72cc50d0ab91c0e3818e59066139f620484a7083939ee204841c88330d9c20c4e7981aa389261bc50d0b2d308e61b832b184539de20484189ceb1d843af4e7389621a62135c0ad04d535de6bb80f29ce303447124079897e0c7c2db86b880ef01dc00380789c37153470d46618a5214343304e6f8846131a736c5bd0b8613da735c5b70d653996362862d097e185430c866d1cc939a633482dd0d11399e258869e9ccb1acc2d4c5a90b5e13da731c46b0215397625b8e5c9cc31e6c3ac4e21896e388272fc4c1060603940a34e5d898e1d643cd8e218dfa1e647104e1988d63862711c4b71c45396e0ad84a5026d39663b087349c2712ec0ad8e129caf119c2aa865e8e9712ec231874a9cab19946b58e411ca71d64728c79b0f31393e2aa85fc9c9b19cc725c4ad0b221a7a724c4b70c520bb43534e478eb235aa722c3510c920d2a721c0c7026d390625b862905ee1a9a71fc1ff09ed38f618780e51add1d2e0ae874a9c7711bc3444e3986020a3a71bc455098d38d63538e338f3238c63cd872d065d38be17784b91c47125c7048e230f2610843ca875b098d38b606280bf004138ae25d8e129c530e041d64d8d9b1a1a22713c7950f25389625c82e7022e04f23a5c4a50dba133a3a4c78b0e95105e203844d082e1d246b54e23896e199470486a70f261e543ce4e21827a10ac3534e1f862a1ad270ec6790c5a12fc36482ff0d69384e2318e129b1b36343c94e1b8c5a12fc2a184f70cee16a43594e1981ba042a70bc6150c3213da70ac7610e05384e25186cf099d38461978e0f8dfa38363cd872c9c17037431c828e9c131994344459f8976167a703c45b0956106a702c4a706ce106a299c5350a66112a02cc16f0a6a0162701c50d0b3138060b88e0082ef05940bb4e01810208020c3c27b0a4a061a042c085092137fe233844a9bfb11ac0864dfb8ad237b238ac1730e2937e63188df788ce156c32e418782ca06940c34df589621a726f9c1730c0a09ba3a1c7570e8537c638887069bdf05cc26e826e9bdb0f1c1e684909bd70e0c1d64dbf810236fa6f4c3850041379e1aa841306c5379617382e511991e2622d844a8cc317842ae405980b2067a32cc659086a19823b6c7890ed9378e2b38596825304a409380209bc3144c6e24ddf895a1a723c3c5190b2d0df61ab83cb06f91c7e1aa850708260d9237dc78d0e3d1bae07a86eb0df51ba630880bb0d471ba43c3469b8d3611ec351417f82da05fa6eec0550895376e1ab837c9bb30d541b286110f0b1d043bd87848dcb1d0437287850c1d375e28e8dd582da00e40bf4dab82da36aa6d4c16d1b511c560568db48e231e3438846e38dc61c526e9c5951ba315a42b58490833b13dc010819d09ee008431d8dcf81ce0a4a0c0c16d0a3a18140c0800b04dd1c6e3c7871a9b9b072c0bcc16d007205e26e5c11f05a537260b681809b8b05b46e24dc782da14746e2c0390301370e1ab803f0a3e0de26e0c357007e147c1bd4dbf8ada080237ac167030d1ba637486f482f705b4289817a9b7b18c414884370cb936ee21b82929b73116c6dbc4ab08391cfe3c4873e9b6b18141384db3807236c60ee8daf82da05e20bec16d007e147c0be4dad8aee021c1004dab8a3a1814138800b030136a6135826d001613740c0459f893e1164266459b8b36136c2cf4da782d201140c44da58f361bf26d1c1730236047c1384da18086148c0c44d9f835e068c5b34d9d8976118c36c84ce828b04640a24d9b897a361a69acd9b0bbe177469a4d9b99f6176467e4d998ae217226cbc2d7075f19f433d84f68247048c01043a9875e10cc1d44d9582da147c0c045718ae215bc2484d9388d204326c8c11b023a00826c7c469021d1d263ad85418f2a1d2229fc54109a614fa6c6c7950eb510a621584290d4d362e25e838107660f626c4c4bb1b0f0e041ee4d858cf21ada6c1c4bb0942132a6c0c6730d4135fe1d983ce9afb12fc31c86790d7608cc16a4d7b8cf2181c1384d7981ea35de37e879b0ded0b4635381118e061d843d04107822210dc08342cf85a2123c1674d758a4215942d34d7381be04840a64d718b16164c27b4d6f824a051a6b6c5d30b9e35126b5c4b3089a124c2634d698232051a6b3c0d5027901fe03f80830921359627784db007a06026b1c0ad04dd) (q (ReplayFast.packedGroup 6 0xf3c0968dfa9f1b0c041a64d17837233fa3a2c7450e1d2f6e68b841317b53e2e2ab86589f13145c1bc4e8381aa3a0a239c66908e510b606a8e970c5210b43cf4f878a360dd27c2c6c70dcd3e0e73a84c69f03036c03a4f7f8cf21aea7bec44507593dee0c781f29ef303740874f7787020f5a34ccd711dca1a6277ac58d1de93dd623585570562197a7b9c5570562196274ac6cd1d29025e0a680938126025c0104f71811e3c6e1d98f1a9edf12bc6c881369edb1b14316865e8323064402d4f6b8d7a19b47b4c62d0d653d9e2588e1a9ecb099c3044f638866111c0864f618c523c5a7afc55109ed3d7623582b102193d6e28f8dda9eb311240874f5785e2045c78545bd8b8616f470b4f558ace16627a9c04d03e13d463b487550b493d3e22283de9e9b00ec1bc46858c0e358a07bc41501ee1a123c6c78d03ed3d2e03e808c9e93129423084cc9e8f065c31d853686db116c30e836d1ced3cfe08f86731e7d3a0e08b8e829e8b01240394f438f3e034c2164f419dca124279fc69f0d3a124428a856b0b313cf618c8da09e7711c43534f3983fa0b5279bc07f011938c66d28e510e9b38c43a64f358d8219b431c831b0d691df622c877c9e670ee42d583d69e6304940a64f2f806201ca796c3b30b8e0f6a3cdc79b09213c8617b8f211c813cae017808d002201ca794c38107b13b2e7658ee50d393c9e04480209e4b14542cb4f23876a12423bdc0e70ef53c863d08e1502813c7e23186d909953c7623186cf09953c6e2dc83da9ca7394c2634f1981be008278bc6650d4d3656233855b1b2a0eaa78ac51b06f13c4e1d983d69e23118c787c4a509993a0e33582f105a1386e08f81369bb3037c0584dcf8cda1ada6d0c18f052506560ca8dce83eb063c0fa4d9f8cda1ad26cac4450cb935f60c7828a8f370edc01047958c6219723c7c38107491e36018803508351e2e0738781809e112a3bfc3711ced1df624f84ca8ef7038401044b389663a0a3afc4b30ebd1dd62838dd88ee71b1470d44178926105a3b8c0391b291d9e1868d7c84c706b46cf41fb836a368209fc4b9027d06160b3818482d705ac131418982ce06220c6c167031905a60b481fa86c30d541b0436386aa0d8a1b2c35506c9105620384148d4f12dc353413b897204ea0a0c4b902811aa625b86a88ea71e3c3a9473d8f1e1cf2384c78f0e111d963c787728de31dfc378442d8f1610b2301c7950c051d463ca875088e71e6c239472b8e561df23abc72b0ee11d1639587448ddf1d5c37747278ef61c9a379c77b0de5135e3c684d68eab1e343ba46038f02180a26bc76509ad1d4e3b384d688e71d4c23947518eaa11ca216c75108591d3e3a7842c9d8319ac08b8ec09e1b148c0c5c16703153c2e06a813d897204f2784c01904e1106622d84a708313c1e08c814f01b2051a355c4b70d553b6e2358eda9c330aac70c426b82e609aa703c4091c0d1c7e015871e9bf30aa46fc4145898205126dac1731b69361625f8d849af705cc6bd437586ae0dd21bdc35706f5182620686088163103c058419f82de067a268c4bb09a1133e25d84ce899b12ec26644cb8976132a20fc409083d106e204841a877b0d6c1de437786ae0dda1bcc35706f10f6625e83d8871b0d641c6420182e208021edc4bd07b50f5e25e83d687bb12f41ee43df897a0f7a35dc4bf0d751ace25f86b28d6f12fc35b427182e609c2139c17304e509be0b9826e84db05cc1364d6382e6358a0a5c4c1029535a62608d68828f13040a341498982052235ac4bf0d691ae625f86b89e0b11847774ebf861e3afa72fc1511cbd3b263368ec89d770c1475d4dbf82e236fa6d6c1711b593c0e2308d829ae713046b94e958cb61964765862b1d293c060728319029b13040a64eff88ba3bf630d865a9df70e0c2254ef980260332375c4551ad61bac3b14ef7805e01c22d4c61f0c2e16a277ac5870c653bce305865c9c3f12fc3168e1e9de30e742254eef8976128426640f781ee1e5a776c62d0d8a3bae25f8e1f8cf2387a263c4b3098d3ba625c80d102791e663cc83329dcf1cb41984ee58ce219bc27b4ed5856634ca196c32d1daa03d2771c58d0b0e13da770c5b91b0d39ae35f866d1cd53b46336831f1da139ae25f8e6a9dbf1b3433684bf0c5a39aa76ec66b096e0bcc31486a69cbb3974211842105a13b6e31882ab0cbd361e260809b1b0d3ad625c8eb49db3159c3194e6f88ba39ba76bc65f0a5a112a71bc6bd0dcf18b432d4005800a1d5c3734d67897238da3b0c0d101e5107620484a908391d3625c82f71acd03de3b0874c81df03dc21180ee9da312fc7684ed58df21cc2737c4091cdd106620484189c0b10247024ed38ec61cdc19a4ed18d7e16dc35b4ecf886e112432d4ecd895a164434c4ecb8c5e150c32b4ec9897e1af431686b49cdf186c7374ec78e5a0cca762c6cd1c953b0e256869e9c2312e47084e0f85ce03441978e0f1c493b0617a82d1896e0b4271ac4b71c693afe26080e5024a053275ec3b309213a9e25984970cca3a9a146c5a318890a2e145844905190b46168813c9d7718e4754c4bf0d863aa275cc47b08fa0b4a71ec4c11c793ade16e832e9d6b04f470783329d671e641984db9881236e2758c46902151ca63ca87289d5f101c1af84149d5b00bc04647218f361c82721c4ab1c853aae2de86338c66) (ReplayFast.packedGroup 6 0x5527afc4591ebd2c760ad8b1c9e3b128c78e4e5d8cca0bbc72e501b8e0604fa6b7c3dd07b60e2480d4c238232053c09b415582aa35ba3c4c4090f11307e205835908d618b4225432798460c941938c1ea143104441f4f9988aa114443242ff823e0bfc7cc4b6d89562db284fc19f04c5427633f8490a12312f44274b7183be05fa131c1c72122098c62d81b916e140368068d8e8c7f102c1ac864d0c7e112a84dc2f521331a9c84bc42b0279097612e8352858f0b1c248509596160d42820c6730d3d3f4625f840b06b218e4820484f89620d6c2058841823e19cc248483f86ae40fc3fc43f39f9e3f4441f83e107e6210241fc84f07ce20fa7e8c35706b63f425b6c45f16d9424e33684bf06b6102c258811909213ebe1ad83591f5d42460e38b8318ee069c6584fcf86ae0d647e7508f83c205ea846c45d211712ac20d508988ba106a823c46b08160d64318904181ba112a7d2cb0b05ad0eee1dd83d89f0b1b147b44595a08216542b486b29ebf127c20d4ed3831e0c341494b318c363a1a593c5491ebd15be294856f09ed1a3623186c70c5a3e1435c8fa50d691a1e343846d0d192c76252904695eb08b40f84aed88da11c46b34ad586f60f3a568cad515da2bd41078ad095db08147694ad5961e2b541048aec96170bec6df4007800e00440464adf96162b7c107821516392b7e56a821315bd0df601d851706f92c465718b45041e2c9a56dcadb1662083c58845ad8b6616b427b5087831e0a42563cab5157a084c5634b05960a08245a24ab995722af2557cabd158e0854557508582e605c416b4e2f85c238ba2bcc57909ed07ee55a8abd041e2aba0b3c16703f5420e6f88176a1030134038507f82e2080427680209da7080c56c4b0b96762c3c1088ad8957f110421886950cb92ae655c8abe86572c2c1954b2d9da635aa195cb3116220cac596507d845e0b5a83dc1171dd141b628981e7006605fa0edc1db20d941e62718598a0ef12fc25d85f10dc141d62f7825ea0e70134024823aa0e3417447d506f85ea269a836c52f20d701340cf506987a235d2833c03100e93a0e3148e82965737c43a74b0b96562c3c1928b0a95730c9455c4193832607c2832c4971f41238e17782ed05d2238a831c4531f8541862498fa091d30bdc17988e8a0bf010c829505d85e227a282dc4bd098201f48244b2b864e0ca459545d58baa4166290853a8e9f011482946038c061d3a82bc0450311415629484bd097e159c2f085c8a0a714940c4505180fa0272827c189209b14ec825c7570e314126024809ca08f1194267504588d6197a821c09b1d7d29268218a4d07ce299a1fcc3f907da0ffc524504387c20fcc52850418ace165281fc45d0952186c73b503d8b620e1c1eb503b894e0ecc2c78371079d3d062568f40a0730e84288803506f540de28685150cad40b62a8865c96db031c20d4b5d8a2e146c34d41c796da06ec0d781c716b92db681681c103522db2816d02d16c140d681a8cdd191e080c6825035a06a08141078c66a06b31dc1048ccaa06712b42c9869ea06306a40d78c709ccf19b473340ff81fe01c2639ccc718e60824680502fa05e40c464c8213191540c610782111a7140be6398d0f042a34020a3c155028d40b60da8c54a057077c6d750298a323752813c49f08b2133a35bc6b70d7218dc73f45598ab238a2812c03d007e106a7e1cfc3098d408e2c885fca04315fc2c08984a03f12ac70d501d82e605c416787e6a0370eec0104e0588b6381280cc56b0779405e22d83ac8d0b00dc01d841a82970b5434282ce8247401c0a5814901c6048a344c6690d113aae73f86b51d561ada80ac455098d404e0bb853b0eae1c3a808c119095e04da807c48b079d403621b8447075539867308f0aa0171b5472550098c523a9a6ecc15120111d163a28360824304846ec40df81be35ba804c4b12009401e06f8d68a00b046409b50038dde1dba800c67305a53ffe24586b69ffb034c06888cc9e33038c78c4ffb85f60d42740c435086e3a027fcc4a109a13fde2be86690d153fd602e83a69fe713ac2cc4d7781aa35dc7854ff1840608441078cde9fdf08241058d069df3001c77c4fed807a3fae28e8dc89fd3002400c80cc9fcf11b42634fe58a5a14ac2254fe387b208dc1eb4fc98a1e3f227f0c209041e334a7efc59101193f7628c8dc89fb7034c0794fd99d1e131a7ebc09117813f5601b80cc9c0f047c7cc436f86de032c7034fd3854a18c47da4fd1895a16441e74fcf88ce15541d24ed98a2a3b627e6c2670c413a661528e989f970be41a64fc98a1a1a6a7e3c09b07bd3f166b58fc39c621d627e0c04d1ded3aa61378df58032002c0464d859bea12c4361866d0d3e145425f811f05fe361416a8ea90ace05c421d86331f7f0d6c2484fbd8b6e1ae27ddc5b71b093ee636d8fb7854a096c7c64fb58db6395a7d9c25b1f630bec1a64faf8b6a0f5a730ce611ad53eb61848ec89f570c242e386b89f5314a473f4449889205327d3c26500413e6e35a86b91f363e9632f86770cea14a428784f68e4b39fc35947238e4a1c8c70a8fa38f3e1d327d0c11705ea19ac72e4f9f8a3237127cec18f03e137d6361866d1be93e6e36486e68aa7154c1b483a49f3319e41694f978ab6197a7cac1ff05a93e4e048813a9f2312bc2484f8f84ae0d326fdc3b5095e))) (q (ReplayFast.packedGroup 6 0x37b425e8b4705ee273273ec45d1cf91d3674b874d0272130c0b084050c620a9417c914910023e9e044808b0ef60a4c14781991f4d1d3674b874d080a225a3a6ce97232a1d348cbc4051345465622a8405225a26823a6c7591b4a39443a69193880a25228c8cb130921463e14e80f49d2f04e426181611d2e44d636d82a51f653a5e09c84c302c2047c257825b05f6452489a8e970eb20fbc4c7918911213a5e72883ef131e250c74b8990a31b0244790518b8a9a19628c3c0d1028144d62dc91872269462622a912ca30f122c789903d06b20ebc2c783cf0a2217e289ac4bd076644d47895173861a45cc71f5185888a0f728c1c03921bd1e6e06e8639216e12fc18d8e0b052609c40cc840d0f353efe2058fbea30344b46b58a86a2ff101452f4a39900e40ec4c84a1f87de285a35fca3908022db41b38a1e8d6710042028a1c8b5f0fbc51545a98cda1afc35985b50b5e12fc204845f0b52112c00a838c9a9b353467182071a15421e06e82a7210d45f61538ed2a17b099485e517b87660f6a8bcc6f30e8110562498414a2ef0ecc89a83de9d17162c34a8e8a939b10141f789cca2730b6c89c49cf811e024478d89ce866b09241708334a077102425e83b3207a40ea75ec4bd1d7936861d98da0a2eb0f1c1eb5173833608f28b8c53b06c245be39e876aa2db0ecc7bb4e4b896216441d98d7f207a392c5ae8ee4a24304ec068889aa07740ec890516b876640f425e83811e663a8c2c783691afd3a8e27b83af1d4545a60988e04a2cf09940585165887a036c74f5163870e112a7acc4351eb13ce60948f390041458628b8ddaa2bf047c842505da0de41744e0515d84163032830d0611329456e3af8330a2b30b6c4ae51578e561c6278ac41b1e2a39ea7c1cf830e69455601e8daea2a735c4350515182e605bc14a48e785de239a8a7c325065230828a6c08f1b15452e1938c3ca29305cc0b882cea1b700f486d4ecd8d7e19b4766514788f61ad28a2c5170a2a39da8a1c2f11acd45062718596a27f44fc1ff83e7140544fe4f583ed13e113be27785969acf125c6b347838092008226bc4d70f050dc61b8841ea27b0954198513b85c244e612483308e07022c3bd43bd80fe0ef209ec703027944de1b38b6c9e5f3be4797513588721242899c367075143f6702808921f944c618a8e06a0370954048901aa25f119426650fd86de43f47ea512d892e131a895c2ef1d4d09461288334a2530b9c175893aa0df0bdc83750a9823e42a2584c35f13a12a8658480a1154115660378558a24f18ec77d51258c720c447bf43758a2e0dd2734c49d1cd1448e2bb83bca2430ebc2484fbb862a3eea6f4c3591bd1447e37c82e322353a2e3198eea88b311643428e8aa23b145c28683a4a2371cc419951198c720c6c35d51178c720c6c7de46cb8d961ce288ac203192d27a6332866913d1444e2f1823a9cd70bbc17589d69c67093c49c424384860cd2130c2611c651e4e39784710f25052633686bf029239aa002c0050e2d444608e8490a21f443c4f182ef141d443e17382f5148143f63bd90fca21b14cc0cf509d89e213b41ad909c9eb7077c6eb403f807e3d6a1bbc37706ea370c01a851103ed442e0ae86d706a5442601e8fdca20f136c26e867ea20b02b413851038956107c6dc84b91e99440627084ef0b313d7e6a68d21041e3292745c4591d163c547af50ff825e124287ec3850f113fce26e8ff2a1f7083c65350f98ada080287bcd2f19fa083c643419d82e609940ce50f5a1ea0bd417889d6a1eb283c17b89aca1bb43744ab50f3886a10dc14850f184ae0d4a876c2ad21d943be08f867905a943b612b834aa1d70e1403483aaa1d3012403840e1831e0a2c14980e104e1439e0cc82929f2703447c950e588621242871c4bf1b5a02042488677040112e628a8517083d11ce25c8472a1c30e141d640f385ee03ca86fc0810119437617a899ea1b714740bf50c9895636e48644fa38e023e8a86ccce519a6083c63650d787120f7a86ac339188d434e2558490a1a340ac64b4f539ea607da867c08f215536ee21a8dba9ea73d4c03950cd86123ef277ac25b06a1052677a869e81c704646b4814900fa038a40dce5f1291206640c881b0041432e0268074a193370c20f50ad88be42b2853d0a7007200bc0fb49b3886a10dc76948ef81a23b02473c2eb05ce26ca471c8e311ce23ba720c2dd1c1d38462308e289aef0bbc70884711c6903ce06980f31aee1bdc2388e511c813f5606180cb004128462c085831421367e3608d9e999b3f5409b4bb798f23fbc6664baf977a2ebc1048bb6a18f0804862c4db1b91430e1ac840b08954306111821f0d7542fe10c8217052542f606b80b0a177340c63a82151a2942e606d805a83230e140c850b782e605bc14850b59a06342c2098bd6a1670bbc17488ce91cf0b9c473451b8956117c28d50b1809200bc03a4da18b723dda239c11708e51ef618d863901ba0a9c6d047bb8f761ef401050af81b6019c084451b96da42b428d868506f142b60638db6a15716e46cd50a99ece00dc33982d5214f07f404640e381c602ac01048e785ca0ba44734ff7893a3fda790c0d51e4129262b6859891d30bb447443f987f2292207fc03101fd3fbe1018fee983f12fc60f50a58cca3922851c1d51f81051e06c8146a05700cc815415581b2) (q (ReplayFast.packedGroup 6 0x226c07f8095082a106408b80d122d210145428d6b0eb2369409d808f0122362c53e44199f4219ac17a849709260fbc20c91691125106674284050f421aa42d0916d14e229ec30d8418882b04e4261816101fe025420a84050802298220ace831f42125c2498401082a22ac44e88af08471174211441588023e8424984971d0603442028ec1138e295c52f8623054a11743688efc812b03fc035841512ba01ac04a8405114d02568b481390986058403589cd080a15044148827135e28246c5916d054a18c46b585a10eb21aac1718095046a1c0c1494541880a0fbc501441580d603fc20a44238da2186c74c4415880a10044f840ff8272130c0b086db082a1d646b585410b7e3f3c07f8fd31062108c21084551d8222ea418cd6b225a0fbc4098e8310da46047258a74902727544098e4b139516fe2a084150eb210046b581390986058436d85bf1156210c4228455225a0fbc52c8e4b149d16fe200883111463e8424b89788a8310543ac8d6b0272130c0b0806b0a8203fc7e98a0b114a27344d54541880226a4450883108aa44b44f944159b4a21a4458806b1076368420a8d6b07de27fa20ac139098605842df80d1082a38c41f78a06882b11543ae86f90eb6150420a8297055a0a9407a805f123d105623385550db63ed432c84450c62182c1d28415135526a66b5840113d922c66d281390986058407f883b10d3045c19588691e36023c89048a3880222c48c48a6290d33694195889b022e034409d8091132103fe22e86db0aaa0d9c70283a9074a1114027865f055a03fa41dc13909860584035840113ea38c441d4849854a3e3241dc6db1f6e26a2418c6db0b22186c34d474d87de10044f545bf87de228a195c1171ca23694335909a80d701ac19584bf109e047c3399085095e1af474390331d161a7a195c06b0ce61d340ac88310b7e3b1419545bf937e047c0358673210a1d342578ec506e621a425e8ebd109e10342e285bf1c2e454a418c06b0e9a056441d88310c620aac25e884f109120ee03586730e9a05647628373136a1d646b5883a937f01ac339874d02b2270c76289bf065718c415580dd061a3b4c424825f0656213a4dfc3730ce63b1408f84af137e21a64e78d6b07de21a24e7c75907de250c7188990937f12f475e89bf22ed270e03586730e9a056408f84af106212f475e9177109e10ec4df82ab109126fe2e089bda0fa0b4a418c3730ce63b144de863105560fbc4188849823e19cc8428848937b46d43ac89b5880a291471889bc86e7031c737406b86e626d40354835906a44dc539437386e60fbc202898c936b18b4215c5c71efd0dce776806b8e9a0564035842b134a1d340ac806b08d610ac26186e106e61d340ac896d236244dc2028833880225da215c4c30dc20fbc235842b06e620cc4a588639c621d646b58996906744dc200917e885711ac26186e106e620cc43189b5089a10ac89549b58cca21a4202840113a6295c8a68f2090d310145384863a15a182c7174833906646ba41dc405146d20ce89b86b286e7037431882ab1db6196c287883301ba0dca419cfcd1d25203e1778665106644b421086a7101e1e8a035c74d02b201ac41d874d07de11ac06e82ab0c6221a486184bd10c521a685b8849861a3e9a41ec2ef1c4120ee08f84af107620f45238a8713b235ac06a82eb0eb20fbc6d28a7f1ee2050241ec3ef107a1d646b5886910d629cc8b5840114b120f66d28e511c6226fc4e782ef027f04fc0a08471085120ee08f84af226e0fbc41a8401109120d62008a5290670bbc3b1880f8e6e44ea035c74d101e04c4155863101ba42dc235811f217a04344198fcf00ce01ac7934833811620ca1b9cb6d018e44dc1b9810d10670c347698293033201d2407c74d02b2047c2578a391f86203c8d882ef106638c4396913a90670bbc41a844d106520d6177811f095e205440989cb22d6270c22988339fce44ea407c80f146620f441d916b08022882407c4971456203c72a8833106a45ac831480f901a203c8b5840113693f0e3a68159147246bc8d8918d235d28e608f84af215a2db489b860b06ae0fbc7e18e2f14713f0e08f84af2076467c24b8fc308a6257a81dc80d207626da515d1b3145546d66b585aea31b1994215912b089a46344a2442b85de10ac21084b3896644ea8d9ce55136d418e4dc9063143146c64a689990492035417582e1089a12cc19851af92da24f472a896490932124425903a94ab10041f78a549eff0c547bf51ad8aae197a355cda51ca21aa43558471212d46ae302851d0c413f9e177872d0e6a12cc7288e751fce10a28d4cb2703ed2cc63688b30a34f151c32f51a59d1e03c28d1c5150c410dc67f583711b910676133819ca3431994345519f907640ec519500b8ce6402a2e0c40f081a09ba2ddc5bb0b82385a8cec0331fd544f6170913ca3370a6419951998b6e3e128cbce75225907d62ab81f4968f1bdc37c8da50eba2d1a8cac6731d8910561ae8414a31f362c114916ca1af0ecc86b474d8e9a130c09c8e1d02c13a5e02f918e9d0b39d470a8b47a02a11bc77449cd88aa034417b86291f862bb423782d08e9b1d3433984c30272058480591970e9a04e426181610ce6402c08f84af05f60b543688e850d3e273415286311f9642fc21e84431bd92736339811f05a612bc34f8df3081e) (ReplayFast.packedGroup 6 0x3640a28a5914a2031405f8efd0ffa1fec0494efd87de294405f80c51dfa053c06c81450fea1fcc0494a5f88d618b436287730cad29465288a5e9cc7124c24b899694bf29647318f0f14be267a787ce631dfa297c4c8c3ef1321398e06c814f1cc60ac414b8e191dfa3c1c17183131e1e258c4a1891312a6093c3cc8edc9e1f0fbc0a78efd14b2262c80883e5130129660a78a589dfb053c06c809b02893bd60ad8a5882773ffc09d4eeb8ab63ada769c6d709a1183e7f2855c86130c24157846b0c1d16f62de8f6a9d9b447c0774ec58df2446a6bcc29f1af13b0608b8d669d6f119c1d646bf8c5a451c35f4ea582e605bc145483589fa20d2749c43f0866111c21c8fe503da0e742ae4e8b829e051273fc189209614e273dcc07184208245f345f58ee617d2732c4bd095e45da72ec31f01361aec245848f07be111c0a64e4b8b821242042cdad0ada02141004e3d91be0b744674e2f881a09c2710c04d20cd38361248245049a24aa705c4d9228108ee0b78171047537fe06b916486f711741bd4d6d8aba18c46ff4d479ada351c2ec8d4a9bcf379c7f88fef1989379e6388c91040e318a471c8e31ecd363e6998c97034a33026bcc05f08a235e483d4d63815a358c17c82708b5716ac7bb4363804613ec1cb841306c6362e8b7853c9af70a94318828e81c700dc0714d1d88aa3a9a642c2a302b23a9260dc2fd02a20d3a595c4d90a5e2afe310865c91c7047c36886730d1a3a1c30a8d6311c60b4a543c6b905ad1e5e8cb8796950b0c1c77a4a7f8dbe3fe2307c6c91f35135e26b860e94fb18b43638eea94f73c8c27b4a7582a638f2539c4630d9e133a538c463099f12940a984ce8ee71dcc33a8f848e9b125c22a8f830e99298e18d8ec894c31b1c58e4a5f863e3c1a52cc4651e1d295e3968fe70ebe394452ac4211e75294e1878f06949f19cc08f8a4e93d70c644f5452b8d3a196432d852b1dc929461838f0680cf036c0338d8e949f37b43464a478536383251ecd4f192e28ee1058ce48893112435d4a3985de1aac7734a379afe3ccc81e87858b1e13da374c50d0cb10c9e8a58327229e30d235cc2fb040112e631686b888b712e420f8e7b0796116c7a645798816103424284870af1184e28386128dcb14441bd46138826379c3c286128c03104c3728de68153180405486e894672fdc6238a2b8412306a510ca19187a0adc15e8c0c94330adc15d8c0e80b314bc02bc059033e015c2254a0b965605da008ca1b07d628b2004c011001201d2504c011001201c2503d0e900923c1c04e4a038a1200a40bb49ff89fe05da4fac1a502ed1d3614d874c93e70a6c7ed49ed88d237a40108067074d27ae072809b0d4704640a6410b82163e040834611818e056480f40b98152104c30080b90d4618423bac6010ee9276e0d381b9196527665cc83971a85275600e800f0119274e00d800d0119273e2eb85d31a39272e302826c81c704c407149c787f610044b749c389f2148c1cc85d90a7526fe27e816713730d844dbc73d0e2526d60f489af820601c24d5c50b0e1205da4d4cbeb123f080c60648e78aea0802471c11f1f4922c626081191f7d044617786650d52044477448af8c5e18ac27b8e172315229623184a50995228e235865a91434224310486d98de32140d78c56907719b425186c10d390a1631482848d1b12c482043118812103431040df86221a32065c11905fa037c70d8ccd0196038a41ac39706c10976156825c8d671acc50d840314791e6e1768eb321491d361728eb68d7f118c36384ce883318b43628f74827f0bbc09f409588321e6c04a815900d610046b5883510763e8474184970d7e0dcc4dc8a1901ba18c4155874c8d7f35ac35f483b944244dc51d483593b644dc4f048138cda1af42e38f688f37106441a862d107601ac40980dd05561d342358fd1055603742e387bd0636446442e8e0b0cea1e6c0868075001609c2409c7591b4a204c41d81591eae24f242ec09921ad216e06e8631114920d63ac881310760564195896c902701ac41d8159129d1d366c5916d046a08dc14945af8d9218b47d5441980d610641f78401080a16bc436874d1ad6204c42e885b106921761738117092e1d7c89c481390da35ac035841907de100420285af0e9a045c450883506e6217453a8a71149e3a0c36685551db6204a450cd6b07de16fc52a913714e91d361f7874d226e35ac4ff486d88320fbc20084050b5e228c03583ef12a516be0ac806b13be285c51791370aaa16bc723846b1b4a3d5c4db82ab1eda21b242dc37310ba216c4508a70914b0aac85b48a385ce1d8c39b913891433994766479b895e031409580ad1af61e6a44ec54f0a8e39fa436c32b146504fe7288da5027d21a643482f505ce28ca434c9df05de281a430c5550b2217d242fc6cd1cad210e075883b812a130c09c81610d9218b47d584188eff187422e877e832301a40c8483191ce238a093c127217918d631a8f64904f11a4857470389623cfa2dfc4971cb910b625b842c8a832afc83b4419812a04e42618161095e10642a083ef08ce18b436483090d721ad42458675080a218442f8e6d06d240dc1e7454188320fbc202840114a1106609c84c302c2025420ac62d0d92433209dcf4f0d7103fe1b3836f1c0a116c04480b3018637a47fa80f0812b03fc04a84150832)))) (q (q (ReplayFast.packedGroup 6 0x214c5238817209a119c423835f063234da1fcc2e909e20ad427686810cfe22c425584a51f3212bc16e912d0e9a0fe41f0881087f31d8c39b832f053e1d8c39b832f052e3cf41f287d287e71fd412882b509da13c41fc83f30f9a19fc45884a5095e21c41f0885687e70fe41f987b883eb0aa412c81f487e70fcc17487f514e61f3c3d187631dba219c3ed868b102e211c233904c8d170d5c81f8d6b0d151f6e1f587f48f9f1cdc1f982e922710fce1fc82510f9e21e441f8a7310e635ac3b187370fb60fcc43b480585523cf23edc25114e621cc3ed82e5103e413423387dd880221323edc25104aa0ccc14b829b053e207c79e87dc87f31fd412882e71ce2369438287590f4620141fc87db10ce21cc6b5886e90cf19ac2d186a88fb739c46d28759100a0fe43fe8d6b10d61a2e1f9886687f31fd4128880908c612ec4028e710e0a1e8c173813901d619ac74186a90d16168c65b83f91e3a0b9c0688875113a35e43ed480586ae40fc402483f86ae21bc81f88788d17188c318881f05d21a9a1fcc83f10d5094612883f90d160b9c08b8d670ffa1fd400e80170d8e027416e8fd68d1709443dc40e981d6003c00f801d002e03a47d3868b0f761d343e4468b85ba0b9c08b8e0f1ace0a6c40b43f984a218b425f80eb003e005c1fc80e9196e3e9c22e87e505ca1a2c3e6887110d61f5608b8e608d170b9425f835b081619b425884910ffa044c3dc8e610ff10fe6531880484a31fd4329825121260fbc43842518ca61ff416e87f504a2126c3348d6b0eb6389c345857b0faa18b403c91932096119c1fc884586ae0d6c40ac4af079d01e631680788fab194c84287d480f31b1403c47d5a1262012329c4630d8e133a128c25114e2426c329909310d5194e432862d0e9a2054825846707ce2112128d09b0c5a1af436286c710d6219c4328f9905ba1d3489688150ec6412c39b86531e7a1f5414f8250a1374284363862d08ba412c1ab903f21354286316845d209611741ab903f099e426e40287e5210b1d343fe507d8c623e9a833c2dd0656296408b8791022217448d05063823e0c82827c4bb109d3e9e25d84632185305660a8fa6a09b18c4825c4c101ca430a81ec4870902112a81dc2e7142540ce2548e768997128c265501f9ba230da806c4630d8e195a805c22f06992d768508b5ca00744b42108f1696bb11745ae4fff96c606b462c4cb3836e32ca7fdc4ad1d793b160698ec49feb186c34e4ec580c2115c14d8ec501e93f9e1d683a906d637a27bcc09b1e3533ee0d28cfa9e73457c79c489d8c620aa47f34305860a18e415286c9113a1ad2723c2a31ef110962128e468e47035439182849fdf1b1488b4ec785da38c414d8ec69fcf118c36c91ac9dcf0cac7734db788ba36da745c0d91d153ace33282dd05d237c675986a882cf37c40b34f3d81ca18c479e4c01a04a3faa5f1cc01037e2f8a7e9c62f0a86197a6efc66f1bbe3fca7d4c2f9069d3a56254845d0c363a5225cc50f097120d60138834996f005c00f80e9218522763168467113a197a656ccb7037632b225cc62d09723ea435a4fc38c5a1dcc82243098c5a0c220a2c40f08121224666410981b2053c0a290b102113b2e22a8e9781a63a5a5aed03f0c3612a45ae8eca9f6f096c7fd4fa5a052375c34d4f718ce6402c08f8ea905a53a3e74789f29d6314342f085969cff159c2f285988d0715ec7d286831f4d36c623184cc9b2b12443368d98937f148c0d98e7e8d0726fc341820d0ee230fa608c5210a763dc43b44c0b80763eda5fcc45f1ced2f9602690a3033e01d406e8eb08a0706d42814bc9805e01f485882291f8645b404649bf8d06081c1068fa50af63e9c6108bc90342077c0f081cb16ae31045ff85038a460e5c0138503137e059c2c0904c979315ec7d281791f4d1a0e7d28be50d06302c6068039042636c4603468397f21a0c7d28be5052e30446d78dd5007a00cc2898bc916a6403460981c901da2202608cfa517ca371c7d28be5181a084c6038bf903be1a0c14b8d9497f33e943b88be48d073e945f286830ee23042341cfa517ca3f4c7f38fef034207740f08c1309f2072c5fc8523181a2d4c1cb80270086302c6e38c190d0614f44bc86590ed21dbc36887110dde257c786829b00c93fbe7d2817917c93f4e7e98fe7980e084c6064fdb806636ba7e9cfa520562f9205ec71f0056104c05e4fd1809603f40384fc3844a281a7dfc1a90a46011482743a1a07207b41d090ad00ed39fe0228e7e9d43075c7504fb780fe12441e2808c9f4f2f945f8820d17d536e66dc83e507f6262a6dcc98107de25f21bcc03b06f236e46ed4c15982a3e9610a915c982b30541048c429f3703b44494e038bde380a4d5c9ab0ed53e362918e7e96e300cc5b84f8389d618827c0c53d200601927b8c71102cd362e2918d8a9e9f077432c4f3f89d6167273dcf3f13533d3c73d8205135102f68bc80bc9ecb0e3c0394f4f9e7e301c5f2820f18193cfe7cf8f329e77166c2cc84b10ce201fa799cf331e7630541028c429e77084c1038c0c9e67301c614820d184102a6209802b01511dd6209802b0ee91e76127919a884f03748be442585de1aaa168c427084a0b42214c79d0dfe19ac2148e249e4f119c31882a91f2d3c8e21080f49e1f00bc0394efd9e32112a52cc2ef06560b747734a51829e) (q (ReplayFast.packedGroup 6 0x1424012818f02ce05da0b5cb03031e060c547802504ee09cc284818500062bc40bb870f0eae194457d82b704be172c0b54183831e2c0c13b82730a1206140018af103d200bc12f8bc90bd62a6c57f84d30306282c572418f831e2bec0d481c115ca2a3c01784d380062bc40268185136a2ac215bc5230a422b941118afe84ef06140018af106862ac2139cb0100062bc43248b02831f2c0c001865115e1000e001818482d70e6429d4003800620ac558400395e6000c572821f15ee0c94244848705aa10f4110814d153610e4242822307be2bfc21d90c1081a103c0b58273031e09dc46288f311f606fc2d18afb160617cc47b4277812221a20b5caf7064a0a5c21d843d15de0a3c15b8277134d000e20480030a16141457c837d15f9000e001816b044a06160c28af282d72bcc0b58185841e2baa0b5c1a5030a05ac57c802d1536282c57f8227000505ae38787570e1a1bbc0d284090076134c57d90390dca2a3c1c7802500861d440b544d388120df457e85230bb214e20c2c4d30309000e00184d38a1213fc5808afb0c8a2c0a001c0030e261c240c2c9f5030700a40b5caa502622ac2001caf704f6069420480030df61c1c0b58f0d03162bec26989f5005a009457c9039151d05ae0d284090002010c4fa89ff151e142c57d903915f1000e57b827b034a1bd457b827b034a13540c18aef02d6000c0c2418388760a5c21e818305261702415c34916051e0e017840b081e01f43c1482390462b741068ace904708541048afc903f2aa40768a94903b10bc872474f8a4a1d3c40cd1570b4d205e20084051499204620490d29003113c75747f588d201bc71447db87fa101452546b1888a1ac41eb47d587ee28723e9c98307ee25da163c2c9058d1f3e37086450d411f36154826c87370e6c1e747cb8bde166a3e4c2ef14ad184e01586128f8f1b345ae40a98a0e02a23e2c6d51f6d097636d825c8f771b3443043658a160d923dac62d20191afe2b38eb08b571b1c35f43b9877216aa043c08722451dfe253877e893f3ebc06c423b847645ca1b8c4a706e1116624f84588f670bbc8374365805a0d923d8c6db1c9d1ebe0ac82a306951eb608b849705ba456a3d3c19b052518d633d86348ea303b40324705895e12ac6ed46ad80760df41e590171f1118065ed8d268893141c30043f388920fcc43681ab036631da224c449195a06dc0df8cb08893315c62a81c518b50fce0d181a919f5055e5c681a71911050626d8f82827710f4248412b98a6173c6284113863e171c04d813b1cba1ab4224411182b20d2a06cc0d902561ee206cc0d90fda1d2c0ab40d981b21fd40888113028220b41f88fef1051050608987511011044e0ab84bb01b21fd408981410fd20fcc427887487e71a2c82783e510ad0506089815701b21fd40a088290d160f9441141418cca0bbc3528157022241f4067812b0fea007400b809d0122050438287a30d520c345e186d907e5044e1f887f48223055c3fa800f003e007400b811102260fc440c475194fa055a089c68b07ca2042088c15702560364088875102263c744154113905a0bac25d840b0d0242943d08e15094a42740898f0a8ea3118c25d862d0d8e2c7465b411182ae29f40ab87f50ea2413c1f883eb022221d23a8c809214a1e8470a82eb01aa1fd40488140825704ac3fe81530fea0fc42528d9d10011ad623383a48cd31b6c54244cf88a6402225ac4a721110fe633c84bf06b6102c08f8f908617104c5ef41478616051a1f9c8010b4620221f3cce1199e083c63543e382a22a121f0c2e50fa90ec66728d0d040e353a168c467055a3e5a146cc3d143230ca128c1171f2503663fa80d907de1ff2074c2270d69036606c874b0fd9036607487ab01b20a340ab84bb208e384c40e40d9851a055c06c825101d20b445308e131d0621e2168c27508c612ec65b862d1d061eca146c15701b2094407487f5051a0b7408b82e707ca1eb4345901b0f610a360ab80d904a21fd414682dd022e0b9c25d9047163a1b6480d8948851b055c06c8251022e1fd458e82d11d120a32168c2dd022e0b9c80d428d8d8e1b6443b415782561ff206cc12b01d20ad406c87af08c6130420584a50232133c53986c72139036609587fd01b20ad427684f102ae38ac33f84a51161094609587c901d23bd43d3412b87de1fd206cc0d9183d04467e7884a81d309443fa83f307c2202417482dd0cd2291c07481110256045c6b387fc825704ac14f866905ba291c07482e90f921ed4711860b1bf20f9c3e1412b85d20b743348e41065e38d43e487350842465a088c40b07e61a0415a825109761fd4252909d02260f8440482dd0cd203ac25a800f002e04441d8849d07c604ac3e586d9113a1ed4038805f173104ae174842905a21d42088c40b07e61a0415a825109761fd4252909d0226118c1f0880905ba0d5c27684e707f204443e287c70d16106c2e487cb02560a32088ce4102220a7c2d18801113a1a2c3e940e9801e007c00e801701d21eec31188ee87f3126c1fc87c51c82419c14f8855113a1f4a1fcc3f90d17118c36c8d8287f30fe43e585a304aa3aca1fcc49b20ce20021f0c4f104a20ad427683f30d0219fc3fa88b1094a12bc1fc887307c221621fcc7f504a213c415a84ed07e61a0433f88b10956129425782dd0cd20d5c17483f910ca) (ReplayFast.packedGroup 6 0x31a66a78c3398662a242c08a6a98bf05846234c5b89ba13ac2cb492b925635f44a44c579b021a8447388ba98ab1a0c6214c39805e3d4a619c57f0b0629a2521d14515f122fe0d68c5c807b3f6c6d7803d020d22d626e8f3e8f4f18ec3d348b3916a22fc2c188b2916b15fc2c088b4944f290c2bf8581144d290e5218583144930c602f890a94ff30c419dca7f06764352618cc351a660d046954a7f94fe34ea616c3450686311a3d6d06d173109e609282788da714940c491570b491b0636986c113451c8e17387ac8beb0bdc39144498d8a17d2015c02b0891032e0aa80ca817300ac05c4c1f918e35ba280c6310a01134e31884d29833174c834414588ee05124e1c1b513852bce1ac8af285b319e416c46098c5618220c7c5e3031d2f960178be4965713945954a37876628da608c1ef235126ae01489aa981306d46084c018d8a3f0a2fac8c70be9141e2218dfe8197054406540b98a0e02e25fec4ff1f7d2fd66ef869a88530bd42144be39bd20eb25edc3d10e9d049e0608126978702cc78a4bb7897a18ec8b14af389be13c45794b8d84aa2bd2531c35906b6298a57fc2e702790a6657f829896bb0c844188d3a969b2a947bf44b98d8a12e23ccc2ed0f3103d602f829f01e92c0e2da8f8494f70ebc53d4243853e090a580c3d901b12bfe14d829f12452bf62aa913295f7082c6a74af99ba2165a57bc35f1a8528e62d08a388ab311a42ac4af585de3b9a538c44514e128065008946935b0bb417489ac95e716b41ad8fc701b12bc61548f8a95df100c4ba4699895a1a62575c24f12312b9604d917a83df05bc0b681ee862f34ec1948d3285b30c5c09282d8959f040c62342998532227a558cd8d22590a6614c8884954b171c06c8e6c94030a6448b44b9897e3b6c42d9047063612e445149efa27e283489f89ef227e0fa4500432d81a60a6c176832c95370bb47624a8f8cd637c2541c5830b022a0a542c2a50da23ea2246c48b091a0b4a23cc47909161a723c2c7851a1a0cf469d478586821e1226bc2e905ba135a451c2ab0c62228a43ac6d1060221d253fc34718791e161a48d00836f06dc1f945898b121e12538c06f1dd5298e1ef80d894af18b435d4a499a1a0d1c610479f88aa392414d879901a61e7c37c80a301e91d6e18380e28c4f1864524462582b2311a280c0dd055642fa26bc665092e1154711912d1d4e1d643ad86250c4e394471386a9234214042b084d68f33392414d8798949b128c769478da04a1e32065c0cb05fa4522523c15d14fd28865cc8c970382352250cce170d3527d614c87e0936b30645fa8203185926be7ee8feb0d3524de1048cc892632dfc1048b7492430ab41a948fb8ce60b5a0dbc8fb036e076c4908cff034632e2490c1a5196523ee6448c7f038606ac5b581db18b923ce0db8c8918fe070c5b541b791e62e340db8b8691e706f468b48c9a1b2232488a8d0c91933f841028c7e918f0d641ad83d701b122ee6f388bb118e08141098c68918f31e41068c5e9177379c7f88215176d07960f2817a9173020445bcdbf11ce1a7a458caf50bed200604086b88933126440048af915e320466a820319ed22be4578cc3041e3182457c209040a31ba2d6c5b901b216b2441c46b1fa6385c45788a290f300cc7ee487588d63a6406e8e190e2a35ea438c08120fd048e049812290db117c436486f939a2472436c4a90ee23004819486b8066073c6d74869980239da433c6311d9e0a4a432c06f0ab607da430c8e7092121660e18c8690af150c70b48559e120802147c43d08760a3a427cecf1af52136220828e9097047c6f64637823e0b522e1c5c30c6e3dfa423c84717c62ff2423c847187206945f74847835206cc5f441c9986a2d5c0e48c408af3018446342b9880a0fec498417f807a441426e817e851b0a3451085790572302241fc4a509a1129e253845d1ced20b633686bd0d3d20ae33c82d88ea30cc439687351ca239d4801470f822e0b9c3af832e8df712c46c046ed89b241e2304c6150c111b9622e844a8bd7119c1d345a381b23aac2e44579944230c215ecd3b1a520af46724485a1b6121229cc1172285134e15284d31d311426005807489f7379489488ce89ab13e42b08f510a71134e287865e890b05f428e88a086eb103c7174363a122036215bd0971e2d09e6189809684ef17e43704273924224dc17b88c883a72aac5a684131691063e2b385150d2a165a01ac409087210bc8b08375006a0eb20c2c03303c626ba0c0d16f0a75059e21e842f021a04c4087400382ce2bac5798003159e3e7c1098afc82cf000c56781671bae06145478003159e059c7f68aa5004606840e581dd03c22b945788afb0086148c0c78af9072e1d443768711031609d413c818115dd063e0018771159d059e0018acf087610bc5808167031e07740f0865c831f000c8aa8ace82cf000c56781671b662bc20b3c185151e2a940118003159e102421e842f052e03b408681670342072c0f08ae515f6010c29184fb06c62be46e0838f1f01059e0c28a8f01da000c567816d090e12142048439087605f457c8413110606c40e48ae515f6144c110852f044643040b38aff07be22ec45c85a3116d0616001902b159d060e01a916082d713fc0d485230a75059e2f785e90af1000e0018af1030a05ac0e98ae503d62bec0c18a8f04e6))) (q (ReplayFast.packedGroup 6 0x28845cc83f516822d144ea89d30b2a0ea401d85170d5a1c1479b83830ad23b942ce45958732130c214833b0fb617946a18d510a4214ec3b5873d07f620d22c0c3f516822d143e58e03096237440968c4687eb2e640518d0c85330a641fa902b005e437c51e43f5853200bc1fa453f9a9e34341088c968a3702845e044578eae14fa214c3fb102d0a6614c8457085112660d08dae88af2e646a7908f1a9237346608503060910a614c803907eb437c1d842999a9e325c14c8d4f192e2e641058ce50436027c5e043e38b9a41621e0c51916e10e761108bc086ef0e4c1b0435f84522f0219dc5171e990afe14482b2853308446864143914a050a10fc21d147506ae0ef81e10781050e15f81ab0286047c10f8a53061e039475f8e5f2292410c579829906760e742d2914916822d1410d8ce50c6215542338657224e375c71f8c970a2a2bea19dc2590b490c163b88d42843f0afc0d5814307c6259c1898d3b1f76251c176899e8357050c0d582be8387225414d89468357047c5a2830518be06ac1869149055611ac76d90471fa6153471f41ab86760c1462f8fbb043e06ac1588f7514e2146c1bb8d4303860d7c4e48b0913890d7e7d1874913023dcc7ba8a710c16264c24c897483870d7c53641ab843e3434182833b18be11ac7dd83f5085234cc7e981ab140224a20d5c1ab038633048358b9888530a5c2148929124603543148d768853093c37f85f513750fd67198a4086770c1410f8d0d049223d2182cfbb043e343417d8fb31f6e34ec46d913502b20ab41ce85551a9202845e0833b05ee227c1828922867722f449c830580be06ec5cc8c97006643a210fc11f16822d147dd825b18be236c10f8d3b22920c1406e85010c620aac2358edb208e0cea10fc5cb056a08941138219043e2f046a88ce5198201ec2b2852502d21c7439580910b4d0cee16a8ed70a9a0eba15fc2bf02850c167358a4105ee26ea15fcb41168a1c0c6344143857e0cec15f830507ea050c18c8d3b07c627ac14c899f05d2255a14cca2307ca28b20a1c3f5057e0c1421484571a76050c5e0829901423432214cc4702a2259a14cc25b04b20a641128d3b1e0e115c2c0429984b2096c745858105323b521cec39d00ee2e6402f84288b0324a4454805f173215e65048eac8287050c623449d805e43a21fac2bf00f20c121cec077110a0e745cc43c193b23522182c2bf060a0cee0a98c46860b0c1415f899b078227ac19d43c187ea160219dc3c10676127422b8d3b1b0e089c12a8d0c87eb0fd43ed449d87fa288a22bc9ad141e0b944eb43c18232044a182c30514d20f9453b430587fa0c1219dc151188d0afe15f833b114a0f02031c45710fe018c43d445780be15e21e0cc5f11b6165422b910f0c62228c76d80dd055634ec2aa83c1093a16961248d0c893b086410f85ef19ca0a446a78dab0416325a1e0c60b1446278c52083c1065628fc3c8849d1c1116564b38c5f0c5a1a942e585b71f7a35442ca8d0d0832093c48b459585c609041128219043e0cc45e08ce519821cb4022807b0aca14946d285a50ef21ddc371871b031a3d5c0b4445796ba165447a433b8e520afc3c2825b188e05644248d0d0e9643d453f833b0c4a155c7c5860b0f16255c4cf832b1d061bdc3a389c9138a227c24c845700c203444e880f1095611743c68bc28f17395c3118957133e3a0c477889e8c4b189472b85550c4635240e28925110a23bc49c435f95020d7c52e47858e96236a394c415057d1bfe0d781a3035a35243d68c968c4b01dc5cc81c3110a10a6030892c873b018c45642bf857e0e7421445d1825a12422cac32120ba34ea239c11715fd0f0650d8a230c363e1c57b8a34873b32241e08473073a2a2c50689050afb3a0c4a44473860234ec86e88da873b236c4cf89571d060ff44e442d18446330215fcb1d08e6189415f8b41168a12c423582d1221e34ec19080dd10b6411c31888a31db60aac22586150c323f9470b8ee50d3e374408e8da3210e0a442ae8199073a38b46c94473963a0afc258846b1ed618b4336869f0d3a40dc30a87fb15490f067d682bf857e2c7463442bf988e0afc214815d05a324141fe88fe857f10a415f8c4702ba0b4454483fd14d50b461688a6907ca18b47d58a7685a30b441fe89f685a32cfc168849d0afa3fdc6a7879108e618b42ca85170782350a168c2d10b010c161f88a6485a3214c428862d060a0b444e4892f05e2094c3c245818806292a214c8a518bd0afe6568c69188e22cc2c08d0d057e23ac47b825511e215f447c42bf8b02343469d83210ba2240c15f890107ee23f215fc7d5057e29bc4608a8d1426383c83d82970dfe118c318865b1c4e182c73442bf96822d1415f88a713e201845cc84630c621e2c78742bf9a1a045c33584290e52081c15f47d58faa2892481c5811a760c846868f271c1917462e88d510462081c67245818b0222ce2cd8d4e8b0332cc2c088eb1a76086467288b30416097c64b81311e5607745f08b9901da34ca475c8eb13ca40ec52245818482289c2c0857f120523de47b857d196e269247bccb114520b9c4fe48eb91ee241c17488ea93cb0bbc17a89e49207261c4fd8af5120532ce659825e996f0bd417789e699673c9c1908d3b1062289a658c2ef05ea2772656cc69191305746234c698b3631a2637c2231b1d) (q (ReplayFast.packedGroup 6 0x104c6904689892e2ac2333c4970f2e1a22330c68318a118960f4865e849720c4125460d85d22a3a301c74502ed17963a589688497092c83889c08bc31024521424b8f66092a091d0070245092e47488e4827b15fc125913d027a11bc3c945db888a37da2eac315105517460688472896f12dc3148f432149169e84a88c88b4b1364271859c8b4710cc22290368b2b12c408d84908b0b336c5e9841319c5160603b8ef708ce013c1d245638232418a29fc35906b62c0229dc4b1108114b60408eac8a4b0f5c35883870e49146e28a86e8847702247168f6e82cb08ec0b28cae8933040c7e0445981222ee210fc189043e2dfa1e0c04b0f0108ee0b2823b18e103a631680e91ed10ef67b582271d910e8614d888e873b207c5944391805e432a1bbccd51a5e082c640436588061f6a1afcc93041633821aac3551a7a0e645c8435587260e545c942d185a2351218bcb63172a082c5bb430599b2322c1058d3885030a0465f42d1991e082c66e42bd975a082c5da429988121b92140cc59041632aa13fca8312fd09f61cb86128477069c5bf421f813e2ee20fbc4c11df906d676d8160835f3c640a641ab82660ef403d4189814602845a74181a04e04c422c417f987207da019c0332101014604e80511bb905f6124883882eb10ec03d405180a202720b5cb3d1666104c5544169842235120b2cfff0372068c5b7414397d60844621411d8a4a206482f407b82661742004c171075e239a000c001023a01ec0a183c11732423c6a48009036a0b42004c00100f6050c00483c117320efc1e5908f2052350c6a481cb035613f441a8d8b1981050e08e800100f617945a08b45192e050c0d08c6f02ca2e641118cc1035235242868e930cc20e8c321844b005e3f420b2cc97034e0b420a1c07b023a000400481431732059467282231982325c1e38229178205a46a4852302ea26dc6d341698ace1794286852903da41d435f8e931f5a0f642e44143823a000404f835e80f7047400080091a9e050c6a4821f192e00e424c821f192e08746728563077e05ac5cc82231982148c0ef817d1a863d6c6a98223198208746728bc9044e2f0403d8da70e261c6c39e81690e3e0ad415e817f17c105ae10f8c97077e088c66089c30ed61cf441a8304828704740a1800082cb000410e811c8287353c847821f192d047600080091aa2050c08e83c1173205946a4816b198206d42908b99077e0f2c6a189d90ba613f40c0883482d700040a1811d039640a20b2c001211e04760a18d510012325c0b28d49023a33041e581751a861d0c2e983930ede05aa0bac4ff077e0f2c6a1802d06ed04766a881651a92325c27f8143000200241df818919ca0f2c6a1802d07260d8439d87550239059664b81431aa2000400483bf0bde14340d78cc102ca0f2c1e68d43045e2e6474981ed1e2605d483a8d8f179208fc5e0833d07a213440c6422f8a1600b40d38043072a26e482941db8ce6212a0d7c50d0bde2d045a2822103ae14bc5e0809f17323a4c0ed90a301ba35b20c6c935080a24ca0bac25f17920cdc11f41658002050c2f7800916822d142b68c37149e36fa0a1cd51000200246a7814302ca339410590d082cb40ac6a78c970a0a086c10b8bc1198201140b28d490b9a06a47c64165992e085c660852504362f0402282191a7614142b083bf167e2d0c0d781751b1e173c1e885a70ef21ddc371873f0eca06342c2827f050209f40b28d430c960e820b2c16506aa0d941b08753089e18341c886670c0506be2b085cf0475050e6a88d4f000200241df8b99035e00e48478d4909f217341178499028508be8478d4902fa072c6608399181106be5cc8c97035e08bc660423b84361652117cd51034e353c1058ce5004a14141178a0b178108be10d8000835f353c64b820b031233920a1cb990286350a0c4c217000308ec6a4822f035e0fd40048d0d0bbe0efc1e590291a8606840e784fd07263304291853b0ed21dac388873d031200041b0423b853208be11781af1a1a002464b823b1a92177c464822d04660f2c6608bc11a860e4c5fe423b835e08bc2b3800916822d1428685290bc2232435f8233078e0f346df8171058e19cc2d1869d07b20d6470b422f835e0fd400488c710f2354468683bf16822d1464b88c90796350c016850b045e35240dd839306c245bc2ea422f879a0f1c6df82c70ada05c4040802f07961434117823d009204a46f68ea30ce619ec2968c37146e1514503422f8a1a05c402681db045600bc6df8129047506be68681af076208cc28d41af873a17f46868d4f1a92176c29f83f51aa2231c2b083b1010221ac66081af17b62f040248317045e078c0c283511c190c5e699803302da3434024900b045e008469d831704f625244958265218d0e7629f8299a0da0fd20a1c9d9106a45bc1f1411d98320e72041c3e1129100260a182990b02169400483c1192d00265a28b410b4a1604017808d0c4a3524041807d023a437c67280090bca166c21486ed09623ca46ca400989fe2f046a885d307a215946ba87790eda00240d081bf14122b3c69940098a421d3c29d8cc1071e075400446258bde143479d45a59f3e160401790df119116061fa85812052423c28c81a10396352473f8d510ba63544660803921be0234672807d0aca16565ed8bc08b03325c2c08d4909fe) (ReplayFast.packedGroup 6 0x23747538fc508a60fec4ca836392ee44dc4c1435b82aa237470e89a31caa18444ca4359912e29844cd83578c5a10ac135c3ef1319098e16d8af4833f11ec807417d801e3dac31686bd0cda09ac2de86091ce640dc552410185be199a05cc109003f22ec1a48c14801f003c3fe80fd003d003e00f8fcf001e02e4200882e817302e40be8101003e3f3c38284010f8505f60be801f1f9e1f720bec49f003d04061778e8515da1e8435485a1118d03f62528f1e817302e43d540d987262e7200fc0d909da0d6426f801f0b2e16648ba853f0b4208a4007817d1e3a03f41b18101104a0b6c686860d0d7a21ca080c00f02fa3c7407e8363080a20a416d8d0d0c1a1af443b40fd9072101441b401f908a275200ecd231a1a005e10a8c7e801f003c00e808d06ae0d6c40a801709da137c1b88596802f003c00f801d002e1b441b1907f01fa04041b184b11f3e1caa080c6d10d36371c45d40fd84ae275400b801f003a003c1b1907f0da205e408480d906b245d4114853e8173036425e904709e2007c13789d506e20f8406c846b08be12bc25e800f06b613b420584df0172047c1fc853b1b92165c080813701fa087411382ce81fb036425e835b081622ec11680fc820327541b880b907c212bc1fc846b08be298c1ad840b01b212f429d811f026e040410d8225059d040627684df0b2e003c6e480d9097a0d6c20588bb045603f616380fd06960e2a07ec2b1055e040421386e10ed502e605c800f002e007c43883e109da137c2cb800f1b92305205cc46b13aa117c00784f109ea137c6e480b901fa067c5528f6a833f137c0078dc9002e007c43883e101b2107425e904706b60d640cf86d11fc60d3a0cfc24b064230f45f68209181d03f606c84bd208e139c00b82b1055e18fc325842704be067c07e8262817327540078017003e21c41f080d908d6117c20e835716da12f4823840b017204bc7fd866d095102e626f800f1b921a040758357096e0ac4157825f1c1a26d460e8bcb0172309225bc46b01b212f48238e3709531f943fc87b90ffa3f1440443e181b211ac4ea845f083a0d5c5b684bd208e05641f043b185c21e6a0bec24d02f9042e08583b119a6083469143e18fda1ee43fe806b07c1117e0ad8eee87c31f943fc87b90ffa0f843f444278fae10143ec441d801e007c27a80931d150e2e19387ec86e303642dc88c685bb0ed46e883ce81370aa404d4047904e011a153c36f1c0a3d2a151c66d0d7a3fd2148c0391b8e0dc48644285823e19cc605409b8c6a26cc04d41ad861a1e9c71f4115853e113424984c70ec61cdc3ac872105da034c1428333035a1baa079c75b1bb102de2e28f12816b1cf43b54047811608ea002c66508a2101c14d85f5096e03cc7448f21008e149c05a80b7022a001482b428785ba174211fc2f9054a19f412b8b271f39066e24b82dd0e1d065e0ac878a824f177c3d6410b876208141098cf0821328f40848ca7041a31b2084c209042a33c2064c3f107d62872060c0c10c76117c30d854681830a440cb845f09ca03048828109047d030627484e509b20304085819704be16b40cd863b09ce03242548673024e0c3479c838b0a6e17cc83a869e847f13a427284d90182042c0cb825f0b5a066c148845f081203745db84e3220a09c420e801300321d9404e8201050e08fa148c2ab0c7603743dd410b832e030431d84e50192037422f82a3054e0cf41488e470f22042a153c2a301ba1e9a148c33d1ac6042a0cbc4e5054e18ec06e81970522109c8828e6e8837273c69285df1abd030631d84e509c6032406e845f081221b4155819b05260a443e4912708960e2c06082c110a9030627484e708be12a420488bb06762fe420d869301823a7a3e4c63b01ba066c148829315be2b441608dbe8f77066c14847b38f6634642e78d1a8f6717642e98d1e8f5b175c2ee8d5a8a8f0aac2a340c9819239ba3cfc2db12151e5e1068baa82870d141a381430e9f1d3c107821518511d3e5f3821317e11c76368874e8287050c38e47938ee221a23c8ce2105211e364e58e9b04d91ca6368865910ce3a647e487288f172a1443a4429950a238a1b2c42906ca296c1fb8a68818f031c721478599722dcc0de8c5c8a9313942a4862f157d1e062ec8d048ef301a4870473b88ce1cea3bbc62f08ce469a3b7c1a516d5183e183860e825319e409482d4857733d415d8cd2818f031c1b788271b211db62ef8c408ed71db43b589db117d1db63b58b6b03462dca3b5cb8713b631fa3b4c45501a2469480a45478a8e19723b2c7151b6a142408647558ace1722284c0130a111d4e4d18e3112911d3e1528fca8e931eec2aa86cd0452408a3a3c2b10b991d1677089628e7f0fbc517473d8ca2098a183c6411de1048e18381228e7718bc77d472b91722322394c4671d411c9623e8e908e3b30b4524471b85ce44e22cac2ed0f3d135629084d489f30ac443243e3881e16521c8c4f907c5073e0ea83908067073c019433b87960cea382c4f515e5182633786088b9b1b3444144d58b9a1352381c1d517c91bfe3178b2a8dd30a94427409b964e1972049c09b01b2024a33ec67d1f291b8e17786e288df0bbc23746e59ca63b7214ec29d171633e40dc8c82836f06dc83588f28dc70cc4237c72d0f923694728846f08da4262344c60b089a1a22358cbd91a2a))))) (q (q (q (ReplayFast.packedGroup 6 0x201c00a87b7048203f400d885b0f523c7440182870fce0c3480e401b8fc200543db82410122018476387a91c26200c85287a30e6e44f200ac24114a21ea474e87e10f3219945398802801b201c0b881730ff60b8c1678091001a208417982f5101a3a743e0400d82e205cc17182cf05de0bb417487bf1d3a202a002c7fb002a02440b8816d094a22ec0068f110262056c0a9801b000a1faa00dc4f309c21884324877c800b0a5c048816308b61e9440388030f6e1fdc3d48e410fce407418687e105660684002400d801a04c4715400d9c56020c0b88173025a23ec367816d02e222ec006801b1fbe02440b88173100e1fac3db87e700c22e3412a82ba802b037c3fd80ef002a05bc0b984a501e6133487987e081e702440ad81530f521edc3f087eb10063a94720830d0fcd00563fd816d01be0244006816f02e600543f087eb094a43cc266815b0f520a7c3e881ef03e2156c03940ef8ff6037c006801b02de05cc3f090f3011a1b3c6c140df81be09d4048816d02de1fec40387eb0ac603bc14d89f50f521f445288465163a056c7218e5b09f21b3c0f781f10f6e0c843fb87ef100603e4320915f080e113c81e837f085903be0b8816d115d037e04887fb100e1fac193901d02a63a0c3db409b8ce6457a048c091006210143a587fa8123003400d808d148e1fec1f784010fe636843f74031801e1ffc018899b012223740a98083006e048c030c00f012223743ff80311336020c07182e312d20184189913912b10246077809112d2037c04d89a081bf00c4367899a8137026c17180de8137018404d89a305de03cc89d89a081e700c44cd86cf01df00c4452899a8137003c018899b0ffe1a9404d86c11076367c6e78ed91ccd026e04d89a101bf018489d409b8062266c1738a7d12b10186018899b00c20b8c04889690136268c06f815311ba0bac173894912b23cd4892811f21de26842e38767043a0b8412484591319037e030809112d2026c4d182e3006216ac4cd409b8062266c17682ef12923a7446e409180621d2c4cd40618062266c030808311ba1cb46d2809b112e461c048898d011e41ec4ac80df134610ac2e3918481bf00c44cd80610e5a369404188dd0136225c8c38091131a023c35585a11b3645ec3e9409b8062266c04188dd1cb6298408f89a306562562041c4a502a64012030c03113361794018899b00c23bd444b4061801e00c44cd80b30e621be43968e511b4a1ffc04d829705362524231808311ba034483d8ee9230e256423880df13461aac35385a1084203c404780311336018404889771b122632041c03113361294041409b81661cc437c80ef0062266c0308977013625640798a7d134503ce4ac8031133603d446e8a7501e503d639886f90e5a39446d28ee914aa1d82079c6a50e5a3944018899b12921d4c7b088dd14e6268204dc03113361184252872d1b4a39c446e808382a61332018c0311346026c46e80f312d2020c44b80ff12b219ac2ca80f5129103fe07989690062268c04d88dd0232020c44b8455062603fc4a482ed01a61654314829b08da198c26382d304c21d6207fc0311346026c46e80f593d609aa018c03111ba0464089826a806303cc4b48083112e1ffc01880d112b238941738da51d821d644d08d6b1d92265418d8e6f08ba05f2041c0f312d2294446e803112b2026c4d1808313421c8c07a80ff129103d63de8aea810703cc4b48a5111ba026c4d1803112b20dcc76489950636020a079c0f5001e1ffc0cb88dd020203cc4d04101832e237440d8151112e115489687590eba394437c8ecb1232040436489a31ec20b8c8764101912e065c46e881b08aa44b43ae86f91d962464156849702a2306c4ac86e50202268c3058e810dcd065e44b8197006225644a48f570e021be476583fb1232260c04d85391346268442186c3055a43c20cbc8970062256422a809b13463aec4d0912d0eb2369412885af131903fe52888dd0062256408b82f11cc226541fd840106c503d60078a5111ba026c4d187ff0611026e01889590cd6045c3ff809b12d220f47d086f7092a124c2628983132a03d444b80d101fe20ca07ad1371065026e01889590afa026c01889590846418204dc03112b241944d04031813603d46c289a30062065c4a4403186462cc4018899481eb003c04d8323023e1ffc4d0849701ea268c0cb894900620a944ca84ab0c22117444b879306b6246411f826705f235f20cbc9cd06b103d670e809b81ea026c4ca40f592d203d44d0880f06ae268a07ac96909560dcc81f82a30c36225c4d186fb01a2115417789cd06762d1c4a48df901ea246204dc44d12d2026c4d0912d0ec61cdc1ab89a305de44ea04dc00f0ffe0dc43398969023e268c1f78d6b084a26343ac85a1027e023c73281968063047c4b482f9054a387401886730e3a2a1425886d105aa1ca404a8627208100c600787ff12d200c444b8e1d054a0be4318811f0926104433e835b123235f404d8267235608fa1adc05f0ed202cc1ad8095032d0d6e09b84af032f0fec4c14031801e0a9417c8631023e104423580dd032e32140ac8e470526386401881d521961bfc0598e3f082e153c7794359912e0d644d0800f0ffe0d6c4d1837187de263435e8f6b0b763a1a1adca5111ba3f141b9899486b3225c1ad896906b2268c528862905da) (q (ReplayFast.packedGroup 6 0x40c191800500f216dc70f9199063611ec33a83d70d16118c36587b51eda0acc12c85f70302468a1ebc89511b639044ab435785c20b6c4ad410380f2040a195c4651f3e16ba0cdc137006e437a081c0051dbe0fe40818fef07de3bb427d832b12a63b040cd8891052e0d5a195c00507ad040e76f83f90d8a3b7c00285b723323bb47f7831b08f619d44678e3d119a311c3a6887d06ae10641958103118612145104149896205221fcc49911bd0f5e581848b0d8a16d422483d70b460fe224cceed1fde256c4a580d508e511c606882ef06663ad4396873108e2394437c8f230d4d12562e984c4854b136c15240479d4a011a249c0050925037e26d80de81cf039c24a41d983b21262133c30d22920944169867d04ce06da2e6c1730c0a06da203c261092104f6170813c87f3101c1fc45bf8c2a18642de43878b620e1a2dec363052a1a7a2ddc93116c116be00185af040a083458d45af961a081c59c45458a8a2e02173c2e71c0916ae02d802089cf0c34752849509ce0b3a2d4ce011b5a136c56a458987260e645bc820916c90dde1bb858918c2085466b45898412083464345858afa2b4c56e821315ad15f62be820f042a2c6a2becb3904222c322b9c82300062ce41058ad68a13366c2848c1e8adf15cc2be856f16c115f6108821316c515ce5c28b69041e2e522b7c21516fd158e1078c9c8a8b083c5b24387870e15147a3454995262a442484547962a464229fcb171632124229cc1e31fb5090e17082428a5718c4080452785620402292c6070cfd0a66787804f00960a62173c08905cd146630288a089fb141c27e86b28a0f0ff401844fd89fa141c8b684051449141e27c873e89fb00c4511916d09f310141f88a2c856f1cb43978da51ca2389c71d82b689ef13642a444f584920ec2279c40112be0fbc3a243578b6e0d5a278c0b1004113be2268455112513b6339863689d315cc100442d89d210b4687820519cd10b6109842c89d334e466c82071a01139e1328020862714646f14125824a0c4c8004127824e1eca152c4e3076a0a92270c3710531137e3b883ce898b13f41c9852122e112de0a882fd01e9015602a8020895312c445c868d1d0e1bb47f9856d0a2a06da24fc25702f111ce12482db08e50c261868309092b0c34873423b826a01fa062c08b0475024e06280bf0125124e1b8865c88cb000c232820504062b5a232cb0d04122b4a22fcc57010222ea22dc08304950c2e85a8585040e0c2c69f4459882e30845f38dbf0412301a227c037025e37b479b442d841a331a212c42d084a3462216c205042633aa213c673150e4002212c20d1995108e5ec8bdf041e05e45e742f791b6267c17b8946884304d487f441d91120b7c44c44178e9e310c5f5821118410a4e229888c808f18c41728292801f003c02341ad801e06b2063c00f018d102e0078746880f003c292423b801e08ea1fcc00f0d6d0026007800883ef003c0fb41af801e06ba1f0c00f14f50ebe0078a188717003c42b437f801e16221b9c00f0b990dc60078e8c812f003c04b4279801e09e21b1c00f1dc50d6e007869886b3003c74a4357801e3002197c00f1e310cae0078a5e863b003c283431b801e1dca187c00f0a550c260078f388197003c06542f9801e27b217ac00f21f90bce0078c1085e3003c7514149801e05220cec00f0339038e00780e285cf003c7ea42e5801e1dea16cc00f0add0aee0078b26854b003c7a042a3801e3dba14ac00f1dc90a1e0078e1684d7003c3194261801e3642128c00f075d08fe0078d9683df003c6b841b7801e13da010c00f0041065e16f890a82fb13842774169885e10f4087416382c6327c1048cea82c708541068c668253003c094415b82b6323c0b48d0482b7056c10782151a31056e64f821318ed055e1028b5e824708346644117992a32941098c7c822735cc75f8df2820311ac32e40ff887611046f640f58112022c07740f38bbe2fba077c00f1e3235a2074c78502ae06c43b740e594562fda06fc4eb211a188204dc4411e6d024650889f90afe27ea030c09100c20f941f78a6881230fc41fe840514c9018653b83fb14cd006e0ae8a4c802b003c39d8e16800b02443f5800501361f9c00a880700361edc08b8fa10b7e124c40187f700c20dcc3d4406181be026c3f38015100e0ba4002801b0f6e11bc08b85bf1006039414b8fa109261fdc47786230d9a3bfa00dc09b0fce018400ac09b0fce03a400d87b7002a29443f087a905ca0a6c072c2db065d006e04d87e701be00140b684e90036200c072872303361ea412082970d8a106442d81b70fa103a604d87e701de1edc17380e881df026c3f380df000a005452887e10f521d34768880281d3003c00287351cea35ac3fb872d1b4a026c3f380df022e3a147128e790ebe1ea406787e1092a125c8568b6d0c721fc440183670b51026e08f809b01d2201a04dc0050136200c077880f0f6d03be04d8803000a05c40b982d914a2201c3d4866508aa44b43ac87631ca21cdc72487e1061e3a9414b833481d305c40b985d481cb0b9c0028ec11005037e00284050061018640380df00c21f8206fca510f5219ac2ca800480c30394318831922a1006e35e866d01d205c40b688c8800b00143fd40158c7205bc0b9831d01ca0a52002c005001b1b1c452400581221fac00287fb001a) (ReplayFast.packedGroup 6 0x544334407981860c8c05284c300f2001406380cf01ba03543e386cd133235ac3b187370e36257408f830d1c9a3a1c33e90a9071606d206ac0a501ba03c4047813f0eb235ac200846f05de033c06180d5052e092419940f1814a037423783ef05de033c063800504921c6c3718333052e03c412c81010f3e0a0c14f88888203096414b80c3014a130c1918673061a18dc0808913053e14044484101861a19cc31b811f0962001478d819b05060582078c0dd014a11bc06783ef0e36092417784b1018603c418686cd1a2103c600289530d9a03c47d2872a81bb031c05280dd07f6235206ec0c7014a03741f788d681bb031c0528da10802234a067c0c7019e237c05280dd10fa46243b1873709860c8c0b0824905c2090c61082591185037606380cf11be01e447086650186029400280dd0556040408f81ad05c215340a4852b0d122362080c0c30556237c03c88e10c62029471e90b30ea2388c127860b1186155c08040cf814a01e4067812507f6261a092c079014a0ebc03c80a51b422642067c0c30c62029400283ef019e263c25e812507f610046b5898512f20bd44cb4125814a0fbc067898f0eb204fc0478f1b2156271a067c80f0149031e0618805018627ac0638a51019e224414f8912822b1824302869c81e31b3457883870b7d0356002863106b2217c4b940c7818627ac05280c302323c044028631098200140678913049e10041fd897112fa0bd43a48989131e0b8459640c3814a01e408a80c312960afc06180c71286033e1f780a4818f029403c81150186252c4a6824905c21b8c7bc88cc818701e405280c3019e29440638453089a266446c897307de04942aa89890fea2452063c079014a04540618e63098e1d8c39b82b30ec61cdc03c80a5022a030c06340cf80f2029408a80c31cc613bc26387630e6e0acc063c2b7066a44ea061c115014a01e406382930186033c0598e0501aa0afc4d2889912b619ac2ca40d5822a029403c845d018e0a4c06180cf0166381426184ab0646422c204811f026e058426082bf134a22642ca86631815033e0528079019e269444c859508aa27cc2368fd8819f029403c80cf09ea226a067c4551d1e4622061c079014a04540638293019e02cc06140cf814a38141fd8940818704544a580a5018e221c8c4875d0df21f8c20887df00f2253426b893b08aa0a4c1b780c3019e03c402e8afd057d033e00280cf04f23ff2063c0a500f2045452880c7063625344d2897b11c2035422982eb09650c6e52880a5063611bc1778401227625e218dc8cd11be234c17684ce818f0cb40528079022a001489b80c706da264418d836286db155422e84bd070238a41dc80fb09c10c6e052831b05da029485287a30e6e0fbc1fd879d12fa1564488432d814a01e408a832d09560db430e90ad05270dcc1d78293080224fa1d7c40112f50a4e176829286e710044bc42938c52402468e8292865b029403c8115065a114c22684ef12e626644a2899714a2199446c83ef1e42433c4c4432d865a04540528e6300f2131c3b1873704920acc15b82e122760afc19a8369129a24fc37188cd1ef20fac4a1432d822a029473184c7022a0cb43b18737014a01e415982b722760afc2578d7f066a0d8e1f78942866b0bb414d82eb1136294447042b792960adc14d88df14a22262196c0a500f2163c15f831b87f6261215fc24907f60b844c3879b12810ade4a5886313490ace12483350666252c17689a48387311c628821517ed052630e90ac822b0014366811509b2136c2c683ae822b1b34258800503861e3430485bd09c60454366807906460014528840b064220c469d915905b61e7c46781251275045636684b1000a070c3c686090b7a150c31787c700f20c8c08a8d490292090412c8fa50566325c42f8d33037e243c440891d1536242208ac079014a456416d893b12aa22240a4811504b2242a0e1c6cd000a047c8ca8e870c2a3aa447d90010d9a1a342c38e87071618542d682190bf5029603c800501fa267c05288db0492070c4a380d5076211cc4ce895709621b3408f8673232a1a3474389810b1a18541f285bd1d52262c1fb85b1137a366c4ba41c381fa092403c899f014a236c1778005038611ac06e82ab0506267433282e114b244ec4ab82b7023e06b4305854d0f290a0e23584b10d9a0dcc7e984db09d616f20e1c0fd014a236c44a80d108e6255c191816100f2267c177830d187a0b844ce9195215104961778e310e5a1e72052c0fd00f2267c12480a5100a09644a383b1133a1b3468682db12ae04948ca8e870c0a3aa2052c0fd0492294444a811900f2267c48b805f038626741d88243128e1ccc78086f1011e02920e1c0fd14a2225448b805f053e092403c899f000a1f1c4c9845103860afc4a380d30c520bb41968e9705b61bdc1418956857f1b34260807901fa267c18c89eb057e255c17482db1a750afe8ca853b010e13b20e1c6cd0962294407e8323000a10bc21d8439081a121c5a0869f0d3a0b6c2c6858706c6255c2d6838b1fa6049415f85368303021c80c88ba829312c46e2872a8207431c20b40798206001403c814901fa267203cc10300f203f40c08557122e280414f84b91129060603c829701fa1b143168103208a3fbc0e140799fde040c03c8a5114c2236c4a386fd1dda255a03cc6810d8a))) (q (ReplayFast.packedGroup 6 0x12c419f8725026e00dc7a582270035026e003803d0b3612c437680050136015c34e851b0529026e1a68059807a0162003c515013612c434a869301be442c1a98151025a0d34585803d000e3d5408380f120a23d2c25e803908ca124206fc09b0d261a542588259025a274c12d84a91f3e041c06f849104bb2d04001820915c1096628a825904b6166212cc09b0d2a0d3c28a8e7f0b0e089400dc01b01e1037e25e84bb00c1026e28a859b0b3a15b42b58569013604c401b812f026a207436d80df1e6e0d4c22087cb0cbd037e217843b1682000c32f8205041217bc2ab902915a5026e28a859d0ad2166c45a86210622037c255845d0d0a3d3404d8fb4848b3f7426f424380ae07d60968e7a839f177c2e981f4803f015c73d8057003e00f40e786dd048a40d4002846515a20d040968031036a1b442cd8089011637b42ef85d318e6090c35781f587ce07d468442438062441c20282f70c620b9427341b5836a37441218af8848b06d42328ad10a1a39ec0968dd1203e090e2cc86911bd908ee0da812f089e1a4480f41f5841231ea0afc15f225d073e1a381c980ae39ea0e3c2c5058637b20dac697079a166a0d9cc5b04dd06c6045819a835b2fac62280a5187d066e044802083330fc44c54163958a2ab410a8aba822b2f1c10a8bb0821f0e9c0f683a481f32e845c9820d16f503c60308d9b06c9015e12d80310da21b7412b834900ae173c2bf868301e205c410e821b013e0fc42028b5b14f200bc28440578dba015c12b825b06920d1408783f1080a100c07c892d231e24ca07cc3450692096c12b80570dba043c07c8115231e262a08ac05704ae0d241a281152052211a087c14b0b3603e661d8c0301f2043c0d2906d17e1052e15c803107fa24ba04cc38901320f6209fc13f07d20ffc4c5413f92ea0fb44b8411584ae096c09f8e5880e30f0403840f981f230ea087cc3b180606c45ac40f9980606cc62640f1843a086c5d440cf887a10e420785aa80b710cc21b805a818b2fa461d82151869018e031830480cf2ebc15e821500cd030e5af820d16d1019e3cb8bae80af0d2402b8217093e305202bc2572052015c110822304b60d241a28abd186a311455d8beb174e019c1df83cd079645ec61f83d1014a3104368852f186e15a422787030186244a052c02d037e1252033c25b00b1015e12d805700b31b442cd40578692095c81480570446085c0b7825b079a022c1518137033212242418031014a0454327864100b1015e1a4821704ae40a402b90a301e2096c19f8037025e1b4470580670b35029605282090ba62fca052c5d3182d019e03380cf00be1072033c2cf0296099c056877f0199015e1a2834902c6019c234816f04ae096c19f80a5021e015c8358703018a03e2087c52f021d058e0e7846b02c5065e3488af882c70d141a4825704b6015c09fc6d11c1503e62cd8ff32152023434880bf01f209c414740f981f202fc11d82711099043e376853507960e9202bc169021e3d64723844300ad0456609820920522fba088cced1a96082465140e381c6020a083c59b0ad611e428a859881b7058c16840d58946207426540c3986a07245ab908f037a2faa02ec40312e100f602e874b007901e62b686b8801736bc6ea800b1bdd00f602e825b007a01e406188c880c7018c10682091931018e632821519cd00f6031805d055e00f205ac3cd1c3500f602e825b007902960178037020d00f602e80a500c6056412e803c814b0174052806302b2105a052c05d0ada2004031811100b9018e052805d00c60ab412d80791f6636fc2ab88b0814b017403182ad010200e486386db1f65018e02e80db014a03540a4824504b602040bc806308b236b487c88e7026604b456f84910afa2b4a031c06300f31b6c02e406380ba07fc0bc80db014a03540a4824504b600147d980630a8615342aa86550c8606dc03b840d016a08ac02c8a9f013e2a4a031c07901b601747db8133023e0bec0ff8179014a035408a814904b6018c09f80070b4a14b484f41498292245a09fc05d04b600142c783c706e204fc2a18b1105e104fe2fd86570b66094440e407981b601747d98fb7026204cc17d81ff022a096c325813f0cf6018c28a859d07962282031c05d02f2036c06a825b014a01e42fb902f02b608b417b80630a5a071c0a4c909118621bc44040638f62025403b80630add04fe08f82d30c0a3aa42fe81258a2a0f2c28c411580ba036c36a81010f8a0bec3398133022a3dc2080c4b111710296052805c81e32d4c1048b5081bb19cc725900081b73ee402e40d5882a0172067c19712350176080811f00f203c44b0868b12ce03744b58497019e0014362896d0cca0494468806b01aa01744458e43018a259406d8e55127a18c415590e680bb040408f807901e22584257868b12ce0494468806b026e02cc06786c512da03744b58497139a1da449e805d00be07d4486412580f203c44b0868b09e6259a080c07901e225843458967020213cc468410180f2253c07889610d16259c06e896b092e033c7d086c512d903c603c80cf07f61b644b340dd8d9a033e03c80cf12ce1a2c25289610e720fdc4af40cf80f2033c03c840107f6257c6d0896081ab01e47d0894f061a0fbc49e89631e4216e4200808f1b36257a067c3ef12c5031e34688b91175030e7cf810a814b) (q (ReplayFast.packedGroup 6 0x3741a5849111ce15d43398147082e2f9c00383cb077e3094285802d007a039c61b8c270726174c1b08c2b0e8608b43868bfb035227fa06ec07900ae02d45598ab50392020435c85750aee108203cc1c90102015c06e80790d720bb420b40dd80ae0d2c0b580dd039102d602b81c901e602d420b8039010205ac1a590c50d7103ce09781350392020402b814302aa02bc6df8f9f0ada109c16981fb090e00f4073901f01e5055604081430696105c0a3c2ad22a9050e03c86b91aca105a092cac504262aea079c76d041e03ca06ec417016b36fc05a8006815f3e7c00c40958bb2177c6834019803203740998131012a0494003409581ba04c400c8057012a02ba07ac18d07e200c2057c0570b0a0374099812d15be02bc16282cd1816057400c852d0c8a1b6c16840dd80ae0064057841700ae2c2c72240af803205cc02b88bb003e001c25b81510e2a404200cc17300ae050c003801915a2007c232811902a237b407a860702a900660a1800700320b3404488e6803303740a18085000e12bc0af80570032103c05680af21f201e475e813722ce032c0d584bf05ed03760a1808504da001c2578147199a0d1c06e80850112022c6df80ff007a090c0d940dd8286001c2578085028e09b46668151068e0d042b6815f00ae1b0c2c983c70112022c6df819d01ba0bde0738adb05c7101417b426d8286001c13684a6859736fc1668dec84db0f2c003413f827e039a121c17304ca0b94184415585fa0c0c13641478286001c25781430486001c02b8147161636fc16681551bda05640fd415580ae1ebc2e04147800e0f2c121805715a2007c23282dd02aa051c6f686910a49090e1218085891e120c244847d0109057e0a180070942057c171408585960212171c1430dae1b7c62d8007094205742cf8da3026e02b46664117822e3d7a0a1c14305c50c1633c88e6822f045c10a82111a150b8e02b82e3060312c422f42e380ae22ec2c28adf05c60b3416082cb06960544099813102ba302c20f80e705ea15fc180852d1d7a06662028198860304c40738133083e05642b7824d0d622f647cd8cfc85eb039c4cb899d049a237c03590210d610b8e02b88bb0102161456f8dad1c02239c275826d060201ec1a540e185c60382176c4db1b890b5e1548dbc84b713e401841f7855614aa0f8c1e90585074e2e78ca082b717642e98ca28243047c25783e081cf00f40184055824206bc02a81f6812b18146d184af024a371c2c28adf117604dc162808901161924322863d0c8e039c057844b012a14c40a0c5f9024f049c01840958c0a368c25781251b8e2b7c31e86470b0a192409b88bb058a022404580e7015e112c13280130c8a0b3475e82c1205e0e340a087b10d1617e48cc8233045a35cc0f883f303a602520a0c6051b4612bc6e381250c8a056c2c28adf117604dc16282cd0282003412d8030828318146d184af1b8e049445d8adf0112161409b82c503fe0014143864502b60b34045803102821b2412dc12704b63af46cc41419b8e22ec3028da30c7a191432486e10282380407382651efe10ac1168d3503e20fcc0c684f907da2802092c6950249050625f8677076a20440a040e7800a00846f9863101cd0b461d48364858b02046d688e700f50a261268030839b44c4871400b8512073400540c18c3e185c06081b684730124026823909d208f2161c03d04bd0afe3bb84670cb2196c2a7862b06b50af60b681711175018e190845b00c50ae661e8c49042a2fb2064c0c9145e100c50b42b7977a0f0c5dd42b3862a43ba14bc0391e950446088826f041a0854635429588d20ea41d6843f18150a4e33988e6835704cc6e88ded0355030e18b80c3042a08245be428f988231145ff8beb03521b4a141cc9b1a7608546ab42798af20f2c2c0427391720422137c35f0221099e258868d116d074e13981d307de248a0e9c2ed05d6232a062c161018902564948095118900460088401143d05ae156817882d307b43124167869e015c1a540e580920082066c48907820982001d02b1b66059c066908f007205b409880e502d2083400182170102086c0674169819a04c48478f9f02d636cc20480591b822d245978b4b15322aac1cb80ed115503960b58db3081201646e08b33152a0e7459a83971155033601c8db30812103c0b480cd01c905ae7cf816b1b66121c206840f087610f41ba826f00720c220b5c16d0912121c01c816b20560b5c169821701020894067416b82d63fb421d842f1b66423c32e416b84ce000c01c840900b237040b58feb03a505ae106816a84cf00e40b682170102380410d84db16e2033a0b5c039081201646e08feb02d5096e2ef85d9163501663b8805884b310241be85ae83a307440bd40e5891211dc09b4059887210bc02c908f20560eaa02cc05923060caa02cc16d081e10bc01c81791b8a144c875819a806f015c000401b95c22b8c248400780b2001c00d8345000200dc86f83431f3e039202cc05901bd055e5b3820916f50166003801b068a0d0c7b38dbf1f3e28ca00dc059003604c47cf85a6813716ec107809a8037001c00d81711b7e037c7b38347007a12a2083cae1041e2c9206fc03d0b35006e7cf801a8137055c5b040079f3e001c04d8b0b003700f42cd84b115a211944648691003e113c6ec4007813600f42cd8007067a) (ReplayFast.packedGroup 6 0x360c21980b707e20174073410781ce2324120809912ce267c4ab82e904c60fc416d8d3b11b6262c1138ae481331014073401b820e039c00284ad02121a4c1e380890116006c1f1802101320662083c1090d2603561e380d4817302e408386730d2212b439581070e9604dc349866f0b261a4400284ad061e0afc32c8433027e0b648ba4137820e123c339866f0e9612b41a18337026e4414146817581ce05362028956820f041c45d80571d85041e25683c7020e130400f801b89062c1400d4107878e0f2c1f18107095a015c34e814d0116022400280210b160a1c3bb80990e9604fa0a6c08b01120014010874b055a0534325864d0b022f8c04c813e820f0f1c232807b1cf502561de88bb08ca12fc33681f51bd9021604282ca80cb041c5a04045a06234140d18c8e804712fc0ba86ba802301940228d07057a008c6a58b39167602840518bbd172a310c03e802f046e34e40088ef5025a04cc0a98f45093a15c48248461046617141e983d50b72171c45d81e71a8a0e9404a851f05e223aa008c0451a0e09340118d4b008a341c0508bbd01462e546218237009200440c282331175004669780451a0e310c6a780a1177a0af40518b9500ca008c6a58b39167634e4194818b0bce35140e285b9002208d41c78cbf04f6148c37a84570e31062e099812d0ae2012412d86b30a0e0f4c51283cf00f60b9c81c839f06d21abc370868f092501960228d070046352c0328233117600e414b807d095e310c0a880a3172a41241e9824480cb06dc022c19d008a2e540118d4b045206b2022c0231a96019465f82c3044e07c411481a103be07b469c8d2f177a32446a2827b008a13fc291818b0e321d5c0d584030a7906e608d80208357351427f8cbf137e34ba032c0230446352a011c065004606f40e581aa804732fc0de81c1172a06e4032809f177a310c0ce81310586086c5ef81dd19be008c69781c981da010a0e0c06503be06aa0dcc065034205e20d9c07b059a0b120d3c03b1e9501960328b95034e35140dc81b3043606f668385d701cd06e645d819d03da0b0a0d3c5d301cd01960518d07036606f410d8c910366088465f81a7004a337c02181b91a5e07ac0d54043a0be1c5c3778565008601941f58403023906f664880250b4235146a384ff0a4207041cc9012837303b45ef8131188506ce0d981b79a0e02845de41b38b4206b45ca819d177a324416181a103aa07b46a38cbf1a8a011427f8f8c835b027c5de41ab8586067602b8d4e831f143c2e6403f9b8600fc08a8788831b20041a84173881a11940b8856d036d05ae03d89a881ab12c4268812d01a9058e78e858b0ad6159c2c381631eee01820b1c58b0b0e0d920afc43f07c637a20adc50f001217341694155868e002a0a6c2af05620b0a0a3cca9042a35820a2c2c5082d0396017807d01c904ee26081190276053208ac4351ef903c608a821b043a039c01e83fd08060fc40a280f112de36244be414581ce0fc4201840522f6262c4b886511e05045610d821d022a05140a380e7007a174c6b0805704bd051e10e80e71a8e08540bc815a828b08740738d47043604540a28179028d051610d821d022a357402b82c2822b039c0f581e903ba351c08a8145028e027c5e2411582b608542e98115013e2e920a3c21503a505165d085cf174504be28a80ee8207002c7fc800681df15b42cb40d983c23d3a062c4dd09ca1572056c4bf092102ae4a782df12d502960528b9b07323552052c39501b1010601780810a5a12bc0528137023e002c02082191b7e040a020c02f010214b42578137023e05c4151804d04720b0c0ef81e9007a07b40348081095e04dc08f8e010abe05c415184e910ba36fc02090110b52167c06282b913de13f417483251a8e0a3a052c52d077e002c09780ab058608740ef81e903da086405685f10a820f2c0778ac915862adc56080a5155903be6df83c7095e002c165853b1c0e36c437040ad810200bc0b8800b025e02ac10c80ef058607b40f481df043a14b425780ad018a0ae401e8145060a0a4c370414582c62abc1df8c0b09fa0c940d68c40824b36b443040ad8a5a3c142cf8f2e815702ac0568ac7082e3fb483680ab015a00bc097852d024a3c142cf8ef900e50496296800b024a12bc0408231028a122c6d686a1062a09da0a2c2c710c102b629683c71b7e0b247cf81fb08422ab4559820f157502ae0178081025e14b425781710016051403980211e0a103c05580ad028607340a38dbf1fba372c80081fb0cf61b8439d837e828f12bc1228416828b0124027804d010214b411c823d03fe051c1e385e3031e0f640aa8e0b0b9212fc1828145084105561e383cb025e12bc348881d20663be20a3c41722122b1c0a3859f1df104960928ab2828f020411c8fed0a5a12bc6c08049009a08f40a381e3064e01a400581551e3600420aac00b0dc218b414c8ef8828f3f6c005841703f6178c7068ab3047609e20a1c48d1b5904d609a81b910b104d667e81bd18f102be109820d17a101e6057807881e708145be405180fa014206ecbd5040a2f6205ac5dd0f0101e66a680791a4102be6a68213040a33ba03cc20d19a1002e02b80dd069602d40e48079091636b46e58019015e002c0f28c290ee214e45fd8c27184a140c5aa407980ae02d455a81c91566020403c8135025e)))) (q (q (ReplayFast.packedGroup 6 0x3bdc0df80eb020a03ec4ff910d0e1609d439382a080a7003c029804d1dee03ec0a78105005e432c0998131025a40a4050812f017e0f2c044878f040602745d640bf809a3bdc77a802f219602fc1d283811b7102fe026816f006a060c8868dd1017e0304881412fa0b62a8a05fc517007a374a029c16f001e04cc098812d0132028c0c481ab152a2a5c03e8053079600ec356837d0a2e37440108447070604bc8814099867606aa007c17f1842003c0518b56801f05fc6108abb001e02640508ba6813317b401781b721d1003e8148beb02fe308404c800f02e2247a04cc1c1035e02da007c1c1005e05fc04c80810a5a010400780bf05f107068148beb02fe30841e5852d123d026604c89a8837b04dc322830080bb17742e78d08808b011402e8cbc836f1434858846920b6183c00280d701c906be61f8393188106b668283931a05048e68181231a2906ae1d48355016d001e1ab8006830322ec0c08691092106a603480b6834704dc000419f870202da081c57f0205067623080b683371ce405b40ab88c20e92003c0070155018e00380628193001c0644199800e096a0cac0070f9d064600389e8831b001c83b418b800e24a20bfc00705850586003816082db001c4b0416b800e258a0b3c007124d057600389de82b3001c5164155800e27820a8c00714610526003894e828b001c4d34143800e277209cc00712c904de00386e0826b001c4f3412f8b9a02c2093c7711175044e233837a820f4084073410385c2004202bc05702030ea405b40e9800e092c190842c81a301bc05b40cb9e0a02da05cc3b31eee02da052c59b05c2029205bc0e7016e02e4202865312e902e646980b7017200344ba40b9816e18b405c83ef12e2095406580d108562542068c0b90e4625e2065c3ef12e2204c05bc97b016e12946d88101111a040c05c80cb05de039c06880b9027a03a2081c007019604e408081608197032c05b41019dea02da074cf1d12f1032e0a988d28173001c4af40b7807a00c42028974814b160c00840939d16024c611409b887a161410d819080d701fc04080590ae501760228caf0376316202bd0350732026c1aa40479c0222ea021c119035d00de13084f0803f047c11f401d825e40b4077401999b6010c65d400b82da05c400d4007800e002c0aa815d0031001e02b8007006e0072003c05d000e040421480078e96007c7db80370386017401b80070ada03bc1df8c37031a145c10e8217008d017601b8057016e232202bc01900ae00dc084815d0171015e00c815d020500760ae801f023e05440ac8343067223240328b11229204c433e8017000e00f41e383cb059614ec17f8f25055a1ba473e805700b9005e00e80170316325a00bc01721f5015e03580e7048e1802023cc4f180a312c6298bf7035200b424a4019808e029402b801f05f600dc12b834d00320b3c36d80ef0aa204bc0a2817f08ce176c88e40a5808e007c01b80a50b0a2b7c45d82bd05f607fc1a6801902863ae40a2811f092219ec15d82f3214e064c0bf839b04a2119c2a940a584ae011a02bc047003e1b4417d8f8e808f007c02380570da23ec202ec01f096e052202bc01f00ae041c01b8019059e05ac023811f05a612042438eb92292049c04080e9000e0f2c80f82790752032c04580a500ba2234487829d127d03a601b8057020e011c8178127026e04c4018816b019615e4810856f084643dc07681351101032e01b80570032007c08382cf01023ae406581270062452470e808b05c6017631882e51c71015e00f8fb1008f049c01b801f00ae0bec08f819903fa011c133805d000d011e00f812705f600dc70e8057023e06640fe8217043619f40ca819b05a603a4089808b008e039c171828282273cc40898ece81d3007c0b5812705f6059c08f819b05a6015c01b8e1d033204c410b90df183600ec846819d0af203a20cec8671b76134c7e640e981d205220cdc057006e007c09382fb023e19f40ca8e1d03320b341418031042e0a2c60d82e2833319f416a86730212065628d859682d7007c17d815902cd05160ac8136824f1b6c7d9801e8173059c10c8136806f00dc0bc4099a0523cca01bc03705f6007c083825702ba248201bc03704ae0ab41a64037801600dc0ae801e806f371c7cf87710e96002c02b815102620a4401b82cf23061bec07382f50afe0514035c99300d6236201bc03d1b8e3e7c6e284dd09b613646f087710d9200e40b6874b001604cc08f8057006e1704754819f1d7a1724093403782aa09943188795032a066c36d846706c9007e04c80b9030a00dc0b5801f192e23246868dbf03170844008416b813202e40c280370ee205e47cf8dc51b8e0ab426d81371c0204c403c82910616264a05cc0b9006e05ac6df80f2817300e436889ae806f127c04c80b9030a00da05cc057096209cc003858b0112080405c418592ae0b7c4ce416b9176006c0034145849a1ac200fc00b02a2015c00f80f321f2022400340f39176161456f8144815f02bc0088bd3040e2f5a06ec0dd01e62e1206ec20d04262dd2057c0af01b904de0058352802f084c00b41078682002a05bc343146502561db911080373c7400d805d81ce02641f8898b231e2bba00dc01b11760f1c348846515a205aa00dc0e7007a02e404a8005095a006c34d869d17ea07bc33981071e06) (q (ReplayFast.packedGroup 6 0x6c0b8808b011205fc1e58053081e026c0104053807e017c00d803d0436086410b80890796099c02883c5043a45b4149817102fe1914044808b0086057c029843109760eb40cc864900de058455c4053811602241f1805300d2016a02fc77100bd00fe01e803f1e3a018201fc09900ee00fc1c084b100ce3d2c0d3802f0bd5026601e817f22020e046fa80a10a1a145c1d4806d01ca0eec04640678ae612f41ec80670916027c79b802f018501de10d821d1b3500fe1c084bd02fe017c0ef81e1007e10dc714405f82fe077c0f083a8806b41cc1304029917615a42b584e309b605cc5688490804f2e841ca8d58804b0e641c98b9f041a2de2011c393016d006620d80308003017c0558099000208742f48019018608a405f40198a1a029a000c02303560004011809902fe06840eb801917222d8c5cb8b6f005a142c10d80ac803302640bf81d70002008c01e821b004a00442b6850d0b320efc04f8bad00322efa012c57b013e2eb45df82b700332eec1178bb28003008c04c8027005201dc0008b971a8202ac286850b004a05fc05081a1077e00d2000c0270046000400c81aa815b282c5a7401980462e44016850b013205fc0d081eb03ae2e245b78a0b02ee2d3c38382250e22061c5c74001805201dc0138023013206ac000850d02fe06840f581d701420efc01280c101da0064012850b006b0e5430140018052008c0d58027013200d40bf81d7004606ac2868077013202841df801b045e000461b818d15d237ec5ff403597ba04c461f4029804e008c04c8011018609bc105802519b605fc0d080ad018a337401a8391135600a2062c06702fe0684008850504de075c5058280815b05fc0d080250022141411080ad0501009e0138c928157008c0d54027804632345b180990356009c04f8bad044205fc0d081eb17d6320409880aa818334b4698822f196902b6841905e814f3d5400d8de280ef008c04c85ef035501ae03580b68047008c03b406b880600c2011c03d000201ac01180a700ab020402a40a7804601ac0608099007a00043b8817f0342029c008801b0346156c35286af01b61354088402380460264056821b16ae027c5d340ad814e3152011c0a701820f143b8800500d60f2404c803d000200ec044812d015a087410b82190436033c09d802302c2065414a40ad803615cc05681a280d71dc406083c50792026401d817f014e12ec7a480c500d601ec2078573013605c401040c581823d2404c800109920da43b8803b02fe029c006855b1d6e37ac3bc8447000a02240a9813104a22f8c004803700c609a43e68f7a81831dc401d8f4b21be029c06180bf813e019a05dc0111a8e08742ec80da81572f3463181c918b1016e010805b1fcd028e2438481091e065a04cc0990146029e1e58517007a0282051c1ab013214340538001013202ec0518b0f161a02ac61040bb81322a5454b8b57015704b40da40a7813217b41fa40a18b32058c2cd4099843e02640988077002204cc09682a700be161456f856f117603cc051823317ae31c402e8d09045615840b28caf023a417c1f28713045e1c246818a03034e0da46058285022e19ec310409996ae028c610407d88fe091203bc071016d017e3b8805e80e3100c073405f9bc206aa02ac305052604da029c4b1080d014625682930d41013612680e680971abc09b403599ba0e5c66d402b94ae04da014cc0d02622f4a007c00f005205fc144817b0afa31c2014c02902fe0a2461040298262003c008817f051205ec15e8b0f18e22f5c45d850500520204015850f0a2242341808117217642d413f8a83017a022c38f80eb0e821d0c379870d017605dc053805f00422dfc025807707460c1a015c17f001e05ec45d808102660a2458780f303fe2f5c15e812d006a06f4182826b169a0c542e18c0b0bfe03140ad90bb071e00ac08b403582fe003c0bd88bb05122c3c0088ef509921b3c320810701ce022c02e857f00e208b40b2891a801f003c01a85ed009a1434096817f00a22c340da4051806a17b4144404d82fe2c3c018825300a900d60bf9029006a12ec25e8ad9161e2cdc0dd824903160fbc0b34035806a003c096817f007a0134029805101120a245868cc51bda1a44182813680a305fc814852d198a337463181bb0295013601e800f026604c4096817f010613240268099043e0454708804500a1013677a8ef700ee0e1402280ab223a0f2c0504045887210241be83a4806b003c0298035020a119c03b403580a605fc02681f9006a42c48898035067602dc0bf8289035900d60bf9029009a01140078133026204b401e805500fa0e0488e83a5079600d4050c3790d2a374a03ec17f20520134022803d00aa014c01781f900fa0f2c1d28465088a03d477a807080fb05fc814804d008a00f402a805303f2003c099812d00c23bd477b8a09070a02ac88e80350302374a02ac4bb097a03d2029c17f043e06ac03e83cb00760232026c17f00a62c3c5868d05009a02640508055088e0eb2050c467013101560078099026604b46e8816f00aa0e141d5844b0a2e0dc202ac533001e02640bf8133025a37440b78131221a028405f8f01063201f40d58115079600ec1be851700aa173488140bf82c23844828821e814304c4155810c809b40a40bf8c71001e04c45eb8029161a2c3c0ec804d19ee) (ReplayFast.packedGroup 6 0x23405981610d46111c04340b3800605fc10b80b3056207ca059c08d02fe04c410d821d03d63d8c043c08707be36e2043c08d043608741ee8086811b05fc04081310432086c10b8171011a07ac045804302c23d8c85c802101ae37f2046c21702fe000c0f980810432086c0b8808b00860ac40b04003843205fc0ee80810072000c01e821b0262077c0f080b3026602d404640bd9b8a02de28e80d8816b122c12240b3810200e40b88043011a00c405983c508060402059c133025a207403d8443097604340b040a5856a02ba050c437088e0182026c04d107e2b345658c4702fe00f40188403080a027c08f80a1095e02cc00b83cb189e02942e9821d18a502ce095821d0cc1028603980a118a101360268c2e814b04040ef8a32811f36c409b4083888a018202bc0b50106015c618408380ae242c0ba80b502920a7c127800501060034467847112b9020e04180e301663b3202bc03d0062053401880bf0552002c04780b5001a118c0528135028606442bf83f102ba100c00d819f00c21e541ae80570c16055422880b6814b002c04780a5017a27ec003800b0062118c12683f1140a100c777819f02a63c4c51c88ec814b118c018824d017e0aa431882e10afe004403580a501c20cc2052c57f05521cbc71386870c161e54048c4030035023e047800b012205144d883fb014a03f44ab409181220fec4ab4091877e22740488073000e004205fc08f127502f6006800b1429023e01e808f119e05d40a98f10811f00c405a808f029102ee0ce84cc815b0ecc05640b7893603da05ac8891dea05d2057c0070001023e175825505360ccc3968da5230e023c1f880d31d8e002c09e83fd140a285479689fa815b067c1ec40ab81760052054c1471aa101f623a807c814711ec05140a5877e029204ac4af0129029e8a481288123002c04840a1801630ca04fc00b0309026e00580ee8133002c189409380161e1a03cc00b1bc501d60058c36800f002c00340738016166a037c00b02f901b60058e0a80d7002c62d406980161afa032c3ad016d01861d280b680b30e9c05b405786ce02da02ac36b016d011603680b68083152c05b403f86d202da01dc385016d00de1c180b68067119c05b402d80161782011c00b15f1005e00b901e8037156c05b4015816a0042005c01b001600fc00b802f057a12c401686cd105a1b3c011845f0b0a22ec0de868f0c8e1854324863d0c3214b404083c1019a04941528c0b07c2064c2c08075063a0052011c01b0d9e12c400b882d0d9a00fc15e800b20da00cc3508d8100aa008c0fb809301d1008e01f80170066006c36786cd09621a8402a8079001600bc34080230ee20234795903f071e3fa405780e70c2609340914033a33a002a011c0170962371c35081790016005c01f803b026239bc15e801b0d9e008c04d802f01120cbc1df86810cde1a3c03c81e3015e00cc836802f057a1dc401b8073002609c416b80e7049a048c2098775017a251409c829b19e500de0348df91b5200da01dc01700d5008e0208022805b005c01f8adf002e12c4240806e80470584799401b807e005c258869f0ce622e40854017801600fc2588681002e05c429680811b7e15b42c983cb078e0a4c08f801b20da008c2a3803b05e214ec29785290f062b9c54e8ad3047a2c7c016850b05822acc5838131154e282c05481a51646192c550403b897612f482d9055153e2c841e880e7080a262a011c00b002e14b42c882888037002c00b852d0b220a240058017010236fc08f852d078e12c4149881d079600fc2a3853f003614ec21f83a50045006e022803b016d005e005801710f2006a023d06d087201643c183d9016e00ec12480c8807712242438b13072614fa00bc00b005e023401f84b100c221e4005c0170d9e002a00bc09f007e12c4063809f007e12c4395800b007a12c4339869d0a2a0354050400b813e00f401f84b10016232445c801700ca2c44339869d0a2a076c050400b813e00f401f84b1007619cc023816300ae0efc005859307960f1c04c864f014e02ac21f84bd074e04fa055c2f1036a14bc294828915a615242a38ae7045e2c7a053c11f0075015e050850d0a2e0262023c03b013e00fc2c288bb15be011c2bb853a808f027c01f8adf0b0a00ec2588d810ce600f4023811f18160262023c1950b860c540c78e068077027c01f803b0ce21a44023403b813e00f401f80f31b7e00ec00d850d014100ee04f803f096236fc568801b08ca3cdc01d8056813f027c7cf8de10ee2371c01f80790002109406e8681014e02bc0988e7a814f039c126827d0245027e258808105263e7c037409b807212c47f58d8080ef0ea405b807707260e645c04077875201dc05b4099875202dc000809901360e545c1820f16cd026e2b18d1281330ea405b839307321514000407797060e54689406f9b8e1a82035c03f1e650186568846500fe1a44464405fa06a0e4c0d6893718e9016e4a083a102d901060b0804080a7087410d83da807f00f401f806a804f00040138053072a32741048ce880a7055c00040278b120002012c1e103be000401280f9004e0e541068ce880a30b6c000403f80a6018435a803f00be006c0b8808b02fe014c03083a900d2098402d8089052610fc1c18ded054a0a1c02840618ab605fa02dc42f0872043a029c03f00be))) (q (ReplayFast.packedGroup 5 0x6005809d0092014400082df07e20542003c0e70022022401c8065000e004a008c0e708060fc4005801f011e00a402c8011002615fc11980ad131d016602c823300cf02b404140598172020a014c01f08060fc40bf821d03da02e40418000803f007c01480399bc222ea014c17f03c2009200fc40307e2101400583cd00d202e400f817f000607b405d800114f20b840ac401f8a1a016c021803900820f1c1e683cb080600c4045801f00ce00a440e807d00e641b421c8058811f143403740878b961d52025c5cb0095011e2e580468057172c01540578b96023a006c00d00ad003e2e5800e80f30ad404f40758b96028a039c1c700ad01be2e5809a80db172c04c406b8b96024a033c63700ad019615a84e880c7172c039405d8b9601e202dc5cb00dd014e89880568087172c03640418b9601d200bc5cb002d00f615a8dbe8073094402b40378b961722018c11f00ad00b62e58136804b000c60a4007856a001a00cc5fb00310076020801c803f007c02b402388060162009c05d0021003618a80a6800b1334201819c8007008c0968131000605fc0058005001a00942f8807300d604dc04583cb096a18b415991a3015e07b40f485270cba058421b8033063e3d940098096804b05fc012855701650096001817f005a1dc4012402d801a008c00180e70016172c05581370566001a006c023026604b409880030992054c36c8031097600343228dc7005a036c055840307e2174c0418111033e08a40568066805b002c035802d2345003636c803102fe024400586d9006200dc0bf8db709ee003400287950cba18ac01e80390ee23f74012403d888a10ec018803d06fa021a01ecef509760ddc031840307fa018402d803f024100de0bf81e903d6000420183f100ca009e0cf808280472294011402583c2077c01281008047000c0bf8005004602f400580df0211008e0bf8003004602dc2a881090796146c0f48026804704cc0968003006e121c2408dc5021200f40114037811604cc0968131000605fc01b81610982371412e8ded021100de2358037205605a407f8108806f0c747ae4027804e040200ec03700c9000e00e8001007a00c410c80af0006123402980be800705fc001803d00860aa425d800b0b8206cc07883c70b35000e10b817f0006007401e80b4817f0fc404140b583e602ce0488030803b00f4018801d0266010c046c4030335007610e821b008614b48bd817f03d207b4001803d0062132420183f1003a02ac041c08305c205aa041c00b131d007600583cb01060072043c40300c1010e0bf80810432086c0b88087005e010c0b0807101a1021e10c821b043a) (q (ReplayFast.packedGroup 4 0x405581a9008a002c1f8840500f20024084800d0059002600280710436019a003c071000a039c000800b020200fc003800f0022086410e806f0102000c00480cb005602a42e785d31ab9004600380710002040400283cb0049003e03880010202015401f800502fe044c00e400780e200043b88100800b039c2018001000a05040038005024e0004002801507e2009c0074007802a08cc05680be800b093400083cb00ee00140278403000d00161268001079601dc01780050102016c01084030796000400383cb000202842078005007a00c42b683cd0086002c21f819f010a014c05880370262015c00c4005849a00041e58077005e0f3402d8043000a232402f8ad108ca40d40e7800f0076067c04386af00fe06e46f6400f8002001e0198060800b093400083cb00ee00bc1e383cd00b601ac036807d008e00d416e4001800205fc0f680a50021000600080e7002212bc046824d1a1a101403c400181ce001c02d808f000202240028465011641b40e880ce800b002c0738017000e143403a800f00820ed4257807b0009003e0738011080a100c03c801b001d000600580e7002e001c047805b0026000200bc4bb097e00b2009c42f087209643c180228003001c073850d00ea016c02e84af0022005c04a811b0232000478983890361) (ReplayFast.packedGroup 2 0xe700020ff4005800500062612002c00101ce0ff40b640038002039c031810280030014073840507e201c400180cb00020f3402d817f000e06a4022800b04c206c4207898b1d7a02e4025804c800301c40028003019605fc00381df01ce))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22598 : (runProg 6 (evenMask 217) (s22598,get4 s22598 0) p22598).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H4_R1_H4_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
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
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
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
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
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
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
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
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h26 h40 h64 h70 h78 h87 h90 h94 h124
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u86 := (R u22 Z1095 22)
  have u23 := (R u87 Z1148 87)
  have u104 := (R u40 Z2049 40)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s22598 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4456 u26 26) u90 90),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1093 u86 86),Z5733,(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨(R u40 (R u8 Z2067 8) 40),(R Z7315 u16 16),(R u40 (R u8 Z2067 8) 40),(R u40 (R u8 Z2067 8) 40)⟩,(R u49 Z2902 49)⟩,⟨⟨(R u70 (R u65 Z226 65) 70),(R (R Z4939 u26 26) u90 90),(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1378,Z5856,Z1378,Z1378⟩,⟨(R u109 Z2320 109),(R Z7444 u94 94),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3158⟩,⟨⟨Z605,Z5288,Z605,Z605⟩,⟨(R u87 Z1603 87),Z6442,(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u49 Z2527 49),(R Z7652 u94 94),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3463⟩,⟨⟨(R (R Z934 u86 86) u90 90),(R (R Z5627 u26 26) u90 90),(R (R Z934 u86 86) u90 90),(R (R Z934 u86 86) u90 90)⟩,⟨(R u107 Z1815 107),Z6822,(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u22 Z2750 22),Z3835⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4514,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u87 Z1180 87),Z5760,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u43 Z2213 43),(R (R Z7334 u16 16) u94 94),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R Z2997 u90 90)⟩,⟨⟨(R u40 (R u8 Z363 8) 40),Z5003,(R u40 (R u8 Z363 8) 40),(R u40 (R u8 Z363 8) 40)⟩,⟨(R (R Z1437 u26 26) u60 60),Z6130,(R (R Z1437 u26 26) u60 60),(R (R Z1437 u26 26) u60 60)⟩,⟨(R u109 Z2357 109),Z7480,(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R Z3209 u94 94)⟩,⟨⟨(R u109 Z657 109),Z5356,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1621,Z6484,Z1621,Z1621⟩,⟨(R u49 Z2576 49),Z7683,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3572⟩,⟨⟨Z989,(R (R Z5648 u26 26) u90 90),Z989,Z989⟩,⟨Z1879,Z6874,Z1879,Z1879⟩,Z2787,Z3885⟩⟩,⟨⟨⟨Z88,Z4596,Z88,Z88⟩,⟨Z1201,Z5782,Z1201,Z1201⟩,⟨(R u107 Z2236 107),(R (R Z7365 u16 16) u94 94),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u124 Z3083 124)⟩,⟨⟨Z489,Z5053,Z489,Z489⟩,⟨Z1503,(R Z6266 u16 16),Z1503,Z1503⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z7538 u64 64) u94 94),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3293⟩,⟨⟨(R Z749 u16 16),(R (R Z5590 u26 26) u90 90),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1661,(R (R Z6598 u64 64) u94 94),Z1661,Z1661⟩,⟨(R Z2654 u60 60),(R Z7779 u94 94),(R Z2654 u60 60),(R Z2654 u60 60)⟩,Z3637⟩,⟨⟨Z1005,Z5671,Z1005,Z1005⟩,⟨(R u40 Z1944 40),(R (R Z7144 u64 64) u94 94),(R u40 Z1944 40),(R u40 Z1944 40)⟩,Z2830,Z4214⟩⟩,⟨⟨⟨(R u8 Z159 8),Z4660,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1254,Z5813,Z1254,Z1254⟩,⟨(R u107 Z2273 107),Z7413,(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R u124 Z3104 124)⟩,⟨⟨(R u107 Z554 107),(R (R Z5246 u26 26) u90 90),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u22 Z1534 22),(R Z6346 u64 64),(R u22 Z1534 22),(R u22 Z1534 22)⟩,⟨(R u113 Z2510 113),(R Z7602 u94 94),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3314⟩,⟨⟨(R Z828 u72 72),(R (R Z5609 u26 26) u90 90),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1754,Z6781,Z1754,Z1754⟩,⟨(R u49 Z2682 49),(R Z7850 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3763⟩,⟨⟨Z1028,Z5711,Z1028,Z1028⟩,⟨(R u40 Z2051 40),(R (R Z7264 u64 64) u94 94),(R u40 Z2051 40),(R u40 Z2051 40)⟩,Z2867,(R (R Z4422 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4468 u26 26) u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u22 Z1100 22),Z5739,(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7321 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2942⟩,⟨⟨(R u78 (R u70 Z282 70) 78),(R (R Z4980 u26 26) u90 90),(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨Z1388,Z5864,Z1388,Z1388⟩,⟨(R u109 Z2324 109),(R Z7452 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R Z3181 u64 64)⟩,⟨⟨Z613,(R (R Z5340 u26 26) u90 90),Z613,Z613⟩,⟨(R u87 Z1607 87),Z6454,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u49 Z2531 49),(R Z7657 u94 94),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3489⟩,⟨⟨(R Z959 u23 23),(R (R Z5632 u26 26) u90 90),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u107 Z1828 107),(R Z6839 u94 94),(R u107 Z1828 107),(R u107 Z1828 107)⟩,Z2763,Z3854⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4540,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u87 Z1184 87),Z5767,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R u43 Z2221 43),(R Z7339 u16 16),(R u43 Z2221 43),(R u43 Z2221 43)⟩,(R u43 Z3018 43)⟩,⟨⟨(R u1 Z414 1),Z5016,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u124 Z1448 124),(R Z6198 u94 94),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u109 Z2361 109),(R Z7487 u64 64),(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u109 Z664 109),Z5377,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1630,(R Z6534 u94 94),Z1630,Z1630⟩,⟨(R u113 Z2602 113),(R (R Z7704 u64 64) u94 94),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3591⟩,⟨⟨Z993,Z5654,Z993,Z993⟩,⟨(R Z1886 u104 104),(R Z7065 u16 16),(R Z1886 u104 104),(R Z1886 u104 104)⟩,Z2815,(R (R Z4070 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4614,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u22 (R u8 Z1215 8) 22),Z5789,(R u22 (R u8 Z1215 8) 22),(R u22 (R u8 Z1215 8) 22)⟩,⟨(R u107 Z2240 107),(R Z7373 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u124 Z3091 124)⟩,⟨⟨Z500,Z5201,Z500,Z500⟩,⟨Z1507,(R Z6282 u16 16),Z1507,Z1507⟩,⟨Z2480,Z7571,Z2480,Z2480⟩,(R u124 Z3297 124)⟩,⟨⟨Z774,(R (R Z5594 u26 26) u90 90),Z774,Z774⟩,⟨Z1671,Z6638,Z1671,Z1671⟩,⟨(R u124 Z2663 124),(R (R Z7790 u64 64) u94 94),(R u124 Z2663 124),(R u124 Z2663 124)⟩,Z3708⟩,⟨⟨Z1009,Z5682,Z1009,Z1009⟩,⟨(R u70 Z1987 70),(R Z7175 u16 16),(R u70 Z1987 70),(R u70 Z1987 70)⟩,Z2834,Z4236⟩⟩,⟨⟨⟨Z177,Z4686,Z177,Z177⟩,⟨Z1296,Z5828,Z1296,Z1296⟩,⟨(R u107 Z2277 107),Z7419,(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R u45 Z3115 45)⟩,⟨⟨Z559,Z5258,Z559,Z559⟩,⟨Z1576,(R Z6366 u94 94),Z1576,Z1576⟩,⟨(R u113 Z2514 113),Z7613,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3326⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5613 u26 26) u90 90),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1769,Z6789,Z1769,Z1769⟩,(R u113 Z2712 113),Z3793⟩,⟨⟨Z1032,Z5716,Z1032,Z1032⟩,⟨(R u40 Z2055 40),(R Z7297 u16 16),(R u40 Z2055 40),(R u40 Z2055 40)⟩,Z2873,(R (R Z4428 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4484,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u22 Z1108 22),Z5748,(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z2155,(R Z7325 u16 16),Z2155,Z2155⟩,(R Z2971 u26 26)⟩,⟨⟨(R u8 Z309 8),(R (R Z4984 u26 26) u90 90),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1410,Z5982,Z1410,Z1410⟩,⟨(R u109 Z2328 109),(R Z7457 u94 94),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3186⟩,⟨⟨Z617,(R (R Z5344 u26 26) u90 90),Z617,Z617⟩,⟨Z1611,Z6464,Z1611,Z1611⟩,⟨(R u113 Z2551 113),(R Z7666 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3498⟩,⟨⟨(R u87 Z968 87),(R (R Z5637 u26 26) u90 90),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R u40 Z1838 40),(R Z6849 u94 94),(R u40 Z1838 40),(R u40 Z1838 40)⟩,Z2774,Z3873⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4564,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u87 Z1189 87),Z5772,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u107 Z2227 107),(R (R Z7344 u16 16) u94 94),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u124 (R u107 Z3035 107) 124)⟩,⟨⟨Z455,Z5028,Z455,Z455⟩,⟨(R u124 Z1459 124),(R Z6242 u16 16),(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u109 (R u78 Z2365 78) 109),Z7507,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,Z3255⟩,⟨⟨(R u78 (R u70 Z708 70) 78),Z5393,(R u78 (R u70 Z708 70) 78),(R u78 (R u70 Z708 70) 78)⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z6572 u94 94),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u113 Z2613 113),(R Z7738 u94 94),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3616⟩,⟨⟨Z997,Z5661,Z997,Z997⟩,⟨(R u45 Z1892 45),Z7079,(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2819,Z4108⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4630,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1219,Z5798,Z1219,Z1219⟩,⟨(R u43 Z2246 43),(R (R Z7394 u16 16) u64 64),(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u124 Z3096 124)⟩,⟨⟨(R u43 Z519 43),(R (R Z5237 u26 26) u90 90),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R Z1514 u94 94),Z6300,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R Z2485 u104 104),Z7576,(R Z2485 u104 104),(R Z2485 u104 104)⟩,(R u124 Z3303 124)⟩,⟨⟨(R u78 Z806 78),(R (R Z5599 u26 26) u90 90),(R u78 Z806 78),(R u78 Z806 78)⟩,⟨(R Z1675 u94 94),(R Z6764 u16 16),(R Z1675 u94 94),(R Z1675 u94 94)⟩,⟨(R u124 Z2669 124),(R (R Z7795 u64 64) u94 94),(R u124 Z2669 124),(R u124 Z2669 124)⟩,Z3719⟩,⟨⟨Z1019,Z5693,Z1019,Z1019⟩,⟨(R u40 Z2006 40),Z7215,(R u40 Z2006 40),(R u40 Z2006 40)⟩,Z2844,(R (R Z4262 u26 26) u90 90)⟩⟩,⟨⟨⟨(R Z188 u72 72),Z4704,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R Z1305 u90 90),Z5839,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u45 Z2311 45),(R Z7425 u94 94),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u109 Z3139 109)⟩,⟨⟨(R Z587 u16 16),Z5269,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1584,Z6410,Z1584,Z1584⟩,⟨(R u113 Z2518 113),(R Z7629 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3395⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5618 u26 26) u90 90),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1774,Z6801,Z1774,Z1774⟩,(R u113 Z2719 113),Z3800⟩,⟨⟨Z1037,Z5721,Z1037,Z1037⟩,⟨(R u40 (R u8 Z2059 8) 40),(R Z7303 u16 16),(R u40 (R u8 Z2059 8) 40),(R u40 (R u8 Z2059 8) 40)⟩,Z2881,(R (R Z4438 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4498,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u87 Z1176 87),Z5755,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2202,(R Z7330 u16 16),Z2202,Z2202⟩,(R u124 Z2983 124)⟩,⟨⟨(R u87 Z345 87),(R (R Z4989 u26 26) u90 90),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1418,Z6014,Z1418,Z1418⟩,⟨(R u45 Z2334 45),Z7464,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3205⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R Z5348 u26 26) u90 90),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u87 Z1615 87),Z6476,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u113 Z2555 113),Z7678,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3506⟩,⟨⟨(R u87 Z979 87),(R (R Z5642 u26 26) u90 90),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R u40 Z1856 40),(R (R Z6855 u64 64) u94 94),(R u40 Z1856 40),(R u40 Z1856 40)⟩,(R Z2783 u86 86),Z3880⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4576,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u87 Z1195 87),Z5777,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨(R u107 Z2232 107),(R Z7357 u16 16),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u107 Z3044 107)⟩,⟨⟨(R Z483 u26 26),Z5043,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1468,(R Z6256 u16 16),Z1468,Z1468⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7530 u64 64),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3262⟩,⟨⟨Z724,Z5411,Z724,Z724⟩,⟨Z1657,(R Z6586 u94 94),Z1657,Z1657⟩,⟨(R Z2650 u60 60),(R Z7772 u94 94),(R Z2650 u60 60),(R Z2650 u60 60)⟩,Z3620⟩,⟨⟨Z1001,Z5666,Z1001,Z1001⟩,⟨(R u109 Z1930 109),(R Z7109 u94 94),(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R u87 Z2823 87),(R (R Z4204 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4648,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u87 Z1234 87),Z5805,(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨(R u107 Z2269 107),(R Z7402 u94 94),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u124 Z3100 124)⟩,⟨⟨(R u107 Z545 107),(R (R Z5241 u26 26) u90 90),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1518,(R Z6316 u94 94),Z1518,Z1518⟩,⟨(R u113 Z2506 113),(R Z7597 u94 94),(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R u124 Z3307 124)⟩,⟨⟨(R u78 Z815 78),(R (R Z5604 u26 26) u90 90),(R u78 Z815 78),(R u78 Z815 78)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6775 u16 16),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2673,Z7823,Z2673,Z2673⟩,Z3758⟩,⟨⟨Z1023,Z5707,Z1023,Z1023⟩,⟨(R Z2044 u104 104),Z7234,(R Z2044 u104 104),(R Z2044 u104 104)⟩,(R u40 Z2852 40),Z4300⟩⟩,⟨⟨⟨(R Z193 u72 72),Z4732,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1362,Z5845,Z1362,Z1362⟩,⟨(R u109 Z2315 109),Z7430,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u109 Z3147 109)⟩,⟨⟨Z593,Z5275,Z593,Z593⟩,⟨Z1599,Z6422,Z1599,Z1599⟩,⟨(R u49 Z2523 49),Z7644,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3434⟩,⟨⟨(R (R Z930 u86 86) u90 90),(R (R Z5623 u26 26) u90 90),(R (R Z930 u86 86) u90 90),(R (R Z930 u86 86) u90 90)⟩,⟨Z1780,Z6811,Z1780,Z1780⟩,Z2731,Z3821⟩,⟨⟨Z1042,Z5728,Z1042,Z1042⟩,⟨(R u40 Z2063 40),(R Z7307 u16 16),(R u40 Z2063 40),(R u40 Z2063 40)⟩,(R Z2889 u104 104),(R (R Z4448 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4462 u26 26) u90 90),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u22 Z1096 22),Z5734,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R u40 (R u8 Z2068 8) 40),(R Z7316 u16 16),(R u40 (R u8 Z2068 8) 40),(R u40 (R u8 Z2068 8) 40)⟩,Z2916⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z4946,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1383,Z5858,Z1383,Z1383⟩,⟨(R u109 Z2321 109),Z7445,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3176⟩,⟨⟨Z608,Z5290,Z608,Z608⟩,⟨Z1604,(R Z6446 u64 64),Z1604,Z1604⟩,⟨(R u49 Z2528 49),(R Z7653 u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3465⟩,⟨⟨Z936,(R (R Z5628 u26 26) u90 90),Z936,Z936⟩,⟨(R u107 Z1818 107),Z6824,(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u22 Z2754 22),Z3842⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4524,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u87 Z1181 87),Z5763,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R u43 Z2214 43),(R Z7335 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z2999⟩,⟨⟨(R u40 (R u8 Z372 8) 40),Z5005,(R u40 (R u8 Z372 8) 40),(R u40 (R u8 Z372 8) 40)⟩,⟨Z1445,(R Z6136 u94 94),Z1445,Z1445⟩,⟨(R u109 Z2358 109),Z7483,(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R Z3210 u94 94)⟩,⟨⟨(R u109 Z659 109),Z5358,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1625,Z6486,Z1625,Z1625⟩,⟨(R u49 Z2579 49),(R Z7684 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3575⟩,⟨⟨Z990,(R (R Z5649 u26 26) u90 90),Z990,Z990⟩,⟨Z1883,Z6875,Z1883,Z1883⟩,Z2795,Z3886⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4598,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u22 Z1212 22),Z5784,(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨(R u107 Z2237 107),(R (R Z7366 u16 16) u94 94),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u124 Z3087 124)⟩,⟨⟨(R u78 Z492 78),(R (R Z5195 u26 26) u90 90),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1504,(R Z6274 u16 16),Z1504,Z1504⟩,⟨Z2435,Z7568,Z2435,Z2435⟩,Z3294⟩,⟨⟨Z758,(R (R Z5591 u26 26) u90 90),Z758,Z758⟩,⟨Z1668,(R (R Z6599 u64 64) u94 94),Z1668,Z1668⟩,⟨(R u124 Z2659 124),(R (R Z7781 u64 64) u94 94),(R u124 Z2659 124),(R u124 Z2659 124)⟩,Z3639⟩,⟨⟨Z1006,Z5674,Z1006,Z1006⟩,⟨(R u40 Z1955 40),(R Z7151 u64 64),(R u40 Z1955 40),(R u40 Z1955 40)⟩,(R u87 Z2831 87),Z4220⟩⟩,⟨⟨⟨(R u8 Z160 8),Z4668,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R Z1278 u26 26),Z5816,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u124 (R u107 Z2274 107) 124),(R Z7414 u94 94),(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,Z3105⟩,⟨⟨(R u107 Z556 107),Z5247,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1572,(R Z6348 u64 64),Z1572,Z1572⟩,⟨(R u113 Z2511 113),(R Z7603 u94 94),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3322⟩,⟨⟨Z830,(R (R Z5610 u26 26) u90 90),Z830,Z830⟩,⟨Z1755,(R Z6784 u94 94),Z1755,Z1755⟩,(R u49 Z2688 49),Z3764⟩,⟨⟨Z1029,Z5712,Z1029,Z1029⟩,⟨(R u40 Z2052 40),(R Z7293 u16 16),(R u40 Z2052 40),(R u40 Z2052 40)⟩,Z2868,(R (R Z4423 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4470,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u22 Z1102 22),Z5742,(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7322 u16 16),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z2946⟩,⟨⟨(R u78 (R u70 Z291 70) 78),(R (R Z4981 u26 26) u90 90),(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨Z1407,Z5865,Z1407,Z1407⟩,⟨(R u109 Z2325 109),(R Z7453 u94 94),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R Z3182 u64 64)⟩,⟨⟨Z614,(R (R Z5341 u26 26) u90 90),Z614,Z614⟩,⟨Z1608,Z6456,Z1608,Z1608⟩,⟨(R u49 Z2532 49),(R Z7658 u94 94),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3493⟩,⟨⟨Z960,(R (R Z5633 u26 26) u90 90),Z960,Z960⟩,⟨(R u107 Z1830 107),Z6840,(R u107 Z1830 107),(R u107 Z1830 107)⟩,Z2768,Z3861⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4548,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u87 Z1186 87),Z5768,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u43 Z2224 43),(R Z7340 u16 16),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u124 (R u107 Z3028 107) 124)⟩,⟨⟨(R u65 Z434 65),Z5023,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u124 Z1449 124),Z6218,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z7492 u94 94),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,(R Z3236 u64 64)⟩,⟨⟨(R u78 Z698 78),Z5378,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1636,(R Z6536 u94 94),Z1636,Z1636⟩,⟨(R u113 Z2603 113),(R Z7733 u94 94),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3613⟩,⟨⟨Z994,Z5657,Z994,Z994⟩,⟨Z1887,Z7069,Z1887,Z1887⟩,Z2816,(R (R Z4072 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4616,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u22 Z1216 22),Z5791,(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨(R u107 Z2241 107),(R (R Z7382 u16 16) u64 64),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u124 Z3093 124)⟩,⟨⟨(R u78 Z503 78),Z5207,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1509,(R (R Z6290 u16 16) u64 64),Z1509,Z1509⟩,⟨(R Z2482 u104 104),Z7573,(R Z2482 u104 104),(R Z2482 u104 104)⟩,Z3298⟩,⟨⟨Z775,(R (R Z5596 u26 26) u90 90),Z775,Z775⟩,⟨(R Z1672 u94 94),Z6674,(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨Z2664,(R Z7791 u94 94),Z2664,Z2664⟩,Z3710⟩,⟨⟨Z1016,Z5687,Z1016,Z1016⟩,⟨(R u70 Z1988 70),(R Z7176 u16 16),(R u70 Z1988 70),(R u70 Z1988 70)⟩,Z2840,Z4240⟩⟩,⟨⟨⟨Z182,Z4688,Z182,Z182⟩,⟨(R Z1301 u90 90),Z5830,(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u124 (R u107 Z2278 107) 124),Z7420,(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,(R u45 Z3121 45)⟩,⟨⟨Z565,Z5264,Z565,Z565⟩,⟨Z1578,Z6402,Z1578,Z1578⟩,⟨(R u113 Z2515 113),Z7623,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3339⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5615 u26 26) u90 90),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1770,(R Z6792 u64 64),Z1770,Z1770⟩,(R u113 Z2713 113),Z3794⟩,⟨⟨Z1033,Z5718,Z1033,Z1033⟩,⟨(R u40 (R u8 Z2056 8) 40),(R (R Z7298 u16 16) u94 94),(R u40 (R u8 Z2056 8) 40),(R u40 (R u8 Z2056 8) 40)⟩,Z2875,(R (R Z4430 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4490,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u22 Z1110 22),Z5749,(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨Z2175,(R Z7327 u16 16),Z2175,Z2175⟩,(R (R Z2972 u26 26) u60 60)⟩,⟨⟨(R u87 Z340 87),(R (R Z4985 u26 26) u90 90),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1411,Z5984,Z1411,Z1411⟩,⟨(R u45 Z2330 45),(R Z7458 u94 94),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3189⟩,⟨⟨Z618,(R (R Z5345 u26 26) u90 90),Z618,Z618⟩,⟨(R u87 Z1612 87),Z6466,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u113 Z2552 113),Z7668,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3500⟩,⟨⟨(R u87 Z969 87),(R (R Z5638 u26 26) u90 90),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R u40 Z1849 40),(R Z6851 u94 94),(R u40 Z1849 40),(R u40 Z1849 40)⟩,Z2777,Z3874⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4566,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u87 Z1190 87),Z5773,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u107 Z2228 107),(R Z7345 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u107 Z3037 107)⟩,⟨⟨Z459,Z5032,Z459,Z459⟩,⟨(R Z1460 u90 90),(R Z6246 u16 16),(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7511 u64 64),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3258⟩,⟨⟨(R u78 (R u70 Z712 70) 78),Z5398,(R u78 (R u70 Z712 70) 78),(R u78 (R u70 Z712 70) 78)⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z6574 u94 94),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2616 113),(R (R Z7740 u64 64) u94 94),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3617⟩,⟨⟨Z998,Z5662,Z998,Z998⟩,⟨(R u109 Z1918 109),(R Z7086 u94 94),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u87 Z2820 87),Z4120⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4632,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u8 Z1220 8),Z5800,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u43 Z2247 43),(R (R Z7396 u16 16) u64 64),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u124 Z3097 124)⟩,⟨⟨(R u43 Z522 43),(R (R Z5238 u26 26) u90 90),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R Z1515 u94 94),Z6302,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u49 Z2490 49),(R Z7577 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3304⟩,⟨⟨(R u78 Z807 78),(R (R Z5601 u26 26) u90 90),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨(R Z1677 u94 94),(R Z6766 u16 16),(R Z1677 u94 94),(R Z1677 u94 94)⟩,⟨Z2670,(R (R Z7796 u64 64) u94 94),Z2670,Z2670⟩,Z3733⟩,⟨⟨Z1020,Z5694,Z1020,Z1020⟩,⟨Z2038,(R Z7218 u94 94),Z2038,Z2038⟩,(R u40 Z2846 40),Z4284⟩⟩,⟨⟨⟨(R Z189 u72 72),Z4708,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1306,Z5841,Z1306,Z1306⟩,⟨(R u45 Z2312 45),Z7426,(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u109 Z3141 109)⟩,⟨⟨(R Z588 u16 16),Z5270,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1585,(R Z6414 u94 94),Z1585,Z1585⟩,⟨(R u113 Z2519 113),Z7633,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3417⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5619 u26 26) u90 90),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1775,(R Z6805 u64 64),Z1775,Z1775⟩,(R u113 Z2720 113),Z3811⟩,⟨⟨Z1039,Z5723,Z1039,Z1039⟩,⟨(R u40 Z2060 40),(R Z7304 u16 16),(R u40 Z2060 40),(R u40 Z2060 40)⟩,Z2884,(R (R Z4442 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4500,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u87 Z1177 87),Z5756,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2203,(R (R Z7331 u16 16) u64 64),Z2203,Z2203⟩,(R u124 Z2984 124)⟩,⟨⟨(R u87 Z346 87),(R (R Z4990 u26 26) u90 90),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1419,Z6118,Z1419,Z1419⟩,⟨(R u45 Z2335 45),(R Z7467 u64 64),(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R Z3206 u94 94)⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R Z5350 u26 26) u90 90),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u87 Z1616 87),Z6478,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u113 Z2556 113),Z7679,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3519⟩,⟨⟨(R u87 Z980 87),(R (R Z5643 u26 26) u90 90),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1867,Z6856,Z1867,Z1867⟩,(R Z2784 u86 86),Z3881⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4586,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u87 Z1197 87),Z5778,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R u107 Z2233 107),(R Z7358 u16 16),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u107 Z3045 107)⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z5046,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1471,(R (R Z6258 u16 16) u94 94),Z1471,Z1471⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7532 u94 94),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3263⟩,⟨⟨(R Z746 u16 16),(R (R Z5587 u26 26) u90 90),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1658,(R Z6588 u94 94),Z1658,Z1658⟩,⟨Z2651,(R (R Z7775 u64 64) u94 94),Z2651,Z2651⟩,Z3632⟩,⟨⟨Z1002,Z5667,Z1002,Z1002⟩,⟨(R u109 Z1931 109),(R Z7138 u94 94),(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2827,Z4206⟩⟩,⟨⟨⟨Z139,Z4650,Z139,Z139⟩,⟨(R u87 Z1236 87),Z5807,(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨(R u107 Z2270 107),Z7406,(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u124 Z3101 124)⟩,⟨⟨(R u107 Z547 107),(R (R Z5242 u26 26) u90 90),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u22 Z1521 22),Z6320,(R u22 Z1521 22),(R u22 Z1521 22)⟩,⟨(R u113 Z2507 113),(R Z7598 u94 94),(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R u124 Z3308 124)⟩,⟨⟨(R u78 Z816 78),(R (R Z5606 u26 26) u90 90),(R u78 Z816 78),(R u78 Z816 78)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6776 u16 16),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u124 Z2674 124),Z7843,(R u124 Z2674 124),(R u124 Z2674 124)⟩,Z3759⟩,⟨⟨Z1025,Z5708,Z1025,Z1025⟩,⟨(R Z2046 u104 104),(R Z7237 u64 64),(R Z2046 u104 104),(R Z2046 u104 104)⟩,Z2853,Z4308⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4921,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1365,Z5848,Z1365,Z1365⟩,⟨(R u109 Z2316 109),Z7431,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u109 Z3150 109)⟩,⟨⟨Z596,Z5276,Z596,Z596⟩,⟨(R u87 Z1600 87),Z6430,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u49 Z2524 49),Z7647,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3439⟩,⟨⟨(R (R Z931 u86 86) u90 90),(R (R Z5624 u26 26) u90 90),(R (R Z931 u86 86) u90 90),(R (R Z931 u86 86) u90 90)⟩,⟨Z1781,Z6813,Z1781,Z1781⟩,Z2734,Z3823⟩,⟨⟨(R Z1068 u23 23),Z5730,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨(R u40 (R u8 Z2064 8) 40),(R Z7308 u16 16),(R u40 (R u8 Z2064 8) 40),(R u40 (R u8 Z2064 8) 40)⟩,(R Z2891 u104 104),(R (R Z4450 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4464 u26 26) u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u22 Z1097 22),Z5736,(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨(R u40 (R u8 Z2069 8) 40),(R (R Z7319 u16 16) u64 64),(R u40 (R u8 Z2069 8) 40),(R u40 (R u8 Z2069 8) 40)⟩,(R u113 Z2928 113)⟩,⟨⟨(R u65 Z237 65),Z4947,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1385,Z5859,Z1385,Z1385⟩,⟨(R u109 Z2322 109),Z7448,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R Z3179 u64 64)⟩,⟨⟨Z609,Z5303,Z609,Z609⟩,⟨Z1605,(R Z6448 u64 64),Z1605,Z1605⟩,⟨(R u49 Z2529 49),(R Z7655 u94 94),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3467⟩,⟨⟨(R Z957 u23 23),(R (R Z5630 u26 26) u90 90),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R u107 Z1819 107),Z6825,(R u107 Z1819 107),(R u107 Z1819 107)⟩,Z2755,Z3847⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4536,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u87 Z1182 87),Z5764,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨(R u43 Z2217 43),(R Z7336 u16 16),(R u43 Z2217 43),(R u43 Z2217 43)⟩,(R u43 Z3011 43)⟩,⟨⟨(R (R u8 (R Z374 u6 6) 8) u16 16),Z5006,(R (R u8 (R Z374 u6 6) 8) u16 16),(R (R u8 (R Z374 u6 6) 8) u16 16)⟩,⟨(R u124 Z1446 124),Z6182,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 (R u78 Z2359 78) 109),Z7484,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,Z3211⟩,⟨⟨(R u109 Z660 109),Z5368,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1626,(R Z6490 u64 64),Z1626,Z1626⟩,⟨(R u49 Z2588 49),(R Z7686 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3578⟩,⟨⟨Z991,(R (R Z5652 u26 26) u90 90),Z991,Z991⟩,⟨(R Z1884 u104 104),Z6878,(R Z1884 u104 104),(R Z1884 u104 104)⟩,(R Z2809 u23 23),(R (R Z3923 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4600,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u22 (R u8 Z1213 8) 22),Z5785,(R u22 (R u8 Z1213 8) 22),(R u22 (R u8 Z1213 8) 22)⟩,⟨(R u107 Z2238 107),(R (R Z7367 u16 16) u94 94),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u124 Z3089 124)⟩,⟨⟨(R u78 Z496 78),Z5198,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1505,(R Z6278 u16 16),Z1505,Z1505⟩,⟨(R u40 Z2446 40),(R Z7569 u94 94),(R u40 Z2446 40),(R u40 Z2446 40)⟩,(R u124 Z3295 124)⟩,⟨⟨Z772,(R (R Z5592 u26 26) u90 90),Z772,Z772⟩,⟨Z1669,(R (R Z6600 u64 64) u94 94),Z1669,Z1669⟩,⟨Z2661,(R Z7787 u94 94),Z2661,Z2661⟩,Z3641⟩,⟨⟨Z1007,Z5675,Z1007,Z1007⟩,⟨(R u70 Z1976 70),Z7163,(R u70 Z1976 70),(R u70 Z1976 70)⟩,(R u87 Z2832 87),Z4224⟩⟩,⟨⟨⟨Z165,Z4676,Z165,Z165⟩,⟨Z1292,Z5818,Z1292,Z1292⟩,⟨(R u107 Z2275 107),Z7415,(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R u45 Z3108 45)⟩,⟨⟨(R u107 Z557 107),Z5248,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1573,Z6350,Z1573,Z1573⟩,⟨(R u113 Z2512 113),(R (R Z7604 u64 64) u94 94),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3324⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5611 u26 26) u90 90),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1756,Z6786,Z1756,Z1756⟩,(R u49 Z2694 49),Z3765⟩,⟨⟨Z1030,Z5713,Z1030,Z1030⟩,⟨(R u40 (R u8 Z2053 8) 40),(R Z7294 u16 16),(R u40 (R u8 Z2053 8) 40),(R u40 (R u8 Z2053 8) 40)⟩,Z2870,(R (R Z4424 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4474,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u22 Z1104 22),Z5743,(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z7323 u16 16) u94 94),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z2952⟩,⟨⟨(R (R (R u70 Z296 70) u72 72) u86 86),(R (R Z4982 u26 26) u90 90),(R (R (R u70 Z296 70) u72 72) u86 86),(R (R (R u70 Z296 70) u72 72) u86 86)⟩,⟨Z1408,Z5871,Z1408,Z1408⟩,⟨(R u109 Z2326 109),(R Z7454 u94 94),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R Z3184 u64 64)⟩,⟨⟨Z615,(R (R Z5342 u26 26) u90 90),Z615,Z615⟩,⟨(R u87 Z1609 87),(R Z6458 u94 94),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u113 Z2549 113),(R (R Z7659 u64 64) u94 94),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3495⟩,⟨⟨(R Z962 u23 23),(R (R Z5634 u26 26) u90 90),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1833,(R Z6847 u64 64),Z1833,Z1833⟩,Z2771,Z3866⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4552,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u87 Z1187 87),Z5769,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u43 Z2225 43),(R Z7341 u16 16),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u124 (R u107 Z3031 107) 124)⟩,⟨⟨(R u65 Z440 65),Z5024,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u124 Z1457 124),(R Z6234 u16 16),(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u109 Z2363 109),Z7502,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3238⟩,⟨⟨(R u78 (R u70 Z699 70) 78),Z5385,(R u78 (R u70 Z699 70) 78),(R u78 (R u70 Z699 70) 78)⟩,⟨(R Z1646 u16 16),Z6540,(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u113 Z2604 113),(R Z7734 u94 94),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3614⟩,⟨⟨Z995,Z5658,Z995,Z995⟩,⟨(R Z1888 u104 104),(R Z7073 u94 94),(R Z1888 u104 104),(R Z1888 u104 104)⟩,(R u87 Z2817 87),Z4092⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4620,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u22 (R u8 Z1217 8) 22),Z5792,(R u22 (R u8 Z1217 8) 22),(R u22 (R u8 Z1217 8) 22)⟩,⟨(R u43 Z2243 43),(R Z7388 u16 16),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u124 Z3094 124)⟩,⟨⟨(R Z509 u90 90),(R (R Z5235 u26 26) u90 90),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1510,(R (R Z6292 u16 16) u64 64),Z1510,Z1510⟩,⟨(R Z2483 u104 104),Z7574,(R Z2483 u104 104),(R Z2483 u104 104)⟩,(R u124 Z3301 124)⟩,⟨⟨Z776,(R (R Z5597 u26 26) u90 90),Z776,Z776⟩,⟨(R Z1673 u94 94),Z6694,(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R u124 Z2665 124),(R Z7792 u94 94),(R u124 Z2665 124),(R u124 Z2665 124)⟩,Z3713⟩,⟨⟨Z1017,Z5689,Z1017,Z1017⟩,⟨(R u70 Z1989 70),(R Z7193 u94 94),(R u70 Z1989 70),(R u70 Z1989 70)⟩,Z2841,Z4248⟩⟩,⟨⟨⟨Z183,Z4690,Z183,Z183⟩,⟨(R Z1302 u90 90),Z5831,(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R u45 Z2300 45),(R Z7422 u64 64),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u109 Z3134 109)⟩,⟨⟨Z579,Z5266,Z579,Z579⟩,⟨Z1579,Z6404,Z1579,Z1579⟩,⟨(R u113 Z2516 113),Z7627,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3351⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5616 u26 26) u90 90),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1771,Z6794,Z1771,Z1771⟩,(R u113 Z2714 113),Z3795⟩,⟨⟨Z1034,Z5719,Z1034,Z1034⟩,⟨(R u40 Z2057 40),(R Z7299 u16 16),(R u40 Z2057 40),(R u40 Z2057 40)⟩,Z2877,(R (R Z4432 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4492,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u22 Z1113 22),Z5752,(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨Z2176,(R Z7328 u16 16),Z2176,Z2176⟩,(R u124 Z2973 124)⟩,⟨⟨(R u87 Z342 87),(R (R Z4986 u26 26) u90 90),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1412,(R Z5994 u94 94),Z1412,Z1412⟩,⟨(R u45 Z2331 45),(R Z7459 u94 94),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3195⟩,⟨⟨(R u45 Z633 45),(R (R Z5346 u26 26) u90 90),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u87 Z1613 87),Z6468,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u113 Z2553 113),Z7669,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3501⟩,⟨⟨Z970,(R (R Z5639 u26 26) u90 90),Z970,Z970⟩,⟨(R u40 Z1850 40),(R Z6852 u94 94),(R u40 Z1850 40),(R u40 Z1850 40)⟩,Z2781,Z3875⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4568,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u87 Z1193 87),Z5774,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u107 Z2229 107),(R (R Z7353 u16 16) u94 94),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u107 Z3041 107)⟩,⟨⟨Z463,Z5034,Z463,Z463⟩,⟨Z1466,(R Z6248 u16 16),Z1466,Z1466⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7522 u94 94),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3260⟩,⟨⟨(R u78 (R u70 Z715 70) 78),Z5399,(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨(R (R Z1651 u16 16) u64 64),(R Z6582 u94 94),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u113 Z2617 113),Z7759,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3618⟩,⟨⟨Z999,Z5663,Z999,Z999⟩,⟨(R u109 Z1924 109),(R Z7098 u94 94),(R u109 Z1924 109),(R u109 Z1924 109)⟩,Z2821,Z4192⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4636,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u8 Z1221 8),Z5801,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u43 Z2249 43),Z7399,(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R u124 Z3098 124)⟩,⟨⟨(R u43 Z531 43),(R (R Z5239 u26 26) u90 90),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R Z1516 u94 94),Z6304,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u49 Z2496 49),(R Z7588 u94 94),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3305⟩,⟨⟨Z809,(R (R Z5602 u26 26) u90 90),Z809,Z809⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6767 u16 16),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u124 Z2671 124),Z7798,(R u124 Z2671 124),(R u124 Z2671 124)⟩,Z3735⟩,⟨⟨Z1021,Z5696,Z1021,Z1021⟩,⟨Z2041,Z7223,Z2041,Z2041⟩,Z2847,Z4292⟩⟩,⟨⟨⟨(R Z190 u72 72),Z4716,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1360,Z5842,Z1360,Z1360⟩,⟨(R u109 Z2313 109),Z7427,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u109 Z3143 109)⟩,⟨⟨(R Z590 u16 16),Z5272,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1588,(R Z6416 u94 94),Z1588,Z1588⟩,⟨(R u113 Z2520 113),(R Z7642 u64 64),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3418⟩,⟨⟨(R u22 Z895 22),(R (R Z5620 u26 26) u90 90),(R u22 Z895 22),(R u22 Z895 22)⟩,⟨Z1778,Z6806,Z1778,Z1778⟩,(R u113 Z2725 113),Z3818⟩,⟨⟨Z1040,Z5724,Z1040,Z1040⟩,⟨(R u40 Z2061 40),(R Z7305 u16 16),(R u40 Z2061 40),(R u40 Z2061 40)⟩,(R Z2887 u104 104),(R (R Z4444 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4508,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u87 Z1178 87),Z5757,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2204,(R Z7332 u16 16),Z2204,Z2204⟩,(R u124 Z2986 124)⟩,⟨⟨(R Z348 u72 72),Z4993,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1421,Z6122,Z1421,Z1421⟩,⟨(R u45 Z2337 45),Z7469,(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R Z3207 u94 94)⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R Z5351 u26 26) u90 90),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1617,Z6480,Z1617,Z1617⟩,⟨(R u113 Z2557 113),(R Z7681 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3525⟩,⟨⟨Z982,(R (R Z5645 u26 26) u90 90),Z982,Z982⟩,⟨Z1873,Z6858,Z1873,Z1873⟩,(R Z2785 u86 86),Z3882⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4588,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u87 Z1199 87),Z5779,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨(R u107 Z2234 107),(R (R Z7362 u16 16) u94 94),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u124 Z3079 124)⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z5050,(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨Z1477,(R (R Z6260 u16 16) u94 94),Z1477,Z1477⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7534 u94 94),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,(R u124 Z3291 124)⟩,⟨⟨(R Z747 u16 16),(R (R Z5588 u26 26) u90 90),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1659,(R Z6594 u94 94),Z1659,Z1659⟩,⟨(R Z2652 u60 60),(R Z7777 u94 94),(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z3633⟩,⟨⟨Z1003,Z5668,Z1003,Z1003⟩,⟨Z1939,(R Z7141 u94 94),Z1939,Z1939⟩,(R u87 Z2828 87),Z4208⟩⟩,⟨⟨⟨Z141,Z4652,Z141,Z141⟩,⟨Z1245,Z5810,Z1245,Z1245⟩,⟨(R u124 (R u107 Z2271 107) 124),(R Z7410 u64 64),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,(R u124 Z3102 124)⟩,⟨⟨(R u107 Z548 107),(R (R Z5243 u26 26) u90 90),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1523,Z6334,Z1523,Z1523⟩,⟨(R u113 Z2508 113),(R Z7600 u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R u124 Z3309 124)⟩,⟨⟨(R u78 Z819 78),(R (R Z5607 u26 26) u90 90),(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1731,Z6779,Z1731,Z1731⟩,⟨Z2677,(R Z7845 u64 64),Z2677,Z2677⟩,Z3760⟩,⟨⟨Z1026,Z5709,Z1026,Z1026⟩,⟨(R Z2047 u104 104),(R Z7258 u94 94),(R Z2047 u104 104),(R Z2047 u104 104)⟩,(R u40 Z2856 40),Z4312⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),(R (R Z4924 u26 26) u90 90),(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1371,Z5849,Z1371,Z1371⟩,⟨(R u109 Z2317 109),Z7432,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u109 Z3151 109)⟩,⟨⟨Z599,Z5281,Z599,Z599⟩,⟨Z1601,Z6434,Z1601,Z1601⟩,⟨(R u49 Z2525 49),Z7648,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3460⟩,⟨⟨(R Z932 u86 86),(R (R Z5625 u26 26) u90 90),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1782,Z6814,Z1782,Z1782⟩,Z2748,Z3825⟩,⟨⟨(R u87 Z1082 87),Z5731,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R u40 (R u8 Z2065 8) 40),(R Z7310 u16 16),(R u40 (R u8 Z2065 8) 40),(R u40 (R u8 Z2065 8) 40)⟩,(R Z2892 u104 104),(R (R Z4452 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4466 u26 26) u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u22 Z1099 22),Z5737,(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7320 u16 16),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u113 Z2937 113)⟩,⟨⟨(R u65 Z239 65),(R (R Z4979 u26 26) u90 90),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1387,Z5862,Z1387,Z1387⟩,⟨(R u109 Z2323 109),Z7449,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R Z3180 u64 64)⟩,⟨⟨Z612,Z5309,Z612,Z612⟩,⟨(R u87 Z1606 87),Z6450,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u49 Z2530 49),(R Z7656 u94 94),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3488⟩,⟨⟨(R Z958 u23 23),(R (R Z5631 u26 26) u90 90),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R u107 Z1827 107),(R Z6828 u64 64),(R u107 Z1827 107),(R u107 Z1827 107)⟩,Z2762,Z3848⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4538,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u87 Z1183 87),Z5766,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨(R u43 Z2218 43),(R Z7338 u16 16),(R u43 Z2218 43),(R u43 Z2218 43)⟩,(R u43 Z3016 43)⟩,⟨⟨Z406,Z5008,Z406,Z406⟩,⟨Z1447,Z6186,Z1447,Z1447⟩,⟨(R u109 Z2360 109),(R Z7485 u64 64),(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u109 Z663 109),Z5375,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1627,(R Z6492 u64 64),Z1627,Z1627⟩,⟨(R u49 Z2591 49),(R Z7687 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3585⟩,⟨⟨Z992,Z5653,Z992,Z992⟩,⟨(R Z1885 u104 104),(R (R Z7059 u16 16) u94 94),(R Z1885 u104 104),(R Z1885 u104 104)⟩,(R Z2810 u23 23),Z4056⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4604,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u22 Z1214 22),Z5788,(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨(R u107 Z2239 107),(R (R (R Z7369 u16 16) u64 64) u94 94),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u124 Z3090 124)⟩,⟨⟨(R u78 Z498 78),Z5199,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1506,(R Z6280 u16 16),Z1506,Z1506⟩,⟨(R (R Z2458 u16 16) u64 64),Z7570,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,(R u124 Z3296 124)⟩,⟨⟨Z773,(R (R Z5593 u26 26) u90 90),Z773,Z773⟩,⟨Z1670,(R Z6628 u64 64),Z1670,Z1670⟩,⟨(R u124 Z2662 124),(R Z7788 u94 94),(R u124 Z2662 124),(R u124 Z2662 124)⟩,Z3707⟩,⟨⟨Z1008,Z5676,Z1008,Z1008⟩,⟨(R u70 Z1979 70),Z7167,(R u70 Z1979 70),(R u70 Z1979 70)⟩,(R u87 Z2833 87),Z4232⟩⟩,⟨⟨⟨Z176,Z4680,Z176,Z176⟩,⟨Z1293,Z5819,Z1293,Z1293⟩,⟨(R u124 (R u107 Z2276 107) 124),Z7418,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,(R u45 Z3111 45)⟩,⟨⟨(R u107 Z558 107),Z5257,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1575,Z6354,Z1575,Z1575⟩,⟨(R u113 Z2513 113),Z7608,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3325⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5612 u26 26) u90 90),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1768,Z6788,Z1768,Z1768⟩,(R u113 Z2708 113),Z3767⟩,⟨⟨Z1031,Z5715,Z1031,Z1031⟩,⟨(R u40 Z2054 40),(R Z7295 u16 16),(R u40 Z2054 40),(R u40 Z2054 40)⟩,Z2871,(R (R Z4426 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4476,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u22 Z1106 22),Z5746,(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7324 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R (R Z2970 u26 26) u60 60)⟩,⟨⟨Z300,(R (R Z4983 u26 26) u90 90),Z300,Z300⟩,⟨Z1409,Z5978,Z1409,Z1409⟩,⟨(R u109 Z2327 109),(R Z7456 u94 94),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3185⟩,⟨⟨Z616,(R (R Z5343 u26 26) u90 90),Z616,Z616⟩,⟨Z1610,(R Z6460 u94 94),Z1610,Z1610⟩,⟨(R u113 Z2550 113),Z7663,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3496⟩,⟨⟨(R u87 Z967 87),(R (R Z5636 u26 26) u90 90),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1837,(R Z6848 u94 94),Z1837,Z1837⟩,Z2772,Z3868⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4556,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u87 Z1188 87),Z5770,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u107 Z2226 107),(R (R Z7342 u16 16) u64 64),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u124 (R u107 Z3033 107) 124)⟩,⟨⟨(R u65 Z446 65),Z5027,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u124 Z1458 124),(R Z6236 u16 16),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z7503 u94 94),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,Z3239⟩,⟨⟨(R u78 (R u70 Z702 70) 78),Z5392,(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨(R (R Z1648 u16 16) u64 64),Z6554,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u113 Z2605 113),(R Z7737 u94 94),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3615⟩,⟨⟨Z996,Z5659,Z996,Z996⟩,⟨(R Z1889 u104 104),Z7078,(R Z1889 u104 104),(R Z1889 u104 104)⟩,Z2818,Z4104⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4624,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u8 Z1218 8),Z5796,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u43 Z2244 43),(R (R Z7391 u16 16) u64 64),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u124 Z3095 124)⟩,⟨⟨Z512,(R (R Z5236 u26 26) u90 90),Z512,Z512⟩,⟨(R Z1513 u94 94),Z6298,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨Z2484,Z7575,Z2484,Z2484⟩,(R u124 Z3302 124)⟩,⟨⟨(R u78 Z804 78),(R (R Z5598 u26 26) u90 90),(R u78 Z804 78),(R u78 Z804 78)⟩,⟨(R Z1674 u94 94),(R Z6739 u94 94),(R Z1674 u94 94),(R Z1674 u94 94)⟩,⟨(R u124 Z2668 124),(R (R Z7793 u64 64) u94 94),(R u124 Z2668 124),(R u124 Z2668 124)⟩,Z3718⟩,⟨⟨Z1018,Z5691,Z1018,Z1018⟩,⟨(R Z1990 u104 104),Z7198,(R Z1990 u104 104),(R Z1990 u104 104)⟩,(R u40 Z2843 40),Z4252⟩⟩,⟨⟨⟨Z187,Z4692,Z187,Z187⟩,⟨(R Z1304 u90 90),Z5834,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u45 Z2301 45),Z7424,(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u109 Z3137 109)⟩,⟨⟨(R Z586 u16 16),Z5267,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1582,Z6406,Z1582,Z1582⟩,⟨(R u113 Z2517 113),Z7628,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3357⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5617 u26 26) u90 90),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1772,(R Z6797 u94 94),Z1772,Z1772⟩,(R u113 Z2718 113),Z3799⟩,⟨⟨Z1036,Z5720,Z1036,Z1036⟩,⟨(R u40 (R u8 Z2058 8) 40),(R Z7302 u16 16),(R u40 (R u8 Z2058 8) 40),(R u40 (R u8 Z2058 8) 40)⟩,Z2879,(R (R Z4434 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4496,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u87 Z1175 87),Z5754,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2178,(R Z7329 u16 16),Z2178,Z2178⟩,Z2978⟩,⟨⟨(R u87 Z343 87),(R (R Z4987 u26 26) u90 90),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1413,(R Z5996 u94 94),Z1413,Z1413⟩,⟨(R u45 Z2332 45),(R (R Z7460 u64 64) u94 94),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3198⟩,⟨⟨(R u45 Z634 45),(R (R Z5347 u26 26) u90 90),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1614,Z6474,Z1614,Z1614⟩,⟨(R u113 Z2554 113),(R Z7672 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3505⟩,⟨⟨Z971,(R (R Z5641 u26 26) u90 90),Z971,Z971⟩,⟨Z1853,(R Z6853 u94 94),Z1853,Z1853⟩,(R Z2782 u86 86),Z3878⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4572,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u87 Z1194 87),Z5775,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u107 Z2230 107),(R Z7354 u16 16),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u107 Z3042 107)⟩,⟨⟨Z474,Z5036,Z474,Z474⟩,⟨Z1467,(R Z6254 u16 16),Z1467,Z1467⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7526,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3261⟩,⟨⟨(R (R u78 Z720 78) u94 94),Z5402,(R (R u78 Z720 78) u94 94),(R (R u78 Z720 78) u94 94)⟩,⟨Z1656,(R Z6584 u94 94),Z1656,Z1656⟩,⟨Z2626,(R Z7769 u94 94),Z2626,Z2626⟩,Z3619⟩,⟨⟨Z1000,Z5665,Z1000,Z1000⟩,⟨(R u109 Z1925 109),Z7103,(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u87 Z2822 87),(R (R Z4202 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4644,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u87 Z1232 87),Z5803,(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨(R u43 Z2251 43),Z7401,(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R u124 Z3099 124)⟩,⟨⟨(R u107 Z542 107),(R (R Z5240 u26 26) u90 90),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R Z1517 u94 94),(R Z6314 u94 94),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u49 Z2505 49),Z7593,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3306⟩,⟨⟨Z810,(R (R Z5603 u26 26) u90 90),Z810,Z810⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z6770 u16 16) u94 94),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u124 Z2672 124),(R Z7814 u64 64),(R u124 Z2672 124),(R u124 Z2672 124)⟩,Z3756⟩,⟨⟨Z1022,Z5701,Z1022,Z1022⟩,⟨(R Z2043 u104 104),(R Z7229 u94 94),(R Z2043 u104 104),(R Z2043 u104 104)⟩,(R u40 Z2850 40),Z4296⟩⟩,⟨⟨⟨(R Z192 u72 72),Z4720,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1361,Z5843,Z1361,Z1361⟩,⟨(R u109 Z2314 109),Z7429,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u109 Z3145 109)⟩,⟨⟨(R Z591 u16 16),Z5273,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1591,Z6418,Z1591,Z1591⟩,⟨(R u113 Z2521 113),(R Z7643 u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3432⟩,⟨⟨(R Z907 u26 26),(R (R Z5621 u26 26) u90 90),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1779,(R Z6809 u94 94),Z1779,Z1779⟩,(R u113 Z2726 113),Z3820⟩,⟨⟨Z1041,Z5727,Z1041,Z1041⟩,⟨(R u40 (R u8 Z2062 8) 40),(R (R Z7306 u16 16) u64 64),(R u40 (R u8 Z2062 8) 40),(R u40 (R u8 Z2062 8) 40)⟩,Z2888,(R (R Z4446 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4512,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u87 Z1179 87),Z5759,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2206,(R Z7333 u16 16),Z2206,Z2206⟩,Z2989⟩,⟨⟨(R u40 (R u8 Z360 8) 40),Z4997,(R u40 (R u8 Z360 8) 40),(R u40 (R u8 Z360 8) 40)⟩,⟨Z1430,Z6124,Z1430,Z1430⟩,⟨(R u109 Z2356 109),Z7479,(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R Z3208 u94 94)⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z5352,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u87 Z1618 87),Z6482,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u113 Z2558 113),Z7682,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3553⟩,⟨⟨Z986,(R (R Z5646 u26 26) u90 90),Z986,Z986⟩,⟨Z1878,Z6865,Z1878,Z1878⟩,(R Z2786 u86 86),Z3883⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4592,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u87 Z1200 87),Z5781,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R u107 Z2235 107),(R (R Z7363 u16 16) u94 94),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u124 Z3082 124)⟩,⟨⟨(R u78 Z486 78),Z5052,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1490,(R Z6264 u16 16),Z1490,Z1490⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7535 u94 94),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3292⟩,⟨⟨(R Z748 u16 16),(R (R Z5589 u26 26) u90 90),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1660,(R (R Z6597 u64 64) u94 94),Z1660,Z1660⟩,⟨(R Z2653 u60 60),(R Z7778 u94 94),(R Z2653 u60 60),(R Z2653 u60 60)⟩,Z3635⟩,⟨⟨Z1004,Z5670,Z1004,Z1004⟩,⟨Z1943,(R Z7142 u94 94),Z1943,Z1943⟩,(R u87 Z2829 87),Z4210⟩⟩,⟨⟨⟨(R u8 Z158 8),Z4658,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨(R (R Z1253 u72 72) u86 86),Z5812,(R (R Z1253 u72 72) u86 86),(R (R Z1253 u72 72) u86 86)⟩,⟨(R u107 Z2272 107),Z7411,(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R u124 Z3103 124)⟩,⟨⟨(R u107 Z551 107),(R (R Z5245 u26 26) u90 90),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u22 Z1528 22),Z6336,(R u22 Z1528 22),(R u22 Z1528 22)⟩,⟨(R u113 Z2509 113),(R Z7601 u94 94),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3310⟩,⟨⟨Z822,(R (R Z5608 u26 26) u90 90),Z822,Z822⟩,⟨Z1742,Z6780,Z1742,Z1742⟩,⟨Z2681,(R Z7847 u64 64),Z2681,Z2681⟩,Z3762⟩,⟨⟨Z1027,Z5710,Z1027,Z1027⟩,⟨Z2048,(R Z7261 u94 94),Z2048,Z2048⟩,(R u40 Z2859 40),(R (R Z4421 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),Z4928,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1377,Z5852,Z1377,Z1377⟩,⟨(R u109 Z2319 109),(R Z7433 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3153⟩,⟨⟨Z602,Z5287,Z602,Z602⟩,⟨Z1602,Z6438,Z1602,Z1602⟩,⟨(R u49 Z2526 49),(R Z7651 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3462⟩,⟨⟨(R Z933 u90 90),(R (R Z5626 u26 26) u90 90),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1784,(R Z6820 u94 94),Z1784,Z1784⟩,(R u22 Z2749 22),Z3830⟩,⟨⟨(R u87 Z1083 87),Z5732,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨(R u40 Z2066 40),(R (R Z7311 u16 16) u94 94),(R u40 Z2066 40),(R u40 Z2066 40)⟩,Z2893,(R (R Z4454 u26 26) u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22598 ok22598)
