import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1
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
private def s26698 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 205173) (lf 3589) (lf 3589)) (node (lf 45437605) (lf 28501911606) (lf 45437605) (lf 45437605)) (node (lf 10890807817) (lf 31717382204) (lf 10890807817) (lf 10890807817)) (lf 12673603213496360)) (node (node (lf 27022135943) (lf 65111672) (lf 27022135943) (lf 27022135943)) (node (lf 14645746219) (lf 28361959444) (lf 14645746219) (lf 14645746219)) (node (lf 16383071587470) (lf 12254362756134) (lf 16383071587470) (lf 16383071587470)) (lf 13097123365570644)) (node (node (lf 21647138441) (lf 15413589072920) (lf 21647138441) (lf 21647138441)) (node (lf 10774259677545490) (lf 16789062871048) (lf 10774259677545490) (lf 10774259677545490)) (node (lf 16934037458070) (lf 16244131530812) (lf 16934037458070) (lf 16934037458070)) (lf 33619041470)) (node (node (lf 8140307) (lf 7049678807921704) (lf 8140307) (lf 8140307)) (node (lf 16794286651) (lf 6697281838933006) (lf 16794286651) (lf 16794286651)) (lf 52837) (lf 205107))) (node (node (node (lf 75403) (lf 42807320) (lf 75403) (lf 75403)) (node (lf 5513169417) (lf 26893914176) (lf 5513169417) (lf 5513169417)) (node (lf 29180138121) (lf 6696460157996068) (lf 29180138121) (lf 29180138121)) (lf 120427)) (node (node (lf 53288587) (lf 6555857423192080) (lf 53288587) (lf 53288587)) (node (lf 6589011495) (lf 16246159497252) (lf 6589011495) (lf 6589011495)) (node (lf 30253883085) (lf 6697148158074922) (lf 30253883085) (lf 30253883085)) (lf 126583)) (node (node (lf 7330465535302792) (lf 8739763483875352) (lf 7330465535302792) (lf 7330465535302792)) (node (lf 10915272581735446) (lf 6204150064894984) (lf 10915272581735446) (lf 10915272581735446)) (node (lf 59093657) (lf 8319482677219408) (lf 59093657) (lf 59093657)) (lf 222127)) (node (node (lf 113301) (lf 24472742956) (lf 113301) (lf 113301)) (node (lf 8470158879) (lf 11702191019028) (lf 8470158879) (lf 8470158879)) (lf 120515) (lf 202053))) (node (node (node (lf 51712645) (lf 45172268) (lf 51712645) (lf 51712645)) (node (lf 31319216807) (lf 27702369356) (lf 31319216807) (lf 31319216807)) (node (lf 14651005509) (lf 8315628480913444) (lf 14651005509) (lf 14651005509)) (lf 12815647313021004)) (node (node (lf 105133) (lf 8738525459543056) (lf 105133) (lf 105133)) (node (lf 8468057615) (lf 14523746509872) (lf 8468057615) (lf 8468057615)) (node (lf 43603) (lf 8176266186360874) (lf 43603) (lf 43603)) (lf 65399513)) (node (node (lf 55913093) (lf 23126890526) (lf 55913093) (lf 55913093)) (node (lf 50687641) (lf 15961199507464) (lf 50687641) (lf 50687641)) (lf 108187) (lf 220441)) (node (node (lf 13078217174158) (lf 12806265531438) (lf 13078217174158) (lf 13078217174158)) (node (lf 21998972991536) (lf 16239850215460) (lf 21998972991536) (lf 21998972991536)) (lf 26511909) (lf 206161))) (node (node (node (lf 43851399) (lf 17343529416762) (lf 43851399) (lf 43851399)) (node (lf 5370334616419582986) (lf 8883534293954656) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 6020121941324106766) (lf 8317002870458404) (lf 6020121941324106766) (lf 6020121941324106766)) (lf 17349177612460)) (node (node (lf 14175577117830) (lf 8883523556536336) (lf 14175577117830) (lf 14175577117830)) (node (lf 10700453750265896) (lf 16795923703876) (lf 10700453750265896) (lf 10700453750265896)) (node (lf 61017) (lf 8317004481071152) (lf 61017) (lf 61017)) (lf 32823869)) (node (node (lf 6414433838244998) (lf 26885001246) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 8471737907) (lf 11428945218574) (lf 8471737907) (lf 8471737907)) (lf 66435797) (lf 207143)) (node (node (lf 30249665169) (lf 54041646) (lf 30249665169) (lf 30249665169)) (node (lf 30789702341) (lf 15965777612842) (lf 30789702341) (lf 30789702341)) (lf 27577895) (lf 221537)))) (node (node (node (node (lf 34311) (lf 215971) (lf 34311) (lf 34311)) (node (lf 85543) (lf 33870641206) (lf 85543) (lf 85543)) (node (lf 5911824443228325896) (lf 16243339876414) (lf 5911824443228325896) (lf 5911824443228325896)) (lf 33481412297)) (node (node (lf 7047339141565572) (lf 66160252) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 14645746213) (lf 28358768660) (lf 14645746213) (lf 14645746213)) (node (lf 10892384785) (lf 14315952306214) (lf 10892384785) (lf 10892384785)) (lf 65399539)) (node (node (lf 28093784719) (lf 7893826718952472) (lf 28093784719) (lf 28093784719)) (node (lf 63796915) (lf 11288263542792) (lf 63796915) (lf 63796915)) (node (lf 23374361) (lf 16383181627452) (lf 23374361) (lf 23374361)) (lf 31769153)) (node (node (lf 79507) (lf 26887622696) (lf 79507) (lf 79507)) (node (lf 21732013667372) (lf 15962004813838) (lf 21732013667372) (lf 21732013667372)) (lf 58987) (lf 212283))) (node (node (node (lf 99987) (lf 42810398) (lf 99987) (lf 99987)) (node (lf 14103629321) (lf 7895893671979072) (lf 14103629321) (lf 14103629321)) (node (lf 7614145052117128) (lf 6204153822991396) (lf 7614145052117128) (lf 7614145052117128)) (lf 62773995)) (node (node (lf 45425291) (lf 8737288508952592) (lf 45425291) (lf 45425291)) (node (lf 8468586023) (lf 16246160021542) (lf 8468586023) (lf 8468586023)) (node (lf 30253883025) (lf 8315629286219818) (lf 30253883025) (lf 30253883025)) (lf 127735)) (node (node (lf 76309) (lf 8740313239693336) (lf 76309) (lf 76309)) (node (lf 50163367) (lf 8174474916549640) (lf 50163367) (lf 50163367)) (lf 8741146621743256) (lf 197903)) (node (node (lf 10069198377858070) (lf 7472853885685804) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 25954184863) (lf 13076581087252) (lf 25954184863) (lf 25954184863)) (lf 100003) (lf 213321))) (node (node (node (lf 43330181) (lf 26221245486) (lf 43330181) (lf 43330181)) (node (lf 46486181) (lf 33876408396) (lf 46486181) (lf 46486181)) (node (lf 54893259) (lf 13491047004196) (lf 54893259) (lf 54893259)) (lf 34019333837)) (node (node (lf 10611335695) (lf 8738937776406544) (lf 10611335695) (lf 10611335695)) (node (lf 90673) (lf 16246162642992) (lf 90673) (lf 90673)) (node (lf 108179) (lf 8319477576945706) (lf 108179) (lf 108179)) (lf 129787)) (node (node (lf 14430743) (lf 13215362735134) (lf 14430743) (lf 14430743)) (node (lf 65367705) (lf 6909211901459464) (lf 65367705) (lf 65367705)) (lf 17209452237978) (lf 217375)) (node (node (lf 50676383) (lf 13219120837678) (lf 50676383) (lf 50676383)) (node (lf 50684577) (lf 13079022697510) (lf 50684577) (lf 50684577)) (lf 61196965) (lf 221525))) (node (node (node (lf 6977933276680327) (lf 52528712) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 25144153739) (lf 14522662278152) (lf 25144153739) (lf 25144153739)) (node (lf 32132931275) (lf 8319476771639332) (lf 32132931275) (lf 32132931275)) (lf 12885122300288046)) (node (node (lf 74257) (lf 8877339877325848) (lf 74257) (lf 74257)) (node (lf 25950509737) (lf 16799283079276) (lf 25950509737) (lf 25950509737)) (node (lf 36375) (lf 15966836652082) (lf 36375) (lf 36375)) (lf 34022746332)) (node (node (lf 9857674860046344) (lf 28495620126) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 8471209515) (lf 15964430716942) (lf 8471209515) (lf 8471209515)) (lf 129757) (lf 199979)) (node (node (lf 22051) (lf 17347405463598) (lf 22051) (lf 22051)) (node (lf 8036632260609156) (lf 13492681738288) (lf 8036632260609156) (lf 8036632260609156)) (lf 61198023) (lf 201065)))) (node (node (node (node (lf 71301) (lf 211867) (lf 71301) (lf 71301)) (node (lf 24606232199) (lf 26892341306) (lf 24606232199) (lf 24606232199)) (node (lf 28104298121) (lf 15970877886544) (lf 28104298121) (lf 28104298121)) (lf 31332864681)) (node (node (lf 7048439728771716) (lf 20438855696) (lf 7048439728771716) (lf 7048439728771716)) (node (lf 45438629) (lf 28366159920) (lf 45438629) (lf 45438629)) (node (lf 13040392777) (lf 16789862905894) (lf 13040392777) (lf 13040392777)) (lf 34022484693)) (node (node (lf 54862473) (lf 7049676660438040) (lf 54862473) (lf 54862473)) (node (lf 125619) (lf 8174062599686152) (lf 125619) (lf 125619)) (node (lf 23368217) (lf 16798721298492) (lf 23368217) (lf 23368217)) (lf 199555)) (node (node (lf 41760395) (lf 8881052876580904) (lf 41760395) (lf 41760395)) (node (lf 8740697647) (lf 8317824551395342) (lf 8740697647) (lf 8740697647)) (lf 124645) (lf 205117))) (node (node (node (lf 9703941) (lf 13424769657896) (lf 9703941) (lf 9703941)) (node (lf 14105727497) (lf 33336389696) (lf 14105727497) (lf 14105727497)) (node (lf 8177645701662856) (lf 6907841270010916) (lf 8177645701662856) (lf 8177645701662856)) (lf 65920747)) (node (node (lf 74373) (lf 13213483686928) (lf 74373) (lf 74373)) (node (lf 14914708015) (lf 28364535850) (lf 14914708015) (lf 14914708015)) (node (lf 30253879953) (lf 13491852310570) (lf 30253879953) (lf 30253879953)) (lf 126647)) (node (node (lf 40184467) (lf 33325903896) (lf 40184467) (lf 40184467)) (node (lf 64843431) (lf 8174887233413128) (lf 64843431) (lf 64843431)) (lf 38427) (lf 220433)) (node (node (lf 21650812559) (lf 7895890987624492) (lf 21650812559) (lf 21650812559)) (node (lf 50165431) (lf 16237689075732) (lf 50165431) (lf 50165431)) (lf 30724709) (lf 212301))) (node (node (node (lf 3936775) (lf 13425310200886) (lf 3936775) (lf 3936775)) (node (lf 61166245) (lf 33876932686) (lf 61166245) (lf 61166245)) (node (lf 54893253) (lf 16377276037156) (lf 54893253) (lf 54893253)) (lf 34019330733)) (node (node (lf 21378702987) (lf 27418204176) (lf 21378702987) (lf 21378702987)) (node (lf 8737021481) (lf 16795918985266) (lf 8737021481) (lf 8737021481)) (node (lf 6128138514200037396) (lf 13492657616944) (lf 6128138514200037396) (lf 6128138514200037396)) (lf 128755)) (node (node (lf 41759383) (lf 24469072926) (lf 41759383) (lf 41759383)) (node (lf 86681) (lf 8316999112361992) (lf 86681) (lf 86681)) (lf 24422989) (lf 199973)) (node (node (lf 30249665183) (lf 14594320924718) (lf 30249665183) (lf 30249665183)) (node (lf 102083) (lf 16377557605414) (lf 102083) (lf 102083)) (lf 64342725) (lf 212315))) (node (node (node (lf 9808650761) (lf 55658068) (lf 9808650761) (lf 9808650761)) (node (lf 8245948021818506) (lf 16795907975176) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 32132931215) (lf 6907841538446374) (lf 32132931215) (lf 32132931215)) (lf 62770895)) (node (node (lf 10884489737) (lf 22588444696) (lf 10884489737) (lf 10884489737)) (node (lf 25816291496) (lf 7328538151626760) (lf 25816291496) (lf 25816291496)) (node (lf 126681) (lf 13494536666172) (lf 126681) (lf 126681)) (lf 65924847)) (node (node (lf 42283671) (lf 23129511976) (lf 42283671) (lf 42283671)) (node (lf 33738815147) (lf 6696319766251534) (lf 33738815147) (lf 33738815147)) (lf 115297) (lf 216367)) (node (node (lf 87715) (lf 6768205708162102) (lf 87715) (lf 87715)) (node (lf 54366919) (lf 23932729394) (lf 54366919) (lf 54366919)) (lf 62770855) (lf 200045)))) (node (node (node (node (lf 71303) (lf 42803216) (lf 71303) (lf 71303)) (node (lf 8104935117636742) (lf 30113579066) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 28104297097) (lf 5992772710976548) (lf 28104297097) (lf 28104297097)) (lf 16042568028328)) (node (node (lf 87691) (lf 21244165136) (lf 87691) (lf 87691)) (node (lf 31856089765) (lf 32804520052) (lf 31856089765) (lf 31856089765)) (node (lf 11827525788405776) (lf 8177090283216934) (lf 11827525788405776) (lf 11827525788405776)) (lf 65399509)) (node (node (lf 23798817417) (lf 25809682456) (lf 23798817417) (lf 23798817417)) (node (lf 125589) (lf 11425702497288) (lf 125589) (lf 125589)) (node (lf 65385173) (lf 8601230118017086) (lf 65385173) (lf 65385173)) (lf 205711)) (node (node (lf 82587) (lf 33866971176) (lf 82587) (lf 82587)) (node (lf 8740691487) (lf 11289874155540) (lf 8740691487) (lf 8740691487)) (lf 124647) (lf 219457))) (node (node (node (lf 18106885) (lf 44123688) (lf 18106885) (lf 18106885)) (node (lf 22726658697) (lf 28506630216) (lf 22726658697) (lf 22726658697)) (node (lf 61710027) (lf 12116655366180) (lf 61710027) (lf 61710027)) (lf 61707947)) (node (node (lf 105105) (lf 24465402896) (lf 105105) (lf 105105)) (node (lf 14910510631) (lf 15971283161130) (lf 14910510631) (lf 14910510631)) (node (lf 15421268400272) (lf 16378081343530) (lf 15421268400272) (lf 15421268400272)) (lf 33485089513)) (node (node (lf 78485) (lf 22590017566) (lf 78485) (lf 78485)) (node (lf 93865) (lf 8175024672367624) (lf 93865) (lf 93865)) (lf 128733) (lf 211225)) (node (node (lf 25677344399) (lf 8881878047178796) (lf 25677344399) (lf 25677344399)) (node (lf 98881) (lf 22053681188) (lf 98881) (lf 98881)) (lf 28625477) (lf 215375))) (node (node (node (lf 39654023) (lf 13426116558906) (lf 39654023) (lf 39654023)) (node (lf 31319216777) (lf 33878505556) (lf 31319216777) (lf 31319216777)) (node (lf 8318658068976836) (lf 8175853064191012) (lf 8318658068976836) (lf 8318658068976836)) (lf 17349179197612)) (node (node (lf 27824824975) (lf 8741136799678480) (lf 27824824975) (lf 27824824975)) (node (lf 6588486161) (lf 31730751548) (lf 6588486161) (lf 6588486161)) (node (lf 7755433910044820) (lf 16378886649904) (lf 7755433910044820) (lf 7755433910044820)) (lf 65918651)) (node (node (lf 48049811) (lf 25005945886) (lf 48049811) (lf 48049811)) (node (lf 65372825) (lf 8599298724896776) (lf 65372825) (lf 65372825)) (lf 59095757) (lf 208165)) (node (node (lf 50676369) (lf 17343110479918) (lf 50676369) (lf 50676369)) (node (lf 5840188786643076100) (lf 22858987562) (lf 5840188786643076100) (lf 5840188786643076100)) (lf 118375) (lf 215393))) (node (node (node (lf 4758337233296296964) (lf 58820192) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 8200149547) (lf 28357195790) (lf 8200149547) (lf 8200149547)) (node (lf 16383207118022) (lf 7330466323521574) (lf 16383207118022) (lf 16383207118022)) (lf 8813030826419378)) (node (node (lf 38084233) (lf 23125317656) (lf 38084233) (lf 38084233)) (node (lf 13217941246096) (lf 21510518792) (lf 13217941246096) (lf 13217941246096)) (node (lf 108183) (lf 16380765699132) (lf 108183) (lf 108183)) (lf 65662190)) (node (node (lf 29167530633) (lf 17065010289704) (lf 29167530633) (lf 29167530633)) (node (lf 17205419664538) (lf 6696732083115022) (lf 17205419664538) (lf 17205419664538)) (lf 15491466895520) (lf 208177)) (node (node (lf 10280714513697314) (lf 26891292726) (lf 10280714513697314) (lf 10280714513697314)) (node (lf 54365831) (lf 25543343164) (lf 54365831) (lf 54365831)) (lf 119401) (lf 205711))))) (node (node (node (node (node (lf 5637) (lf 207221) (lf 5637) (lf 5637)) (node (lf 60117669) (lf 8740317266225206) (lf 60117669) (lf 60117669)) (node (lf 14112033289) (lf 31985818684) (lf 14112033289) (lf 14112033289)) (lf 6489412817325690920)) (node (node (lf 27017945737) (lf 66123811) (lf 27017945737) (lf 27017945737)) (node (lf 8200149541) (lf 14522128550932) (lf 8200149541) (lf 8200149541)) (node (lf 107089) (lf 8175028698899494) (lf 107089) (lf 107089)) (lf 13097123769010260)) (node (node (lf 23794622089) (lf 39869464) (lf 23794622089) (lf 23794622089)) (node (lf 49114803) (lf 5851894024521736) (lf 49114803) (lf 49114803)) (node (lf 25473621) (lf 16381571008572) (lf 25473621) (lf 25473621)) (lf 32830049)) (node (node (lf 8140299) (lf 25008567336) (lf 8140299) (lf 8140299)) (node (lf 16793237037) (lf 13075775780878) (lf 16793237037) (lf 16793237037)) (lf 54885) (lf 210231))) (node (node (node (lf 83595) (lf 51195928) (lf 83595) (lf 83595)) (node (lf 14103629349) (lf 8880231464079424) (lf 14103629349) (lf 14103629349)) (node (lf 31327621769) (lf 6907566392101924) (lf 31327621769) (lf 31327621769)) (lf 29153899)) (node (node (lf 44906123) (lf 7470651104317456) (lf 44906123) (lf 44906123)) (node (lf 8468586027) (lf 14522670142502) (lf 8468586027) (lf 8468586027)) (node (lf 28105874065) (lf 6908254392180778) (lf 28105874065) (lf 28105874065)) (lf 31780407)) (node (node (lf 13380115) (lf 27688737816) (lf 13380115) (lf 13380115)) (node (lf 10915272581729302) (lf 11700580406280) (lf 10915272581729302) (lf 10915272581729302)) (node (lf 65385161) (lf 8600957656027216) (lf 65385161) (lf 65385161)) (lf 198921)) (node (node (lf 29569922196) (lf 7471891813004332) (lf 29569922196) (lf 29569922196)) (node (lf 25954186935) (lf 8315214016566292) (lf 25954186935) (lf 25954186935)) (lf 120483) (lf 204101))) (node (node (node (lf 76421) (lf 45123116) (lf 76421) (lf 76421)) (node (lf 44387977) (lf 28507678796) (lf 44387977) (lf 44387977)) (node (lf 5984586550283113540) (lf 12254094320676) (lf 5984586550283113540) (lf 5984586550283113540)) (lf 12815647313020972)) (node (node (lf 14041896522884) (lf 7261194137665552) (lf 14041896522884) (lf 14041896522884)) (node (lf 14914706983) (lf 28366108720) (lf 14914706983) (lf 14914706983)) (node (lf 109267) (lf 8317003675764778) (lf 109267) (lf 109267)) (lf 65393369)) (node (node (lf 77335) (lf 8878302755313694) (lf 77335) (lf 77335)) (node (lf 65372855) (lf 16236078462984) (lf 65372855) (lf 65372855)) (lf 128715) (lf 210207)) (node (node (lf 13078081645710) (lf 13218583964718) (lf 13078081645710) (lf 13078081645710)) (node (lf 50691761) (lf 12116950016038) (lf 50691761) (lf 50691761)) (lf 62247653) (lf 211285))) (node (node (node (lf 52240007) (lf 50415168) (lf 52240007) (lf 52240007)) (node (lf 5372024291182269986) (lf 33887942776) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 6020685853485732878) (lf 8177090014781476) (lf 6020685853485732878) (lf 6020685853485732878)) (lf 122479)) (node (node (lf 14177456430730) (lf 7892177451498520) (lf 14177456430730) (lf 14177456430730)) (node (lf 10699422554935312) (lf 16795926849616) (lf 10699422554935312) (lf 10699422554935312)) (node (lf 45591) (lf 8177091625394224) (lf 45591) (lf 45591)) (lf 16807942717)) (node (node (lf 78361) (lf 27421874206) (lf 78361) (lf 78361)) (node (lf 8471737899) (lf 11703823127566) (lf 8471737899) (lf 8471737899)) (lf 113365) (lf 208167)) (node (node (lf 7894515137982608) (lf 55617582) (lf 7894515137982608) (lf 7894515137982608)) (node (lf 8036632798268098) (lf 16240655521834) (lf 8036632798268098) (lf 8036632798268098)) (lf 29150759) (lf 197987)))) (node (node (node (node (lf 9739) (lf 199555) (lf 9739) (lf 9739)) (node (lf 7394316839) (lf 8883528656810038) (lf 7394316839) (lf 7394316839)) (node (lf 5912387943877871624) (lf 16793095694398) (lf 5912387943877871624) (lf 5912387943877871624)) (lf 33481412265)) (node (node (lf 7048438653193348) (lf 6554757911556112) (lf 7048438653193348) (lf 7048438653193348)) (node (lf 23801976485) (lf 16246155302932) (lf 23801976485) (lf 23801976485)) (node (lf 13040393801) (lf 15965226039334) (lf 13040393801) (lf 13040393801)) (lf 34021435093)) (node (node (lf 28097979023) (lf 24467500056) (lf 28097979023) (lf 28097979023)) (node (lf 8527424342803602) (lf 6696318960945160) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 25473609) (lf 16795500060732) (lf 25473609) (lf 25473609)) (lf 51572174912)) (node (node (lf 79499) (lf 27424495656) (lf 79499) (lf 79499)) (node (lf 21732014455340) (lf 16236883769358) (lf 21732014455340) (lf 21732014455340)) (lf 6381115388755739682) (lf 219451))) (node (node (node (lf 6836920372497540) (lf 51199006) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 6587435529) (lf 28504533056) (lf 6587435529) (lf 6587435529)) (node (lf 8177095005538440) (lf 6274522567693348) (lf 8177095005538440) (lf 8177095005538440)) (lf 65919723)) (node (node (lf 53813899) (lf 7048713514014736) (lf 53813899) (lf 53813899)) (node (lf 6589009423) (lf 16795915839526) (lf 6589009423) (lf 6589009423)) (node (lf 30253882057) (lf 8597104265027626) (lf 30253882057) (lf 30253882057)) (lf 65400551)) (node (node (lf 9716662359303172) (lf 30104666136) (lf 9716662359303172) (lf 9716662359303172)) (node (lf 50163351) (lf 8315212405953544) (lf 50163351) (lf 50163351)) (lf 47691) (lf 211217)) (node (node (lf 10069198377858062) (lf 26888671276) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 50691767) (lf 13488899520532) (lf 50691767) (lf 50691767)) (lf 8530729332999330) (lf 214345))) (node (node (node (lf 51718789) (lf 83502) (lf 51718789) (lf 51718789)) (node (lf 23800924809) (lf 8883531609600076) (lf 23800924809) (lf 23800924809)) (node (lf 53843653) (lf 14315683870756) (lf 53843653) (lf 53843653)) (lf 34019333805)) (node (node (lf 10615529999) (lf 8879675265810448) (lf 10615529999) (lf 10615529999)) (node (lf 6589012521) (lf 16795918460976) (lf 6589012521) (lf 6589012521)) (node (lf 109141) (lf 8601227433662506) (lf 109141) (lf 109141)) (lf 66451187)) (node (node (lf 14433815) (lf 41442334) (lf 14433815) (lf 14433815)) (node (lf 98985) (lf 8175849306094600) (lf 98985) (lf 98985)) (lf 25475669) (lf 218399)) (node (node (lf 59064991) (lf 48788526) (lf 59064991) (lf 59064991)) (node (lf 25953919136) (lf 14315973287974) (lf 25953919136) (lf 25953919136)) (lf 64346853) (lf 214359))) (node (node (node (lf 70153) (lf 53577292) (lf 70153) (lf 70153)) (node (lf 12804953031818) (lf 28355622920) (lf 12804953031818) (lf 12804953031818)) (node (lf 28105873039) (lf 6204154091426854) (lf 28105873039) (lf 28105873039)) (lf 25166254480430)) (node (node (lf 6581132809) (lf 6555858496933912) (lf 6581132809) (lf 6581132809)) (node (lf 25950509713) (lf 9776435043336) (lf 25950509713) (lf 25950509713)) (node (lf 6165082517612825622) (lf 16241715607602) (lf 6165082517612825622) (lf 6165082517612825622)) (lf 34022742236)) (node (node (lf 19253271211016) (lf 30106239006) (lf 19253271211016) (lf 19253271211016)) (node (lf 5660817894048289818) (lf 16376747580430) (lf 5660817894048289818) (lf 5660817894048289818)) (lf 49759) (lf 203051)) (node (node (lf 26147) (lf 65073198) (lf 26147) (lf 26147)) (node (lf 8036632797480068) (lf 14317315465264) (lf 8036632797480068) (lf 8036632797480068)) (lf 61197991) (lf 207209)))) (node (node (node (node (lf 75397) (lf 209281) (lf 75397) (lf 75397)) (node (lf 12529537205382) (lf 27429214266) (lf 12529537205382) (lf 12529537205382)) (node (lf 31325523593) (lf 16245755795536) (lf 31325523593) (lf 31325523593)) (lf 33481396905)) (node (node (lf 11279883) (lf 8736188997316624) (lf 11279883) (lf 11279883)) (node (lf 31855040165) (lf 55394364) (lf 31855040165) (lf 31855040165)) (node (lf 10891858449) (lf 8598065800838182) (lf 10891858449) (lf 10891858449)) (lf 66450165)) (node (node (lf 46482065) (lf 25004373016) (lf 46482065) (lf 46482065)) (node (lf 64317093) (lf 8314800089090056) (lf 64317093) (lf 64317093)) (node (lf 31765017) (lf 16386939738172) (lf 31765017) (lf 31765017)) (lf 201607)) (node (node (lf 49102491) (lf 30108860456) (lf 49102491) (lf 49102491)) (node (lf 8740697631) (lf 11703824700436) (lf 8740697631) (lf 8740697631)) (lf 117443) (lf 208189))) (node (node (node (lf 18092549) (lf 12804414010408) (lf 18092549) (lf 18092549)) (node (lf 10421727417092104) (lf 33873262656) (lf 10421727417092104) (lf 10421727417092104)) (node (lf 20748875) (lf 7330053738222628) (lf 20748875) (lf 20748875)) (lf 62772939)) (node (node (lf 45425285) (lf 14175560031248) (lf 45425285) (lf 45425285)) (node (lf 14911036943) (lf 14525355555882) (lf 14911036943) (lf 14911036943)) (node (lf 15421268400328) (lf 14316489177130) (lf 15421268400328) (lf 15421268400328)) (lf 127609)) (node (node (lf 76435) (lf 33862776856) (lf 76435) (lf 76435)) (node (lf 25683650215) (lf 8315624722817032) (lf 25683650215) (lf 25683650215)) (lf 6237280849675981850) (lf 198933)) (node (node (lf 25677872791) (lf 28499290156) (lf 25677872791) (lf 25677872791)) (node (lf 50165407) (lf 11704364717092) (lf 50165407) (lf 50165407)) (lf 27576901) (lf 216397))) (node (node (node (lf 10228231) (lf 15419383005238) (lf 10228231) (lf 10228231)) (node (lf 31317117577) (lf 30120394836) (lf 31317117577) (lf 31317117577)) (node (lf 62235341) (lf 16789594470436) (lf 62235341) (lf 62235341)) (lf 31869737645)) (node (node (lf 27821153931) (lf 27686640656) (lf 27821153931) (lf 27821153931)) (node (lf 6589010449) (lf 28371355708) (lf 6589010449) (lf 6589010449)) (node (lf 6128983214411523092) (lf 14317294483504) (lf 6128983214411523092) (lf 6128983214411523092)) (lf 128747)) (node (node (lf 40185479) (lf 8738252460682270) (lf 40185479) (lf 40185479)) (node (lf 127657) (lf 8177086256685064) (lf 127657) (lf 127657)) (lf 32815701) (lf 202021)) (node (node (lf 42283665) (lf 15418957791278) (lf 42283665) (lf 42283665)) (node (lf 104131) (lf 16789874468902) (lf 104131) (lf 104131)) (lf 64342693) (lf 207763))) (node (node (node (lf 9808654857) (lf 55674452) (lf 9808654857) (lf 9808654857)) (node (lf 16105366963338) (lf 14519711049742) (lf 16105366963338) (lf 16105366963338)) (node (lf 32132404935) (lf 8174478943081510) (lf 32132404935) (lf 32132404935)) (lf 32139496654)) (node (node (lf 18702439554056) (lf 8878027072098328) (lf 18702439554056) (lf 18702439554056)) (node (lf 23801712784) (lf 11291504691208) (lf 23801712784) (lf 23801712784)) (node (lf 111255) (lf 14319173532732) (lf 111255) (lf 111255)) (lf 65924799)) (node (node (lf 40185481) (lf 13216704912424) (lf 40185481) (lf 40185481)) (node (lf 33737762475) (lf 11426507803662) (lf 33737762475) (lf 33737762475)) (lf 12391577405141072) (lf 198961)) (node (node (lf 91811) (lf 25012237366) (lf 91811) (lf 91811)) (node (lf 60658375) (lf 13080633310258) (lf 60658375) (lf 60658375)) (lf 64868007) (lf 203117)))) (node (node (node (node (lf 75399) (lf 37783056) (lf 75399) (lf 75399)) (node (lf 15829951136902) (lf 8741142436823098) (lf 15829951136902) (lf 15829951136902)) (node (lf 31329718981) (lf 6203878945082404) (lf 31329718981) (lf 31329718981)) (lf 8741766846058664)) (node (node (lf 104075) (lf 8736601314180112) (lf 104075) (lf 104075)) (node (lf 62218925) (lf 14522669618212) (lf 62218925) (lf 62218925)) (node (lf 11828556983734288) (lf 8599302751428646) (lf 11828556983734288) (lf 11828556983734288)) (lf 66448101)) (node (node (lf 28093784713) (lf 7472851201331224) (lf 28093784713) (lf 28093784713)) (node (lf 64309909) (lf 7329775102217224) (lf 64309909) (lf 64309909)) (node (lf 56994457) (lf 8177094309748804) (lf 56994457) (lf 56994457)) (lf 206083)) (node (node (lf 79509) (lf 12804923350060) (lf 79509) (lf 79509)) (node (lf 8471211567) (lf 7329639273875476) (lf 8471211567) (lf 8471211567)) (lf 118467) (lf 222127))) (node (node (node (lf 70277) (lf 51204136) (lf 70277) (lf 70277)) (node (lf 31317118629) (lf 30117249096) (lf 31317118629) (lf 31317118629)) (node (lf 54367883) (lf 6697147352768548) (lf 54367883) (lf 54367883)) (lf 8812479994762410)) (node (node (lf 53828241) (lf 8738250581634064) (lf 53828241) (lf 53828241)) (node (lf 8468059663) (lf 16246161070122) (lf 8468059663) (lf 8468059663)) (node (lf 15421268398224) (lf 16790399776810) (lf 15421268398224) (lf 15421268398224)) (lf 65400553)) (node (node (lf 55915157) (lf 8737290388000798) (lf 55915157) (lf 55915157)) (node (lf 93849) (lf 13074970474504) (lf 93849) (lf 93849)) (lf 113307) (lf 213273)) (node (node (lf 11016497343630) (lf 33331146796) (lf 11016497343630) (lf 11016497343630)) (node (lf 17071677) (lf 13078754262052) (lf 17071677) (lf 17071677)) (lf 28625445) (lf 216399))) (node (node (node (lf 43848327) (lf 15419384053818) (lf 43848327) (lf 43848327)) (node (lf 61166217) (lf 8883532683341908) (lf 61166217) (lf 61166217)) (node (lf 106063) (lf 8316590553594916) (lf 106063) (lf 106063)) (lf 16317982808236)) (node (node (lf 27824823947) (lf 8881874289082384) (lf 27824823947) (lf 27824823947)) (node (lf 8737020433) (lf 31999188028) (lf 8737020433) (lf 8737020433)) (node (lf 8600134121530516) (lf 16791205083184) (lf 8600134121530516) (lf 8600134121530516)) (lf 129661)) (node (node (lf 41758343) (lf 8738527338591262) (lf 41758343) (lf 41758343)) (node (lf 65360537) (lf 8319473013542920) (lf 65360537) (lf 65360537)) (lf 66437853) (lf 197927)) (node (node (lf 59064977) (lf 52465710) (lf 59064977) (lf 59064977)) (node (lf 5840189336398889988) (lf 13079559568426) (lf 5840189336398889988) (lf 5840189336398889988)) (lf 29151847) (lf 217441))) (node (node (node (lf 4758337233298133510) (lf 17072546181216) (lf 4758337233298133510) (lf 4758337233298133510)) (node (lf 14642600491) (lf 14526153525262) (lf 14642600491) (lf 14642600491)) (node (lf 14321487285390) (lf 8174891259944998) (lf 14321487285390) (lf 14321487285390)) (lf 125557)) (node (node (lf 42279567) (lf 8737564460603416) (lf 42279567) (lf 42279567)) (node (lf 91699) (lf 13490527963144) (lf 91699) (lf 91699)) (node (lf 126663) (lf 16793084132412) (lf 126663) (lf 126663)) (lf 65662142)) (node (node (lf 56967833) (lf 7893828866436136) (lf 56967833) (lf 56967833)) (node (lf 17205419660442) (lf 12113702576142) (lf 17205419660442) (lf 17205419660442)) (lf 30256771232) (lf 197939)) (node (node (lf 5263725831013024772) (lf 27428165686) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 8106588688450694) (lf 26348652604) (lf 8106588688450694) (lf 8106588688450694)) (lf 16267907625) (lf 209263))))) (node (node (node (node (node (lf 9733) (lf 203659) (lf 9733) (lf 9733)) (node (lf 60119717) (lf 30112530486) (lf 60119717) (lf 60119717)) (node (lf 14114132489) (lf 32791128124) (lf 14114132489) (lf 14114132489)) (lf 12674634408824872)) (node (node (lf 27022140041) (lf 66143868) (lf 27022140041) (lf 27022140041)) (node (lf 14642600485) (lf 14522665423892) (lf 14642600485) (lf 14642600485)) (node (lf 10892384841) (lf 13078997006374) (lf 10892384841) (lf 10892384841)) (lf 34022484723)) (node (node (lf 28089589385) (lf 17062862806040) (lf 28089589385) (lf 28089589385)) (node (lf 48064147) (lf 5992631513925640) (lf 48064147) (lf 48064147)) (node (lf 23374409) (lf 15970863194172) (lf 23374409) (lf 23374409)) (lf 32830017)) (node (node (lf 15482395) (lf 25813876776) (lf 15482395) (lf 15482395)) (node (lf 16794286637) (lf 13488094214158) (lf 16794286637) (lf 16794286637)) (lf 54887) (lf 214327))) (node (node (node (lf 99979) (lf 17343520503832) (lf 99979) (lf 99979)) (node (lf 6587436553) (lf 27430787136) (lf 6587436553) (lf 6587436553)) (node (lf 31329718921) (lf 7329778860313636) (lf 31329718921) (lf 31329718921)) (lf 28628523)) (node (node (lf 53302923) (lf 7892863572529168) (lf 53302923) (lf 53302923)) (node (lf 6589011471) (lf 28363487270) (lf 6589011471) (lf 6589011471)) (node (lf 30253883081) (lf 7330466860392490) (lf 30253883081) (lf 30253883081)) (lf 31247927)) (node (node (lf 39660179) (lf 7895888303269912) (lf 39660179) (lf 39660179)) (node (lf 50163379) (lf 6907837511914504) (lf 50163379) (lf 50163379)) (node (lf 56988313) (lf 8601232533936208) (lf 56988313) (lf 56988313)) (lf 200969)) (node (node (lf 81439) (lf 25009615916) (lf 81439) (lf 81439)) (node (lf 25954186911) (lf 12114507882516) (lf 25954186911) (lf 25954186911)) (lf 124611) (lf 206149))) (node (node (node (lf 84613) (lf 51206188) (lf 84613) (lf 84613)) (node (lf 61166247) (lf 30118297676) (lf 61166247) (lf 61166247)) (node (lf 11688645606021706) (lf 6697284791723044) (lf 11688645606021706) (lf 11688645606021706)) (lf 12814616116631596)) (node (node (lf 73231) (lf 7894512839983120) (lf 73231) (lf 73231)) (node (lf 14910508559) (lf 14526162438192) (lf 14910508559) (lf 14910508559)) (node (lf 108227) (lf 8177090820087850) (lf 108227) (lf 108227)) (lf 17144231350488)) (node (node (lf 8139287) (lf 12528165346334) (lf 8139287) (lf 8139287)) (node (lf 48059033) (lf 16373517940744) (lf 48059033) (lf 48059033)) (lf 104091) (lf 213279)) (node (node (lf 42286745) (lf 47737902) (lf 42286745) (lf 42286745)) (node (lf 50691745) (lf 12254388970534) (lf 50691745) (lf 50691745)) (lf 64344805) (lf 212309))) (node (node (node (lf 43855495) (lf 51216448) (lf 43855495) (lf 43855495)) (node (lf 5372023466279846922) (lf 28364553770) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 6020685853485730830) (lf 8317827504185380) (lf 6020685853485730830) (lf 6020685853485730830)) (lf 25166254492750)) (node (node (lf 14177456430726) (lf 21246262296) (lf 14177456430726) (lf 14177456430726)) (node (lf 10700453750265872) (lf 16248990390376) (lf 10700453750265872) (lf 10700453750265872)) (node (lf 42567) (lf 8319478382252080) (lf 42567) (lf 42567)) (lf 17419646130396)) (node (node (lf 19244814706696) (lf 8880501778585630) (lf 19244814706696) (lf 19244814706696)) (node (lf 8202774059) (lf 12116139991054) (lf 8202774059) (lf 8202774059)) (lf 66435789) (lf 214313)) (node (node (lf 18979) (lf 58769454) (lf 18979) (lf 18979)) (node (lf 7473132551373956) (lf 16790411339818) (lf 7473132551373956) (lf 7473132551373956)) (lf 62771943) (lf 204131)))) (node (node (node (node (lf 4650039322884967428) (lf 201607) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 7394315783) (lf 7472306008916026) (lf 7394315783) (lf 7394315783)) (node (lf 31325523653) (lf 15969267273796) (lf 31325523653) (lf 31325523653)) (lf 33481411273)) (node (node (lf 7048439726935172) (lf 7469551592681488) (lf 7048439726935172) (lf 7048439726935172)) (node (lf 46488235) (lf 16795911120916) (lf 46488235) (lf 46488235)) (node (lf 10892382737) (lf 16240104994854) (lf 10892382737) (lf 10892382737)) (lf 66448115)) (node (node (lf 42279561) (lf 8738251655375896) (lf 42279561) (lf 42279561)) (node (lf 91813) (lf 6907425195051016) (lf 91813) (lf 91813)) (node (lf 31769177) (lf 16248963387452) (lf 31769177) (lf 31769177)) (lf 51572162624)) (node (node (lf 95899) (lf 8739765631359016) (lf 95899) (lf 95899)) (node (lf 97855) (lf 16374323247118) (lf 97855) (lf 97855)) (lf 118501) (lf 198973))) (node (node (node (lf 68101) (lf 17343522076702) (lf 68101) (lf 68101)) (node (lf 14105727525) (lf 8881056097806400) (lf 14105727525) (lf 14105727525)) (node (lf 8177644761352328) (lf 11704338502692) (lf 8177644761352328) (lf 8177644761352328)) (lf 62248651)) (node (node (lf 88715) (lf 7893138450438160) (lf 88715) (lf 88715)) (node (lf 14911036967) (lf 14523476500522) (lf 14911036967) (lf 14911036967)) (node (lf 28105347729) (lf 8175029235770410) (lf 28105347729) (lf 28105347729)) (lf 126707)) (node (node (lf 18977855382532) (lf 8741137873420312) (lf 18977855382532) (lf 18977855382532)) (node (lf 64847543) (lf 12112897269768) (lf 64847543) (lf 64847543)) (lf 47643) (lf 215313)) (node (node (lf 10069198377856014) (lf 27425544236) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 50691743) (lf 14313536387092) (lf 50691743) (lf 50691743)) (lf 117349) (lf 216393))) (node (node (node (lf 51726981) (lf 99886) (lf 51726981) (lf 51726981)) (node (lf 31319216805) (lf 30118821966) (lf 31319216805) (lf 31319216805)) (node (lf 62233291) (lf 15964957603876) (lf 62233291) (lf 62233291)) (lf 31871310509)) (node (node (lf 10615537167) (lf 7472850127589392) (lf 10615537167) (lf 10615537167)) (node (lf 8737021485) (lf 28366633010) (lf 8737021485) (lf 8737021485)) (node (lf 15725791765) (lf 12255704933424) (lf 15725791765) (lf 15725791765)) (lf 66451179)) (node (node (lf 14429703) (lf 6556821374921758) (lf 14429703) (lf 14429703)) (node (lf 98969) (lf 7331836686534664) (lf 98969) (lf 98969)) (lf 25475661) (lf 220447)) (node (node (lf 25946308249) (lf 17067426214958) (lf 25946308249) (lf 25946308249)) (node (lf 35395) (lf 15965240741926) (lf 35395) (lf 35395)) (lf 62245573) (lf 221527))) (node (node (node (lf 5509489161) (lf 54101582) (lf 5509489161) (lf 5509489161)) (node (lf 16105367230114) (lf 14526151952392) (lf 16105367230114) (lf 16105367230114)) (node (lf 32132931271) (lf 11704606938150) (lf 32132931271) (lf 32132931271)) (lf 25166253431854)) (node (node (lf 10876100105) (lf 7470652178059288) (lf 10876100105) (lf 10876100105)) (node (lf 25950507665) (lf 7328125834763272) (lf 25950507665) (lf 25950507665)) (node (lf 111315) (lf 8175854943239218) (lf 111315) (lf 111315)) (lf 17419646130396)) (node (node (lf 19253271209992) (lf 33327476766) (lf 19253271209992) (lf 19253271209992)) (node (lf 25684698795) (lf 5851894829828110) (lf 25684698795) (lf 25684698795)) (lf 48719) (lf 207147)) (node (node (lf 84643) (lf 66123822) (lf 84643) (lf 84643)) (node (lf 101959) (lf 16241460828208) (lf 101959) (lf 101959)) (lf 64872167) (lf 209257)))) (node (node (node (node (lf 83589) (lf 26210229264) (lf 83589) (lf 83589)) (node (lf 15829951401634) (lf 8739768047278138) (lf 15829951401634) (lf 15829951401634)) (node (lf 29180138181) (lf 16798732839016) (lf 29180138181) (lf 29180138181)) (lf 17073763371208)) (node (node (lf 73355) (lf 8876926486720528) (lf 73355) (lf 73355)) (node (lf 62216875) (lf 28371402820) (lf 62216875) (lf 62216875)) (node (lf 13040392721) (lf 7331840713066534) (lf 13040392721) (lf 13040392721)) (lf 33484557013)) (node (node (lf 54870673) (lf 8738526533284888) (lf 54870673) (lf 54870673)) (node (lf 84629) (lf 6203875186985992) (lf 84629) (lf 84629)) (node (lf 59093717) (lf 16799258171452) (lf 59093717) (lf 59093717)) (lf 201987)) (node (node (lf 49100435) (lf 8741140020903976) (lf 49100435) (lf 49100435)) (node (lf 8740695599) (lf 21513664532) (lf 8740695599) (lf 8740695599)) (lf 117411) (lf 209815))) (node (node (node (lf 9710085) (lf 13425306530856) (lf 9710085) (lf 9710085)) (node (lf 23800925861) (lf 27432884296) (lf 23800925861) (lf 23800925861)) (node (lf 54368971) (lf 8174478674646052) (lf 54368971) (lf 54368971)) (lf 62772907)) (node (node (lf 53813893) (lf 37772304) (lf 53813893) (lf 53813893)) (node (lf 8468059687) (lf 14526160865322) (lf 8468059687) (lf 8468059687)) (node (lf 7895689420968080) (lf 15965762910250) (lf 7895689420968080) (lf 7895689420968080)) (lf 31779433)) (node (node (lf 55913107) (lf 8883524630278168) (lf 55913107) (lf 55913107)) (node (lf 25683644055) (lf 12250336224264) (lf 25683644055) (lf 25683644055)) (lf 113363) (lf 205077)) (node (node (lf 25677872783) (lf 30109909036) (lf 25677872783) (lf 25677872783)) (node (lf 50163359) (lf 12116681580580) (lf 50163359) (lf 50163359)) (lf 27576869) (lf 210255))) (node (node (node (lf 10231303) (lf 47793718) (lf 10231303) (lf 10231303)) (node (lf 46486153) (lf 8741145926484052) (lf 46486153) (lf 46486153)) (node (lf 62233285) (lf 6909215659555876) (lf 62233285) (lf 62233285)) (lf 34019318445)) (node (node (lf 21378702983) (lf 28491950096) (lf 21378702983) (lf 21378702983)) (node (lf 8737021457) (lf 28374507580) (lf 8737021457) (lf 8737021457)) (node (lf 32939281045) (lf 15966568216624) (lf 32939281045) (lf 32939281045)) (lf 128699)) (node (node (lf 48050839) (lf 8878989950086174) (lf 48050839) (lf 48050839)) (node (lf 127641) (lf 8317823746088968) (lf 127641) (lf 127641)) (lf 32815693) (lf 204069)) (node (node (lf 50676377) (lf 50364462) (lf 50676377) (lf 50676377)) (node (lf 100933) (lf 12117486886954) (lf 100933) (lf 100933)) (lf 60132005) (lf 211297))) (node (node (node (lf 4757210232804084740) (lf 17345813477460) (lf 4757210232804084740) (lf 4757210232804084740)) (node (lf 88621) (lf 14522663851022) (lf 88621) (lf 88621)) (node (lf 32132404879) (lf 12116923801638) (lf 32132404879) (lf 32132404879)) (lf 30729779)) (node (node (lf 18702447682062) (lf 7470927055968280) (lf 18702447682062) (lf 18702447682062)) (node (lf 25816291472) (lf 11703821554696) (lf 25816291472) (lf 25816291472)) (node (lf 108231) (lf 15968447265852) (lf 108231) (lf 108231)) (lf 65920703)) (node (node (lf 40184457) (lf 15415736556584) (lf 40184457) (lf 40184457)) (node (lf 13081846043802) (lf 6696457205206030) (lf 13081846043802) (lf 13081846043802)) (lf 30255981217) (lf 201009)) (node (node (lf 84517) (lf 8738530559816758) (lf 84517) (lf 84517)) (node (lf 52792967) (lf 15966851354674) (lf 52792967) (lf 52792967)) (lf 60657319) (lf 209261)))) (node (node (node (node (lf 83591) (lf 51191824) (lf 83591) (lf 83591)) (node (lf 86569) (lf 33334816826) (lf 86569) (lf 86569)) (node (lf 31325522569) (lf 6274247689784356) (lf 31325522569) (lf 31325522569)) (lf 17073763356840)) (node (node (lf 40705675) (lf 8877338803584016) (lf 40705675) (lf 40705675)) (node (lf 62216869) (lf 14523474927652) (lf 62216869) (lf 62216869)) (node (lf 11828556983210000) (lf 8601226896791590) (lf 11828556983210000) (lf 11828556983210000)) (lf 66448085)) (node (node (lf 28097979017) (lf 26883428376) (lf 28097979017) (lf 28097979017)) (node (lf 32795871380) (lf 8174200038640648) (lf 32795871380) (lf 32795871380)) (node (lf 59093705) (lf 8317831799152708) (lf 59093705) (lf 59093705)) (lf 207763)) (node (node (lf 82581) (lf 45112364) (lf 82581) (lf 82581)) (node (lf 8471211551) (lf 11427313110036) (lf 8471211551) (lf 8471211551)) (lf 118435) (lf 198981))) (node (node (node (lf 39129733) (lf 12804950881324) (lf 39129733) (lf 39129733)) (node (lf 46486183) (lf 33338486856) (lf 46486183) (lf 46486183)) (node (lf 8247326714725514) (lf 7330466055086116) (lf 8247326714725514) (lf 8247326714725514)) (lf 121453)) (node (node (lf 88709) (lf 7049675586696208) (lf 88709) (lf 88709)) (node (lf 14914706987) (lf 16383600024618) (lf 14914706987) (lf 14914706987)) (node (lf 15421267873936) (lf 8175853869497386) (lf 15421267873936) (lf 15421267873936)) (lf 33484559065)) (node (node (lf 76421) (lf 8878027877404702) (lf 76421) (lf 76421)) (node (lf 127671) (lf 13487288907784) (lf 127671) (lf 127671)) (lf 108235) (lf 214297)) (node (node (lf 13078217176214) (lf 33868019756) (lf 13078217176214) (lf 13078217176214)) (node (lf 17071665) (lf 14315704852516) (lf 17071665) (lf 17071665)) (lf 30722629) (lf 221519))) (node (node (node (lf 52236935) (lf 48842298) (lf 52236935) (lf 52236935)) (node (lf 8174891678910600) (lf 33344778336) (lf 8174891678910600) (lf 8174891678910600)) (node (lf 14919441935) (lf 7331840444631076) (lf 14919441935) (lf 14919441935)) (lf 17349179185324)) (node (node (lf 10877042234502) (lf 33323806736) (lf 10877042234502) (lf 10877042234502)) (node (lf 8737018385) (lf 32804497468) (lf 8737018385) (lf 8737018385)) (node (lf 8600133718083732) (lf 7331429738380336) (lf 8600133718083732) (lf 8600133718083732)) (lf 32828013)) (node (node (lf 48053911) (lf 7261196016713758) (lf 48053911) (lf 48053911)) (node (lf 17068247830680) (lf 8601222870259720) (lf 17068247830680) (lf 17068247830680)) (lf 115421) (lf 200999)) (node (node (lf 59081377) (lf 53516334) (lf 59081377) (lf 59081377)) (node (lf 5840189336935760900) (lf 13491876431914) (lf 5840189336935760900) (lf 5840189336935760900)) (lf 31248999) (lf 218465))) (node (node (node (lf 4758337233298133508) (lf 17347424090208) (lf 4758337233298133508) (lf 4758337233298133508)) (node (lf 8199099941) (lf 16246153730062) (lf 8199099941) (lf 8199099941)) (node (lf 16383207117966) (lf 8315628749348902) (lf 16383207117966) (lf 16383207117966)) (lf 16808995413)) (node (node (lf 46473871) (lf 8878301950007320) (lf 46473871) (lf 46473871)) (node (lf 10770410849977362) (lf 15964429144072) (lf 10770410849977362) (lf 10770410849977362)) (node (lf 102039) (lf 14319978842172) (lf 102039) (lf 102039)) (lf 65658046)) (node (node (lf 56963721) (lf 24471694376) (lf 56963721) (lf 56963721)) (node (lf 17205014647962) (lf 6697144399978510) (lf 17205014647962) (lf 17205014647962)) (lf 30256767136) (lf 199987)) (node (node (lf 10280713976038404) (lf 8739767510407222) (lf 10280713976038404) (lf 10280713976038404)) (node (lf 102985) (lf 27959271484) (lf 102985) (lf 102985)) (lf 12674634408839240) (lf 218023))))) (node (node (node (node (node (lf 5639) (lf 214393) (lf 5639) (lf 5639)) (node (lf 8033879178167428) (lf 33333768246) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 5912387943877872708) (lf 15968461967422) (lf 5912387943877872708) (lf 5912387943877872708)) (lf 12674634408300584)) (node (node (lf 5921439234722948) (lf 66123843) (lf 5921439234722948) (lf 5921439234722948)) (node (lf 14645748269) (lf 14523470733332) (lf 14645748269) (lf 14645748269)) (node (lf 13040393805) (lf 13491315439654) (lf 13040393805) (lf 13040393805)) (lf 33484564181)) (node (node (lf 23798817423) (lf 17337741761560) (lf 23798817423) (lf 23798817423)) (node (lf 49112723) (lf 6203737748031496) (lf 49112723) (lf 49112723)) (node (lf 31765077) (lf 16245742149692) (lf 31765077) (lf 31765077)) (lf 32817729)) (node (node (lf 81563) (lf 7472853348814888) (lf 81563) (lf 81563)) (node (lf 11126791401141292) (lf 14312731080718) (lf 11126791401141292) (lf 11126791401141292)) (lf 58983) (lf 219447))) (node (node (node (lf 83603) (lf 13425303909406) (lf 83603) (lf 83603)) (node (lf 14105727527) (lf 27699223616) (lf 14105727527) (lf 14105727527)) (node (lf 8177645701663940) (lf 8174203796737060) (lf 8177645701663940) (lf 8177645701663940)) (lf 29152811)) (node (node (lf 74379) (lf 22586347536) (lf 74379) (lf 74379)) (node (lf 14911036971) (lf 14526159816742) (lf 14911036971) (lf 14911036971)) (node (lf 28105872017) (lf 8174891796815914) (lf 28105872017) (lf 28105872017)) (lf 65400563)) (node (node (lf 7400970914441363) (lf 28494047256) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 48064167) (lf 7330049980126216) (lf 48064167) (lf 48064167)) (lf 65385113) (lf 206089)) (node (node (lf 10069194215795726) (lf 25814925356) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 50691771) (lf 8315626333429780) (lf 50691771) (lf 50691771)) (lf 124579) (lf 209221))) (node (node (node (lf 100997) (lf 25007256622) (lf 100997) (lf 100997)) (node (lf 31317118601) (lf 33339535436) (lf 31317118601) (lf 31317118601)) (node (lf 11688645606021700) (lf 13078728570916) (lf 11688645606021700) (lf 11688645606021700)) (lf 12815647311435820)) (node (node (lf 6316368399) (lf 25807585296) (lf 6316368399) (lf 6316368399)) (node (lf 5444222897855681550) (lf 14527773057072) (lf 5444222897855681550) (lf 5444222897855681550)) (node (lf 124627) (lf 8317828309491754) (lf 124627) (lf 124627)) (lf 32831035)) (node (node (lf 6565383) (lf 12803044301854) (lf 6565383) (lf 6565383)) (node (lf 65367721) (lf 16785836374024) (lf 65367721) (lf 65367721)) (lf 128667) (lf 215327)) (node (node (lf 42286737) (lf 17066889341998) (lf 42286737) (lf 42286737)) (node (lf 25954181793) (lf 22322116646) (lf 25954181793) (lf 25954181793)) (lf 61196997) (lf 217429))) (node (node (node (lf 52252295) (lf 17343530989632) (lf 52252295) (lf 52252295)) (node (lf 5372024290913567754) (lf 14519709476872) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 6020685853350202382) (lf 8599302482993188) (lf 6020685853350202382) (lf 6020685853350202382)) (lf 25166254492718)) (node (node (lf 14177456166022) (lf 8736602387921944) (lf 14177456166022) (lf 14177456166022)) (node (lf 10700453749739536) (lf 16798746208360) (lf 10700453749739536) (lf 10700453749739536)) (node (lf 42519) (lf 8601228238968880) (lf 42519) (lf 42519)) (lf 34022746348)) (node (node (lf 19253271211028) (lf 27690310686) (lf 19253271211028) (lf 19253271211028)) (node (lf 16524801579) (lf 21512091662) (lf 16524801579) (lf 16524801579)) (lf 113357) (lf 197931)) (node (node (lf 20003) (lf 17072526508078) (lf 20003) (lf 20003)) (node (lf 8036082504795268) (lf 23664293936) (lf 8036082504795268) (lf 8036082504795268)) (lf 64869095) (lf 199017)))) (node (node (node (node (lf 69253) (lf 213919) (lf 69253) (lf 69253)) (node (lf 5299825134215644166) (lf 25818595386) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 31327621831) (lf 16244145182788) (lf 31327621831) (lf 31327621831)) (lf 33481411241)) (node (node (lf 7048439728771718) (lf 7891764060893200) (lf 7048439728771718) (lf 7048439728771718)) (node (lf 31856089771) (lf 28364587050) (lf 31856089771) (lf 31856089771)) (node (lf 13040393745) (lf 16377544472614) (lf 13040393745) (lf 13040393745)) (lf 34022484709)) (node (node (lf 46473865) (lf 8878989144779800) (lf 46473865) (lf 46473865)) (node (lf 91797) (lf 7329637663262728) (lf 91797) (lf 91797)) (node (lf 25473561) (lf 16386402865212) (lf 25473561) (lf 25473561)) (lf 197891)) (node (node (lf 41760403) (lf 28498241576) (lf 41760403) (lf 41760403)) (node (lf 8740697655) (lf 16786641680398) (lf 8740697655) (lf 8740697655)) (lf 120549) (lf 203069))) (node (node (node (lf 5509637) (lf 12529536101416) (lf 5509637) (lf 5509637)) (node (lf 14103628297) (lf 30115151936) (lf 14103628297) (lf 14103628297)) (node (lf 8177645701663880) (lf 6696735035905060) (lf 8177645701663880) (lf 8177645701663880)) (lf 62248619)) (node (node (lf 105099) (lf 23123220496) (lf 105099) (lf 105099)) (node (lf 8468585999) (lf 14523744937002) (lf 8468585999) (lf 8468585999)) (node (lf 30253882001) (lf 13079533877290) (lf 30253882001) (lf 30253882001)) (lf 126695)) (node (node (lf 18977856170500) (lf 8881875362824216) (lf 18977856170500) (lf 18977856170500)) (node (lf 48058007) (lf 7330462296989704) (lf 48058007) (lf 48058007)) (lf 42571) (lf 216337)) (node (node (lf 5155429569463331854) (lf 27693980716) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 25684700831) (lf 15962810120212) (lf 25684700831) (lf 25684700831)) (lf 28627557) (lf 211277))) (node (node (node (lf 69127) (lf 12806293058614) (lf 69127) (lf 69127)) (node (lf 44386953) (lf 33340059726) (lf 44386953) (lf 44386953)) (node (lf 31864494789) (lf 16239836559396) (lf 31864494789) (lf 31864494789)) (lf 34019330765)) (node (node (lf 4866635141830415366) (lf 26881331216) (lf 4866635141830415366) (lf 4866635141830415366)) (node (lf 6589012497) (lf 16246163167282) (lf 6589012497) (lf 6589012497)) (node (lf 6128983214411523140) (lf 13080339183664) (lf 6128983214411523140) (lf 6128983214411523140)) (lf 66451131)) (node (node (lf 40185491) (lf 6767927609027614) (lf 40185491) (lf 40185491)) (node (lf 127681) (lf 8176261622958088) (lf 127681) (lf 127681)) (lf 32817757) (lf 198949)) (node (node (lf 25946308241) (lf 14182002491438) (lf 25946308241) (lf 25946308241)) (node (lf 101059) (lf 16240118650918) (lf 101059) (lf 101059)) (lf 62245541) (lf 210267))) (node (node (node (lf 9804456457) (lf 15421668114516) (lf 9804456457) (lf 9804456457)) (node (lf 16103487915146) (lf 16246152157192) (lf 16103487915146) (lf 16103487915146)) (node (lf 28105870991) (lf 6696735304340518) (lf 28105870991) (lf 28105870991)) (lf 62772943)) (node (node (lf 10884489743) (lf 7892864646271000) (lf 10884489743) (lf 10884489743)) (node (lf 13217941246096) (lf 10188751906824) (lf 13217941246096) (lf 13217941246096)) (node (lf 111303) (lf 8601228507404338) (lf 111303) (lf 111303)) (lf 34021169372)) (node (node (lf 21649239689) (lf 33864349726) (lf 21649239689) (lf 21649239689)) (node (lf 25684694683) (lf 11289068849166) (lf 25684694683) (lf 25684694683)) (lf 48671) (lf 208171)) (node (node (lf 85667) (lf 17350626701358) (lf 85667) (lf 85667)) (node (lf 20746823) (lf 16378899782704) (lf 20746823) (lf 20746823)) (lf 62770887) (lf 199021)))) (node (node (node (node (lf 99973) (lf 15419373043728) (lf 99973) (lf 99973)) (node (lf 15828072088710) (lf 27697650746) (lf 15828072088710) (lf 15828072088710)) (node (lf 31327621829) (lf 16799269709932) (lf 31327621829) (lf 31327621829)) (lf 17073763371176)) (node (node (lf 79499) (lf 6766276462525456) (lf 79499) (lf 79499)) (node (lf 46488229) (lf 28374548560) (lf 46488229) (lf 46488229)) (node (lf 13040390673) (lf 8176265649489958) (lf 13040390673) (lf 13040390673)) (lf 65399525)) (node (node (lf 54878865) (lf 7472301445513240) (lf 54878865) (lf 54878865)) (node (lf 125605) (lf 6274243931687944) (lf 125605) (lf 125605)) (node (lf 56994505) (lf 8176268870715454) (lf 56994505) (lf 56994505)) (lf 203659)) (node (node (lf 49100427) (lf 33330098216) (lf 49100427) (lf 49100427)) (node (lf 8740695583) (lf 16239310198804) (lf 8740695583) (lf 8740695583)) (lf 120551) (lf 211265))) (node (node (node (lf 18098693) (lf 15419379335208) (lf 18098693) (lf 18098693)) (node (lf 44388005) (lf 27701320776) (lf 44388005) (lf 44388005)) (node (lf 61709003) (lf 8315216164049956) (lf 61709003) (lf 61709003)) (lf 65918635)) (node (node (lf 88721) (lf 17061789064208) (lf 88721) (lf 88721)) (node (lf 6319525391) (lf 14527771484202) (lf 6319525391) (lf 6319525391)) (node (lf 14390073069712) (lf 16240641865770) (lf 14390073069712) (lf 14390073069712)) (lf 13237654830239832)) (node (node (lf 40184453) (lf 7892865451577374) (lf 40184453) (lf 40184453)) (node (lf 98999) (lf 7330599735944200) (lf 98999) (lf 98999)) (lf 113355) (lf 206101)) (node (node (lf 25677346447) (lf 8741140557774892) (lf 25677346447) (lf 25677346447)) (node (lf 13219823971486) (lf 12254120535076) (lf 13219823971486) (lf 13219823971486)) (lf 30726757) (lf 213327))) (node (node (node (lf 37556871) (lf 51211318) (lf 37556871) (lf 37556871)) (node (lf 61170345) (lf 33341632596) (lf 61170345) (lf 61170345)) (node (lf 62241485) (lf 7331428127767588) (lf 62241485) (lf 62241485)) (lf 17349179197644)) (node (node (lf 27821153927) (lf 30102568976) (lf 27821153927) (lf 27821153927)) (node (lf 8737020457) (lf 31193878588) (lf 8737020457) (lf 8737020457)) (node (lf 8600134121530564) (lf 16241447172144) (lf 8600134121530564) (lf 8600134121530564)) (lf 65922747)) (node (node (lf 41758355) (lf 6768202486936606) (lf 41758355) (lf 41758355)) (node (lf 65372841) (lf 8388192490790920) (lf 65372841) (lf 65372841)) (lf 59095765) (lf 207141)) (node (node (lf 59064985) (lf 17068231524398) (lf 59064985) (lf 59064985)) (node (lf 11428729413) (lf 12254925841450) (lf 11428729413) (lf 11428729413)) (lf 8601235784829092) (lf 213345))) (node (node (node (lf 4758337232222555140) (lf 58803808) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 6588487205) (lf 14523469160462) (lf 6588487205) (lf 6588487205)) (node (lf 32132402831) (lf 6697147621204006) (lf 32132402831) (lf 32132402831)) (lf 65922739)) (node (node (lf 9575653213215752) (lf 7893139524179992) (lf 9575653213215752) (lf 9575653213215752)) (node (lf 25816289424) (lf 12253577372680) (lf 25816289424) (lf 25816289424)) (node (lf 126675) (lf 16243326221372) (lf 126675) (lf 126675)) (lf 64872127)) (node (node (lf 42283657) (lf 44063784) (lf 42283657) (lf 42283657)) (node (lf 17205419664554) (lf 11701385712654) (lf 17205419664554) (lf 17205419664554)) (lf 30256771280) (lf 203057)) (node (node (lf 10276865685341188) (lf 25817546806) (lf 10276865685341188) (lf 10276865685341188)) (node (lf 60661447) (lf 16241729263666) (lf 60661447) (lf 60661447)) (lf 8671741968485542) (lf 197999)))) (node (node (node (node (lf 99975) (lf 15419375140888) (lf 99975) (lf 99975)) (node (lf 6587436581) (lf 33871689786) (lf 6587436581) (lf 6587436581)) (node (lf 31329723081) (lf 11429460593700) (lf 31329723081) (lf 31329723081)) (lf 17073762832552)) (node (node (lf 44899979) (lf 11564211523600) (lf 44899979) (lf 44899979)) (node (lf 16241464267940) (lf 28362962980) (lf 16241464267940) (lf 16241464267940)) (node (lf 28105874121) (lf 12117460672554) (lf 28105874121) (lf 28105874121)) (lf 8883537143515348)) (node (node (lf 28097987217) (lf 27420301336) (lf 28097987217) (lf 28097987217)) (node (lf 8470160935) (lf 8596412506852360) (lf 8470160935) (lf 8470160935)) (node (lf 65389273) (lf 8319481066606660) (lf 65389273) (lf 65389273)) (lf 209815)) (node (node (lf 113313) (lf 7893829403307052) (lf 113313) (lf 113313)) (node (lf 8471207455) (lf 6204151675507732) (lf 8471207455) (lf 8471207455)) (lf 124651) (lf 200005))) (node (node (node (lf 43324037) (lf 13425307579436) (lf 43324037) (lf 43324037)) (node (lf 23800925833) (lf 33875359816) (lf 23800925833) (lf 23800925833)) (node (lf 105037) (lf 8174890991509540) (lf 105037) (lf 105037)) (lf 16805829165)) (node (node (lf 105093) (lf 25002275856) (lf 105093) (lf 105093)) (node (lf 14910510607) (lf 16795916888106) (lf 14910510607) (lf 14910510607)) (node (lf 108115) (lf 7331841249937450) (lf 108115) (lf 108115)) (lf 65399529)) (node (node (lf 109205) (lf 7893140329486366) (lf 109205) (lf 109205)) (node (lf 50687657) (lf 14311925774344) (lf 50687657) (lf 50687657)) (lf 128723) (lf 217369)) (node (node (lf 13078217176206) (lf 8883527314632748) (lf 13078217176206) (lf 13078217176206)) (node (lf 17070641) (lf 15964972306468) (lf 17070641) (lf 17070641)) (lf 30722597) (lf 203089))) (node (node (node (lf 39657095) (lf 51213370) (lf 39657095) (lf 39657095)) (node (lf 7931189803) (lf 33881651296) (lf 7931189803) (lf 7931189803)) (node (lf 6020685853485732934) (lf 8176265381054500) (lf 6020685853485732934) (lf 6020685853485732934)) (lf 8882779749193900)) (node (node (lf 7258857692533894) (lf 33860679696) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 5478632320136138768) (lf 16246167885892) (lf 5478632320136138768) (lf 5478632320136138768)) (node (lf 45639) (lf 8316592164207664) (lf 45639) (lf 45639)) (lf 32827965)) (node (node (lf 48049799) (lf 25811255326) (lf 48049799) (lf 48049799)) (node (lf 95803) (lf 10189557213198) (lf 95803) (lf 95803)) (lf 58043085) (lf 202023)) (node (node (lf 30249665177) (lf 17069842143278) (lf 30249665177) (lf 30249665177)) (node (lf 28642218693) (lf 14316510158890) (lf 28642218693) (lf 28642218693)) (lf 27577927) (lf 220075))) (node (node (node (lf 27015844487) (lf 65095288) (lf 27015844487) (lf 27015844487)) (node (lf 14641550885) (lf 16795909548046) (lf 14641550885) (lf 14641550885)) (node (lf 16383207115918) (lf 8597103728156710) (lf 16383207115918) (lf 16383207115918)) (lf 13096848487663700)) (node (node (lf 54862479) (lf 14176633773080) (lf 54862479) (lf 54862479)) (node (lf 10774259678340642) (lf 16239307053064) (lf 10774259678340642) (lf 10774259678340642)) (node (lf 126615) (lf 15969252575292) (lf 126615) (lf 126615)) (lf 64609470)) (node (node (lf 79387) (lf 8738253802859560) (lf 79387) (lf 79387)) (node (lf 8740173357) (lf 12251141530638) (lf 8740173357) (lf 8740173357)) (lf 30255718560) (lf 202035)) (node (node (lf 10280714512909316) (lf 27696602166) (lf 10280714512909316) (lf 10280714512909316)) (node (lf 14114132549) (lf 31180509244) (lf 14114132549) (lf 14114132549)) (lf 12674634408839208) (lf 199029))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x26ac3de2fa89a96f1cb462cb80b610b5bc32e18c2d6efcd7e6eecb8a30b5bb72e18cb56ecc0860155b971569b956ebcc5e04c852a1385b6f6db8ea12c5cbd62c541470518a916eadb2a32d5ba72e58dd16e8cc5e1365b77313857e04984c959bcbd61209b713b4c0aa15b83ca3b4841e2c08b0a0fc966e6e64ed30f28eb63ae90164068e9e3b483f22c19b993a9db763a95b9f3aa870e3c8cff23c85b9b049856e1325b972f18ccd6e4caae26d5b2f04f84dd6cacb966c7cad23745ad72b08dd15abc1fa17a566f3b38e9d3d2cfa63d2565f6d98e9d0ffc3ca0ff48af22688ae2a456371119635578c47a10c48972258a913bdc51a3bd55db1e185ed4cdc7ea01550871e6899a1ed4fcb0f98b2e2cf843600d86153bec3e600c804210d8b321854e2f3118c85389ca2e28049ab0338431024c09626a4013024846e0044b5b3148cb10cac32e0ca80552c5c0c210d4013186966e3898fca3b58e2e3bf80122d69ad62c58ef93f2d63602484a25a98bc20048b5a6b5964e6cb843a3f286ca59f4fcb0f484c61308b1200380161079b2a1804b171af8b153c0ced63af9b01387ce1e0064efb004964e2d6965e186967e4cd966d3bdc1321354e8303084de2cb843538cc5621704e271008091377c32a1bc40133778c6a0044ddf024846e58d83ce12896a66cb96ae100862e186967e5ac966e2d88cea0048c5e5aa8dc64218ddd004c01202484021af83da13640130048e81388cb9e32c40130048b17024846e58d83ce18b862a5ac95e233a82461804013024846e58d8b5a59783da004855615695da5ab813e31a840213740130049b1d0dcc37206e4013024846e58d8efa3898eba0f3843a12896a62f0841e02a95da04f80123c08e323f28ef63888f1a6cb83da2d88cea2c58c42137852659f96aa37187116cbc4ea2d6965e0f6967e13c850e59396aa04c9b413f1cc6e2a447d71e788aa1f54c8f1e68b7a26687b9024c3da02484ea6cb80922d6965e2e796aa143967d024d67e18b96b2323805a026969a02495e236f8fc56d3d0163bd4fc72668b7a3f18ffe0918e813f1ccea3a0c61a59b4e433908e81323d67e18b96b20f6862a5788fc65aa8dc6373861a59b83d633a82463238e223bd86021b2964e6d385221035b4f10293793ffcd020968feb38e9005323c62e5ac967e3f196aa3718b6e18a95e23f78ffe3408996266969a1e78baa1f5887e3234fc718a95e259f862e5ac83da2e7840e149861a5938fea59b83d21b28cea09186026d38efe4028ed5377cc462ed8c862c58fde4058fc5373cdce29c8ddd6e3c79e1f55b8b0338a01323c62e5ac967e5aa8dc62db8c8d6e1cda233c5b832f28c316dfcbca30b5b7b3d190033fc90016ddce2e3c787156dcc0c210b5b6f4068ee96dac42610a80322cb84e53fad64e2d6965e6b5854a3fa80c25764feb5938b5a59783da6b5854e10b8be25ab4e3f38f8fe96d9d0163ad4ebf38b8ebd6d8cc566d7cc5a2a45b4f13a9b4d6d6c5c26d5ceb64058ee56d4cee61715b4f1318c4a14e96a96d2d01a3b45b4714b83da2e99b2d6d0cc5e1375b3f0c686f12d6c52e2d65b3b1e7809a2ea87cd6cdc79e0268baa1f44e6f3ad8e223f38bfd38ece3a39b5b330f68b926cbc08a1034ecf4058ecd6caceba4068ef96c9ca2e3d0cac626d4e674028f412d6c4920f69b225a68b5a008805a02495e2186862e59b96b259f83d60918cea266825a3998e223bd86021af86ca135964d2d6c4926c8969a0f6840e18a861a18b8b1e2d68b9e578966e5ac967e5aa824626683d633a8dc63408ffe3888ef618086be1b284da5935b230f6809a2ea840d6c7c62e5ac5b1b3f99b174028ea56c4c8b63325b0f2dd806a0ff5b0b31c814a1385b0731a84dd330caae28a8af132eccba2c78cc16c0c3d202a856e1075adf27889de6b75aff39581cb4088e85071c1c600c81c96bec1925275af76be9af6468890a4695afb467946a244946d6bdc92624694816bbcd6a6bb5af30298bc21075aef36e94c56bac14a2a45ae70ed89522be5ae331487a62268b5633888796b7caea37c8a8623c5adb2768a914cdc4f21b2933530fcc3e4b04f5b3fe8f596b5d63659785425935ad328e89622bc5acf06a9ab530fd2722fd92d930ecc3e2c68c396b2c5aa4815ac7167934d6b0c44e10f96216afca3e2bd5abb250886a23d5ab70c38375206c8362068a016accc6a3395aaf31b84dd6aac6fa218cdb236b8b550c8c322015485721889de21549ab1e789aa2e887d56a9cc663188a916a8c3120c580556a7cfae303d01e3e24c0b3038b023024de72808de62a45a9b1f8886a24f88f56a5c7e223f5a9336a8df96a3c9566a2cab22bb5a8731a84e56a0cade289828a0d69a7f0b59a7b3a1902239c46ef13584de0c68c6e31c8a911bac6ee2a386e969dcc4a3215a73176840e00884dd69bcb8a30a5a6b05c816e32d5a673249a633278b55697cc963288b55696c3260de5a570c38379694c2960d4412f04b81362a45a4f0f283f5) (ReplayFast.packedGroup 6 0x3f68fd13d4c8163d4899d0acc2b274a50273a38f724095d4f2ae9d4d757ca2e7275d5b6a988ea21e5d5328b9d51755c2920b55d530ce87bd578c86e2a442bf0af95e1753ca3e2bb5d4b0428a463099cf9751c7ae26888863d9cf663e35d4337c88d22a45d3f10484b974eca3e70acaba70a5d370ab805574cd7f620197fd74bc9e66ad5d2b182824d749cba21f35d232ad8af9747ca3e2bf5d1b2ae8af9745da4e6db85cd740c8662305cff29888c171fcb6a6935ba30ab824d6e6cbe210d5b6b3648df96d0cab671f5b0f2e387cd6bccaae28a8aed6b8cd9237c48bf21988bd6b3caae2bd5ac701e808226c5ac302e8a0169ccb962e68d8a27d884d578c2b20154d1f22188be3da8f5d343cd0e34750272b69cfd408cc5232d501f0e39d0104dc1366b8501b1759a711bbc3e21bb50172879acd404c5ae6d04a172b58a150fdcb820fd500f0f89b693a0c3e23a04e2f2d78e2d402c3e26e84ffb0f39b993fdc3de5784ff31129ac13fbc5aa6b14fe31149af117fc3ca6c343572b783550f5c3d617f46030f5860117ec3d617e441f0f3841d132c3d213244c30f484c1133c3d213344c70f484c51ecc79a1ec47b71e687b51eec79a1ee43f30f283f1230cada23049a726089a5267c982267435f2b7835d0d3cade0d3435b2b78359233cada23348cb2b688c922fcada22f48c72b688c50fec3ca0fe43ef0f283ed006d00a0064f3f4068f3d3a8d01a3a84fdb4068fe13d9cffa3d94e5f3fe8e5d38ad01238a4ecb4048ec93e9d0124034f974078f953d8d01e3d84a674088a653cacf2a4094fa33ca8ff53e7cf2a3f64f4f3ca8f4d3e0cfa63e04e4f3e98e4d39acff239a4e1f4058e1d3e6d0163fb4e534058e51299cf9e2994f973e88a65275cf9a2754e2b3e589d5006ce2a0065d130a583532b78351743ca1e2b9cad62b95d0b0c3838a0a88379323c06e3234b170f78b156ddc3d26dd5b2f0f89b2d6dcc3de6dc5b070f89b056abc3e26ab5a870f89a851f1c79e1f147d31e787d133cc98e33c424f264824d103c3da10344330f7843110dc3de10d44d70f884d510bc3de10b442b0f78429109c3de10949bb26189b926cc98626c487b1e988791f2c79e1f247cf1e787cd1fdc7a21fd44e70f884e5136c3e213644e30f884e1137c3e2137561f004961d185c3e618547530e48751741cd9272c5b873569b856ebc3e26eb566f0f7966d6c2c3e26c25a8f28e9a8d26dca322b1898609f89b5740cfbe05381f201582ae6ad5cff0d38a622305cfb1f8894e21749b734c89b5712c2922afca1e2b582d67128abd708cad23499c2173dc0760435cf308d811d73bc2921915beb3579be973acd926f35c9f2b1898609f9c9d739dc76099827a738c14e0155cdf1f88a013c4cf123a25cdb105978d209c82628041ab2669595068c1a206a8055735cab225088b1734cade0a28351733cd9a3658b55732ca8e3764f574048f553cccb563428d4e3624e973a58f321e0515703991553bfd00a3bf5cc716984165e15bcf1da9bcd05ac16a01549a326089a1730cc527205cbf2fd935572ecb9e3735a533a38f0a1914e370068fa638d4f3703682d5398cade1d09a51396cf3639842cb0b28e7a3964f6b4088f6972dcd9e3498dd16d0c5ba45742db0f89b410b2c2da27182c91efc9861ef5cb33548df572bcaca3754ee310586450a0cffa3b8426b0a0826972ac3260e15ca721a8a91728cd6271c5c9f34e89b5726c2ba1da9a55725c8e20715c933648d621d58df56c9c9866c94f134078f11723c9821eb899d3c1d0223c15c8b2908af5721c6320d15c833568d5e2d55c070e49c061d689fe37d4f432618f4171fca3a2bb5c7b09c9c772b483453ddcffa3dd5c733648df571bc0de0b55ad734e9ad571ac86a23c5c671d68daa7158df5718c76669647530c38751717c98e2a45c5b2f58c31285ca1624b8ae5715c9fe714c74a6965b932619b913a6cf363a65c4f3a386423c2d0123c25c4b3ec8e7b4048e79355cd563538b5509ac26a0155c472b48d9e3745c431d6837a2a38df570fc3927015acf2b5830a2b98faa408828a1cf9acd701c75a6954e877018e8570ecda63688b556e1c98e6e15c3715f99b170ccdaa1d98e0170bcb8632c49af26189ad70ac3b62bd5c273149bb5708cd923745c1f69e82cd048c28a6fe411f047801e0485c1b3648ab63745c172f29c132e18c31204c0de2045c0f3448d2e2d55c0b2b48dd5701d0223ea5acf3a183511d4c7520ae83793efc2b66b34fbb3ee8f333ef8f31700ca3e3e25bd31d782ba6964f8b0ee8f8909bc7626f4426309b82620155bff2ae9abd6fecade1c9830a0d44f8b2ae8af53d4cf8a4078f516fdcf8a4078e756fccdaa3549bef1d38df56facbca37c4d1f2618d2a6a98b55342cd0a3478b556f9cfbe3a55be32ad8af56f7ce864088f2d2afca1e2b943f701c83f51efcabe1ef89b16f6ca260b55b0704c9b053adc0ee3ad90163915bd72fa8be62805bd336a9bcf3588df56f2cb6235a8bfd)) (q (ReplayFast.packedGroup 6 0x1dc801621385460f59f1600284c313098b1002df1613a8db613386ca00284c662a44cf2f09f1613a9f1a1338b6a1118eb23e799e21ff8c010f5c3d617e870f1b286d264245fb17e800a1319845002cb6a00245fb64384c71ff94210f5d92e64583d6613401717d86ea6108c5213a8db617e80167c3909e130863e64b83d664544c367a9a2e0f5cb8200240172da800a1338e9e3b39b4e00586d264284463b497062388ce5005c4c62c483d618080161308ce6238870e18f84463b497051c3d90a15d96e5133cb6a0ff83f201c844664344c713384c60498ce6238970615a96e5002c6ca1c3800a3c78f1a6c58ece0ff800613345fb6108c5213a8db67c686ca1c397363c78f1a3bf8ece13384c6005812617e8ce623896da5b85f1b623983e7c5c6d26e7c63e427d09e4289a5d610c3de10c803e69757372c48b0a1b2870e3c78f1a3bf8ebe3b386020f580161308ce610a88e25b698425b884166c056db18f85765b6454717d86ea1a5862e13a87726e785462c49f1662586ca1c38f1e3bf860209186325cd5f172c48b0613a877200299fa67980721b483fe3a79b4e10a83d618f9911002cb122c186ca1c38f1e6c58efe0ff800a1805b9f68d9a0a63180722e083fe7c39b9d66ec6c21c38b6a01c8f1e6c583fd151c62e13a85361dc869615198ae66e99e611686ca4c145471b49f161c38f1a3b384c6151856a10a98f17c5d9a6625845a4c14c832d78c817c4c04a72049a728189a57c3df0e1b486c265a5f0f67a86ca65e4fc33968fc13a1ca063a15e9b1759e997c2c9422bb5f0778c8c2d7c0cc6a13658371149835013c04e0149c817bfc02a00b9c81771cbe27715efb448892a48f5ef721384b62145ef32318a562b95eef37e8dfe3579c390abc9fa0ab82b67bb88f5297ca5e38a5eef06d80557bacb362d08ce57b9cb1e3395ee310d8d5e2f88e017b7c71a3319a91794de523eb5edb1ba86f20cb84dd7b5da5e3754a7729c8a761bd4a2f21d80551efca2e1ef5ed309380555e8c5565e843831d68795068dea206843232e184b9068c1a27a883820df82b60c85ecf7208dfd7b2cac66959ea20c389e60ad837e26c812a02380557b1c12a0705e5724b9e556fbcdaa6fb501f09081624075ec33009ebf3e78eb17aec30e2b383457adca8622c5eb30c9837d7abc7f206b88f574fc6460359d3d738c1627385ea70e49ea57aacf4e1ec5ba30c79ba17a9cad27a75ea30ab9a557a7c30e0d15e9b0ec8795698cc526985e972b28caa3755e9330080ee7a3ce4e3f55e8b23889717a1c8662315e832a18df9792c2927925d370ad9d3579ccab279c5e7f0de8af6710c9e22799c410deca7629c875a0de875a37d5e7b01d9d7d203cf5635a880d79dca3a2588afd79cc95e2be4f0f6f98f0d79bc19a785de160d75e6b0c68345223caa21eb888d799ca7237d5e6313b850a141996d797c4fa13f99ad492ca1a4925c1f0a29c1e7345e5b0259b8d795c0de2af524b2838a26492481f20f881e28054ab2f48bce28052534948a1e52a5e533d8888978ccb8a78c4ea73a983f1268c7ae2685e4f3678dd679186f9792c28a4a95e4714a82d96d2db4a3ba5e430c69de93a1ce867845e3f219819a75c5157036915578eda7a7445e370088111751ca0a7514e8304f8e8178ccb863735e2f309897978acc6a1374e233178e212b5d34e0ee8ad5785dd6e2324ad74d39e167248ad572dc132137535f02d9cf547acad272d4ad747c936a4d99c2247a9e2677d8ad23648dd62e583b20e48d1a4a0828a2a589822b5915e420908a4d093764d2933a3519d124058e8e241892a2478e2a4d6935e1f6886a3d988f1789ddf62b48d923758b960c6874e6a486f671c8c520f889ee7209e231e98a91787c0d62155e177859e1b4da937a3819375785c69e4d35e132a58ae5783cbca70e5e0b27f8385781c742780c18e0d65dff70e8df177ec73e0d55cc377d8d922b48dd62e59c727308df977dcd926c75df33148b5577bc60677acdaa1bc5da70649da62315de72b38a914d8c75670e8df547adde647a8a1e4d85de72848a0647b5de30369c493d3cf4e3ac4f673388cde2d54e9b37c8df6331871a3a688c91fdc7f6280488f2678f662234a673638a653a6cf7a3a68355777c1ca0d55ddb2e887c5775cdaa3805dd31f888f1353cd4e33c5dcf02387c922fc7de22f5dcb06b8055771c0c210d5ccb7329c75770cace6a8834576fce862b95dbb3649db73548df1307cc1e2d55db32ea9b8d608c92a2b95797608979611197793edcf763ed49a72698c0e3eb8ae576bc08e6e35d131ce830a7445dab27b8a91769ca620d35da31f889716b3ca2a6b35d9f27d8901766c08e1f3502739e9025765c12a061437b27f8379764ca3a2bd5d8f3648dd5762c7aa0358859761cc2630787cd760c31a3679d6975fc0ae0445d7b1d99d7736a8df5750c31a36a9d4175ccdf637c871a331835a2319d6f3dd8e9175acdd63748a922e58c5a32d5d672298185758c12e0615d2b) (ReplayFast.packedGroup 6 0x2a481427565f670ed9ad1347c8663475f633518d6d7d7c79e2b1827e26c5f5b26287a22938d522805f573498dcd7d4cd9258e9c097d3d0d631f908977ac31a1d39de92c4cac62c45cd71e787a67355ccb1e787a62ac895e22c5a6b10c8ff1613cad209f8d3a7325663125840d58ecb422c99a6941eca8e3754ff341e96623fc984e11596397d2c0da2af46df1b78a917d1d07214f42ab35882a97cdcad21e9898a7cd5f43668970a15299612c4ca362c45e5336487a62628ad263dc30e2a4587f2a6890e2199e5260d41071e787a20418a4a214566341e966261f844263d5f3f1269b310aac2aa2804e873a183517cecad27cdcd9e0c68a917ccde461be5f2f3499b1d21dc1a621d88f5585d61632b8c5637c4c1f2ab89b1305cc163075f2b2ae9c897c9c62a0d15f2319b84297c7c01e00c81851f5c08e2e687d57c6cc6a6cb5f1713584da0089ed9791c1327915f130f983e21be567333c8b5531dcc762d54fe302a96710f3c3ce3f8535f087935d7c3c0b60435ee30f884e22d08055131c08a1315edb2c7840d7a6c1321355e33022840d784c0d20155cfb08381c5730c65272fcbd610a460333a86016e7c30a7345b572e484a601f840d6d2c0ee698ce4e3ab59db2cb8cb566fc62e37459bb12c85f165ec8ba469595b2118115650cbd610c592f31284c9641cbe210a539f0308425458d39e0649161639cc4632258e302d842d637c0b610958b702d98b32f5842d62bd65e61558ab029984516fc77a16f588b0888971621cb6a2ed9ec20fc58772ed8c01615c0aa16298472f1841d5b8c1265b84c9b3268b55610c13e6a1583b3ea98372819e1160cc41e5facc025e6cf9e3b1578b2f89b71046ca4629381195dfc062693576f03380c223d57376c68c895b8cc4e15385c66d284c95b6c0aa2f0967315585c66d5841d58bc7de24588c119ac9fe37c8df62f8866a10d562b58a946a245948158ac90e248946d585cc5232b560723c89020828979348ca322b08d2226b509f20e8b8e02087d1223ca0a223508f2e18b96362507304c84e53fdc0822e3883a1f34ea73178b9e1498cb5002cad20024b1309d89b1005cd926b5400b3648dd218b8d920059cc21e99c7227b8a92374803e0028d5e7419c920cc87963fd86221a59f062c49075005cd923a98016423802a01181862b488aa375401741c9e9a71c8d5e74185d27c1801541ccea60f883da00a8b2a364853e6b587d53a9c3da0f78b2a0029c7235789f62789d063a9908e1758796086822a2148c2a12e909e41e9071423cb462ca8d922b48dd605c8cb53a9dc723579d063a986967c14ea71a5801700283e20f986ea0f683de41c8ea66159886622983a15a80164234ea700a83de0f9803a3a9869a043509f0f883e61ba83de64199d2676995a1b1856a423507f2e68ba2373507b41e845a1138462581507b41e845e111962941ed83658350632b28c9e3754eff57e979a110977d3b4d2e272f93753a9cea6117844658b4ea7641844259c4b135db978a11197e91c3c8f6339401762286c6615400b0028d9237e83d631480160f89e26138804a730401717d86ea00590be1c39df52b5c1fa08b88f51c3c5f61ba8d9237e9c720f58c520058d3642e9c81005cd9237e83d631480160029c7272486be2b585fa2c49ee21c34ad72c98b2a730470f1c398de1b098d9005cd927029c723579d06417869671c800a3648dfa3148546005863e17d9c922b586ea3a99f0e4f94ea718f93e61b486c261684464be44c3111844e61c401700583d61308d9237e8c5200285f671c8d5e7418ad63a99efe1a58ed13a9de322e78ea5130cd9237e8c5200285f636d87722b58efe78c8b9e2e684c265e4eff71c8d9237e8c5217d86ea0028d5e3569d0632d8efe7c3905f1a59bc13c7c13a06e4eff41e907e6984ed37c1840e3a9d97a62c84fa67a4b130f88c6a7c484e10f5cd9270240173649c0a005800a71c8d9237e8c520f58b1217685464b884461e497750f5cd9237e85f600280163148ad60f586ea2fc9c7235789e23398b121768546623985e1b2821e08b9cfa58598ae20294212c4c01600284cd2b5deda7c045fb00e803e72043d7005800a0f584cf1a585e50f5c3d608997f10f5c4fa08997b5005c00a17d8d9237e9c721dc87961a5869a1338c5215180164b89eda7c083d6650987613e999d0f5c3d661784f262345472e79efe10344cf3758dce2b0862e2b584ce15198b6143988d151c50614299ed133d87666f851266744c72e7840d0f5c50613b9bae6574017111844e61d400b3648ad2375852a7249c723568d5e3648ad237586966109d066f08dd218b8ca232a8d3a37e8c527bf9b8e13a8db61dc800a00598e663798da60c99ba638401717d86ea37584ea36d80160f5985e6578b6a1118ea50f5c63e42786c261684464179062697401717d86ea65e9f0e6e7400b17d86ea7249c723568d5e3648ad237586966109d066f08dd218b8ca232a8d3a37e8c527bf9b8e13a89f62788db6))) (q (q (ReplayFast.packedGroup 6 0x37c8df6331871a48b83562968a622b98fb62314a571ea8e12381946646f83aa499828a295943e6fb874e09b8d42790941217d9c4e4f64a573818e1251983aa49987aa46f8a1a58b81ca3ea8a565248d6f2a69821295ce0638494660ea92661ea91be58b8e8e39e828a2868a5635b9c6e51f562f6e7873e4f64d6f0c29d5252c8d6e4f64a5738187aa46f8e1251983aa499830a29594a20a2892e51f9a9a062834e3a38e7a7dc86964cc4a570a28e06286891e064834e3a481ca3dd8faa60d8ae652c8a562a6962e52487be51f5c5f2d588627175edf24781927b7922e3ea834e7bcca5a2b95edf06481ca3da835a7b79da577ecd621d58dfd75ac59e12f858d1efc27e1ef522f3a481ca3dd8faa7bc4d6f1cf8e851f0c7c222c49bb0639df91eace061ea83b238494651eac3b2384a10a21f89ba364887e2b4a1060ec83a638494566c78dd633d8d3631e87aa0c6822a05b987e75a8cb651389ea29e8c5223c47ab38493ee35192320a29456286a0fe5078e8a3a3830a1ce8c0e3e98e7a48b8e868248d6e0b5944224187a9841c3b28418e12842c17251249bb34e827e26e8dcd841c3b23848e06519826e35883b20e98e123648df26c78d1a34da10648c522f2a68a1a2488ae63ea8fae0728c0e825922e6e79419841ca9a43290c650793aa3d99fc640556a75a998c61109931840d4aa30b60ff4fb9d1250760fb2e69b8d83dc31a7c460f313f97b183bdbea8169a6e372607b05ca07983ad20616691f1839cfa23b160e30399bd9837c2961cb8359836cea20fe60d76f889e271c58ab11298a9834c5ae4c95f930589f91833c3e60f886e941fd07e6e360cb1948df5613c17209f8d3a26e984d694c0c210c4ee30a587423b84e630a58742398841669460c72cb8cb1830c28a69f834d82fc0ae01560bb0a2829648760b74f685aa46f60b32289dcd7b6c08a04c85227b684dd82bdafe07b5f7716a81ed404d0127dd914d82acaba79a60a704b8879828c0c206e60431eba04222fc90a22f5ddf7778f2d827d23a491891a44848db2368a01740c90e740609b1cb93e5810e04282460971eba0932838aa2267608f16e9325822c5227726087364876e37d51ff06391fd820cd363468b5547fc19247f607b05ba079817ca3a817607f31c88793e5c5aa07a49cf06488662aa8ade0c2872636383562728e8a2738f9581edc4636a8aba3758b9632d9d82314a07727b8df181ccb1a339606f28e87e225288514cdc7a24cd606b39581e90afc15a0af606719c876d272cade27260633588df1272c866064891275b834e2728f963a2605f2528aed6badaea1bb605b2e18c29815c86603e60534f285a24c9604f3578e01812c16e6c160473d287b5810cf763e3603f03982d580edbd610c47eb2c687e980dcb262cd8c2980cd4aa30a602f2ca8b3a30b5e5b2c69e5976cc12a476c0ae06e511b47680e2446409b0269db180ad07e1f160276fa9f05739c0320c59ce5808cb1e2cb8c2d807c84630e5ff704a81b926ecac626e9b267fd9d99749cb2a2d18cb56e4c42610a80ca6f54c1f28a9b927498c1d806c14a1395fbb1d39fba2bd5b0f20b9b0d805c31a36a86f51facb2e32b41031fa8102216601302b810d803cb1e2cf8d3d802c78637d5ff32838a264935daf2e89dad7f8dff27f85f9f2b1862e7e760073588dfd800c53632e5fff6c281322a49ffb36984e17fdcb962e689b97fccb222cf8cad299cade2995dcb04c8185069c1a677244d313486f57fbc91275c5feb2b19f9f6c99f9d7f9c1ca7815fe32e58d3d78ede3a7dc4e271f88e25223ccfa2235fdf1d387957f6cac626e5fd71d39a917f4ca6e2a283450acc3120ac5fcf0358abd7f2cc7e2225e030a29e017f1c90e51347ab1ea8bf2787424b0c39a560df812a0925fc342a90ae0155da32169da22155fbf75787d62155fbb2789d757edc7e221d5fb302d81157ebc8fa24087e225e5c4f78187427135fab36a9aea1bd5fa745380de4c45fa31c192257e7db3a26e5f9b248919d7e5c18e0d55f936a89ce51b5c4be1b55f8f31e8cf63765f8b007802206e5f7740485b64b85d6f21981920d39d6e2305bdb1c9828a6e79a7a6f65c9f28a9c9d654d8827979951059c7a22628a01054c152059805528dcb1228d9d267dd5f870a7824d7e0d9a266d899a5d259e35d499e226699f57dfc85e2148b8e6e35f7b02b807604540fb2608aa23e540f703d800203e4a670c28a657ddc2763d05bb371d82666ec49a32a889a1092c2b60928055621c45a62156db11396d97dcca263cd5a732e19a71406c3e24065f632899f6166ec23a66e49a72a589a5797c4ee79752534929251781c2967815def1d89ded755ca267555ae72ae9ae54d7c47e4d75f6f2f29bc17c2cab27c2466b03286690fdc13e13543cb0f283f53bdc3e23bd439b0a883997cacaba7d94c1f28a8c1d79fc3ae7ca43a30e89e7d3efc38e3ef5f6b1849b8528bc8fe23e87f228b5d5b0c3838a0d1439b0e69c51389c9863894143) (ReplayFast.packedGroup 6 0x2ab9ac630752371708eee3af98553c0cf023fe519b3548dfd451cbd66dc4c77262898e29e8a7e31d4d072de8d05446d11a45180e60369199446d11a48d5b7b2e387d14ecc88220087b1290ca422bf45ff2dd806a4ec85fd62bc4ea32d4d0726690866de8d055f7c99a4219b7a33f493322e89315e8c81e30e4fff33a82463ff465f279865e26a46c35b297f21b086d25ec56d738393695b2c6c21b297b526ac9aa10c80ca28053d32f59f214ecceae266a0454ebdb1a0ff483b20ea1554e9d3b24eb93ce38293a54ebce0e38193ad4ecd3de4f48e124ec43fb62b83f9459c1de22e91655b0d6c25f797a25b556c35b0856616297855b0d6ca15696c185cc032008811585bd7ce10f978d85ac032008810d5d5e16a01a80725d5616b5cc806e62461670be884a04742570918255858cd8620f8c39857cb7e01a83f9698c06669880ed856cb6a0fe44cb3b18ede003c41e00384c9855cb8e30d5c6f2889c6d81ac75a0025ec702b9ec5722c38e6ad55f721f89961eb9dce57d4283064828281a43bf0ef9c893fac2462668cea0958fea34047bb0959fe61ee5da38519da225e61531f98859853c04a00b8185852cba276661472918a3e25e487321c8901850d16a16e93a984fc03601081c184ec80a467613784b932584cc7ea6f0612f4cb8e064cc5a6369883c984ac13e139612338194093f0cfc207a610b1d9832675d9a9227f9f1a0e1435f0c282961ce835d836c3b66b3424b0ce8249806cb5e2f0880a3005fc32d983ce1ec8f3e3ae5f8712a82ee0435f7b2e0a0d97c4d77213b97b1782c1427825ef30e4830e2b1827e0d1431f07c812a0438056476831e7e1552f54b8a91785caba2bb5d9f23c88fa1fc81b9760c0aa155841d0dfc30e0df47f76f587f5717cc6e1365c4f2b48d9e3755afb24a9dbe7815a733518ee1380cd62380583b09b8d621398c6e37c536336a8df13c7c6523c7530320187b1418c6da6a14f1f11b8425379e10a5174c7331c84dd271cc1a3049c39232c35a0d589c67bc42833da81ca232404f0748ae20d282c60f1804e0a0878a741434f00e804606e42830b1834d013c2c601382823648ae20d281d20f18ace00290623758c9221a8de637c8ce237487aa34690fe4408b55379c9e227f89ee27d85fa37b8de63c78901013c7aa527891e0b182822b8834a07483c6287804d3f2ca4669c4fb72819fc1268ca0a2684f5307c9f793becc72806466719986da3be8fca1394a5b2b49d811efca0a3d443a735893610d3c2820d28ae2074869e0f142830a287aa0e9830a3ed87be6a68a560628cc60d38e920a093d629681824dd47bf3ed83a61ea93021ef891e52747bf0728faa74387be84853030a293013edc3a61ea8fb660e81ca3ea9d0e2a794c560ec9ba4f553030c29afa0d34fb724b94790e9c3a61ea9439231dd9e37f47c303693010e9c7aa3ed83a61f086aa46e47c30c687c23679f123ed8ace1ea9f364188dd63249c8237c8cc62319c4e1aa949d285c91e84a98391f0cfb60e99c5e46f9c5e1ea8fb60ea9e163548a4e2b3831a36a9e2284c886a7298986263a12e52c826e504910a4f68a963d99e0642381ca3ea8a1660d947e24187c184cdc5e1ea8fb60ea9e163548daa84b8cc623194a184bcdaa76d5c5f3839c5e3ed83a60ea918d717ce0e2a787aa3ed83aa7858d522938ace0c68daa788826e76d93ee4ea90c63319e0623181ca5138faa21a8cde3388a167179442423893e1f05e175318e0e51848c737d871a064891e23189c626f9d722989e1584ac91e73f530f06688c5451d146037930d849d3fe0669389844c19a8444fb705ca125230cfb623061272b8834a84183c548bd22e60d610736a874e8418df9848ca9e2a594b5847c0e67125cff3da81ca064835a0d589d273f611b0a283597edcb9e1008cb57e3e0927e388853e5c18e3e5494f2539fb5845c08a82261131cc83594f8c73e4f85dd736a831a1bd9aea6c189ee7755e232629e21843c5b607a610b842944165dda2a65d84f666d610b24b918d841c31a0609b061bd60ff21a88f97f9ce6a3d15fc32a5899d7e5c5b64d05eff24793fd7b7c5b616e92e1769c11e30e8ff175ac2522695d53229889a23c58233cf8fd158bc33e2a448cb06488c90acc2660ac48cb76989d223249bb0c289b9295c86a24f9dd11eaca1a38487aa2958ad258b918e36498220c69c4609b8dd62e593ee754944a2a6892a2b98faa0729e064ea5d5309b93ee0a58d9243190ca3249c8237c8cc67b7944e713c86a3389c5d608ca56384962e36487aa4638a1a507830a608944a2a6892a2b98faa072a0fe3588df61c69f964ea58231ea8e1258b8a56507918e0c28d9243190ca2b48dd64188182324934e7208df237d8cc61c693aa0638fee12f858d58bca56438c78a002404f3648ad2375819223189ee22b8d922b48dd63249df62e5804e17e9efe002871a72482fe0c59fc20a58e8600590e64389c8148bdfe63ea4a5b1cf9d69163c35616382823a448c7)) (q (ReplayFast.packedGroup 6 0x4218f4640097b23718d0233a861a5eb4c8f3239dbf5ea850e5ec4c8f6ff976613a807e59884962e98baa5f297ba087a17204781860b1827221f9726097cc8e01b899a09742e702c82e604358331118bc202a983176bc83271dca360445c5b1209c59180c2461805b275d9978214097711f3c08e1f39b266e357c75f19bff144a0f15f1d7c613e98016f7de7e25e5b5f7de8fd16bfcbc239b566301f96616b4cb6a1178bb62028c02504cfd23a8a1590b8cd6a0b84b3f2cf8cbd0c5c316504a1ae13c9f11097dfe60975a7f13a8cb9613cbfe3f3981b3e68ccd504c3165ea976614197b10c5c31613a940e0228b9e061951e366ccba32d8ad2366812d0c5c4ea022818650384c60c5834260684f25489411606c4ea1319526504c12e3159fb50c5c4ea02281860c5940e71d8cb9503d40a50397c613c9801503c50e13d97b1502d7aa5f685025f353ef266806e3ff4a3728d87c9290c3ae290538b01d81114d0dd3628052a31c98e96744521729f9db545cc8667f24fb73038fb50c7c0ae01d831d42bc0fe73850ab3549d75231de8223150173549d79319d4aa30c49bb29a8a0106bc9ba24a9dbd04dc136354940e06b93ee06d9e7e4e241b704d89e206d941231992a285d9015319c1ae4fb9216319917204d8d5a35781b65048d9227b8ad242a90ae6c78dd68209a5e4fc93427e593e682686fe500c7826f781214fccad20c69b5e7134c6704d89e206d9412319940a0ed9be14e2ce12502413704d90175028c67319940e06d9c225044c6706ba1c104dc13679f921504dc1b65048c662b4901604d92a20c39c854becad2364a1928118dd504dd01606d94123198d1a34d8ad206b90aa0d2a0d63649be23758df2276876e0c68135405c1b65048c66349940e3468d367278ad242a90ae0ed839645c92a23649c72375871a37c8c523d9a0828499bea6a080d603793f228e9a8e76ba151319c1b6706941106dc1ae4fb81b6382940d2a9c27e3d041b706d92f921ecc6621e41b706d901645c41b72a993e606b93ee3838e0a06d940a50383960eb9d4e35492a2485890675d938a0a280da1c6818e0d693ff6bf9f752a9c1ae4fb81b64ff87262a992a14ffc1b606b93ee4ff8aa70e58aa54ffd01645c81ae4fb92a23838e0a502940e79f89b648594024fd92fb1a992f94fdc28a69f501706d81ae4fb83b62a9ce0e50241b706b93ee3838e0a5029bfe50341af06b94122a9940a381a1cd06be12245c83b26138ad206d92a21a692162a9940a84891720ec90aa42b94022a5981a4fd9f920589df67898d9237580362e58d1a4f9938a405890624393fe06b8f6628b581b848817245c4aa784891720ec9c022ae9ad250393f22a9941279ca0da4fda02a50086961eb92fa30e8bf66064aa784891720ec8aba6b493f2700940e06d92a27ee9eca4f9940279c9ae62608aa633e93f64ffa0962198a663e16123848a1cf1a7940d848c1b64a8869a485a1221c6874e4f99b9e3a38e7a0a29f721a592f9872c3ba1e56123848800a50461231a69216074869e503a1222ae83ba2be8af676489da27889e64fc869603792fa5e8811e7bfcbf657e5ecb0ee9acd06dc3921d69a560df83a2502869a48590aa42b9eca50086962a592fa06d9efe05891717bfd0ae42a875a7b283921a592fa0e8940a5008a961e59a560a1869a48581d27d2892a4fd818217941b70a190aa42b81a274d917206d9efe7d25ecb0e4824a7b261c72919cdd870ce124fb61032e4a1014c0cb664c061bf0c98daa1d986f5003cbc631385720034ffb6d98ece6c08b0a3fe61bb12b8c3186dd96a645856e5c4597f65f984a11496a565fc3ea11796a539bce6e107564f65f880659361b320198b9813c42a641a04d86bd7aa5f384fa5da60c72e18cad2b7c92260d4a5f3a48f763a38ade1f7819a29788cd4a6d46238194654a3d3d616a91b94a2d112404ce0a440472b404934e4c285b24634723826872a4a687224a2472b1c7872a4a342a70a99ac1826c72682653938298a9104ec13a0c381bd4e1c4320b99bd54e0cb1a83146d34e492921ce938518fc6d215a863e4e05aeb0c686e26ba61ab3499c19869c0de6f65e5f8699e62797993d869d87262784f66165a7f0368a1269f9b9d868c0261856027364a025867c49a30c44d3015832a134619b1d58d622808a7e37d47bf1eb87bd353cb5630b886234486123535cfb0da9cf9301c48a65042e30178b62201899a1ed982230142070bd82e2280407b0ba807a12a820680461971568cd1275c7de28989d63909c6d864cd922b4830e0e59be227689e22798df20509ab5863c38e3ef9f91862cc7e4d961873518e6179bc7de79b61831d683920c3837a0d1824b09e82491b5cd8e1c186d5578d5e22d5617b2aea17985fcaba28fa17b0e58af585dc3966f8413704d8a91855c75e7425f23367831a7c860470c388ad7c8c8ae713507b2b4907963dccaa7d54edb3648ad26b88dfa27b8d6263d876d38dce363b65ac728f8d523624aaf) (ReplayFast.packedGroup 6 0x5ba841641a86b605955eb1af90eb43a90f142dd0ea44080fa57aa17e42d55eb405910143ad10243a928b03e9f3642f50eb43a90ca383911143ac0fa6fc90bd437cdaa1e9898a0c69de51afcdaa57a40fb03e86be440502b33e90dd3b6c17632c46bf40a86be41290f11afd02a3b6834a1af8b420128b3600f90f21ea9c920028ce6073909a10d87865b0502b1af80fa2d28b262ae83ba2729d9280d90ea40a8d3e4a2982940ac6be0ee8aba764902a4a2c6964348bf641d502b1af80fa3b683ba2ae9d9280d834a436804a00f9f5206f96d2064819a40a50eb2ae83ba2be9d9233d905a37388a658e896d416d0e633e9111412ce064444f871058596635437f1d6837d3d7d96665285066194edb41586be70f89fe1d69eea37f4d232ae9d910aaca4a0aa4b134408e1243c46bf43280fa1af87a62d08b363398eda4a24a6709f9fd9272ca2a7d749170c2828a75b48875fc96ca5f940fb1a780fa43242a324282a1041c28a27240fb03e810641141673548165041de7e04142a32aa89821eb8a0a2998f5e3e1888636e899d041d0f20a88d2238386be041905a293877226287a235482aa82141070a88d2238387260c281062c48e860a19f59041d0da241891624790d204190392c4c7a22628a4e0aa8d521dc86be1e7a0862c490e9348c0fa41142a338380fa794904a0a89f5903ecd2238380fa7949111348c0fa85f90f1273c79e4398d2244440fb41595fa38390da43c81223a38e7a3a2830a3638ada28f9c2a5c9886603e89cd5c9d03a57b90d66a390d1273c9ce26d91a95b5c90e5c955fb708911157bc28a71b55eb2ae831a78853ff0e383454dfc3ba4b84fc35f19b25336ca7e2804cd73118b763219b1a5df4ae73f08ae52c2ccd62c28cd94ddcab62bb53736d89c2d4dbcb6220190854d9c36a476535b2288a35268c17232e42d328282d2268535718b8d894d2d5ea57b86ca57c533f18b9cba103533b584844a60f5303364a0ed4beca922249d614b8caba7ee48131eb8811409c1b2722491b064891a1f7828a4099c6d4a1ca3a3e252832788df10efcab20ef527f314a07240851f385e89da4be51ef0da81c51fddb8a1fd515f12398b5455db1a0f250832a69af9203c80e3dc42c30199301059c03e01482c205943af354919a7838df506dc3ae1a7934e1aa915647b933a28f90824b89d4e70aa17a24191f206d928245780da06393fe781521763a96f615b993d47ed9064859b9147bd1ee0eb869e5b5934d47dcbde23b8ce547bdc220eb515b1949905025c0961f2515719e83ad401ca1e3cdc2923cd4f0f0e487953b4cee23c39e0519dc42a6418be637f43af19d900619d83ae786460710a99063579ae10ebddf62b4a06a4ce83ae72182fe4dd860642092e204da1864a04677181908219d877279f86b919dc3ae42092e24d39e7e2ae8f8a7648afa8588ed219d9e7204791f245595f919ddace4d98aba76493563b48afa79f9dce4b891f24d680e61eb969e088811d0ebc6760eb83ba4d343af19d860642087720eb86b919dc67647b915a438900547bd79a4d383aa47d8e0647b515b47e937e0ea934d422c92a77846774dd867642086060b186ba1e2800a38187aa0e4928519dc2c642086061ae87921e292e287283b20e4936e4cf915a49f8a260a48d463cd933a39c8f063b8460719b93764d38e1242290824b88676181936a4dc91f24d286521da9c1a80985e24a0862e3fc80d66f657bb7778781181c60636797de713508b422866e4d342d36fd82d14dec1c65bd5373728908b4de8e0a4dd50831a990824dd86964d38e0a4de50834dc8ab65f09c723648d5e37e8dd63149082422a0826c753734da97c24dc9d061a597ba4d353731a99bfe4db937238297e96ffc6a66ff937e5fa5bff38397eb1a5934d5b5d6d64de57c31a586a65f086724d3937638297ea1db937a6c0cdaa7069c4e18897dd275cada27557eb382a17a27692fa4de57df0c69f315f2c3b674657c31a99007401934d5eece124dd4fbb1e08fba60d579b3838e0a4db537f4dc8e124df57272a68ae5401d3763849369400dd9e0714e3b4ea93ca3848e0e4f59dba4f64d032289b0d323cb8e76642570958c8e13d85026ff8c7a13a9b265fd97ce1249b2133fca02198a03933acbc2300979a6c0489702388967584bfb0f481260288e1d1eec99a2dc82463fa8c7e1ee4b0f1148b0d095cc8e13d85026ff8c7a6c997ce12482552c3cbc22018b725fa83cd095cc7a6ff9b26323850213d97ce2dc84ea6cc9b465ff980a18a972a01b861a5f88cea09587fa35a97dd095cd6a33a806e2668b722c38cfe201900657c8e3a08782560b1811d2c3c06e2dc90865f78f4a2c38fd62fe4c8f6ff84ea5d98c8e1fe90025ee97b214397aa1248d0218a9725340c06e340508701b9085400dbfe5d984ea6c8849276f4c8f6ff976676f84926ff976613a8c8e6cc97c1323dbfe5d9862a32395ea6ff976613a9b225ee88060199dbe5c98d036c897ba2dc9b465f2899a)))) (q (q (q (ReplayFast.packedGroup 6 0x53a954611e9789227dcd653445bf534806200a955a2da845e7868eae3938eb23e785be55b8bb622745bf20280ee02880a653a8213551847a6dc8bb2300402b534806275b84ea1159e1a3a78eb23a89b663e78eea084956e078802a55e88ce171954615895665f195722da80f7202987500ad4d2084956e07880621159e1a3a88eea3ac8f9e3ab8f823939d6e13a94ca25f802a55c880a03d8c0a38485cd00ad4d2084956e07880621159e1a3ab8e4e2618bca16f9d460f7802a55180a603b87fa2009b7a55a45bf534821255b80621159e1a3ab8f4a75b898627a89da55d93b255a8b8e02387d20609f7d084d4d201884567868ea23ba8ba2735957224e821253a81d625d85be551497775b84ea15585c5084cba224e87fa0a388e2084897524ed4d22e89cd624e4ba353484560189e1a3ab8e4e73294ea0a381fe2e88bba7a2893b55c94d224e95792eedd6e13a8e292e8c4560189e1a3ab8e4e73294ea3ac8f9e2da8bb924dcbc2300428f5348ba224d957273594d22e8893655c8b6a556828e01884567868eb23e78eae3939cca2ee94e9084c2125474bbb3008bc22ed95466be957924dd55a01884567868eae3938e9e6d9893673294ea2ee957a23395462efc48a4514bbb11580627868eae3939cca53a828e3d28eaa3c89d6e13a8bca2388bba55180a603b81d2547833a5428bbe3089af638ac87e228928a55a4c2375b84ea26389863088c2620b956a421957e34f8db6558877e1c54bbf01884567868eae3d28bbe20b956a4219bbe55f4bbf11593112eec48a5e249371fe955a0a380621159e1a3ac8e3e3ab8e4e75b84ea24d81d207580de53a9cc255a8b822ee957624e957a2f288e26bd887e3228c42339493b01884567868ea23ba8e9e6d99d6e13a89392eec0621159e1a3a88eea3a79b6675b84ea229896e238957a24ec8ce38c95465f1956524dd55a24d957a2f2893a70486a6816493b75b83ea14f45bf75b84ea1229afa45694ea559855e16f493701884567868ea23ba8e9e6d99d6e13a88ce551848a2f585c61599b7253a48cf15698a90a3ca6a2768aed03dc1e211580622da880a7328c02302893603b80f624e8bb62ef8bba28988660a38e2a3dc88cd2e8d4d27a09df210e84ae11e95725518bc20189e1a3ac8f9e2da8a6a2768aee227ca7e263898629a8c022ff9bca1fe8806359957e55a8ba27768d3e2278dd57a0ca6a27687922bd5df377c85ed786dd6e13a83ed783cbca7515df329a89da77c5cd72619cd5083c20e547592f201992d779ca7e27ba00975bdd6e7779d6e76f9de577ccaf608f8aed779c5ea75b5ddf1e4951d76fc2265475db30bb951d75bd55a558850606d5d47263898a2e19df174acc523395cfb08f951d739ca7e81d5cd71fe8806202956a82c956d732c0a207580ed730c9860239b7a34087fa55b81e203d5cbb086951d728d50a723c33a5475c8b01d898a264812a82f5af725b9af655b5c6771995421409535719c51213e957524cc1da220893158bcbc6615a0e633455eb2ed8062117880a57a46a324b9469196c36a1e3865a08386a2725876e4d889ee36a9cfa235831a58b465b083836a1a89c96818878e083865a17b468b00f804a06e465b73e86a2237865a0da820e1a8878e2ba868a0f15c332829c8d196c6561968cd9707c13e8285bff27d8dee23c5adf38294791a8c20e0da878e6b783c61a895d96b7dcfa1e3820e0da8aba17b8aee2769ade23a8dea2a4831a819545b04aa0a1511d4461eb94596fdc4ae17b4f7f818876d1b8c3ca43e9a011b7c6e21b749334ec88023998f7e24c5b8b3d99db95aac8065aa5b27432909a16a90396c6c8061ed5afb04a81fe23880c207059c72d78bb638b9d2a3004d0701b8d05197c9fe19746d31c886d1459c5664595933078a13964bc0667f053ef01a9f794a2c0724a2504b2aa90494d9c13e4d9508b2de93ed3c3ca9a4224aaf1d28f0d28aca2a2ab53b32dc93b1635c2327e14047012804543ac4f643a4e231498e21612cc5270b57eb07c9db15f9c4b685950872de90855f1c48a73057c314b9f3d131c53a131414b052a07d31cc14a31c579b73580f95c9db722cb9b2d5bacaa27e356d32899c1d407c38e40740470119ce50cbc32e7ea56cb2a89d4509fc27e7e756c30bb84b938cc77a38c563b2da806a57adec20fb528b2e09eaa0f251732498c8943ecb7669350eb152812664b50db43690ea61e844e63150eb111843e67150db64c98f2116984942dc90e46950b37be9255428cb765df504b244917140ac13610593313b6dc6227f9c3106cc74a06c9eb10d5c19a1cc83551afd02a43e41672d08b263b640fb05980fa4a2904903ed0f21af80f9424c9e26b840fb03e90bd413c39271949b326b863626c416742d80fa05995ea4134edb3b69cc9059d0ea1af816644090ea03e9c0242c416703e90be09b90ea03e81661af90a1059c16603e95ea424416700f8b3610d804a42d81ce1cb877244090ea28f80fa436819a57a876e) (ReplayFast.packedGroup 6 0x52c8e0e515556314d85e50c9cdaa0c954eb2ae83962be43270c9876675e94ea6a4555f05286dd3d7cf5e55884fa5575563558989555ec696131557708a977155cc0a62f09e9155bd65a13e964155acb6235a8e29559d6de61c854a6164b0765c85665bb4b032c08b0633455633d784f261e555f65984ee669555b54d955a13e85065ea555b5da954713c976554dd7725ec84ee5f352531e887a623c80f940ac1b6406de5e406902a13c850e61b502b6208502614501b7979e621449951377c4a26cc460f1838ddd3bfdbae7fe8dd5345caa270c4c374029c5e3754adb01c8ac32e083f929dcac23658d16374494f2b6a05521dc556636454752a8c35145c8665b2423b145874e1e585d208e451706d9e261d38516604854638884ea1d38a7677545471d3977615188765ed45471d385167919811145c4ea0959b067f5423b6fb8d5e09b9fd61d38daa813979208e97b614581b609598123148876151977521dc4fa5fc451709b874e40a97f21ba8dbe188981508edbee27d826e7f5874e5e49e266fc8c6a6ac851608e902a14797f2370981108ec5e678a894e21d8c3a254823a3bf9509145c5164948e22179980e604901a6bb8ba6605502b174800a40a93d93bfcefe111845257950934249be14a0d2826e4531b420931934ac51a29d48876f598e11bdc51a1bd46c7453892a4c546c322186c234a86c65eb551f7e991e14f8c69e1e185d24f8950b4c9800a84b53e3174878619b81364bb800a0e8933249c87425fc8dc214d98114abca8637a8901184c61233c529f38192fd1cdc5ae4bb472378984d91b4c7221b4929e1cd87424ab529f4f8929d53ac9ee78254d38209cce6c7413f04f81c1532cb6a1179a4d506cb1a67653af42793c94d4c3e24189671492d24a4f2534f2e4a19d4d1ca020dcc0be0dc525b3429b1d494cb921268c2d492d3aa38493d5446ca46214509f4ea8e0e4f64f83494924a2818a124964f736008dba6024f235a38dba5a14d2b1b097e12e8cba258c49af28c89ae34a8d8926bcb8e2e289ad3aac0260454e6f2d78c466134e2b02a8bc21558e6d2e8cba26454c2315b857e64743232e78321302c53e79781b52eed65a11499a92e8c45e60f4b7f2dd93ae322497f0bb811d25dc566171493b54595d226695bd24dcdba321489f54f845a56b485f37195cd0e1c44e0e140f3194939d00adc8e558802a54d8a8229f8986542885e03c870a1c0861a18b86fa55f8dc655d853a1f59346266956903cc85e227950a55880f2556802a54d8a8229f898624d84024d3850e1c195761f5956a186862e1be957e266941924dc936217d50a24e957603c955a558850e00a9536186955e18b957e06d802a217953524ed50a00a953626187d655a861a18b955e422957d227c89e5424937558802a54d84c63709575227c02a54d861a18b8696557957e03c955a558802a54d84c655d850e37181b6217c986422956a060809916fcdbe42243ff10081b50a3c98627a89da216885e228809903cc02a54d852e00a953603c9b4600a849254d40f355f9c8e00a953612480f26cc957103cd50a00a95361249b2255a899a03c94d2017898627a89da2fc880621693520a382c6131957618687ba557428f27a89da03c8bf221694d22619dbe44640f300a9536125862e55f862a54280f25989b222e7861a55a9576558955e371908903cc02a14b953500adca2547802a03c84aa08c821103cc02a0bb828e53a806a03c9572556845a01d821a7868e9e6d9838655184867c343872f09d810a3c06a03c957200a81f254782ee0a3955a1169e1a3ac8f9e01d9c8a75f83de1fe820e551428f00a81f212a82131e485ed083cb6a111893503cdc8e54280f200a84b6083956e2119db2047420f03c802a261909e55a84b675b83ea29e89ea241820e556853e08494ea23d81de46a899a55f8d7e7db997a55e421300a807603c84b676ca011083dd6e13a802a261909e55a80722e083fe3ab8f4a09480f208380ae2a08a6a01d98d60d1420f241956a29e89ea29a88f614d957622c88821ec87fa6bd40f372e802b084956e534820e53a81da028806200a87fa03c9b4a78640f303c94d229f89ee0a3402b75b821255b94d208394ea07680a203c84ea29f89ee00a956a2009a620a3c44255197c637d402b03c802a55684ae30e8d7e55f8b7e08394ea53480622e39c5a86e95462f284420fe9579083c02a556820e03c802a5569bf600a9de6556421300a955a77780f200a955a12b85ee00a9cfa55640f35349572735957253480621179e1a3ac8f9e2da821255b80f261d9579084c5be53480621179e1a3ac8f9e2da802a5569d6e07694ea14d9576806821103cd57216f81d253480621179e1a3ab8e4e00a955a0a39d6e2a0898a261899227a89f2276889e53a80a203c951e0b18bba1e483c625e838605e815a21695da6e3847a2ca9e11227d57216f81d2534845e0a38bba7a245bf53480621179e1a3ab8e4e00a955a16f957a22780ee02880a6)) (q (ReplayFast.packedGroup 6 0x2dd8bc63a78eae3ac8f9a3d28e4e38f93b263999a232387fa03b891233253ef0298b166899a1262881e201890a23ab8f4a39393b203b9a061fe8c8d2c5c8ce1568eba6d98ea23b985c607898964289a0d090c13a0358c0a09099a661c99ae66c98ea2f58b1613a93ee5bd8b8b6cf89326684b1701899a604c90a23ab8f4a39393b26688c8e1fe8b165bd80a207680ed090c13a3028b8a06d9e924fb8bbe0358c0a782848a453933209083b60ec932638393096cfd25204c8b8e0238c8e6e388627729a9626182420528ac14fbce8209b83f52e2c13a13a8b8a7cf8bbe122816e4534d73122914d2efc1e2075970d2e2cb8a2ef991d2e2c13a30284ea49483e205b9e8e60f991a64480622dd8cd60788dba74591a26488e0a2208b8a46e8d726439d9a2718df1155da2614298a104edb3e3408c0a155813a61c99a266c9b5e5bd98563ae9f5a77280864fb97496d7cc0a07f9dca7a6986e7e24ac30cf83322a448630f888627fe413b340813a6d79716689989e68080622b05b5f06d850a7d1413b302813207f9dca00780866d788b606f813a20fa17a25c5b5f06d8c0a7be9a266d78c421375efb14298a23119b5d04ec96a06f813a2ae83960d145570298d0230284ea155987256199b201886e23a79b6661598465bd85866679eae5f3455713a9f7a7be9f865c698a21559f120189b6e1b85f872338eba6d98ea23b990a225d96dd7deda2662788ce018965e1b85efb7be9f476288ccf3118bc6233855a3335efb13a8c0a01886e23a78ea26d98eea23395b66ef99f27ab98056efc77a15485c16cfdefa6ef81b66cf9e917bedbbe06d848a7a4df4660f5bbf13a9e927be9f3e13a8bd67de987266b99b23358dba6ef99b57decbd613a816e45381d65b79bbe7aa5e9313a9e921229f3d7bac33a5af5e937a4848a60f5e9313a8d0230280621b88ea23ba9e9263a954a7ba991d6cfdb3e3025f5f08a98016cfc1326ab9cbe5f19e9a1939b3d7d6c22a5f35f535f3833e1bb5f4763a850a6465f3f63a983e646991e5b990a27ccdb6e25d5f1307585c524dd9ae66c99b631189357aad7167aa8dba5c75efb13a8c0a45198ea60f991a552991e4288ea23ba9eeb38c9ec3642978e7abc1fe47b88d60cf83321b7853d7aad71a33597157a4cc0a7a3c1322c5d83a2c55e5f5f99e5d7a0cc6a798c51a72d5e5f211995a807811e35d82a5107cfce3f49b663cf841e00087b1608d82261d5e1b1239145082c0ae0825e1302d848e6565ccb2da8bc20838fce3f49b663a8841e0009a4d3d3e15e3d3936d33fc0662d99cca7a39875210ceb23e79875208c2e604588222108cfd656c07608899594a2c8824a25de777986a324a86a1782cad27138c3542dd0b64685df31508bc23008f9e1325b5f233a0e66d749770758975206cd7620656632e78532598420b0828115779df9a4685ddf2f69ab126acd7626a5db36d49ca24535b531dc85a285059df36a8dfa75d88d22788aed59ce05251752bb46ba08e51752936d99b51461c4ea061517b01da01117cc4ea17c51632ad9d8d450d17a039914144bd12e458818e066918544bd12e4ae81964a44fc729396c93becd52851967114fc53e7d18efa3f1536b52f9db24da463f66599de68c863e64e572f095972d76fc2566005db331f94892cfcb222cf5d834998c7e48f5d7b5198c7e5125d6f1699325751c56a64f5cfb60185725ec415721a89467ab8155735d96a67a856a6455cc331380a62f185721078ccf8398ccd22fca8e37c47bb01b87b9203ce0a52f441b810880e22f429b106829a1915cbb30e99a9728c5aa4bb5c8f03780e2475535b023935906bca9a06b5c6b4a394616d7cbc68654feb01b8fe928bd25228b5b1b2d798e524cc06624c54cb2d99b19197c9f21974daf01894c9184cdae184536708093654ecc0664ec4f1f0308f1d340c08e3404d9b0568d9957dc7fa57d597f01a9b5d48dc55648d4feb2de8fe9245c91224558332da98314fcc0d665f4db336c93f1716c8ba162962d70dce0a46f5c331e887a605a4c671958c656f8ca323625b7b38391bd578c8625785b73248a11d6d2d48a38394916bec77255f94a523dc8f603e5af76d88cb13eec9223ee59db05d81b565ec87225b4ca72509c69326cca632659533469f69649ce0e46c580b49f90915cad72a5fd899a60258ab369a129620dae23259c8161ed6f670d993d61bc7666a4585b08a8851614c63640ac53e40a481f24b8fb91fdc81e1fd584f41c8c09605dc3a76d58133d981c5603c26e04d57f36fa8a7e52a57b72918d893a6d7b64b5494f219819a3a689d275c43570d5894e3a257e338392655edce0e4b74dcb383943d0b2cab676e8d923499ac637286a670541e70b281e55ebd9be12e579310f98955ddc416649576786294b12cecb3a2d18ce55b2cd5259cd08e58556437eb8971579ca6e2a18dd1342cd0a37447372b28caa763439f166873505ac90203e4157055816906cc39e06c4d573558a01573e10a86f557f) (ReplayFast.packedGroup 6 0x3004f4b12192ed3bcc8464fb9805083c05a0ca968a0888c0a01d855606d95b66288f4a64790a21fe884620c9a1e6819412083432b016832a08a822257c432b0168c0a0ca8e2b06d9dca01d8aaf584850a5a1432b01684ea05e832a62796123118aae5b78ef26268b5e5d5983e615923638a8eba3828fda38b575702d84864ecc10e0bb97713bcc566784884660f962e22d896a79f84b60474aaf0ca805a584953e3028f4a2ab983d1b8cfa23bc432b13a805a0ca93b261b981a6d797166469a1a615956a60c8eba6009a2a1fe8ea20cea14a5d586e16d7d81a6cb8cca28a581b15685665b94a2b0f290fa01a997e6068832773897a28a833a6b35b2f2ed8bc6645586f30284ea4ec817a61b968602d84860439b130bb980161bc1320f88b7613a986e0f290fa01a9b1215995d65c296be02d88321e7826a7735b134bb848665fd5de0ce95f161bcc463a78eb23e68f9e5cd85665c48bb661d87fa6c4896d5cdd2ee3328bb612196814eccd024ec973661b971668098e7615965e0f2586f1568bc63408cca0f290fa606d7560ce97f55cdd632211978e4fbc4b60bb9cf14eccd02784967a0f28ea23ba8e325f196750cac05a30283e233f832a5a193b26468aaf15680ae05e81320f891da070909a23580561989ea22ab875a2ae8e394ecc0ae13a8c0a04ca0a278481c268688d62da86622ab8aba0d0897a5d887fa20c806a61d9ebe1b8432b0168c0a0f88cfe3d28b7605e84ea0ca8aba0d0897a1fe93ee4ec855a4bb869638e53b364593b255dd876504debe0f253ef34088465d596321b8936f2f1855a332432b30283e233f8f4a05e81320ca936e4ec855a4bb84ba47680ae07088d61988aad4ecd90e58c883228dca3675f536f3118c0a0f88cfe13a81320f28e9e3e69b9658c91da0c3832614f432b311817a13a8d020ca83ca3a78f9a6e5963221190a302b8fd76f781113d2c13282880c207088d61988aae29c983a3b0cdf22f984352abc30e0f8853e0d18aae1b79b260924cff72294d5332cc466068e9d0cad67a64391da21180ae1569d7e4268262756405b0168cca21f987266b99b2311832a13a95863074cd706081b5332ccca54f8c0a0168ccf0608bb1332c05a06081b631bc50a56c8c1f3028bb304c8b172b386ed05ac7a205a49972c79a92138432b2dd973642842430fe991904ec1321bb40f72dd98e5016cc0a04e80f606d805a4948242669987266b99b266a880a0188b7661d8fd23f58f3e39393b2668808e77281d255c80ee7a480a20ca96f5090d2521558242627989a6258c462d78bb620298763f38fd26d98f9a3cf88ce4ec9e92624808e0ca96de15988ba334432b0f883f66cb8e82030832a31b864e19486f1090c0621429a0e686880a2da8241016cc0a016987266c9f5a66b8b7601899aa772808e6688806090d41261d405b06d8c0a1558242626805a5b788de624808e55d9dc9016d89e6268b5e07f9dca782805a021808e5cc989220198763f38fd26d98f3e233936e1ed9e9262989965c99b2e3a0868e803424306d8c0a1429a1a09097162379a020239f5e77248df2018cfd090cb6a14281fe77280860239762680880665f987503dc13a30284ea307824203d9a266849a1e6288b7642881e220280623ab8eb274595723938f9e1de991e03b8c0267c809e210cbb2194843503dc4ea2c588de03d989e626983e6258b5e20298766718f9e3bc8e3233240f713a80f66839a1a2028b6a2108dad03dc4ea2dd8cd64288eb23a88f9e3ba8e3203d8ccb13a813205b8cca82840f764580f66444ccb33381e2679836a5fe424304e84ea30780d6302824210484ba05b914e0758cca689971a62895b660190a27ab8ea267c8eea6ef4ccb15692ed307d87266b99b266a8b7633590a236e8eb266d8f9e61d87fa201a14a668424313a813a09088de687971a6288dae02881d60188eae6018e4e08a80ee1fe880605e833a25e9a063079dcd237c8de627971668689766db8dad237cc46237989a5b78bb615989766068ee5237cb764288eb23a88f9e3ba89765c49eaa61d87fa201a14a5c24243302813207f824264795b6030813e06e88d660186632b0986e62a424313a813a19882426868b6a2ed8dae3ac8f9e61d9bca1fe880668aa14a680466307f8c0a04c983e03081ba5dc953e3029eae0e58392623856238e424313a8c0a4288ea23ba8e32090954a7b0424305e84ea4288ea23ba8e323ac8f9e3a78f9a3358b7607f8c0a04c83e2030813e06e88de0908cce332879e0159d362648ec220a9bd6280866210d4ec3852897a0e58f71333cdb61739b7a38291ae85f91b9332c1fe30280c204f88b604c81ba0358cce33285aa2c24ccf07f80c204f88de1fe885a61d89da5ff9eae67a4ccb25e86960e59d32510424376c84261d4930904ecc0a04c813a0908cca33395867d44ccf04e824233281b602985562338ec23938cce683989e078806203b87fa2008c8e6804ccb02984ea4fb99a661c99ae66c80624288c46))) (q (q (ReplayFast.packedGroup 6 0xae83f27a4843e54f8c1d0fcc00201680f60ae843a302817202d807604c83e204381162928a5603e80566a88262264824f0a7824e182a0390aec0d613a843a3028e2a086977210f82ba62d9e910aec45a1429a1903dc2ba0168c0a00080060838aae11597c613a953e2b397720cc80f50aec05a1558c0a00080060838aae11597c610e8bd613a97265b7989e09a977208a989624c9b3e624426b13a9dca007a00610c405b06d818206d800210e805a09a989e0ae983e130989a3fd98920fc96de123853e62543f301d81f202b93b10aec1b6016826a628953e01d800210e8c0a02d838662582ba5b788ba07783f208697710aec0b601d813207c939e043a0a26f1a156139426b000843a302845a10f826a0ae96e6645991a3fd990e123991214fc1de220816e468448f088995a21180ba0479e7e0ba82ee25a9fd224042bb302800209a845a01d843a02d82ba6879712227838668288ba077816e0fcc1166a591a50e1c0b601d822220842bb000843a62d426b01d843a04c81f202b810e09a82ee85b426b4e7a0a21949d09016c00201698a21159689016c002001820e2f5843a451805a09a953e627989658496de24c98921978b8e323881a30b426b10e914611595d659f856607788ba5f196761de8b0a1b885c9083c20e5848462626420f11684565a0405b000800610e805a083953e62796125b78c4611881d6159989a3408bd6197a1625f198926238b721de85ca3b98eea3e68fda2c28c8622d8dba1fd98a635d9bb9083c002001843a11684565a097c6070e00672f405b000800610e8c0a04c81fe828939e0309146070842e0ae889e2358b2e139875e1989a59001d33a115843e58c400330281320168002561965a00184ea2c5819f01d8c0a772809308697cd001c002016965a06d8006669818266b99b2311987206796f671698ea02499aa3fd848e66888824c5409366b99b22dd8bb615799a20248fd26f2987666d87fa852409366b8b763a88fda43e893601a80925d2419f01d8b7607c88426688ff628a99aa1fe99c661d8dba3f499b63a8809243e806a5d240070168002596807666b99b23119872088819e00196f608399aa09a80b663a858a58b9cca22d87fa25b426b2dd9dae3f599a21fe9575083cd0278499a263998e9067cb7621f88a232291566684007016800259680ae088807666b99b261c8b7676b99a20f28eb23e790a21fe884661d99a9000cc0a0008006083953e067420f0018c0a000850a56c819f13a8bb103dda927ff400733580030168c0a00084ea38a8aae08697721429801000c20e0168c0a06d8002627961205b80766288c46625813200196de07788ba71691a2469983e2209a9602d9c7662440076258386158988e4d99771000c20e016800606780026899a125c680f6086980503dc1de45391a22209a063fd9a1e5b684866474003016820e00181b605b819e0fc8002683991a5c58bc60778fe1000d81a311853e03d8ff66cb8cca43e800201a8c6e1718eee3b98ebe3e6984633488ba5b940f731180f609a85536439c5a5c2453f2dd981a644970e2f180aa33283ca43e99fa01a8ff619943f30678c0a0fc9a0e5c5856628d43f301d813249483e22dd853e3fd855233f85665c483f22ed8c463ac8ea238f8f9e3ba8e2e61d8bfe38291721734cff0f88132494807628d855131bc1de7ba96cd28dd3ba45a891224993c26a593b5154c0b6682970e2ed856633290fa01a84865d68262043453f457853e15485665c4855e5c245535cd916a0f281de5c2453f68299fa5c38bb60f28566332419f01d8c0a04c83e207c8cfe0679a26684853e64788426818ff66878a2a1fe9cca15499f24d9980528ac1f201d8a35210c8824a291a21fe892e75f9e7e522453f684a0a253a8486210419f01d8c0a07c8132067853e3fd8c6e28a9a1a6469cca1fe8a3531bc55a158990a4d9978d28acb763fd9b2e07c813233290fa000806a199838747683864ee466768299125d69afe0248d6a685453f14f9a020f28ea23ba8e3267b9366600453f03d826a64399fa15691da0e1d4ea28a426b0f288824db9911067d2523d28562302813207ca0a20f8807674d9e1a02b80566a881b60678bb609a93661999ba20d09c6214f426b01d9d0a09281125d487fa58e419f67a93665ff4007083805a59f96865a2826a575856607788ba1718eee3b99b1639490fa0008006067426b016826a07d95f109ac05a083967e5a1968a0e1963206d92523029e8e5a0855e59e813282880c20f8817a015826a59d9ea21de85620e493a909ac0c20f886661949ba210d826a7964a2b45a892a4f248431b1914e75b92ed157c7fe4a243872dd8bc61568cca0fc420f0838c0a04c838613a855e54f8b15157c4ea31b4387335820d03dc0f63f78fe66d99b160f290fa64380020cac55a611420f016832a68998a2155968a2dd8076088820e5c68ef2687855e64783863ae8ea228a455f02d9dae68183ca3ac8f9e3d2855e67c8fd61fe8842) (ReplayFast.packedGroup 6 0xfcc62a0fc9749168c1826cc43f32dc806e18b861a66d83f266642f332989de7c2401300480020bc869e000801205c82f22b385a20ee8f8a278862a22f8345168c5a2022818206d933e17085b284d45a31a582f305c85ae1a982f216885cb0ed9e71168c5a216bc1821ca45a3172818206d846e12782f279f979a6a385a22b383da1fd9d1a2bd88a216b86622e9918e510923251980de3c847f70608ace0e583321019ce6022846e5e683da16b9eee2bb86724be8daa1db42f305c82f1168c4a230e9a8e18b8dce16846bb26d9b351a3ce12203460b27b8ac1168c66607085a249245cf1a3876d16bc9de2788bee77f44cb26d80990e7d18e70d91b90bcc3d617081c216a924909fc27e0264273026882e6bc4013000801209c82f2088925207c821a02283da05b814e4079d1a06d840e2c78ba637384ca1a784de0e744cb1ae9db629c8a8e7c942f3004849e000427309c8012000849e0f5808a82282f2155869e132455779f928604744cb02282e670f839d0bcc4ca79f82f23548a4e4d544cb804805a85092ed0e7d7ea01682df4f593ca38193d909cc0120009b5605b80120009b561488b923fd84a602283da05682720e7907a3738ad27d59c0a18d8c3a29f8346212a1020b780b2043439f12983da0e7869e4948b9212983da30e8c2e21292862cb8bce170a1827b38df21c68a722a191da76789b201693c24f1929628593c90e7d2520e79db63548a7e27182a7045811e29382a50e7cc3a2129e160bce13617085ba0704273656884600f80ba02b80b2047805a79f827225a890221c8a6e29e8a862a2834670283aa0bc8d564e940130008012173808a05b860a1039b222c78ba618a827e05b81b6053839e0ec84de76f439f373816e06d839e1aa84ca1d785ae155475f3738f7251944cb373816e06d822a0ed88561b885ae132a0d11b8d30a519923251080e63c8439f05b81b605386ba2ae83b62bea0aa07f84e2016839e4ea46bb84d85ae07046674cc930a382932d182c5ca1a5860914fc53e4f6460b11b816e06d860a101862e1a9862a1f3866275e94626868d6a68a466316697fe57c98025fd8b0e5e3460b05b81b60ed86a6070859a4e945cf004800205b8ddd098cc4671641c34a6945d004c1c2000826200480be5a0844e58c40bf118844a645401300081c2098843a02283da2e49b3205685ce1e79b3a0269b0e20d898600589b66bca10230b85c274d9bea1698a8677480be2ef8a3600440bf02f81bd173c5ce59e862e18a861a17fcf225a395de4229669173c44a646990e0198b7218b862a18699225ce99020fcc99a36e8ffd098c08a822826201692ee022a08a098805a12883f245a45cb18b8dcd0fcc05a1a593aa16d83f207596ee5c69cc25b9453f38e93ca1ab8e064f5426314f826218b8dce4cc8f7213293260ee930a3829ac64cb44cb4cc8e0e84b930a1e291990fcd6465a1968a5a096320fc85722d78c4a2ed84ca38f8f9e38b8e0a2ff45c346f91ae38191b9157c1e25fe453f0f68b92128862e18a827e37387ce14f869e84b8c3a4a19325155cdce3dc972a4c8453f373853e41d93324c28e0a4cb86aa76d91e22719fa514fd5de3c8968e59e899a4c8448f0da83c510cd5ba569899a5444263022812a09843f3591968a58c85421708eee3b98ebe003cece00342631008185093c8ce1569b59070c262000808a822824e016862e37381c20fc916a01681d63c893d90fcd5d61189711070c002022826210e862e093a08a0f68bd62e48c7618a87ce09f861a0fc93d2070440b07595f1070cdce10e81c216e877a46a99e2194819e1ae9e7e10291c238491b5102ce0a64941c337381c2194819e1ae82c679f840a075997e59e8f225a38fea59a440b465919238191890fcd7165c296be5c796fe0aecdba422424f10e808a0f6812a061862e3c78dce093826a102866e6948b2e2cd9ecd093c5ba1de824e46f426b46385a68504263000808a822846e098805a4bb426304a80c218b8f1e3739332093877a4c2816a1e5424f67d8dba67b41bb7289309067cbd636189a905ac39206e4093463944a518892a753945d016cb06153854a5c64003302805a0009586333400305a805a024805a09a99a605a819e13a99ae66c8c4661c800209398ea13099aa3fd99a201c88822df424f05a8076302813209a92520169586000843a0f880b604381160159aa22928262093426b05a805a000843a09a98ea13099aa65680ae123426b016816a561800210e838505ac26a05c800201698720ae84ea09a8c0a596844263a845e66a97c610e8bd645183f2224816a56181325f38ac226588610aeccd609ac05a66c8c0a61c8002596844263a845e66a843a2f591465bd99ae0ae84ea09a97ce08a8b8a669426b10e8bd65f182690aec1b605b805a61c800211098ea11799aa10e97c645183f20ae97cd0fcd6f666c99a607688ba23191a50aec33a5d297c62f599ae34099a246680f730e9bba1fe85fe66d405b000805a13a80f6)) (q (ReplayFast.packedGroup 5 0x349dc10e7dc6a0e78fee25a432706081b6170859e0b7426b0c9866606ec6a674e9c0206e9b5209a41bb06e914d199c326199869e1a9967242788221658819199c3261a9869e4ae909e20885a6136466351f8e0e51d44db46b9b7a46343270c98001100c4ea13643270c9866202284021999ae605b840e1d7cb1a7b946670c986621008aba02283da84586660ee92863e285561e59d1a27689de2798dea1d5990625b88e22348a9215280d24269aa1100e136100816e06d85960b746630c98c0a31a86621d7a04a199475f2ae83ba7ee984d199c6660e785ba16993a9198cc0a8128326100e13617085a60b7432723189361a5832610083b6836816e746809a06d822211b866218b875d100c3261a5839e71a896a1008fed0c9cc0a812893623186960e78c0a31a9e7e2ae984e71a826e0c6832604d88b61c6896a16a92be48c828a3519e063a38e7a3c29d3e755496b4ea8e0a4f648b775d88b677749371a581c1231c4a21a581c22ae8c0a04c8c6a2f29ab2613a05e0c69a6e22d8dee418863a0ce9d1a2bd89da75048b736a99de76a9d75227cb926df48777b78fee16c92e5218dd366ad481f1489b051fdc33e1fd481b05b81b51fde0a62b047cf5ff844e5e345cf3999085152c54a5bb85425b9454b152887516bd5d61529645157c4027c0440b15795f104ecbbe59f81de575401310296cd000c7ce000801216b813a28f85ce35485a24d545cf1f3800200485ae173813b0f59a8e66b813a1fd9cb904ed9ae2ac882e10e813a66c47cf16b801200087ce1a79f5621f99ae66c83da2069db6354919a4d88da6368871a21885a218b817235499b63628dba2918a3252f946646f94b2207947d218cd66311843a30599aa2d78bb62ff8e6e3f48fda6c68c8213a9c5e64f84be50c8e0e50747cf16b801200083d666b87ce168882f1fd99a91f3c696203413b1298476596813a63a45af00080121f3882e75399ae16b862e6b145cf28fa17a7008d524669362173482f66b9f5620b484301f9f0d20bc69e76d919a1c6881a20b862e20dcd5266d8d8a36e8a4628c949252f946651f8fba52c482f2a183da2e489c670e9b3a2f499a220b88f224081fe25e482f25999a658a888252248234c293263839331206d0ca4448e0e43c47cf00480021f399aa66b83d61fddaee1fd480f0f581c3070868e52e8e0e531413b5619cc264f852204e47cf00480022e499ae0fcc62a0fc862e1f399a116bcd0216b47f718b99b516bd9a2) (ReplayFast.packedGroup 4 0x207809205b81b65d99d7a20dc7ae19843f319980f6000826a15783f266b466703d800209a855e0f5866666b481f6d29449199c81e64f84a24eb866605b817206d936a75e84be372831a42a8daa1be871a1898835199d3ae207993e354958613686662b3818206d84be227831a86f8daa0e79ca60639379227d432372941d199cd660248a464d540936ce8091157cc0a66b86666c19c4e05b9bf2405826e15793ae0e784da06396f670797ea63a84ba20b455f6c1818205b817a157990663a882f20893ae1058135157cd663099d86024c97a66899a602488826d240f709a80020f580f666b855e227882d157d9ae03d880e157993e0b788c61e297cd231d99e15a846e63a455f12899aa6bb99b61899dea15745a3110965903dd872302880e66b86666c184ea1a59dea6fb874e09b99062f6950a63a861e11084465d2965a66a80f620e99a1006c24600643f31688b920fc48b707696f5199cc0a31a984d09ac3d609a43270c9843e11398990c9d83e116991509ac00209a81720c9439f3a692bd0c9c39e0c99c0206086a61ca439f06083261a784da3fb93ad0c9c1720c9979a060817e6c18c0a0f6839e1a583ba0e88f8a1559d1a1e589de279862a725915a))))) (q (ReplayFast.packedGroup 1 0x3d869e000826a03d855e0f58d5219983f266b8822359808a4d58a462938a321ae99a2024817206084da047840e34b965a1b880e21984093) (ReplayFast.packedGroup 0 0x930cc9aa61fd4003)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,31734194236),(1,5851894030295593),(2,66421438),(3,7017952859361398823),(4,5639275969274385),(5,129749),(6,3662869445675231742980),(10,55399466),(17,33999102603),(19,7223873141223953),(22,8385581942858287),(30,23795670665),(36,4512023838824437921),(37,14595962014357),(38,28507736741),(47,8174189823676937),(60,25679711887),(62,105667),(64,8177644760814215),(65,1126911498020117295633),(70,8775843361131652),(71,13766483845257),(72,19662509981209),(75,33612211339),(77,93238),(78,7328125829538321),(79,14179201261190),(80,4512023838823888015),(81,8811239545853579),(82,27702433451),(84,6837678436328070),(85,7297278595900561),(89,17347560965777),(90,6801667013809286),(103,8776948521717927),(104,3501489495608205956),(105,3735817411837107844),(106,4402949244878872597),(107,1750498179494460945),(108,14250884808337),(109,88108),(110,65389105),(112,33887994048),(113,27690344591),(114,211743),(121,2816470442843144),(129,16933228987033),(130,7367300248048260),(131,8174062588158505),(132,23800660624),(142,25953124414),(144,571397925437635027226861060),(146,13357122403989),(147,2001853407536631305),(149,22859012653),(151,8050397425685),(152,3912966606966287),(155,95927),(156,8213448012171941),(159,53578405),(160,3875789103709713),(163,15971291318920),(166,10915272581733895),(168,1154455513346898949663),(169,2301058581694792143492),(170,14458119876249),(171,1922197484753781599876),(172,93843),(174,8054826624533),(175,6838367111687812),(176,22279223282185),(178,34022474440),(180,1533938089839831048),(182,31854777994),(183,33887993902),(184,2111386003336866313),(185,11565176787588),(188,32002907853),(197,7189729393057837),(199,3501067695725551241),(200,8354456611933320),(201,8174203785208361),(202,10351839843208710),(203,15146520508043),(211,21918982287),(212,19662099985430),(213,1126785397235119832602),(214,19662099983374),(215,19661703626254),(220,13145724755594),(222,29712793759),(223,25946046094),(224,25950240927),(225,14459185745545),(230,25953123993),(231,17347423321118),(232,59081375),(233,8108099710054050),(235,8776950940794018),(239,30252827289),(242,20075359784997),(243,20217631100425),(245,129772),(251,20072003291652),(253,25009673871),(254,2003119425784651268),(255,44386860),(256,31455794733),(258,7329362780119569),(259,15691170269828),(262,293080321850639226738347076),(263,1705716888382521411653671),(265,24471752326),(266,30917873831),(267,30914203270),(268,8599512944781884),(269,30917873286),(291,4041993812634050703),(304,6203733590430247),(305,62214309),(306,33473792677),(307,25950509200),(308,1182384384219665763208324),(309,25009673866),(310,17347423313936),(311,31452124810),(312,16105367230090),(313,31455794826),(325,1948551218833166868),(335,17349310763566),(337,2291601656901175169174),(338,5992769762910767),(340,927117472357917156997160),(341,15487830401161),(355,1015689508846934176782),(360,3175323341894733349),(363,3067453281363320328),(367,8049455818261),(368,17350652928016),(370,59087505),(371,27297354648085),(380,13217940185133),(382,33213237383),(383,2254760448047789144072),(384,21043878585877),(385,34004881575),(386,33619285153),(387,33604335251),(388,33081648827),(389,16655125669522),(399,591072034259677209345714284),(406,25682068111),(407,30914203287),(408,17347425374273),(410,65621655),(413,25549164711),(418,26213949583),(419,33881649729),(424,14045642269201),(431,4547524318470662752),(432,13080635981883),(433,7189176131035688),(436,13219151821887),(437,5660923447027194394),(439,7755020111804075),(442,25550480554),(443,15146515781258),(445,8809174867991194),(451,4313690220284972174),(456,17417485244587),(458,13217269096497),(461,66427565),(468,50687647),(471,62769870),(490,21640823327),(492,11406618723912196),(493,11406619797654020),(494,2111524470667882517),(495,1071787896534285455880),(496,1848031001423823249929),(497,15696548434117),(498,14595962014340),(499,8174203248337449),(500,15696547383940),(501,62236869),(506,33885114060),(509,8812201619593377),(515,33347977408),(516,1549749397164411139404305),(518,74284),(519,17347426484300),(520,17347423326248),(521,4439754863674731657),(523,8881880746774567),(525,4547523479061432897),(526,8741766837915785),(528,5922472849383561),(533,15970888681608),(535,4403690527253647421),(536,3500504195612087428),(540,16386830994574),(541,6767241752500753),(542,16451657373322),(545,7614278053735561),(547,2256064555841002057),(549,4511354646806213776),(555,17211733940890),(557,3175535892848714249),(559,64609435),(560,12425591528131598),(562,6351137682297994766),(563,20218437193225),(566,4439965969909390998),(567,2003297341852884489),(573,14320815146638),(581,1425851497190273553),(582,5438644695569),(588,3912966614556169),(589,33887994025),(590,4403831274281687125),(595,2310277371435979390490),(602,33873261102),(605,5480285985354817033),(607,13766486204553),(615,11970670340647492),(616,33885083793),(617,7984500744212),(619,17144227412181),(621,127701),(622,16934710119574),(625,8848419869525154),(626,59091651),(627,33471395924),(629,1118156606040701152273),(645,3418735867608593),(651,4294759441364491396),(656,59089049),(661,31998188233),(662,17414266910380),(663,1356409523169436475604502),(665,64072388),(669,66447061),(681,64073941),(687,3419217028459528),(688,33609585825),(693,14252095660689),(694,3910212324706831),(695,24202297252425),(697,1750639675715887630),(704,25166253169710),(707,3842321375841801),(708,33344816705),(709,14458649925258),(718,62758051),(719,17349985278124),(726,17349448419500),(744,4185192348230111782),(750,4185542257601958439),(766,7009926146103710212),(769,31320526470),(771,213845),(773,4494115958587740834),(776,8385296055686671),(781,17415604361387),(782,33347178664),(783,8739490763428382),(793,2153160581729679666856),(796,53303467),(803,31326310597),(806,4367838968524921506),(809,16385488820934),(814,33885100204),(816,30254932128),(821,105004),(822,17281662946454),(826,1895035234288684559),(828,17212950832818),(832,61186757),(833,4371124198607381),(834,2338025501971564299426),(835,1178133293932367349105818),(837,23380213668425),(839,1016519721563463126084),(840,59085472),(842,15212554838701),(851,2162474519576435314850),(859,24202298038801),(860,16034090209296),(870,16317172783243),(875,20080191621641),(876,34018796731),(882,17342298096186),(883,66447596),(887,61167781),(889,7895069050839616),(896,33616919735),(903,7009925527627107332),(904,33885083301),(905,16933634019990),(909,5388629661773728772),(910,32002637870),(911,208749),(912,221977),(915,207625),(918,221969),(919,217873),(920,4155541796699674),(921,203589),(922,204565),(926,215833),(928,12530075127439),(929,1750392832935080982),(933,19731230259248),(936,201509),(937,31863166629),(938,7048439057683078),(941,5316783586016496644),(943,203559),(944,17211860799110),(946,215849),(947,199467),(948,4155541796699665),(950,31992922271),(952,10915271640109599),(957,48849579),(958,8883604780587152),(959,8916789433030282),(960,1913118077396995599),(961,211767),(962,215863),(963,3418182885061137),(964,161567),(968,8601222872594440),(970,208769),(972,1197059563351058759648418),(973,9857678891561489),(975,201541),(976,32805857940),(979,2111383731701033481),(980,26887659145),(981,215881),(982,217929),(983,7330466882428973),(984,213837),(985,8531072656442530),(986,211791),(989,217935),(991,8812474077639838),(992,17072550654041),(993,1626381770624710497321),(997,9575655502790161),(998,199535),(999,208745),(1000,208751),(1001,215929),(1005,28671616526916),(1007,41755271),(1008,16240656597037),(1009,17350790584473),(1010,17143019446473),(1019,13217237851665),(1020,8174891275718697),(1022,13689750181400079),(1024,4294759097229713034),(1025,9858297366852113),(1026,31858448555),(1027,12806295212199),(1028,33337178689),(1029,65369759),(1030,16241463478317),(1032,16455824414892),(1033,27824827537),(1034,31721608356),(1042,11689812091492881),(1043,50689695),(1046,17345813475957),(1047,17074301029569),(1052,61437099),(1055,17414535350916),(1056,1750498178957590033),(1057,22280832846357),(1059,17144229513944),(1060,34019590816),(1066,65371323),(1067,7085412149961353),(1068,7895338560037400),(1069,7262018776375824),(1078,4186670920545378345),(1079,53839547),(1080,66421409),(1082,20493046666767),(1094,8775229331048584),(1099,7261196034015247),(1104,1848031006371625574409),(1110,32128192679),(1112,66443489),(1113,7257891174375951),(1118,11565311008393),(1121,14038136850477),(1126,65395902),(1142,10877042234505),(1146,66450107),(1147,14181890072719),(1148,66437791),(1149,32139480719),(1150,17140188532903),(1151,7258430177813007),(1157,3176526907431739439),(1163,1750392831999753745),(1170,33344815150),(1172,62496963),(1174,4566456058538198178),(1183,16455818647724),(1184,8812476491190439),(1185,59085505),(1187,17061789073969),(1188,10382763206135824),(1191,4473985947746462760),(1192,2291115287666719),(1195,17276423732878),(1208,30249678496),(1216,17419374803144),(1219,2310277970189191241247),(1222,307503165943301340067285450257),(1229,7085755747341444),(1232,1163698193149439382459524),(1233,2272848033494591413898),(1234,6274522053375496),(1235,16042560676517),(1236,310080955790626680631388362378),(1237,17144228196517),(1238,28104034969),(1239,23800393865),(1240,64609467),(1242,8881882354735712),(1244,4547983161795631258),(1245,34016178384),(1247,59081403),(1248,33885114028),(1249,1996037798770669589126),(1250,13764334260870),(1252,4511847916963993754),(1255,24471752335),(1257,17350652952622),(1259,33881686062),(1272,13286660980776),(1276,4186670233060135433),(1277,1533409364335669777),(1279,15139665946769),(1280,1173121465285885465),(1282,8315629299851309),(1283,16241463476269),(1286,31870261420),(1297,2328115855856634202688),(1302,22455853199),(1322,16042699105430),(1330,11406963394220548),(1332,8917757425976482),(1338,59089055),(1346,8741143394734120),(1351,7048439728721929),(1355,4511354510035203152),(1357,6204153852360749),(1361,3068228986950933028),(1366,12117487992877),(1367,3970570573867480747),(1368,31856087184),(1369,3176526769992785444),(1370,4123793666625039),(1371,3176524833227033096),(1372,970258039749507813892),(1374,62227109),(1375,17345812677204),(1395,49109151),(1398,25682071696),(1400,586208347883935445650588826),(1401,66447563),(1402,2003299476452690441),(1403,19251259519505),(1405,5638856811778568),(1406,65373820),(1409,2199205067248520760457),(1413,17350387943628),(1415,14311925762056),(1418,14183645102673),(1421,1921456566119264700936),(1422,1895105603167078933),(1424,4295322534408691854),(1427,1921998196476869644842),(1431,151333),(1432,31856085641),(1435,31319215759),(1449,2143575159334322085929),(1450,2180467588098120782405),(1451,25816291471),(1456,4185544539602240153),(1458,17350790590668),(1460,4261573797884436),(1461,24202298039885),(1464,2001325298223685647),(1466,421703537169784013304662103108),(1483,8315215637666324),(1499,14321487269511),(1501,2253931361294928862761),(1503,10280714513697289),(1506,32122162831),(1508,3752770632618889767),(1509,4186670233081126953),(1510,31734471363),(1512,4476242225764061334),(1515,2338024902867904973960),(1517,17144231350473),(1518,1173121463805031438),(1520,61170341),(1521,61177511),(1522,59089041),(1527,33616656050),(1528,17337734693400),(1529,31329689737),(1530,41492105),(1532,31333396630),(1538,4565997008668678304),(1539,95798),(1540,2236369509552821444751),(1541,8777294815528098),(1544,11442562909900840),(1549,47270111824),(1550,31991879306),(1552,32126883471),(1554,17349448422060),(1556,16867993408661),(1557,20218434833935),(1558,3898195769643311752),(1565,12674015933009960),(1566,4293630996130062383),(1567,7434744929869),(1568,4566033020624657058),(1569,3912690523461669),(1570,15421268400265),(1578,33737496207),(1579,16317982808109),(1580,31316856454),(1589,12184992418948),(1591,24471752329),(1592,30914203273),(1597,34022464173),(1601,32125833383),(1611,3699591022661129),(1612,7046784136536585),(1616,16036109831814),(1620,66447035),(1622,16039733695110),(1629,4403828865601927213),(1630,2199403296000600252558),(1646,8212346883627145),(1647,34022733989),(1654,53813804),(1683,10280714513697284),(1685,25543392918),(1687,4566173758381447842),(1688,665327331016819347974),(1689,4566173758384342178),(1690,1097713684418779420888105),(1692,10915477798539807),(1693,12815647311419435),(1694,147225),(1695,33885100077),(1696,4261573797616648),(1697,32126883466),(1698,30255718605),(1699,59087561),(1700,62487739),(1701,16383207117454),(1702,27836912270),(1703,181077),(1704,13353362459780),(1706,2125489689979423114394),(1707,33733826186),(1709,21516594318),(1710,15489719176334),(1711,33479309472),(1712,8670227165942407),(1713,33484296417),(1714,10454097473553),(1715,59091616),(1716,3912691728257540),(1717,66450645),(1718,17209454072986),(1719,17069306581057),(1720,66448622),(1721,59088529),(1722,7755018634352811),(1724,59091664),(1725,4547982818198247578),(1726,17347428526145),(1728,66437819),(1729,62740651),(1730,27295045803),(1732,16238367791164),(1733,203557),(1735,66450676),(1736,26486067365),(1737,26222862385),(1738,34022742757),(1740,31317905573),(1741,28506688165),(1742,27432946341),(1744,34016174281),(1745,32929829029),(1747,199475),(1749,31317904009),(1752,16318114931866),(1753,199463),(1754,66444478),(1756,1750638918863966745),(1757,20493313791503),(1759,17074569463976),(1760,16455287541928),(1761,64087730),(1762,4566420392318436514),(1763,15696548432516),(1764,14871640494247),(1766,32125832838),(1767,19662107328025),(1769,17419644291804),(1770,8918857878706348),(1771,62223531),(1772,4564479745154684038),(1773,16317984118956),(1776,17074301029544),(1779,65629855),(1780,25146769567),(1782,4261783715721736),(1784,17144231350485),(1785,219935),(1786,65655527),(1787,64586427),(1788,65372859),(1789,31323153040),(1790,19662509981206),(1791,17001682408639),(1792,65389249),(1793,65634975),(1795,8777776389260450),(1796,16317849112744),(1797,16455825723560),(1798,66447585),(1799,11773486375055),(1800,129785),(1801,16455825725612),(1802,59093137),(1803,17349179200172),(1804,62490254),(1805,17336667243024),(1806,17279518606498),(1807,50675350),(1808,29175922847),(1809,66447547),(1810,3419217036325384),(1811,66443451),(1812,13287999749782),(1813,16999663878303),(1814,3912760448536079),(1815,33737496747),(1817,8318034482592301),(1819,19251257945105),(1820,66448574),(1822,33999107225),(1823,10281058111080964),(1824,17005177570466),(1825,32941097114),(1826,28362481289),(1827,3356599552448143881),(1828,66421431),(1829,16452047937679),(1830,48054431),(1831,66437845),(1834,13081841052814),(1835,34022742221),(1836,65663678),(1837,61429931),(1839,31320527015),(1840,7633643785737),(1841,3176385745946169873),(1842,1894048285298019877),(1843,8918925657080994),(1844,19662099985433),(1845,4186037189515180079),(1846,5851608950529577),(1847,8670227180917398),(1848,13353360106118),(1849,122067),(1850,66416287),(1851,10915272581729305),(1853,11565311005318),(1854,8385584358776359),(1855,14536653850295825),(1856,11758256690334734),(1857,66450110),(1858,49888921),(1859,24202299088921),(1860,38401764895),(1862,59089056),(1863,33479303328),(1864,34016174240),(1865,31863167139),(1866,32140283086),(1867,29167271566),(1868,8176264836053001),(1869,6836922120737924),(1870,65389201),(1873,3176519818316635687),(1874,17138985554577),(1875,65389264),(1876,16387099433670),(1877,19257708261896),(1879,66431689),(1880,4511354647745732740),(1881,8353081678959748),(1882,10254796761680),(1884,2310277371435572538382),(1885,64584891),(1887,7047339143139972),(1888,8880500969331224),(1890,8177644761287177),(1891,66443484),(1892,30256763552),(1893,14041896525444),(1895,4294759446736347274),(1896,2300806873320189403272),(1897,1172994738615584632676393),(1899,3772200457488108676),(1901,65663726),(1902,66450158),(1903,16240655497261),(1905,32125832847),(1906,14041903603844),(1907,28507738309),(1908,16383207118025),(1909,29577803436),(1910,16864779538629),(1912,1750639122602799633),(1913,14045654598225),(1914,50689714),(1915,49114778),(1916,501541105224551053938727),(1917,129780),(1918,62489271),(1919,8671741699261602),(1920,10066997341336081),(1921,19661164658193),(1923,16455825729186),(1924,31327604361),(1925,59093200),(1926,31316582025),(1927,15970888681481),(1928,33612203674),(1929,66421435),(1930,32123213450),(1931,4493798608825569936),(1932,30646816933),(1933,7047339142091398),(1934,1117092803933618056209),(1935,2310277371435979390486),(1936,49903282),(1937,121515),(1938,8738252460667415),(1939,8916789568812170),(1940,66422431),(1941,3419216088935441),(1943,8212417882431625),(1944,61432491),(1945,64600766),(1946,29577003156),(1947,520199608588817691063318),(1949,30251761809),(1950,13764334263945),(1951,115353),(1952,62743211),(1953,11759150178277902),(1954,8424486197076111),(1957,34022726317),(1958,48847019),(1959,29569924756),(1960,25543392915),(1961,34007760532),(1964,13081841319566),(1965,8847524773337796),(1966,27556658836),(1969,27686674057),(1970,59091649),(1972,917783781660550981291140),(1973,2338025255404732766882),(1974,44912805),(1976,3356741605425482884),(1979,16385888058530),(1980,55935647),(1981,7614145052117161),(1983,4184979315842372104),(1984,32126884011),(1985,17419374808232),(1989,12804953034917),(1990,32123213455),(1991,27425579143),(1992,34012240571),(1994,59085457),(1995,66450681),(1996,5282127601750515209),(1997,66422459),(1998,34012239035),(2000,3537026258733922351),(2002,1750639120719555601),(2003,14044990863981),(2005,66450156),(2008,13237654558633497),(2009,30256763537),(2010,64087739),(2011,17074570515112),(2012,9859944751049745),(2013,4902735617424890888),(2015,1996074744839839223940),(2016,4402421487757457456),(2024,6554755362216472),(2027,4295322396969738382),(2028,7048441742037636),(2029,16317976498853),(2030,15491460855456),(2031,8917963847602824),(2033,7261187830225472),(2035,4826937134428694),(2037,62489275),(2039,25953132704),(2040,8883537142196428),(2042,16796194261652),(2043,1182861996090245885993486),(2044,28494066265),(2045,21244223110),(2047,7755017959331482),(2048,33885100209),(2049,62487735),(2052,5921439236297348),(2053,49903274),(2055,17073757835401),(2056,33347719848),(2057,34022216360),(2059,33347162275),(2060,4475784486135107734),(2063,9857681307480598),(2064,2183831177381321289),(2067,17205418348711),(2070,17074301029576),(2071,30256766665),(2072,65658039),(2074,66421407),(2075,15489718126728),(2078,34016163473),(2080,8918513877615778),(2084,11971017158466116),(2087,7261744984531480),(2091,10103418794548232),(2093,17336668029489),(2094,8878989144768023),(2096,3098358543817736),(2097,17349179200204),(2098,33619013287),(2099,49903267),(2101,34016165024),(2102,59091601),(2103,19662508932622),(2104,2182315153505402393),(2106,11840168157720),(2109,65631907),(2110,16315023723140),(2111,16383207119502),(2113,53838523),(2114,25143891615),(2115,9575655502258702),(2116,10068167992557078),(2117,27425327760),(2118,19662099984910),(2119,1750639125022396953),(2123,17350638223912),(2124,8883536067401896),(2125,17350652940328),(2127,27687461007),(2129,17140329846928),(2130,32936923333),(2131,27431622800),(2136,31329723048),(2138,11565311006345),(2139,6203878411358757),(2140,13766481745545),(2142,59093151),(2143,65389215),(2144,26088916127),(2147,17412108402321),(2148,34016172191),(2150,14870032772758),(2152,16655125669509),(2153,2182315153502777873),(2154,66450145),(2156,1921997983236976035849),(2157,4185333223974271023),(2159,49108127),(2161,8777841881485974)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s26698,get4 s26698 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s26698 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x229925230584ba1ad807675f81823f28cb10dacd525b28fc65858a4679e832106fc1be1a580c506fdce6086800230881c204a9b6a3649ae227d836a3248c9e22b9d5217e836e06f436b0709ae227d8d926da821a308812a031857212e8c2e01d81862b484ea374836a06f85fe2a2833258187fa5ff98065dc98865f345ff12e85de5b08b89177c48e721436b0db836a721457303184b600081c2364821a3089ce6031843a15c89722358ac2601978e5ec9cc257c45736b88d5e81689f62788d92130c8526b587d5102c48e10297cd086c0c608685da177421b031800214d85ea1ab800214d85ea086812a17f889a22990021d6a06a15c82dd086c00214d85ea09a821a22984c26da82dd130c0c610e84c1086c00214d85ea031843a800821a6da84c31e384c117fc99680045df17f8e39168d19a6da81c115ec8a6086d6420868ad22a19ba5130d8065e397b213097f9086ccb63169641071d18e46e8e1246b40c708685a2031857a4bb40c7168821a17780024bb854a15c812a0319dba76d875a2a181c67678bd32298ef9031c75a1a29ff60d381c60319d527c78c1e84d4ba754f958613b8029212ca5606f45a308685fe4bb44c33139c5a5b3421b2e980060868ba600180760c980020b984c216882a6552843e54f44c30c9800680b9bc2807884a2f484c272294f256195b623f9165212dbc230e884a52a4ba731185de1e4821e2e94c475588001086c21a85b9771177c5de2089dba30245df1778c2204a800200183262e1807630b995a49481f23d4a0122128c462df9c8a015829e52a98166f04c470c99dba8094c2f02b8c231528e39168c32600195860a9457b15281f615e44c3669979264443270c998ea13099a9001c5a200198e9162c58a38e4c1f3289881177c002307853607e85dd307c26a38e4c0b4c29326384932d2f3c1f62f34bff51e947e38194752fbcbd67c146bb1ae9fd677e900d016c05a61e4bcf030836a7fd468302d868273d4bbf637820f0839872596845e66a4bbb61c965a6689a6222dd9a220199a904ec13a22d9659046c11a4d54baf358860528dd71613d96ed22dc8b6669401300497cd231c56a19699ed20fd70e15b996502cc0b26b0482b5f982e652a454b1529215209e02684d42a735d8d860b988260a9480f2ee844e1129681168c0061689871199cb926df8c3a15c826a295875a07145831998232160470f1879de91aecbe228d455f77e98dd0aecb926e040cb7a09fd63bd400300082ba032818205c8492179442f49883a74998e0649542bb03281820ae8172000847a17942bb00082ba7a080ca06081b62ab880d0aec0ca060880e1578002032817206085e60f5880e1ab8bce0b740cb00080ca14b82ba11a85e219b88c50aec0ca0008492032800214b97c26d185e21798dce1a7821e0aea13505addfa4a040cb00086ba11e86ba1c38be2000816a08b897225e87e22fb990610b80ca00f83de000875635883a68668df620a883e29c8a8e2ef8bad1c3c0021ae847a2fb8bfe1ae416b2fb86ba000816a17685d200086ba2fb816a1768bfd05ac0021ae8bee05a847a174cbe25e2990610b875635880ce37d8a86318870d05ac16a2fb80021e1919905ac0021ae8bee2ff85d211f81b67c783d61709fd67a681691a0c6826374bff00087861614bef1ae800211e8ba11aec80e1a786b92f6dde646b4ba75e395f211097712abc7923f046bb0f5880e0008ba62f685d21ae83d62e9800208b880e0b78bda1749f1e2ab9e8a7fd875a15c4aaf1748aae06d4bdb0b7822e179851a2f39e8a57685752e9c3d620380020b78bee1708bda2e985d206d86ba7c7816a01d818604a8aad2e9c5e61468ba52fbc2de07e816e1e185767a0889d2f6c3d620380021708bda17484b206d9f1e05a86bb7a0855d05ac0f626c81da1ae8fc204a81692f6c2de84d879219b9cda04d4bcf1e185712efc7927214bb31e483452e9c5e6056817a1e1950a15d866602b810e74291d9203c0022e886a62034ba3178816e17b4b8b0ba83452dfd10a43b8e0e431413f030813d2abcaae15d4b7721a976d2abc78e3f049ab2ab89a92c2cb1a10b4b072ab99fe26ac80a59e457715d89a92abc7fe20096810aedb2218a861a0ae4a37641842e00c826e6a146e31b89a1928ac21e04745835dc978e11197fd15dc5765b9856a5bb4577160857663649b3584968613f964526ad706642856e65749977c7812a7fd81860219ea503dc0f668348c710a84262c6801e10345ff09a858b15c865a15e42bb16285fe23184526869a225d782ba67448c764699225ce82ba64046671998ba1227da927178df91b8d89a13f9969199c666111845258446bb5c596de13f96ed199d89a5a08442645458b67f967a114990d15edcfa5e3457315c857a647856a65c457365799f215c9909161dce68018dfe2789b9115ec58615e98d9157dfd67a643f356a8ac25fe426b09a991e636857e5b9426b09a8c2215c971909ad97216296ed03dd96613f9895) (ReplayFast.packedGroup 6 0x6988e4e1fe80ea0b18a51001c00604b811a03185ee02f40c7031840a0da8001046c17602f812e001840a2088002178853216040bf001840a0708d5204b8822000832602f8e2204680ae15293ad05dc0c60008176102c12e001840a17b8002001812e1028526708a0261608c09149c532178440b364812e00180020318c5214a9c228098c0a0c980be2e7807e1039ad632a8526026840a7a280ae804811629291f6213452b04b8006708a02630280be14a812e0019c228098c0a0c980022e780be01f840e149840b152924904bc12e00183731a981c10dacc52831818261242f705c84c105dcc528318176612412f001800204b85365ab8002001812e14d82f608785e90bdc002001812e14d85ea00080c604b9e82089836a21f88aa0bd8d9204b836a2b28dd200080c62f285aa74a436b00080c6001837214d9e82408927e7098b9a2e595e62b589de27d908e492a1b60da87210dcc5360dbc22e17a436b21589aa510947a38494750bdd6ce5ff97b25e395f25fd856e64b412f364800600080c6314812e2f28ce279182f6152836a12e85fa7ed436b07c9ec50bdc6a6492412f20f8d9200180020318c5223882f632a81b67918ba622b812e12e85420c397e904bc2f62b28d920008caa06d80c631480062389e462e9812e22b883e3398dd217f88ee0da860a816924a0718fee63a993e15a999e37b83720db9cde4768a4a102460b3549d0635e93450dac1f60da45ff00080c63148ce63648aca37485ab6a68d2681642f700080c6314800636488e220f87ce79182f612e85425fa830e2b481427229586425903216a90c5150cd9200180020318c520c8854a23c42f700080c63148ce61f38006364883e17f88ee1faa05a492800279188ea15082f61828df50bdc8ee04a8dee0dc848e38982f61f59ef5150d78e5f385425ec47eb04a8d923549d060dc8d7e36189ba37445ff00087ce0318c520018d9223884b60018002791854a49285fe45a47cf00080c6314800636488e220f87ce12e81f21fa832223cd24a42592591f3c0c61f38001238c3da7ed8aca374a082349826920fc0020318c522299fb620f8bca338988a12e483f00088a600180c6314883e7a2897a791854a492909a354a146309908e4258f3120fc0020318c522299fb608887ce12e482758a9476522890a52646b32b483122a445fb2b297ad15cc26a697400700080c600186b215c9e8214da00222a85e661288a61ab82de1e184aa73585fa21589aa2ff47ef229878f1e390211c8c83e64446b3000800617589a215cc0060a6c7860024007031800215c829a1a587221fb882623888aa1ac86860019cf601d80ba00e9e0e0a940072388006453813a23c885604d91e24c993324c482922a79e5523ccc522f29c1633988ee44648e37db832684d47231a5829a00080c63148d9232a872206d84c62e9889a2b095351fbc1720a6c0020318c521a786967db829a32ba1362e783250a6c0021a780c61a59f6e0a6a06a724813620983264bb914e4cb93264c5927228690810a6c69e031800207486967db82160c9950a4bb932e84d93264c5871a1d68dea1d387562868a9a49c930604d8d4643897fe35a87ea06298420d78e8a3a3869a6b58c0e39e8f0a478931e2678d16755829a5dc953669847cf05b9c2515cc00222980c615c9e8a1a580021a787ce1fb88271a582151c8ccaa1c8457300088a600080c615c880f05b927d15cc002031869e1f388e21a585721fbc3264bb87eb791854915cc00203188e23388c520f68b9e3a98cae408854a002909a37ba08218685711f3cbca417478f2e59df5199cd525ed45ff12e9e2e04e45fb644996615a99e5176da0a59f880667e45737338cf2697452b08087ce5f340bb0479cf629180ba21343231e887a623d40c700080c614a800203181320b641bf00c9e35052c8d605240c706f80020318b9e0c88571046c07e046458b14e812a75945737399db629c8a8e14e9af502fc80e02f98e90c8ddba06fc1be031800212784c509acb1243241cf12984c506fc1ce09a81be0c880be0708c0a3648ad25eb432363a993e66c965a2039cc102fc80e02f426b031826a0c884a22094323000843a6f0a0262cb87ea05d9c2d09ac0c61288002031a026070a13219982dd073c69607340bf02f9631085c4c600041cf00084c603141bf00080c62e783da14c81be09a82164948322176840e00780227bb875a073821a316886a32d4323162826b00080c606f826a38e85da131421b23c9bfe1fb9dfd06fc00203185320f6808a06f812a061889a229925217aa18240041bf00080c6022966214c8b9e0f69c3209a85ea0b79ce67bb9ae21e389fe27d8d5a35780d26998d9a6a89bb1031c0c608681be0c886ae15c8c21130c16e32e432303186960c8436b05d83690c8c1be08680c60008c2207081fe07c9ce63649ae212e832227889fe27d84c280c457307d816e0dad53606d41bf03181be1ab81be76d8da20008c5676e821a0318c222df836a)) (q (ReplayFast.packedGroup 6 0x1a58daa77a9bee37e8032788a04e183862227889fe27b89f635080560608aa60508f8203480d6182828a0b58e723c181363b882dd0eac26e01386960ea870e79a43ab0ea8792477911e48091c6169921119acf0e524404f413804d187c39205e9c5227e89f22799c561d2a0ce0569341013c26e013861e19f92aa0608a1e1d39bf219a87aa10ac42a1e5467f187804e1a5842a060816e19f913a49e8f0e4b2467f6fc874e287866a1ea8795187c04e187869a487461f013816e77a874e1a59d76350861e19f920e479912a3b491d119fc3aa19f8795169c4161d085a606398ee4e796f9013c69e013842b1e1831a36a86f5013c42a013816e1a5929e2a781823819e4a45d93fa24a9f49013c16e1a5842a2879fde381868245492f249d804e4c6468310a86967f78e061e28daa77aa04e18881820008dbe1a184161a098fe16991351a1d3be3c3916d1a0c7425dd467f34a9e6910ac16e1a6818210a8e06486442b77a86221d3869a10a9d762788aa63e08e06473920a4209241134de0669e8f3500cc04a00c802201084d1182dbf218292d519ad4164f794961d0908208e83b247044d383384d1197d39a50a90824fa465b2b89c9200287361c690b23a1829604d465300d8ea9182d2de38192d917fcade6a78d1517ec1962b945e3247944d176d43a381943d04bceda04ba1bd174caa21ef432724283250aac9120aa424f112824d0e1c4860e1448b1119cc9067c48a06745af0209dad16adcea1a342a324282a1162c1fe162458726486b1160c4ea21d457b11888dd09cc2726ce4573113956915bc47221041f307c917915acc6a4d4455f1149571109c15e36642b74e784260ad9ca9150d49205c84d914fd74e670899a673453355f945110dc30a10d452b42f9c39149c5b64a844c310598f1106c73a0c2818e10686d510dc73e1b5442b3819125106cf120d7440b2199fed0dac72650043271eb8a0a1f784190a8c7ae2a882a10b4df0222741ef06589127558e7239f8f063da8e5e03c9e8615681ed0aac19273f8e5684342a31f78d1d085c8660a842032749c6d06fce0a50e4177031926500ec186758812a27c9ab5007c01e00f9389007d38a06f801e00e80ae21841072aa830a041415703982d104bdf1a7ac40f33519ced031ce0a49840b72ae839674b8af1016c7326a040071968df5000c156016800200185365ab4007001805a031817603c80b604b81c103cc0f2080868104bc1f245e869207c917a0f79c8a04b4177001805a03180c205598b202d8176083882105dc0c60854157001805a031978a77e939d046ca9a6dc40f303c8795031c6a61a581c202dc00601680c236480b67718ec102dcd62832409f2c185d9016c00602780c6016847e05d85ed016c156031809e001811a63898de2f88bea05d80b64e9805a739983a85a82aa85c417700180c604698e22f8855d05ac15a6a8833a7b4415700180c6046815663840b700180c602d809e04698de1a49cf5046c00612180c702780020c99562046836a0c980c600182de07086ba016411b046836a0c9809e00195da161411b0da9c320c980c6001800204686ba76d805a05d816a4bb436b0c980c6027800600099060da95627db81c205a8756542436b0c98006641809e0da868617b436b0c9800664180c61a181190c9c00611e80c624d80c61ab8119031c09e000836a55880020c9836a0018bee031816a6419c92302436b02780060f780020da853617a840a70c9c926b88be635684366999f1d102c53617a8c522f88ce672487ee1e38b766e6436b0009e460c9809e00183de0318c522f88ce61a581c6364801204e88e2234836a06d8ba62b0436b36485722638ac1031c002791809e00183de70c805a0319169055cbe205543270018326741915a05543270c9832200183de0009dba3648ad23148be234243270c9809e00183de00088a676889721e78b9a1f58a766e24327122800505ac4c6083411b02780021368bd204e40eb42d91ad031c13a3078579027c002001809e0318536178811a05a40c7000809e131800679180c6016815638e92ee0b79dfa0c98bbd031c00202784c60018c522f8990633998e203a820e0da8c0a03195090dac36a1a188210dad15a74143271a19cbd05dc3de2f58b862718c3103acbe20f7865e03a416b73985d677e816a055842a29c8a8e2c69af5055cbae6b8412f02d8a4e4e1411b2f8990674a85d672485d22518cb903adbc27059e0e35d8d8673740c71d59905027c00611e809d02fc066532409f000809e02f853e791805902fc09e70c80060f7800276e8d926b88c1e8188be61a5924a10d805a00c82d9027c09e0dc8006000809e2f88c520f7867e339843600d803e05584c1027c0027918006121846e12280023148be21a58ce6364843a0f786a6492826a0278df66ca9c81027c0060f78002314826a364866a0748dee1949b9a00d809e03381566ea95660018be200083de13a85722638a7628087d67d08bba01c83ca16b8eae) (ReplayFast.packedGroup 6 0x52690b624a9481060c31a50e416736aa0f502dc1fa08b80b5056c15a06d40fb2ae83967a7404f1419545012ca727ad403f3679c5d00bc03e00b8016444403f00f8e0643c89ca00b403f013910100bc04e00b901200f911100bc1f603e9ae600b803e433803207d8b422c98cb25e6a14d00bc20200b90d607d803e03e8166060894253a402f4328b2600f887e2d08cae2d2804e34f80fa00b87a61e8804a00c81b67d39a2a137999613c99ce2b58185080c03e013905a44041f700f90f2444804e3819101060c0fa2d287a22c98ca60ad9ab9014cab6817403f013802e2d080522d4804a2cd8b2600f81f644090d605c9f36060903a42f9ee206d820243c9e5242682d61a2818e12f87aa5b142037cd90be03e817240e804e44089426a39e7e08094ea4349046432a1a6415420303e9ae600b804a00c83ba746894206141f721f81f603e90f24398ab681790d21eb8b262cd804e30a910228380fa1e7802e00f9ae679f903a044904624980de5a78d6a8248f8e3e48f5a390820220441f70138b422c98ae209a803232d83d5013c04e07d90f238395f907dc69e432404f01380fa254832207d9d1d013c04e1aa9045013d03a1e780fa14a804e81b90d2037869e4328aba42685d26af83967539056241818e1cc8285043c7fe5a5404f28f86aa03e802e00f810e044894a309804d14ad03a14a90f2176892a06090d5176d0f21a790ca1768e0e27345db43c869e43298363ea81ca17691127cd90be0489e5241545db43c869e38390c914acb422c9852a7088cb114ae14e2b39d8e853869e06d852a17690de4329dbe1c286fe430452b853979a1e98b42262804a2b084de1aa869e0f181b686f8529176c02e014804a00f90de7b8452b0008b522cd8b2614a870644445d71df8001174d09a6c9803206d859e40e45a72299a89155cdaa0c69e426ba86f914dcac63438f4110ac30e4ff438b0c3838a71e43ab0f09fdd0e9c3961d9812d0e6d3da4b7818e46f43834fc96a658d961d0dfc37e14185125f6437f5da850e5e0437b7a690190b7ca2280f41b306c8bd90b5d05653442bf7339ed506cc6a206c42b70d3868a604428782ba11906cd4762499489055c17a0af404f1e8879e213403305b804e81a804e708804e2b490e205680327638c961399df61a6869618881560a181b2348855654793490a1c2860138db613a877200087163c98f2a38642870139c9204d869a0139df634e8f820558ad24389c860bf8696724860600287860a182b649c9cc64a542b7002871a1cd82967448e8e0728e7a3ea8d6e5218e8619690061b1428746e9132351914e3989169055c04e77d8d1a1a58ad27638ca24388736724869a00c815674881b2348909225b906a4198f65055d3e650c82864ad918205592290a1ca1a45f939650990824ac4157287865d039c28a7dc9a7a0d4404f1a7804e0e8804e0e4815601383921a680e606087520a1941652594c249a8f0e47085d60e042871a5804e0c383921d48032000838236f8dc21d69c060df837a7a8867636898aa721861614d863d039c04e0e8804e0e480e6055d3e20e040e7039804e0c381820e49ef21a6817a1d69c3e710837a0df87960a189fa27f834601e85d637f82527a29f7e49994b252481562ff40e701383a20138e0643b90f2860404f19b816e04d804e7b280e64b680321a680e649882b60c29d121a58e8e39e82d646c932a3cd89c239893cd0b5dd12287a12e0b791b90adc5da50d40e705b81360139eca0ad92d61a582b6039829200c91ae4c99e3a50c42b70398696060a12e381866a46f40e71a683a5013c16e013869a039869600c917648694064fa92fe4a993f61cf938d039c04e1a692da1a5803246e932e498943a0ad94ad013c16e04d82d61a6804e4b7869644c92d24b5927247280da33e83ba2ae8afa348890630f92c217481824b1404f00c86961a682d60e6804e46f94b250f82b64cc404f1a682d60e6869600c804e0ee943246b93260ad94a5013c69a0b58696060804e4c9931e4c58d22155951e57d9311013c69a0b5839a1a5804e52991aa2ae8af62be8d2215580da8589efe51c404f1a682d60e6869600c8cfa0ea8aba2be8d22155890603980da58095f27f8804d039d1a24678bf603985d10ead4320ad91ad0e6c696499924e33e925644891e20ee8aba2be8d22060890648e923e2fd80e217442d71a6869600c82d605b8ae23e0a12e176813617082de74492d90b7cae23a38e7a3cd842d0b5c69a1a5803205b8ae284b8e06176813610b85c24b794b20adc73a4fd41b32ad869e19b869a10e800a43886067068786764862e769414337096b900cde264df8031013cdc257f40331a780321d4874a1a582b60e49c520e6804e7bc861e05e8b262d280fa41b90a640f90f642686be34f81b2105902e0b980da58f403305b874e00c833e10a40331d3866e0ea804e1a5869e00c926e4ba932a4bd914a0a28d461d09e063a38f0a19085f677a40330ea831a05e869e0b1a0ce))) (q (q (ReplayFast.packedGroup 6 0x292660ad803210b80026fc9fa10adc00a0a0d7e248c400b3648ad20028d36374400b0029c2249892320ad8cc60a091222679c224988ad27069c9e7d99ae61728cf6493923a491a04248f428341082b60f58c521818cc60029232364852607b868633892066b2924647f828223c923e219891275c894e0a582fe0c2813677b92250a0c1d21afa09e0a045270029c224988e1248c42b70029c224989232364904281883d66b89ce604d868a278860636c92261bf8e1207b9c2a1499121002dc9204d829678992260c2800a1c692064109df60f58b9634682b607b92860ee923a74890922418cc61879e6e49142b70059c224989ff277d8d1a0f58b9678980322b488de489920612f9c9204d82960c2924e002871a0d290421ea89024488a16420818e3a196c6491923e24182b621a8219240c3d677d8b9670892624819c9204d9e26489803205c881262b9ae231689f6240835e3a38f0a69c86964784903062819a2409245267ce1207b4997349926113ad44a17f944108ec4ea08e472313a87211bdc4ea1bd433713a83351afc4ea1af498b13a8efd061c4ea06146b313a86b100fc4ea00f436f13a836d00ec4ea00e498313a8b59155c4ea2cf41f713a81f506dc4ea155415705581b50e9c4ea0e9403300c81b5251c4ea765412f13a812d0b4c4ea0b4493713a938105ac16a06d489f13a889d249c4ea7c7490b13a9e311cdc73606d48f713a8b1523cde9606d468f1a381b523bc4ea6bd48eb63d81b51a2c68a06d42db13a82d9238c4ea37748df13a8c35225c4ea506487713a9e991cac4ea1ca486313a9371210c4ea6ed483f13a9849204c4ea40847ef13a88951fac4ea84247df13a9c5d0fdc4ea0fd47cf13a8c711efc4ea83a47a713a90091e8c4ea749479f13a9dc91e3c4ea7ff415305481b51dcc4ea6d5475b13a99b91d5c4ea6cc473f13a9f151cec4ea78a46ef13a8e811b3c4ea6c1462313a9b2117ac4ea6c245e713a9aad16acc9606d453b14e81b5148c52206d452f14b81b505ec17a06d451f14781b5146c51a06d440f13a840d163c4ea17944d713a84d5145c4ea17a44e313a8cbd137c4ea13844d313a84dd133cca206d437b13a8cb10d5c4ea1bb42bf0af81b505bc7ae5fd89060d1825205b822e14581b614397d1069c1a628b423b7c88a5907bc23a04d835652f81ee00c81b609b837908ec4d20d594be07b803206d823a4b584ce0dec37a50c44cf0e480321d284ce1e5423b08e93ca13491ae0d594be07b803206d841a50c833e00c874e775423b4f2874213491ae0d594be07b803206d841a08e9431134c1ee00c835652f81b6000870650c84d24b593ca1d0858e1889de9163c1ee000803206d835652f870650c817232e936a36f874e68c44d300081ee0ec835652f803206d90ee1c19432058874a068435707b869607b803206d9e2650c93ca12f9c9204d83560f59df62e590226b889e22b48c3600a800a4c99b921e18f850d5c1ee1a681ee81a92d60d5943249581ee00594a61a5866e4c981361ce93f61e7435778981ef16394ba1d581b613483564b5816e46b8002364945e43b838a05e92561dd85aa0f59b1e7a59ad61a281363288c9683e8d1a52294a61878d460a486824f2898252689722758bca07b9e1e51d458f70884d10d5c7721d680021348d921d581b651790ee175873e0f59e9650c8ca21a2948a0c28cc66b58d1a529861e4f2949a06683561b3858d1dcddf6134475b51787324f244d313492561aa81c1134d4be517875a1dc81361d581b64f2878e4b581c226d94a628486a64c984d205b91ad1e7c17246b478f1c394311dcd4be517826e50c875b1c080011d5d45e1d594be1c280011d5c75613a945e1cf95ce4b5475751794321bf80011d4c7263a59bf91cfc0021dd9c467138d9e34994ba09b81364f28d460a5873e46b9e063a38f0a19085f65f7473f05b81721c8dc467138b964089ce6296470f40581c113bc02a1c384f213b953d1c3d58613e95391bddae660282f51b5c37e5f3976a6eb84fa5ea4337021833622b9d61038d11647580e248846bb1b586ba67246d713c850e66446bf6a38cb51aec5026534187088a16a061400f6d9800d1acc1322c59f1d0dfc37e600977214297cd14dcc6a14a402f00b8535055c02e05542bf00b82bd05ac02e05a421b00b82191abc02e7bb46a300b98151a4c02e578468f00b8c991a2c02e307468700b94d115ac02e15a43af00b83ad069c02e069468300ba08119fc02e42b467700ba18d19ac02e353431f00b831d197c02e271465b00b9ce1092c02e092415300b815118fc02e6ec42af00b82ad068c02e068461f00b8f65183c02e733460b00b9c0d181c02e72045db00b9aa1174c02e6aa452b00b8b55015c02e015437b1c180010c8d4c62fd947d0b5c2d663484fa66442d7144850261a428700c9cb509ac0320de81b5080c15e05f820106ad58a06a950d080c02e74d9a5507dc02e4e08cb22d18c5260540eb07d80ea244891e52241f7) (ReplayFast.packedGroup 6 0x1b82c628a94d501bc79a01b80be2fe8f39061ca8229f9e621be41030408186188849e128828d06ae0b6519418726181023358099040c62a040415311d8755040c62e04081aa061815208a9531061c10206a864a00a959656e84f214e95d20ff95c21e6951a01b808a06194e2186802a56e8a8229f89921be95a21b2824607394fe19595561129305073c3d204990ea0288e35061c10206a95c2192802a56595ba13c853a5748b72546806e1fe83da72294fe43a8ed639987b61ec88825718846073856e0bb89a1040c08a0408a8227a8a6a27697c214b885a213849606182ee0d141ab1fe855606a950e562908601b8f4639a950e09682461869581155c64a00a808a0f68a7e29a855656984f214e83fe37695be2db8dc669d8fde3b390ea53d89927228656536868e553455716e8432155815208a9525054c3da26489ea27688522138772054455726191aa192810215587aa16d859e00993a1155c98600c83fe15545bb2de864a00a808a0f68a7e29a84f214e83fe16e8dda24e899a3718c4a19f86d672294e643a8ede38f8c851b5c99253391be07594e619595061a3c44a4cc467f26489ea2768152214822a268464b04083da2a0899227a8a6a276a1160d1867e61645bb0ff85b9054c0fe05445bb00c8986155881a46a45574c785ba51541cf57095d22dc95d253f8c4a2a08a6a43a8ede38f8c861c2864a1138ce9040ccd623881ce229808a18a8cd625683da26489ea276885a15587aa04c810201545572a08a6a1258bb217c41030409ed9073ca7a27a8a6a27688b221481ce21344e300c8696103404f58884fa5944027009829a26f402700c802655e833a1e59e4613880021d3804e1b544e3009833a55e9e4600c86e20c54027791957a00c89c60ec80261e2833e13889ca155866e805868d272dc463748d9619b868d138c9c60cc833e00c84ee6d88b9643884e1271c0321a584c655649c36d8802a13c958d26fda7e00c459b166918d26ec82603d49ab5ad96821409651268d52a540899a54c499f24180ea6a581b11b1c6c607b49975ef97fa13e9779034c9de27980d103dc0f626585021449865265d98e13e98c9227d60a14096251f7c4321408939135c3ba13580321e18696163822e1cecafe2be89e279946f73f080311b8c0320f086e1135c0320ee84d61b8c3aa1bd8269135c3ba2ae80320c5803221d831a230424b09280f90cbcb9670642d322782d237d873a27b832d010c7ce1b780410b5c2d61b841472ad9ada4dd40431f387de05184d5009c0420099185253dd4666748cb1768345230c346021879d157c8662438732066855e0d688ca27488c1247c92673d46132d386110c8c3224cc49035428c0923cd07240a40c701980c50b7c2920b746570f7865514dc3e214d458b022858921ec5ca52440930cf8091217c222797482b1139df105ac17a05a46af12d88290a9c4b60a9421b08686ad1facb2a0f68b461389019079c0de07947bf55b960d1eac02a1ea84f214095911ead58613d95b11e0c7fe202964a13e96191d2c50654e850b550850e54f450714285061449591142d5b214295851c7dc6600a95b213f953d17ac5ea2b0470b55495563719549192ca7e29e864a21795ad050cf2236f8141194da961948a2d184c60a184427b5f597da22097d1099c27a09980551afc70a1c786be583471f142850e584470b599962614196851afc512596468f1858639195c12a0308055029c0a63ad88cd13ac4ea515464b5728a9114dcbca14d45e32348879157c1ca3ea8e923dd96d626f9d0110dc64a1959b865fc868d10bc2ee08d83c5106ca4625943930e8839237943a307b892a463439307b839229594490e4c5e2463420708183c50d7d4a224791bd0bfc1ee7f194490a0d2da38492d5080cd4a2f0864505dcb5e2f08452300412f2e78379031cb66201855d002c12e0028aba07b81760a0400b0808176499812e00c923200291ca0e59abe031428300c828105dc17604bc00a472812e3648ad2080a19237588a653a412f0ad800a47282fe48c812e1d992061ef922612f820221d993e02d8515080c2b6000412f00291ca0ad812e0e5800104bc2fe48c82b600291ca4109c9a04b820204d922669f9d821c799ed0bfc2b600291ca0e880010adc00a47282b60bf92661c1870a48992321d2839204b42ff0ad800a472a06a48c86fe48987ea86f42b700c923200291ca05d92661c08e0a4899016498417700c923200291ca3648ad21cd8dd286481ee3848995002c00a0bf923205d97e207b41770bf92320ad912200283b62ae9abe05d42ff0bf9226002926600c87060ad912219b813648184363c59be60d7819a4919ae600042ff0ad91220ec800a6fc92e210b42b70bf82b619b81350adc2b607b82fe00c800a4998aba0ee9fba489841a48142ff0ad81ee002926648c92060bf8702489826e04d9e063a48e5e382926275385272418f950bfd20606392321cc9aca1e097ba3cb830a0729226837980d0adcae2)) (q (ReplayFast.packedGroup 6 0x2285d9042c1a675787d63158c5a32480261618c522d18162053810a4cd88522769f3a14e41a73248c5a3148c562d1858606983f22d18c563148c92009850a2b485aa3168586069850e0c3831a14ecf7e168450f3179b6200189c1142cc922d18c523158c5a16a8c5e16181a67398ac226541a7069816206c41a720981a606c44e308a837d107ca365bd43af2f0841e3004383138838237381c235483ad0e0cdce000838210c8dbe142842a519450b0e08dce0708d5237c800202e93ae1d8813614299062088f86165841614098f9142cdce0dc43830e08515138c00237381c202e8b7e29c8a7e2a18a8e0ab8dea36a878e10a86a613885f205c822608b81fa0d188fa18a89b9138c43236f946510ac0021bf812d0ebc6ce37c43830e082262e884923f043833738172207800240a843236f940e08a833a7fa809a5199afa1df853e14084e222099450dec8f61e7435f24a81ed015c07604a805502ec0ba070425b1109929055c1563364233228808e1e741a386c961d050c38208c979502ec69e02e81a20599d0651990aa5078002036c70620640bb72c81667418b7e0eb82ae068946602e84da09686a6000882274282b6036811e05042af1978665096d4660008dc236f982e1aa83c5068dd0605981ee2df83ae0de957e42a812e38381a24b7800209686fe1a9882220684da4fd86aa5f841a3741816642a812e2df80021bf817a0ab838e06842af0599d0672c8b7e0eb90aa00086a620881ee04b86fe05e9d0a5f88e0e0de957e2a58a8629f8d5213680da19e81360a49c4a79589060d786620aba1c50ebcd324669cb236881667418b7e33d81ee42a957e34b861e00083ae507946651387063708cd661f881d0ebc0024eb81ee281812e38386fe528842a0eb92de335855e207442b07b94a2243835e676881d0ebd3ae2a58a72269825210a84da06a85f90dedcb229c8d5226b83ae6f840bb05980ba0009d0600c81ee1aa86a619e82b6208813600c8cd60bd881e3c384d904bcdca50c40bb72c919a3189d06059812e1a79a7e33590aa6eb88a64668c52354837a20f908e05c8a4e1a984da00085f21ca80ba20887be03682b5043c10e5a4880a68b410f200810d141c3e21fa44f31d288f5139c0320fd87461bb44e36528502669443714385025cf443310d8431135d74613c974d10cd97610c99cd10dd97614384f266544331409955100cb0a24243c312a85f10e6c5920e643bf0cc86f217a439b0e6902a04c83ab17987ce2b0439b141850908ecb3219a401f1729a8e2ae80fa0e594ea85e801e335815e22989da08e898a373863609a43431c68e021b443230f683e240a42ef31486050b2cd66071428f022894509cc33e6d888ae1fd426b26c889e14484fa595425b1dd800102ec91e22a80b9084c63236240e32b49c4e26240cb686992e680404b00c869601280ca08b858d032c04a1e487861ce404b032862a01283da06e808a0388b1e08483c200c83aa096421300c89262ae83ba23240cb135804b084804a03881ba00c87920328fc1084c04a03881ba0ee92e209a40e302284e1012c04a2578ab206e916200c816609c87861e480ca2bd9fba1a589da27889e65e88fc20ef9a8e1a5811e00c862e084861a1b080e109ccb1e2ac81ba00c83ba7ee825b100940d012cab206e80326a28afa27689e21e4878a6fb8df62a3804a2ea878e40a4213050832226a41cf37094c506ec0260ee88a67464167700816674e81cd059caba0a382120598a3e2bb81ba09c82ca096902a3448d2e18788f242a955e22486dd0b2c28e09c902a04c8d524d89db636984e509cc62e08440e309c80e106ec21218b8a7e72c9ce628f8aee0a3916274e902a0968132139876672581ba53b95865648dc20e6428f0848a3e1698d265b2421374e86a6084425b31a8c5240a4213084825a6b1828e72c9db610c9c160ae902a1b6863a0d0833a6af428f084825a6b18daa369828e28f8a726af8da636a8a8e29f82120969ac6706816637a878a10d82ca0bb44371e296ca2e188ee704843652a83661db443376d9b8270582ba2c788f10bbc8f21db8b9231942cb0d988f252a8b921a8428f4669c160ae88f1084dac612b828e29c82126af428f5769cb109cd14272387c1096cd226b181661978c2630683ae1e285ee30486a228f9c1a6a396ca354818640a827202281020a9a06e024418704c8569059dc024318a3e86a825a6a383e20f696ca0599e7e85f902a164800a414910a06190b9096c3e20f68a3e0b2825a40a85a65b2425b28f9c0270a81cf1a985ed061c7020da405702b805500ac21e17c400726181026cd849202284c614b9b46103862a1868b1e061840200a87de29a8a8218a834629f89ee001810229a84922a0852e18a8346089897e022840e2c7861a061840200a97c213189866cd81ce56f951656795ca53e94de091806d073c52e124808a1038b1e1868186100802a18a9b465f089860409b36140843256e959a54495ae53c824656987ba) (ReplayFast.packedGroup 6 0x18971610e800e0c599ae01c968602881d60b49036148862a65b861a5d883d20499b76675805e0064073003808a66b80625c5843a0f68cc60c5807215b811e646844e686884668386524594073003843a18b9a2a0c582c60ba976201c8522845862221f825e68040730be843a0c5800e02282e666b95b265b8072686844e221991901cc2ea5d882fa10e8316003808a0b9862e68a80625c595b22e487561ab82a66dd883a1518ed668087fa1734063003806201c9685006c01a3b5407310e831601c99ae051852d01cc08a10e84621129a1a64680c265082b2195406310e800e0c5807e804802b79f8001003d89e00a806200380725a180ae10e95b26569a1a111838501cc45e115844201c400f02a991a003902a00a831656c80a65fa9ff65a186b201e40a702a991a600802a003812a40a832201895b20d8833e0d58cd601e814a5a180ae02940ab600802a003812a40a8322018831656c80c2516813e0d888d6029cac217998aa1b9816901ec00e66b806262788ce59780a9003c07a5a1806262780a600c80aa1468e9e65b800e646810b11e831617b40a70c5810a1454083228808e251407b042806b0c584aa17b406300a989e0c59a0e018968602b81a607c810a01e84aa02983c25d89a1a01a8b6a2ed9c7e3ac8f9e30087fa1ff81160209a0107cc02a018968607c822200a80625a199ae40a82326279a1a01d812a0c595b21569b1275f87fa0de848908cc4b607cdb1207c41a762781a666b845a10f9a1a7869919069c43a627807a0299a1a111991a0f7939e193831d029c31602b97e601d98d60fc407366b9a1a59b9919018d89e02980626839a1a2da95e9018c0a601c99ae00a989e59b991a018851a65b406311080620038e9e0fb40a701c99ae029831612b814704285f1029d89e0189a0e6b49a1901cc0d6683802a6278cc60c58592078845640a80720299a1a453993212e813e1f39dd1029c07200a859204a902a0c595b2029991a70783f61bb87ce1798ac26f440a7627845668381e201880a61fe88026808b8e02382721f44073627845668381e200a814668381e2010856267b8bce60040430c5916900ad89e5c5802a66b902a15980725a184560699a0e22e804225d8eee3b99b163e68b025df4043683971604c80426469c5a31084d1010d9ae683971622e81d6331831656c91a623f88fa83f87f229b8a862a288c201083be1fb864e6808c0615e9a19069d71600a99ae01c96866278456018902a0c581a608c9a022e0824200a99ae5c580725a1831640a8232680857a68681d6627845635c41a766b84567cc80ab36b83ca6868d02680407301d802a66b9716331831601c9a0e07788ba4699a9623fa0fe06c87f2290811101cc072121807210e802a40a99ae5c5989e0c5991a02a832a3ae8ea206999ae0f29a0234088a220ca14a686857268a407300a99ae5c5989e0c5807264680aa10f832a3ae8ea20e683ca68088324d6811d0e6d89e00a99ae646843e5c5902a0c581a708c8ada680407301d802a66b989e0c59e127ec9a1a1fe88322da845a61d9a023f480726008ea20e69a4d00ad71662795b212c968600a851a65b9b763b58ebe0fe9a0e069850a0e1c38664641a710e847e069450b56c9856111885e68643fb12c968600a971622e851a65b9b763b78fa215f8c4e33183163348bc66468cd64d79e7e267402b12c9686042971600a83fa10e847e683991a7168c423139e6265b43fb12c96865c5989e0c5875a00a9a1a10e847e2da991a142892616b83f9142c43a5c5991a62788a20feda0201c83f912cc4225c5989e0c585ee018843a12b847a686991a2da83f9108c0020ee98010fccafe00041a76159919031d9ae686844e17180c668088a206986210c5d8020c4c3b600042d31188456686875662742736bc8001088c48664641a7686843a2f080c60f39a023b19b3a3e787fa18b8c022d89a29051d91a1569292233410b012800103fcdaa0b440eb13b8ac255640d316a8c9203380261458c5e03a85aa3248316033cc5e16a80ea008822e5568b4603f8312196802207f82220c6830e03a8c920098c5231584c604280d2033842221c876e8358965034cc922b480d206987f205141a73148c922b48872051caf6259410b258853903fcad26d8802203f81fe08b8ad203a834632485aa3148c5e27a84ee21c810218d9c1a25940ff2b480ea0d180863158c5a6b6802232485aa31489462bd964103ac022324802616a8c5e2b4822a0cc9b6203a836e13b40eb27a8c52162810265e40233168c56008803b2b48afa0cc8145008cc5a31481a67748c9200985aa3178c562b49d5e1f580220cc82726b689ea04084ee213885208984b217c402332485aa3158b462b480ea04286760c3892600e802218f40eb0699d5e1f58c563168c9200985863149dd216a8c5e2d18b1e24280ea058814e196933603f911a8089fbd03ac0ea17c8f5d042cc5a31481a67748c9216a8c5e3158b462b4810a24980ea54b8996)))) (q (q (q (ReplayFast.packedGroup 6 0x519407f009804a00b82fe51380025198dc20708d5202e84da25c93aa1d78196585972247b9825012c02600b82fe5138002519881e07b8a9a0708d5202e871a4d8941e1c189b614c881a1368a1601f402f00994660708d52000802e4d8941e1c1881a0098002070802e26d853276d8a8e2a18a725198dbe02e83927eb86aa00981ee1239d6a0d1402f009881e07b8a9a07080ba37a93aa01284da0e8802e50789b614c8a0606b807f4af86aa1da800a04d9de21a98821012c026070867a0098ce233780ba37a80025198dc236f81ee20781c22df804a00b89225109d4a291990620b96ca1829939012c0263388cde02e94660708b7e1db860a0e3804900bc0260009466370881e07b8a9a02e871a1d992be00b800a7438faa3eb81ca3d89cd2298888900bc0260709db609b80ba1d9802e29396ca1ad80260009466370990620b979d00bc02609b81364ea8ce24af81ee0708b7e01f84da0f1922e0c68a4e515827600b407f009826e3388cde00094663708dbe0708b7e1829f6a18786a6641930a20b993664e823e08da0c62e78ff101ec02651382fe78f403701e802607080362e181f63618cd65b2407b0098382012803600981c219e81361a9882202e93ae5f184162068ba206a9785012c02607080360008dbe54c86a619e882204d819e5e984164eb403700981c235486666f88d8a29386a619e8136009882200081ee002957e2a5829200d8662383811a795854100dc0262a594665108dbe0b7a11e60a8e761ff8fb500cd3d64b6819a5274027012803600980321d386ce6a44027009807a00c8aae40a402706e8026841803501ec07a02980368058032029803601e807e0cf80fd029c3ba01fc69600c890a2c7828601f878618686ea012803501fc0321a584c6503407b012874e00dc07a55e803201f80a600d878a556403701e807e029869a02a866e1a7869600c802605c889a13b80762b387960cc833a2b0863a33b861600d886224d890273d9a6902ac03200984ee01d8ace2e5955a0cc88ed029c0321e9807901fc69600c807a0098172163407b01f879201e80320298696186862e18a862200082565cb981e60b85be5fb40a701e86f5020c082003974213d9749020c436135407f01f83b200c940e01f83b21a580321cf837d01fc69e1a583d607b803201e902a18b902a10c800284b85c218a87561888dbe1ae85b22998d6a073853e52d407b21d803101dc07a335807640a84ee36488ad01eccd60cc955a01dc29a0184073682998a13e98c5018c1720188cd62268d9214580e901ac062229889a00a40632b29d8d007c00a6a3944e51080de246801d015c05666184fa63040571448502618403b229889a00e401f00792bd00acd9200e401b25398e9003c01a000800e0c5804a463401b00a8e0a006800e0c591b900ac0022ae800e0c59d8e46f401b0598001003c0020039a2656c8aba00699ae0159716600833200a8aea075968601d9e7e0c58062234a05e2a4811237880b1018c01a66b80565c598020e5802a108800e689831656c912e16d877a335815a67b85e237a8ac1015c0560e59801015c02a0039a260c59c9500ac01a66b9a0e07781e25c5968660080020e597e9006c4220c59bf601a96860c5802a62798020039a267a0996e006991a68685161148dae3a79b663fe83ce2319715010de7e002402b1248079006c422042400f0c5800e0068056010802a11a8061010c056006800e0c5804211a8145010c056006831666b8042159854e158859a5c5996e13999ed015d91a01c99ae00a855a010402b66b801a00a9a0e0038cc60c581de07885b602297165a1980204a828e02b80560e48a420e5884a75f401b00a9a0e006800e14b852266b996e01f971607796e101fc00e00a9a0e022801a0c5807e5a183fe8048cd629086c501fc00e14b99ae148996e153802a68381e2010402b00380a60ff800e02980aa6468476686802a5a1807266b807e075971600683160a3808221f9a020b08b66201982102ac0a600a968601c99ae01f81d65c5800e0c5855a02a828e020887e12880c902ac02a5a1800e148996e0069cc1029c02a5a180a6646801a0039eda730996d029c00e00a968601c99ae01f808a075971619582b24e7407f00a968601c99ae003807e128846e646855a2339b663b980c501fc01a0c5914d00ac42200a405700c807e0f680560a380a6295a13d029c69a75f402b00380a60c5807e02a802a75f40ab01c800e04784a668680c264680a666b80aa65b854e313801a0c587fa20c8115047c0c264680a602b807266b80aa65b854e313800e01f801a0c5820a65687fa20c9a1a045da022d983ae20a887e0a340c300383da029805601f831656c847215b9fb229280c1029c07202a95b20e1971666b996e1538c4e006800e0c58bc63c0849e02940ab00380aa14840c30a7888502ac00e12780720c5872a66b40a7160913d01cc00e124807101ec5f214b401b006843a01cc00e0c5852e018c42217c401b) (ReplayFast.packedGroup 6 0x59947a02580b2382947e00a872102dc096059947a81e807f382947d01ac09602c83a64b0816651e919e01f946a382806a51f407f025807e0aa40b300b80b602c831a0258aba20692c246781660a293b651e873202a8e0a3a3826e51f8f0a04d8d4619085f60569e4d02dc04200b40b31d9a0ce092802d017c05e00b817202d881a8648505017c02e01780f902ac73278040a7059802d00ac94221a8029025c026510407f1c9872e6039421018c29271b405f3ef814e099404b5d29f820918626666403740a965a028818a03b80120ce862e7e0402f009802e00d81c201280623648aca66f404b0098036070802e3649e4672b4037009805e00d804a34b8b860e0404b0098036017804a3548b7e00b800207d8382344809610a807e1c18091025cace0c68daa4d89bea14d869217486261c74093009941d01fc026012946500dc02600d802e01286aa017800205c83c61c3842a51987065074037009804a017803634b81f600b8ace35480ba057817201f80960248da621b830e7ae9ada084409700984de145940d00dc04a00d409300980a501fc026012802e05c84da2b3805e35493ae36a936279a859e1b3851650295220cd405f335802d012c02e23a802e7d591ea1a98c9e2b2817e10388de01d402f07b802601f805e00b800238480aa025804a52390fe6f38ad202483d62a68136374881a1a28c5213381c624a8016346817a1a0838a187907e2f2800a25c88560a49fcd02acd9200b40970259f2e00b409701f802e0a08ad2374802601f8e1243f802e0f58002024868a2e5948e346861e492855e52740931c886fe50e407f00b8ad236483d63748b9601f80d262b407f009802e2b48d9237483d62e581ee01290c616a860636d80021c58f263ca868a4928d1a187807e38582fe51392be286930d01fc02600b8ad23648dd2346801643183d62e5805e0c3867601f8812314861e0af817a25c87e62f2907e21389da4e4407f7398df26d88605017c02600b8d922b48dd233d81ee01f805e13a407f005802d01ec026518405f00b9c2207b8e1200b8d92523947a2b48dd233d85fe6b594ad012dc2200bc02e00981c201f805e00d8d2e207804a0d784da24196ca17589b6058807a6e3882609e8d7e0878855017c026207804a0d784da01f81c235480ba2df838e00b81ee243892238394a2198807a7528d8a0ab8c1a19e9db6187876e3378239012c02607086aa009802e175807e07080ba01787661da842a04d93ae012807a2068972025882247e85ee130404b009807e0708d523628036024838e012407b00981c234b8d1201f8b7e02a861e01e8049017c026207807e07096ca00b81ee00981c235480ba1c68b7e0008a9a38382b644391060e78a1e743828a3ea8fb22af81ca39e835a0d49b9e0b380a20c0830604b805e4eb9362387855e3c694a23378ce21c4860a0e040af009876d024c02607081ee02489b655f4093009802e07b81c235f803660d8faa07280ae0cf809102bc02607b8e0e070831a0c3812e0e79bfa1aa867a82e409300981c235f803607b98363ec8eca00b85d601f96ca0e080ba02b8dea6fa8096208881e02480c22e380b1030c0260708d7e07b98363ec8f5628183822fc80ba456882203086621eb881609698b9030cd7e37a9bea30680b30098dea354881a06185ee40a40932fc83ea13282ba11981020358a9202488e621440af00981c23549362025882220781ee00b8a9a10a86aa19e800a04d881a77884d9025c0260dc407f00981c235480ba02587664d880ae1d7961600981c227789da3548d8200d807e08140af00980c202e809609b81c235493623378b7e338860a18486a6641882214a876627789da361803608180ae02c8b9e05090d9030c0260708a4606c82f602bc02607080962df8d524d88cde338860a01f40ab34b8d121879db62a18219025c0260708a46025882602a81b1025c0260708a4628c809602b8d52207800203080ca5858b9e2e18d2e1a9867a20880da0318dbe6339a46111845e64d98de5ac40db62e9a36111845e64a98de5a640c300981c22918a4e2078002370802e03086a619e882204d81ee0468661032c0260708a4628c809602b881e0009a3a0318dbe3609a49031c0260708a32291944620d9af9025c09a77687c602587ca18e8b2219ea1a1030d7e249740b300981c2291896635493623388cde02e876609ba1462df8612182861e1a9882264180b28318b9e00d842e08f8ff102cc02601f40af00981c2291896685180ab27980ba40980a719e876d01fc382206407b00981c202e9db601e89de10681fe4ab407b00981c276d8a8e29c96ca053881a08b822a0e085e66148345012c02607080ba2df897225e804a01e9db5012c02607086aa012407b00987e229c8a8e0ab92ae1aa85dd012c0260708d5202e8b7e3378ce21828d8a306803614a83c60d9898e236402f00981c2354881e02e802e0128dea01f80a6507826e1d993ae04d92be0a58079029c02600080da)) (q (ReplayFast.packedGroup 6 0x180ee032821e05c800e034884203380222e78001003c0ca05c821e03b800603d800e0068011000c00201c885600a964e13e81a1006c08e00a9b3a0068001004d98a6908502682400f5f080f5001c0ca0038006317822601184d1001c006003808a00a80122e18b9a0878002007802620098be13e9981009c04e000401f1e08001004c01e0034007003809a2e798ae31687a2225860e204808a4d396620019b3a00a805e7ce810a039810d003c09a022802a00d80266ce80121d5821e003402700a8026000826a200880a0b58c8e01540131268496003c00200389aa00488021409981026c5ca00b408f5f0809a215408b00b89066d040872ad802d020c94a00a406720680a500dc132038401b59385025aa9a39004d6b62009a3d003c80a1ff96a21409649000c002004801a5f08081000c0120009e82021800e76f82260328011003cb8600d40030218012032801208981fa08b8066000843a1209e4600380f2019801208b82260009e623109e46120843a07e801a022808e15499f9023c00e08981fa08b97fa24c96cd022c0120899805019c0660228012032801a0278b8600740030318001022c0ee0044067019801a004800e09a84fe00080ee053811600a406700680125849892628806602280ee03d408b00389325b781fa03240870068012020c0ee027406700698925848012019809e626822e2298bb6163804a10e8b9662997720ce82e25cc4067020806662540832e180825b781fa12b858d020c1da00780a501bc1d203240372048076260401b00480ca023801a058814a1f2401b004822e0c48cc2000401300680122e688aa0124013000801a004801e2e59c1a0bd401f05c80ce0bd4013004809e0068b86029800279f8aba7539d1a2bb83322768a3a2189b6200aa05a62b816a2f282f216d801d004c0a60068036019814604799a2006806666a9872596820e2299a7e03498ae2e599b600491860218f4e5d2401300688a669f80d262b8b9666d8db601999aa029812a004833a35a8d065d240672298b86012d8ae0349a7d00dc01a229808a4618b9e02981465618425006c12e040814205d801a054817a056811e00a804a00d813a845404b05e814205d801a054815a047802a040812e04e828d00dc17a056814205d801a054811e00a810204e817a64f841e049965a028812e02980120f4815a05081760068152249833a020804a00d843a100403705e965a64f815a66880660508176006815204799aa00d806e091861a666404b59699a2019879a66a8e463928e1e3cf804a02f415b050815a040417704b80a60519585006c1765038176050810205e817e006815b228827d006d9aa63a800e0568142040812e668811e2c3802a152801a0a3893e47b417f238814105ec12e05180a505dc14204b813223da115050d02a04c874a0ea837d04ec956000410304b80a604e812a05e817e0cf81021d2835640a4103238812e029817a05f8102003815a078993e0ce808205087fa027862211b99aa63a817618b861a3f399b66669b666d3860212f83cd05fd5f207897cd040c14204b80a604e828e2b3810204a835505ec12e029813a04a800e66995aa5fe84f605e414304b80a604e812a003802a05a84f605095aa5fe817b0ea9965050c00e04b816a13d80a604e812a07894d605088f6591416b02999a6596892e037800a79f81ed04bc12e5f28001058df2a000415b59684f6591412f000815a258802a05c822a04b84e1056c8e2138414f6588802659409b7578099052c5ca000414716785b602d414300386be13da116591413f817802904bdb3a74c95f1047c8b6596411728e9e1503cd6325a2967e09895d5033c81a03398ad008cb9a22a881a0bd802262b409f215809e00a40c77479e7630e40a703c8116029903203140f304580f246e411770880a5031c11604440a702991ba70d80c5046ca3a00a411770691622e591f20468116031411b3648df273980e636c8605045de7e00291f244c828a45a8d922ae8dee0458a3a8179a8e4dd91a6468890678f411745a91f244c9e7e00291ba00a811645f80ae8388672453411700a8cc679f800a47c91320a29c1a4588b96289826e04d8d460468116469411b297a111045d95218741134589c1a2e59c720bb9b69009c21e40a401f009801d042c0260d040ff009923103cc0260b240ef009836d03ac02625a40e70098f7d036c02643140cb0098515031c02646340c3009944d02ec02651940b700993a902cc0264af4097009945501fc9860409b3501ac026512402b029947a025802a4b0802e47c807d00ac02e00a947e02581666b7402b009802a508830a02587260d28d922b4802e0599e7e706916251e800a33d93026f696d20a281220358e8e3e98f0a01a813635180f27d88642104820211493125eb85921d486fe1b2963a0ff851e1db985d01ac02a508809600b9e7e00287260c2816651e9162364a06201a919e03986724c4406b1729ae6203402b00b80b601a946e) (ReplayFast.packedGroup 5 0x3a38daa0c68e7a3c295ee190800e17d8cd605781b61be806e791801200740332ac80320098af900dcab26e78e8e39e95ee046800e2bb402b00d800202e800609b809200a803a79f80fd00acaba0098af62be9ace046802a00c8096030821601a403b00d826e024800202e800600e80c2246811a00f806a0039a8900fcd8e041403b001816600d807a289826e024830a00080ea063a0c22ae80de04f403735881660008006005801a531910a79f8aba002828a09b943e6f68726037811a2bb8906020800e5289492064886624582aa75c87da055403325780a500ac95202940270ed80a5008c05e029401f0b684f1004ca6a004401b006826e38281360598006005801e78193d5007de7e0028aba05980060058e8e3a48e7a397806200a8a3a2bb89063e593d5006de7e0028166001801607481be1c08e0a4a38369005c0a6001800200b9c2a6b9a0da2ae81667ca83b617289e27738afa00a8016531887a52894b20c9816e33188bd005c02e0299f2a00a83b62ae8afa172a0da7739ae6382949e52b948e05b8216060400702c80024b78e0a4b6816638381ed000c0060008065001c00600780da00b81121c6801600280223a48f760368ab60068cc60009162133873601a80b600c818e18780c22449e85008e11a06380b5007c01600781361cb802600b800202b881a04480a60f983de0f8909642e834e06385765bc86ca5c0401f00b8d920059e7e00280262ad8002818881a33180a600d81220078e8e2ce8e7a008403705980021cd942650e9396063805a02a80de3a4802a3dd8a3a014937650b89067a1401f00b800220680a6364a0620f584ce059801679f800a2ad80320af861e00d937628e801e869802900dcd928188bde6fa801600b9e7e002800220680320f584ce059873625b8a3a6b5801e6f680d61f5885900ccd1a70640238178021009db0200b402357b8029007c00245885aa2ad8736364801643f948e006860679f861e002881a52780320a2840a029401700b80164b490522b4801a331800245885aa1338c7a1cd92c605992da7068d9202c929620680a634686861879bea2f792ce06582a221989127a1802a3db8f7a28e8f623038e5a5ba9d8a7dd401b000868a763400f2558029001de7e00b400300380020218006375803e40a400700b800e021800623780760cb8049001c02e0218d9e3748b96001401329e807e22c400f0f584c600b84060218d92375800700e8049000c00204c80e27918003))) (ReplayFast.packedGroup 3 0x2e0108006000830e0e580fa85e94ea09489e604689060dd818a0794007008800300b8aba0008166003801a5319e7e002801600193da06380aa0168e920378e5e04685262bb400f059800201e80ba003806a0048aba0099ace2bd9d1a0198096046890631f888d004c0b6003806a00a8136059807a351800202e80060a5818e1d09e7e2ae800a7818e8a3a38e923d88e7a3c28f7639795ee75586460468aee2418082030904a7a1824e07a400f00a8136059807a35180060a58ab200c80b61d09e7e00280367818092)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z275:=zu 5 1 [4,7,13] (by decide)
  have Z276:=zu 5 1 [4,7,21] (by decide)
  have Z277:=zu 5 1 [4,7,37] (by decide)
  have Z281:=zu 5 1 [4,13,21] (by decide)
  have Z282:=zu 5 1 [4,13,37] (by decide)
  have Z284:=zu 5 1 [7,1,13] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z286:=zu 5 1 [7,1,37] (by decide)
  have Z287:=zu 5 1 [7,13,21] (by decide)
  have Z288:=zu 5 1 [7,13,37] (by decide)
  have Z289:=zu 5 1 [7,21,37] (by decide)
  have Z290:=zu 5 1 [1,13,21] (by decide)
  have Z291:=zu 5 1 [1,13,37] (by decide)
  have Z293:=zu 5 1 [13,21,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z375:=zl 7 0 [6,5,3,15,39] (by decide)
  have Z377:=zl 7 0 [6,5,15,23,39] (by decide)
  have Z378:=zl 7 0 [6,3,15,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z381:=zu 7 1 [6,5,15] (by decide)
  have Z382:=zu 7 1 [6,5,23] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z384:=zu 7 1 [6,3,15] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z387:=zu 7 1 [6,15,23] (by decide)
  have Z388:=zu 7 1 [6,15,39] (by decide)
  have Z389:=zu 7 1 [6,23,39] (by decide)
  have Z390:=zu 7 1 [5,3,15] (by decide)
  have Z391:=zu 7 1 [5,3,23] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z393:=zu 7 1 [5,15,23] (by decide)
  have Z394:=zu 7 1 [5,15,39] (by decide)
  have Z395:=zu 7 1 [5,23,39] (by decide)
  have Z396:=zu 7 1 [3,15,23] (by decide)
  have Z397:=zu 7 1 [3,15,39] (by decide)
  have Z398:=zu 7 1 [3,23,39] (by decide)
  have Z399:=zu 7 1 [15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z486:=zu 9 1 [8,11,13] (by decide)
  have Z491:=zu 9 1 [8,13,25] (by decide)
  have Z492:=zu 9 1 [8,13,41] (by decide)
  have Z496:=zu 9 1 [11,13,1] (by decide)
  have Z497:=zu 9 1 [11,13,25] (by decide)
  have Z498:=zu 9 1 [11,13,41] (by decide)
  have Z502:=zu 9 1 [13,1,25] (by decide)
  have Z504:=zu 9 1 [13,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z596:=zu 11 1 [10,15,3] (by decide)
  have Z597:=zu 11 1 [10,15,27] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z608:=zu 11 1 [15,3,27] (by decide)
  have Z609:=zu 11 1 [15,3,43] (by decide)
  have Z610:=zu 11 1 [15,27,43] (by decide)
  have Z611:=zu 11 1 [3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z648:=zu 12 1 [13,14,44] (by decide)
  have Z651:=zu 12 1 [13,8,44] (by decide)
  have Z653:=zu 12 1 [13,4,44] (by decide)
  have Z654:=zu 12 1 [13,28,44] (by decide)
  have Z699:=zu 13 1 [12,15,5] (by decide)
  have Z702:=zu 13 1 [12,9,5] (by decide)
  have Z708:=zu 13 1 [15,9,5] (by decide)
  have Z712:=zu 13 1 [15,5,45] (by decide)
  have Z715:=zu 13 1 [9,5,45] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z755:=zu 14 1 [15,10,6] (by decide)
  have Z756:=zu 14 1 [15,10,30] (by decide)
  have Z758:=zu 14 1 [15,6,30] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z804:=zu 15 1 [14,13,11] (by decide)
  have Z805:=zu 15 1 [14,13,7] (by decide)
  have Z806:=zu 15 1 [14,13,31] (by decide)
  have Z807:=zu 15 1 [14,13,47] (by decide)
  have Z809:=zu 15 1 [14,11,31] (by decide)
  have Z811:=zu 15 1 [14,7,31] (by decide)
  have Z813:=zu 15 1 [14,31,47] (by decide)
  have Z814:=zu 15 1 [13,11,7] (by decide)
  have Z815:=zu 15 1 [13,11,31] (by decide)
  have Z816:=zu 15 1 [13,11,47] (by decide)
  have Z817:=zu 15 1 [13,7,31] (by decide)
  have Z818:=zu 15 1 [13,7,47] (by decide)
  have Z819:=zu 15 1 [13,31,47] (by decide)
  have Z822:=zu 15 1 [11,31,47] (by decide)
  have Z823:=zu 15 1 [7,31,47] (by decide)
  have Z828:=zl 15 1 [14,11,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z920:=zu 17 1 [19,21,25] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z953:=zu 18 0 [22,26,2] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1015:=zl 19 0 [17,23,27,3,51] (by decide)
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1017:=zu 19 1 [18,17,27] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1020:=zu 19 1 [18,23,27] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1023:=zu 19 1 [18,27,3] (by decide)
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
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1133:=zu 21 1 [23,17,5] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1137:=zu 21 1 [23,5,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1156:=zu 22 0 [23,30,6] (by decide)
  have Z1157:=zu 22 0 [23,30,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1162:=zu 22 0 [20,30,6] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1172:=zl 22 0 [23,20,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1202:=zu 23 0 [22,21,19] (by decide)
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1225:=zl 23 0 [22,21,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1238:=zu 23 1 [21,19,31] (by decide)
  have Z1241:=zu 23 1 [21,31,7] (by decide)
  have Z1244:=zu 23 1 [19,31,7] (by decide)
  have Z1248:=zl 23 1 [22,21,19,31,7] (by decide)
  have Z1249:=zl 23 1 [22,21,19,31,55] (by decide)
  have Z1250:=zl 23 1 [22,21,19,7,55] (by decide)
  have Z1251:=zl 23 1 [22,21,31,7,55] (by decide)
  have Z1252:=zl 23 1 [22,19,31,7,55] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1335:=zu 25 1 [24,27,17] (by decide)
  have Z1336:=zu 25 1 [24,27,9] (by decide)
  have Z1337:=zu 25 1 [24,27,57] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1347:=zu 25 1 [27,17,9] (by decide)
  have Z1348:=zu 25 1 [27,17,57] (by decide)
  have Z1349:=zu 25 1 [27,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1392:=zu 26 1 [27,30,10] (by decide)
  have Z1393:=zu 26 1 [27,30,58] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1440:=zu 27 1 [26,25,31] (by decide)
  have Z1441:=zu 27 1 [26,25,19] (by decide)
  have Z1442:=zu 27 1 [26,25,11] (by decide)
  have Z1443:=zu 27 1 [26,25,59] (by decide)
  have Z1444:=zu 27 1 [26,31,19] (by decide)
  have Z1445:=zu 27 1 [26,31,11] (by decide)
  have Z1446:=zu 27 1 [26,31,59] (by decide)
  have Z1447:=zu 27 1 [26,19,11] (by decide)
  have Z1448:=zu 27 1 [26,19,59] (by decide)
  have Z1449:=zu 27 1 [26,11,59] (by decide)
  have Z1450:=zu 27 1 [25,31,19] (by decide)
  have Z1451:=zu 27 1 [25,31,11] (by decide)
  have Z1452:=zu 27 1 [25,31,59] (by decide)
  have Z1453:=zu 27 1 [25,19,11] (by decide)
  have Z1454:=zu 27 1 [25,19,59] (by decide)
  have Z1455:=zu 27 1 [25,11,59] (by decide)
  have Z1457:=zu 27 1 [31,19,59] (by decide)
  have Z1458:=zu 27 1 [31,11,59] (by decide)
  have Z1459:=zu 27 1 [19,11,59] (by decide)
  have Z1464:=zl 27 1 [26,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1475:=zu 28 0 [29,20,60] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1523:=zu 29 0 [28,31,61] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1534:=zu 29 0 [31,21,61] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1544:=zl 29 0 [28,25,21,13,61] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1602:=zu 30 1 [31,28,62] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1629:=zu 31 0 [30,29,63] (by decide)
  have Z1634:=zu 31 0 [30,23,63] (by decide)
  have Z1640:=zu 31 0 [29,23,63] (by decide)
  have Z1646:=zl 31 0 [30,29,27,23,15] (by decide)
  have Z1656:=zu 31 1 [30,27,23] (by decide)
  have Z1657:=zu 31 1 [30,27,15] (by decide)
  have Z1659:=zu 31 1 [30,23,15] (by decide)
  have Z1668:=zu 31 1 [27,23,15] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1874:=zu 35 1 [33,39,43] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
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
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2034:=zu 38 1 [36,34,54] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2072:=zl 39 0 [38,37,35,55,7] (by decide)
  have Z2074:=zl 39 0 [38,35,47,55,7] (by decide)
  have Z2075:=zl 39 0 [37,35,47,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2090:=zu 39 1 [37,47,7] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2102:=m.sepC 40 (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  intro h16 h56 h64 h70 h78 h87 h90 h92 h94 h120 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u6 := (R u70 (m.sepC 5 (by decide)) 70)
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u26 := (R u90 (m.sepC 25 (by decide)) 90)
  have u28 := (R u92 (m.sepC 27 (by decide)) 92)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u111 := (R u127 (R u109 (R u107 (zu 46 1 [44,42,62] (by decide)) 107) 109) 127)
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u63 := (R u127 (m.sepC 62 (by decide)) 127)
  have u128 := (R u64 (m.sepC 63 (by decide)) 64)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s26698 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 57 3 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨(R u90 Z920 90),(R (R (zp true [26,41,55] [] 0 0 (by decide)) u56 56) u120 120),(R u90 Z920 90),(R u90 Z920 90)⟩,⟨Z1850,(R (R (zp false [15,29,53] [] 0 0 (by decide)) u16 16) u94 94),Z1850,Z1850⟩,(R (zl 51 0 [50,49,55,35,19] (by decide)) u56 56)⟩,⟨⟨Z177,(R (R (zp true [55,59] [32] 0 1 (by decide)) u56 56) u120 120),Z177,Z177⟩,⟨Z1104,(R (zp false [9,15] [40] 1 0 (by decide)) u16 16),Z1104,Z1104⟩,⟨(R Z2048 u111 111),(R (zp false [18,24,29] [] 0 0 (by decide)) u94 94),(R Z2048 u111 111),(R Z2048 u111 111)⟩,(R (zl 57 0 [56,61,49,41,25] (by decide)) u26 26)⟩,⟨⟨Z384,(R (zp true [11,22,47] [] 0 0 (by decide)) u87 87),Z384,Z384⟩,⟨(R Z1279 u26 26),(R (zp false [3,15,57] [] 0 0 (by decide)) u16 16),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R (R u107 Z2241 107) u111 111),(R (zp false [29,33,53] [] 0 0 (by decide)) u94 94),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,(R u127 (R (zl 62 1 [60,58,54,46,30] (by decide)) u111 111) 127)⟩,⟨⟨bk45.1.1.2.1.1,(zp true [19,28,35] [] 0 0 (by decide)),bk45.1.1.2.1.1,bk45.1.1.2.1.1⟩,⟨Z1523,(zp false [6,24,30] [] 0 0 (by decide)),Z1523,Z1523⟩,bk49.1.1.1.1.2.2,(zb 24 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.1,(R (R (zp true [11,55] [16] 1 0 (by decide)) u56 56) u120 120),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨Z992,(R (R (zp true [31,35,55] [] 0 0 (by decide)) u56 56) u120 120),Z992,Z992⟩,⟨Z1881,(zp false [17,18,30] [] 0 0 (by decide)),Z1881,Z1881⟩,(m.sepC 52 (by decide))⟩,⟨⟨bk65.2.2.2.1.1,(zp true [7,19,28] [] 0 0 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1149,(zp false [17,53] [40] 1 0 (by decide)),Z1149,Z1149⟩,⟨Z2077,(zp false [20,23,30] [] 0 0 (by decide)),Z2077,Z2077⟩,(m.sepC 58 (by decide))⟩,⟨⟨Z404,(zp true [11,37,59] [] 0 0 (by decide)),Z404,Z404⟩,⟨(R Z1383 u28 28),(zp false [3,20,23] [] 0 0 (by decide)),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨bk107.2.1.2.2.1.2,(zp false [39,51,53] [] 0 0 (by decide)),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,(m.conC 11 (by decide))⟩,⟨⟨(R u78 (R u70 Z715 70) 78),(R (R (zp true [21,26,55] [] 0 0 (by decide)) u56 56) u120 120),(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨Z1589,(R (zp false [9,20,29] [] 0 0 (by decide)) u94 94),Z1589,Z1589⟩,bk113.1.1.2.2.2.2,(zb 33 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(R (R (zp true [21,55] [16] 1 0 (by decide)) u56 56) u120 120),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z1022,(R (R (zp true [37,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z1022,Z1022⟩,⟨Z1955,(zp false [17,23,53] [] 0 0 (by decide)),Z1955,Z1955⟩,(R (zl 53 0 [52,55,49,61,37] (by decide)) u56 56)⟩,⟨⟨(R u78 (R u70 Z293 70) 78),(zp true [7,28,59] [] 0 0 (by decide)),(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨Z1165,(zp false [23,24] [40] 1 0 (by decide)),Z1165,Z1165⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [20,33,51] [] 0 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,(R u92 (zu 59 1 [57,43,27] (by decide)) 92)⟩,⟨⟨(R u90 Z505 90),(R (R (zp true [14,21,55] [] 0 0 (by decide)) u56 56) u120 120),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u92 Z1445 92),(R (zp false [3,29,51] [] 0 0 (by decide)) u94 94),(R u92 Z1445 92),(R u92 Z1445 92)⟩,bk109.1.2.1.2.2.1,(zb 11 5 (by decide))⟩,⟨⟨(R Z775 u111 111),(R (zp true [22,26,28] [] 0 0 (by decide)) u87 87),(R Z775 u111 111),(R Z775 u111 111)⟩,⟨(R (R Z1646 u16 16) u28 28),(R (zp false [15,17,53] [] 0 0 (by decide)) u16 16),(R (R Z1646 u16 16) u28 28),(R (R Z1646 u16 16) u28 28)⟩,bk49.1.2.1.1.2.2,(zb 39 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zp true [28,61] [32] 0 1 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z1063,(zp true [47,59,61] [] 0 0 (by decide)),Z1063,Z1063⟩,⟨Z2018,(zp false [17,33,53] [] 0 0 (by decide)),Z2018,Z2018⟩,(R (zl 53 1 [55,49,61,37,21] (by decide)) u120 120)⟩,⟨⟨(R Z349 u87 87),(zp true [7,59,61] [] 0 0 (by decide)),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R Z1223 u56 56),(zp false [33,57] [40] 1 0 (by decide)),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨bk43.2.1.1.1.1,(zp false [23,33,53] [] 0 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,(R u64 (zu 61 0 [63,53,29] (by decide)) 64)⟩,⟨⟨Z559,(R (R (zp true [14,35,55] [] 0 0 (by decide)) u56 56) u120 120),Z559,Z559⟩,⟨Z1467,(R (zp false [6,15,18] [] 0 0 (by decide)) u16 16),Z1467,Z1467⟩,bk109.2.1.2.2.2.1,(zb 18 4 (by decide))⟩,⟨⟨Z823,(R (R (R (zp true [22,38,55] [] 0 0 (by decide)) u56 56) u87 87) u120 120),Z823,Z823⟩,⟨Z1769,(R (zp false [15,20,51] [] 0 0 (by decide)) u16 16),Z1769,Z1769⟩,bk49.2.1.1.2.2.2,(zb 47 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.1,(m.conC 8 (by decide)),bk1.1.1.2.1.1,bk1.1.1.2.1.1⟩,⟨Z936,(R (R (zp true [26,55,61] [] 0 0 (by decide)) u56 56) u120 120),Z936,Z936⟩,⟨Z1859,(R (zp false [15,30,53] [] 0 0 (by decide)) u16 16),Z1859,Z1859⟩,(zu 51 1 [50,59,35] (by decide))⟩,⟨⟨Z189,(R (R (zp true [55,61] [32] 0 1 (by decide)) u56 56) u120 120),Z189,Z189⟩,⟨Z1113,(R (zp false [9,29] [40] 1 0 (by decide)) u94 94),Z1113,Z1113⟩,⟨Z2053,(R (zp false [18,29,39] [] 0 0 (by decide)) u94 94),Z2053,Z2053⟩,(R u90 (zu 57 1 [56,59,25] (by decide)) 90)⟩,⟨⟨Z388,(zp true [11,26,47] [] 0 0 (by decide)),Z388,Z388⟩,⟨(R u90 Z1287 90),(R (zp false [3,17,29] [] 0 0 (by decide)) u94 94),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨bk43.2.1.2.1.1,(R (zp false [29,39,54] [] 0 0 (by decide)) u94 94),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,(R u64 (zu 63 0 [59,47,31] (by decide)) 64)⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R (zp true [19,35,55] [] 0 0 (by decide)) u56 56) u120 120),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R (R Z1544 u14 14) u26 26),(R (zp false [6,29,51] [] 0 0 (by decide)) u94 94),(R (R Z1544 u14 14) u26 26),(R (R Z1544 u14 14) u26 26)⟩,bk49.1.1.2.2.2.2,(zb 28 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(R (R (zp true [14,55] [16] 1 0 (by decide)) u56 56) u120 120),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨Z999,(zp true [31,41,47] [] 0 0 (by decide)),Z999,Z999⟩,⟨Z1885,(zp false [17,20,23] [] 0 0 (by decide)),Z1885,Z1885⟩,bk113.2.2.1.2.1⟩,⟨⟨(R u70 Z276 70),(zp true [7,19,59] [] 0 0 (by decide)),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1153,(zp false [18,53] [40] 1 0 (by decide)),Z1153,Z1153⟩,⟨Z2084,(zp false [20,23,53] [] 0 0 (by decide)),Z2084,Z2084⟩,(R u127 bk107.2.2.2.2.1.2 127)⟩,⟨⟨Z459,(zp true [11,41,59] [] 0 0 (by decide)),Z459,Z459⟩,⟨(R u92 Z1391 92),(zp false [3,20,51] [] 0 0 (by decide)),(R u92 Z1391 92),(R u92 Z1391 92)⟩,(zl 43 1 [41,47,35,59,11] (by decide)),(zb 6 0 (by decide))⟩,⟨⟨(R Z747 u16 16),(zp true [21,35,41] [] 0 0 (by decide)),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1604,(R (zp false [9,29,30] [] 0 0 (by decide)) u94 94),Z1604,Z1604⟩,bk113.1.1.1.1.1,(zb 35 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(R (zp true [22,28] [32] 0 1 (by decide)) u87 87),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨(R u92 Z1026 92),(R (R (zp true [37,55,61] [] 0 0 (by decide)) u56 56) u120 120),(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨(R u70 Z1973 70),(R (zp false [17,29,33] [] 0 0 (by decide)) u94 94),(R u70 Z1973 70),(R u70 Z1973 70)⟩,(zu 53 1 [52,61,37] (by decide))⟩,⟨⟨Z309,(zp true [7,31,59] [] 0 0 (by decide)),Z309,Z309⟩,⟨Z1201,(zp false [23,53] [40] 1 0 (by decide)),Z1201,Z1201⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [20,51,53] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,(R u127 bk109.2.2.2.1.2.2 127)⟩,⟨⟨bk43.1.1.1.1.2.2,(R (zp true [14,22,31] [] 0 0 (by decide)) u87 87),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨(R u92 Z1449 92),(zp false [3,30,33] [] 0 0 (by decide)),(R u92 Z1449 92),(R u92 Z1449 92)⟩,(R (R u109 (zl 44 1 [45,46,40,36,60,12] (by decide)) 109) u111 111),(zb 14 3 (by decide))⟩,⟨⟨(R u78 Z806 78),(R (zp true [22,28,31] [] 0 0 (by decide)) u87 87),(R u78 Z806 78),(R u78 Z806 78)⟩,⟨(R u92 Z1668 92),(R (zp false [15,18,30] [] 0 0 (by decide)) u16 16),(R u92 Z1668 92),(R u92 Z1668 92)⟩,bk113.1.2.1.2.2.1,(zb 41 5 (by decide))⟩⟩,⟨⟨⟨Z139,(R (R (zp true [35,55] [32] 0 1 (by decide)) u56 56) u120 120),Z139,Z139⟩,⟨Z1076,(zp false [3,20] [40] 1 0 (by decide)),Z1076,Z1076⟩,⟨Z2025,(zp false [17,51,53] [] 0 0 (by decide)),Z2025,Z2025⟩,(R (zl 54 0 [55,52,50,38,22] (by decide)) u56 56)⟩,⟨⟨Z353,(zp true [11,14,61] [] 0 0 (by decide)),Z353,Z353⟩,⟨Z1238,(zp false [53,57] [40] 1 0 (by decide)),Z1238,Z1238⟩,⟨bk43.1.2.1.2.2.1,(R (zp false [24,29,51] [] 0 0 (by decide)) u94 94),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,(R (R (zl 61 1 [60,63,57,45,29] (by decide)) u94 94) u128 128)⟩,⟨⟨(R Z589 u28 28),(R (R (zp true [14,41,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1477,(R (zp false [6,15,51] [] 0 0 (by decide)) u16 16),Z1477,Z1477⟩,(R u109 (R u78 (zu 45 1 [44,61,13] (by decide)) 78) 109),(zb 20 1 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (zp true [22,47,61] [] 0 0 (by decide)) u87 87),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1781,(R (zp false [15,23,33] [] 0 0 (by decide)) u16 16),Z1781,Z1781⟩,bk113.2.1.2.1.2.1,(zb 51 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(m.conC 6 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨Z970,(R (R (zp true [28,35,55] [] 0 0 (by decide)) u56 56) u120 120),Z970,Z970⟩,⟨Z1870,(R (zp false [15,39,51] [] 0 0 (by decide)) u16 16),Z1870,Z1870⟩,(zu 51 1 [49,35,19] (by decide))⟩,⟨⟨Z193,(R (R (zp true [7,11,55] [] 0 0 (by decide)) u56 56) u120 120),Z193,Z193⟩,⟨(R u70 Z1127 70),(R (zp false [15,23] [40] 1 0 (by decide)) u16 16),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z2060,(R (zp false [18,29,57] [] 0 0 (by decide)) u94 94),Z2060,Z2060⟩,(zu 57 1 [59,61,41] (by decide))⟩,⟨⟨(R u70 Z392 70),(zp true [11,28,35] [] 0 0 (by decide)),(R u70 Z392 70),(R u70 Z392 70)⟩,⟨(R u92 (R u90 Z1337 90) 92),(zp false [3,17,51] [] 0 0 (by decide)),(R u92 (R u90 Z1337 90) 92),(R u92 (R u90 Z1337 90) 92)⟩,⟨bk43.2.1.1.2.2.1,(R (zp false [29,51,57] [] 0 0 (by decide)) u94 94),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,(m.conC 0 (by decide))⟩,⟨⟨bk109.1.1.1.1.2,(zp true [19,41,61] [] 0 0 (by decide)),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1574,(zp false [6,39,53] [] 0 0 (by decide)),Z1574,Z1574⟩,bk113.1.1.1.2.2.2,(zb 29 3 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zp true [19,26] [32] 0 1 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z1008,(R (R (zp true [31,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z1008,Z1008⟩,⟨Z1889,(zp false [17,20,33] [] 0 0 (by decide)),Z1889,Z1889⟩,bk113.2.2.2.1.1⟩,⟨⟨(R u78 (R u70 Z284 70) 78),(R (zp true [7,22,31] [] 0 0 (by decide)) u87 87),(R u78 (R u70 Z284 70) 78),(R u78 (R u70 Z284 70) 78)⟩,⟨Z1157,(R (zp false [20,29] [40] 1 0 (by decide)) u94 94),Z1157,Z1157⟩,⟨Z2093,(R (zp false [20,29,33] [] 0 0 (by decide)) u94 94),Z2093,Z2093⟩,(R u127 bk107.2.2.2.2.2.1 127)⟩,⟨⟨(R u78 Z486 78),(R (R (zp true [11,55,59] [] 0 0 (by decide)) u56 56) u120 120),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u92 Z1395 92),(zp false [3,23,51] [] 0 0 (by decide)),(R u92 Z1395 92),(R u92 Z1395 92)⟩,bk45.1.2.1.2.1,(zb 7 5 (by decide))⟩,⟨⟨Z755,(zp true [21,41,47] [] 0 0 (by decide)),Z755,Z755⟩,⟨(R u127 Z1611 127),(R (zp false [9,29,53] [] 0 0 (by decide)) u94 94),(R u127 Z1611 127),(R u127 Z1611 127)⟩,bk49.1.2.2.1.1,(zb 37 1 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zp true [26,28] [32] 0 1 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨(R u92 Z1030 92),(R (R (zp true [38,55,61] [] 0 0 (by decide)) u56 56) u120 120),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨(R u70 Z1982 70),(R (zp false [17,29,54] [] 0 0 (by decide)) u94 94),(R u70 Z1982 70),(R u70 Z1982 70)⟩,(zu 53 1 [49,61,21] (by decide))⟩,⟨⟨Z328,(R (R (zp true [7,37,55] [] 0 0 (by decide)) u56 56) u120 120),Z328,Z328⟩,⟨Z1206,(zp false [24,57] [40] 1 0 (by decide)),Z1206,Z1206⟩,⟨Z2177,(R (zp false [23,29,33] [] 0 0 (by decide)) u94 94),Z2177,Z2177⟩,(R u127 bk109.2.2.2.2.2.2 127)⟩,⟨⟨bk107.1.1.1.1.1,(R (R (zp true [14,26,55] [] 0 0 (by decide)) u56 56) u120 120),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨(R u92 (R u90 Z1453 90) 92),(zp false [3,33,53] [] 0 0 (by decide)),(R u92 (R u90 Z1453 90) 92),(R u92 (R u90 Z1453 90) 92)⟩,bk45.2.1.2.2.1,(zb 17 1 (by decide))⟩,⟨⟨Z813,(R (zp true [22,31,41] [] 0 0 (by decide)) u87 87),Z813,Z813⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (zp false [15,18,54] [] 0 0 (by decide)) u16 16),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,bk113.2.1.1.1.1,(zb 44 1 (by decide))⟩⟩,⟨⟨⟨Z160,(R (R (zp true [41,55] [16] 1 0 (by decide)) u56 56) u120 120),Z160,Z160⟩,⟨Z1093,(zp false [3,57] [40] 1 0 (by decide)),Z1093,Z1093⟩,⟨Z2032,(zp false [18,20,33] [] 0 0 (by decide)),Z2032,Z2032⟩,(R u127 (zu 54 1 [50,62,38] (by decide)) 127)⟩,⟨⟨Z372,(R (R (zp true [11,19,55] [] 0 0 (by decide)) u56 56) u120 120),Z372,Z372⟩,⟨(R (R Z1249 u87 87) u120 120),(zp false [3,9,39] [] 0 0 (by decide)),(R (R Z1249 u87 87) u120 120),(R (R Z1249 u87 87) u120 120)⟩,⟨bk107.2.1.1.1.1,(R (zp false [29,30,33] [] 0 0 (by decide)) u94 94),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,(R u127 (zu 62 1 [60,58,54] (by decide)) 127)⟩,⟨⟨(R u92 Z597 92),(R (R (zp true [19,21,55] [] 0 0 (by decide)) u56 56) u120 120),(R u92 Z597 92),(R u92 Z597 92)⟩,⟨Z1507,(zp false [6,17,30] [] 0 0 (by decide)),Z1507,Z1507⟩,(m.sepC 47 (by decide)),(zb 22 3 (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [26,28,31] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨bk107.1.1.2.1.2.2,(R (R (zp false [15,24,29] [] 0 0 (by decide)) u16 16) u94 94),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,bk113.2.1.1.1.2.2,(zb 53 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(R (R (zp true [7,55] [16] 1 0 (by decide)) u56 56) u120 120),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨Z986,(R (R (zp true [28,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z986,Z986⟩,⟨Z1876,(zp false [17,18,20] [] 0 0 (by decide)),Z1876,Z1876⟩,(R (zl 51 1 [50,49,55,35,19] (by decide)) u120 120)⟩,⟨⟨(R u70 bk65.2.2.1.1.2.2 70),(R (R (zp true [7,14,55] [] 0 0 (by decide)) u56 56) u120 120),(R u70 bk65.2.2.1.1.2.2 70),(R u70 bk65.2.2.1.1.2.2 70)⟩,⟨Z1134,(R (zp false [15,57] [40] 1 0 (by decide)) u16 16),Z1134,Z1134⟩,⟨(R Z2072 u56 56),(zp false [18,39,51] [] 0 0 (by decide)),(R Z2072 u56 56),(R Z2072 u56 56)⟩,(R u90 (zu 57 1 [59,41,25] (by decide)) 90)⟩,⟨⟨Z396,(R (R (zp true [11,31,55] [] 0 0 (by decide)) u56 56) u120 120),Z396,Z396⟩,⟨(R u92 (R u90 Z1349 90) 92),(R (zp false [3,18,29] [] 0 0 (by decide)) u94 94),(R u92 (R u90 Z1349 90) 92),(R u92 (R u90 Z1349 90) 92)⟩,⟨bk107.2.1.2.2.1.1,(zp false [30,53,57] [] 0 0 (by decide)),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,(m.conC 3 (by decide))⟩,⟨⟨(R u78 (R u70 Z699 70) 78),(R (R (zp true [19,55,61] [] 0 0 (by decide)) u56 56) u120 120),(R u78 (R u70 Z699 70) 78),(R u78 (R u70 Z699 70) 78)⟩,⟨Z1580,(R (zp false [9,17,29] [] 0 0 (by decide)) u94 94),Z1580,Z1580⟩,bk113.1.1.2.2.1,(zb 31 4 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(R (R (zp true [19,55] [16] 1 0 (by decide)) u56 56) u120 120),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z1018,(R (R (zp true [35,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z1018,Z1018⟩,⟨bk109.1.1.2.2.2.2,(R (zp false [17,23,29] [] 0 0 (by decide)) u94 94),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,bk113.2.1.2.2.2.1⟩,⟨⟨(R u78 (R u70 Z288 70) 78),(R (R (zp true [7,26,55] [] 0 0 (by decide)) u56 56) u120 120),(R u78 (R u70 Z288 70) 78),(R u78 (R u70 Z288 70) 78)⟩,⟨Z1161,(zp false [20,51] [40] 1 0 (by decide)),Z1161,Z1161⟩,⟨(R Z2099 u120 120),(R (zp false [20,29,54] [] 0 0 (by decide)) u94 94),(R Z2099 u120 120),(R Z2099 u120 120)⟩,(zu 59 1 [58,57,51] (by decide))⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(R (R (zp true [14,19,55] [] 0 0 (by decide)) u56 56) u120 120),(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨(R u92 (R u90 Z1441 90) 92),(zp false [3,24,51] [] 0 0 (by decide)),(R u92 (R u90 Z1441 90) 92),(R u92 (R u90 Z1441 90) 92)⟩,bk109.2.1.1.1.1,(zb 11 0 (by decide))⟩,⟨⟨Z767,(zp true [21,47,61] [] 0 0 (by decide)),Z767,Z767⟩,⟨Z1625,(R (R (zp false [15,17,29] [] 0 0 (by decide)) u16 16) u94 94),Z1625,Z1625⟩,bk49.1.2.2.1.2.2,(zb 38 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zp true [28,31] [32] 0 1 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨Z1034,(R (R (zp true [41,55,61] [] 0 0 (by decide)) u56 56) u120 120),Z1034,Z1034⟩,⟨Z1990,(zp false [17,30,51] [] 0 0 (by decide)),Z1990,Z1990⟩,(R (zl 53 1 [52,55,49,61,21] (by decide)) u120 120)⟩,⟨⟨Z335,(zp true [7,47,59] [] 0 0 (by decide)),Z335,Z335⟩,⟨Z1213,(R (zp false [29,53] [40] 1 0 (by decide)) u94 94),Z1213,Z1213⟩,⟨Z2203,(R (zp false [23,29,54] [] 0 0 (by decide)) u94 94),Z2203,Z2203⟩,bk109.2.2.1.2.1⟩,⟨⟨bk107.1.1.2.1.2.1,(R (R (zp true [14,28,55] [] 0 0 (by decide)) u56 56) u120 120),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨(R u92 Z1458 92),(zp false [3,39,57] [] 0 0 (by decide)),(R u92 Z1458 92),(R u92 Z1458 92)⟩,bk109.2.1.2.2.2.2,(zb 17 5 (by decide))⟩,⟨⟨(R u78 Z817 78),(R (zp true [22,31,61] [] 0 0 (by decide)) u87 87),(R u78 Z817 78),(R u78 Z817 78)⟩,⟨Z1754,(R (R (zp false [15,20,29] [] 0 0 (by decide)) u16 16) u94 94),Z1754,Z1754⟩,(m.sepC 50 (by decide)),(zb 47 2 (by decide))⟩⟩,⟨⟨⟨Z165,(R (R (zp true [47,55] [32] 0 1 (by decide)) u56 56) u120 120),Z165,Z165⟩,⟨Z1097,(R (zp false [6,29] [40] 1 0 (by decide)) u94 94),Z1097,Z1097⟩,⟨(R Z2043 u111 111),(zp false [18,23,39] [] 0 0 (by decide)),(R Z2043 u111 111),(R Z2043 u111 111)⟩,(zl 56 1 [57,58,60,40,24] (by decide))⟩,⟨⟨(R u70 Z380 70),(R (R (zp true [11,21,55] [] 0 0 (by decide)) u56 56) u120 120),(R u70 Z380 70),(R u70 Z380 70)⟩,⟨(R Z1253 u120 120),(R (R (zp false [3,15,29] [] 0 0 (by decide)) u16 16) u94 94),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨bk107.1.2.2.1.1,(R (zp false [29,30,54] [] 0 0 (by decide)) u94 94),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,(R (R u127 (R (zl 62 1 [63,60,58,54,46] (by decide)) u111 111) 127) u128 128)⟩,⟨⟨Z609,(R (zp true [19,22,59] [] 0 0 (by decide)) u87 87),Z609,Z609⟩,⟨(R Z1515 u94 94),(zp false [6,20,30] [] 0 0 (by decide)),(R Z1515 u94 94),(R Z1515 u94 94)⟩,(R (zl 47 1 [46,45,43,39,15] (by decide)) u111 111),(zb 23 5 (by decide))⟩,⟨⟨(R Z905 u26 26),(R (R (zp true [26,35,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z905 u26 26),(R Z905 u26 26)⟩,⟨bk107.1.1.2.2.2.1,(R (R (zp false [15,29,30] [] 0 0 (by decide)) u16 16) u94 94),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,(m.sepC 51 (by decide)),(m.conC 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 57 4 (by decide)),bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,⟨(R u90 Z924 90),(zp true [26,41,59] [] 0 0 (by decide)),(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z1853,(R (R (zp false [15,29,54] [] 0 0 (by decide)) u16 16) u94 94),Z1853,Z1853⟩,(zl 51 0 [50,49,59,35,19] (by decide))⟩,⟨⟨Z185,(R (R (zp true [55,61] [16] 0 0 (by decide)) u56 56) u120 120),Z185,Z185⟩,⟨Z1106,(zp false [9,18] [40] 1 0 (by decide)),Z1106,Z1106⟩,⟨Z2049,(zp false [18,24,51] [] 0 0 (by decide)),Z2049,Z2049⟩,(R (zl 57 0 [59,61,49,41,25] (by decide)) u26 26)⟩,⟨⟨Z385,(R (R (R (zp true [11,22,55] [] 0 0 (by decide)) u56 56) u87 87) u120 120),Z385,Z385⟩,⟨(R u90 Z1281 90),(zp false [3,17,18] [] 0 0 (by decide)),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨bk43.2.1.2.1.2.2,(R (zp false [29,33,54] [] 0 0 (by decide)) u94 94),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,(R u64 (zu 63 0 [61,59,47] (by decide)) 64)⟩,⟨⟨bk45.1.1.1.2.2.2,(R (R (zp true [19,28,55] [] 0 0 (by decide)) u56 56) u120 120),bk45.1.1.1.2.2.2,bk45.1.1.1.2.2.2⟩,⟨Z1528,(R (zp false [6,29,30] [] 0 0 (by decide)) u94 94),Z1528,Z1528⟩,bk49.1.1.1.2.1,(zb 26 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(R (R (zp true [11,55] [32] 0 1 (by decide)) u56 56) u120 120),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨Z993,(zp true [31,35,61] [] 0 0 (by decide)),Z993,Z993⟩,⟨Z1882,(zp false [17,18,33] [] 0 0 (by decide)),Z1882,Z1882⟩,bk49.2.2.1.1.2.2⟩,⟨⟨bk65.2.1.2.2.2.2,(zp true [7,19,41] [] 0 0 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1150,(zp false [18,20] [40] 1 0 (by decide)),Z1150,Z1150⟩,⟨Z2079,(zp false [20,23,33] [] 0 0 (by decide)),Z2079,Z2079⟩,bk43.2.2.2.1.2.1⟩,⟨⟨bk1.2.2.2.2.1.2,(R (R (zp true [11,38,55] [] 0 0 (by decide)) u56 56) u120 120),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨(R Z1385 u28 28),(R (zp false [3,20,29] [] 0 0 (by decide)) u94 94),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨bk107.2.1.1.2.2.2,(zp false [39,51,57] [] 0 0 (by decide)),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,(zb 3 0 (by decide))⟩,⟨⟨(R (R u78 Z720 78) u94 94),(zp true [21,28,41] [] 0 0 (by decide)),(R (R u78 Z720 78) u94 94),(R (R u78 Z720 78) u94 94)⟩,⟨Z1599,(zp false [9,20,53] [] 0 0 (by decide)),Z1599,Z1599⟩,bk113.1.1.2.2.2.1,(zb 33 3 (by decide))⟩⟩,⟨⟨⟨(R u70 bk65.1.2.2.1.2.1 70),(R (R (zp true [21,55] [32] 0 0 (by decide)) u56 56) u120 120),(R u70 bk65.1.2.2.1.2.1 70),(R u70 bk65.1.2.2.1.2.1 70)⟩,⟨(R u92 Z1023 92),(R (R (zp true [37,41,55] [] 0 0 (by decide)) u56 56) u120 120),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z1964,(R (zp false [17,24,29] [] 0 0 (by decide)) u94 94),Z1964,Z1964⟩,(R (zl 53 0 [52,55,49,61,21] (by decide)) u56 56)⟩,⟨⟨(R u70 Z296 70),(zp true [7,31,38] [] 0 0 (by decide)),(R u70 Z296 70),(R u70 Z296 70)⟩,⟨Z1166,(R (zp false [23,29] [40] 1 0 (by decide)) u94 94),Z1166,Z1166⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [20,33,53] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,(R u92 (zu 59 1 [51,43,27] (by decide)) 92)⟩,⟨⟨Z512,(zp true [14,21,61] [] 0 0 (by decide)),Z512,Z512⟩,⟨(R u92 Z1446 92),(R (zp false [3,29,53] [] 0 0 (by decide)) u94 94),(R u92 Z1446 92),(R u92 Z1446 92)⟩,bk109.1.2.1.2.1,(zb 14 0 (by decide))⟩,⟨⟨(R Z776 u111 111),(R (zp true [22,26,31] [] 0 0 (by decide)) u87 87),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R u92 Z1656 92),(R (zp false [15,18,23] [] 0 0 (by decide)) u16 16),(R u92 Z1656 92),(R u92 Z1656 92)⟩,bk113.1.2.2.1.1,(zb 41 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(R (R (zp true [31,55] [16] 1 0 (by decide)) u56 56) u120 120),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z1064,(R (R (zp true [55,59,61] [] 0 0 (by decide)) u56 56) u120 120),Z1064,Z1064⟩,⟨Z2020,(zp false [17,39,51] [] 0 0 (by decide)),Z2020,Z2020⟩,(m.sepC 54 (by decide))⟩,⟨⟨(R Z350 u87 87),(zp true [11,14,47] [] 0 0 (by decide)),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R Z1224 u56 56),(zp false [39,57] [40] 1 0 (by decide)),(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨bk43.1.2.2.2.1.1,(zp false [23,39,51] [] 0 0 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,(zu 61 0 [57,53,29] (by decide))⟩,⟨⟨Z565,(R (R (zp true [14,37,55] [] 0 0 (by decide)) u56 56) u120 120),Z565,Z565⟩,⟨Z1468,(R (zp false [6,15,20] [] 0 0 (by decide)) u16 16),Z1468,Z1468⟩,(R u109 (R u78 (zu 45 1 [44,41,13] (by decide)) 78) 109),(zb 18 5 (by decide))⟩,⟨⟨Z828,(R (R (R (zp true [22,41,55] [] 0 0 (by decide)) u56 56) u87 87) u120 120),Z828,Z828⟩,⟨Z1778,(R (zp false [15,20,53] [] 0 0 (by decide)) u16 16),Z1778,Z1778⟩,bk49.2.1.1.1.2.1,(zb 48 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(m.conC 0 (by decide)),bk1.1.1.2.2.2.1,bk1.1.1.2.2.2.1⟩,⟨Z941,(zp true [26,59,61] [] 0 0 (by decide)),Z941,Z941⟩,⟨Z1863,(R (zp false [15,30,57] [] 0 0 (by decide)) u16 16),Z1863,Z1863⟩,(zu 51 1 [50,59,19] (by decide))⟩,⟨⟨Z190,(zp true [7,11,28] [] 0 0 (by decide)),Z190,Z190⟩,⟨Z1122,(zp false [9,53] [40] 1 0 (by decide)),Z1122,Z1122⟩,⟨Z2054,(R (zp false [18,29,51] [] 0 0 (by decide)) u94 94),Z2054,Z2054⟩,(zu 57 1 [56,61,41] (by decide))⟩,⟨⟨Z389,(R (R (zp true [11,26,55] [] 0 0 (by decide)) u56 56) u120 120),Z389,Z389⟩,⟨Z1306,(zp false [3,17,30] [] 0 0 (by decide)),Z1306,Z1306⟩,⟨bk43.2.1.2.2.2.1,(R (zp false [29,39,57] [] 0 0 (by decide)) u94 94),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,(R u64 (R (R (zl 63 0 [62,61,59,55,31] (by decide)) u56 56) u63 63) 64)⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R (zp true [19,37,55] [] 0 0 (by decide)) u56 56) u120 120),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R (R Z1545 u14 14) u26 26),(R (zp false [6,29,53] [] 0 0 (by decide)) u94 94),(R (R Z1545 u14 14) u26 26),(R (R Z1545 u14 14) u26 26)⟩,(R u49 (zl 48 0 [49,50,52,56,32,16] (by decide)) 49),(zb 28 4 (by decide))⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (zp true [14,55] [32] 0 1 (by decide)) u56 56) u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1001,(R (R (zp true [31,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z1001,Z1001⟩,⟨Z1886,(zp false [17,20,24] [] 0 0 (by decide)),Z1886,Z1886⟩,bk113.2.2.1.1.2.2⟩,⟨⟨(R u70 Z277 70),(zp true [7,21,35] [] 0 0 (by decide)),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1154,(zp false [18,57] [40] 1 0 (by decide)),Z1154,Z1154⟩,⟨Z2086,(zp false [20,23,57] [] 0 0 (by decide)),Z2086,Z2086⟩,bk107.2.2.2.1.2.2⟩,⟨⟨(R Z483 u26 26),(R (R (zp true [11,47,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u92 Z1392 92),(zp false [3,20,53] [] 0 0 (by decide)),(R u92 Z1392 92),(R u92 Z1392 92)⟩,bk45.1.2.2.2.1,(zb 7 0 (by decide))⟩,⟨⟨(R Z748 u16 16),(R (R (zp true [21,35,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u127 Z1605 127),(R (zp false [9,29,33] [] 0 0 (by decide)) u94 94),(R u127 Z1605 127),(R u127 Z1605 127)⟩,(R u113 (zl 48 1 [49,50,52,56,32,16] (by decide)) 113),(zb 35 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(R (R (R (zp true [22,55] [16] 1 0 (by decide)) u56 56) u87 87) u120 120),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z1027,(zp true [37,59,61] [] 0 0 (by decide)),Z1027,Z1027⟩,⟨(R u70 Z1976 70),(R (zp false [17,29,39] [] 0 0 (by decide)) u94 94),(R u70 Z1976 70),(R u70 Z1976 70)⟩,(zu 53 1 [52,61,21] (by decide))⟩,⟨⟨Z310,(zp true [7,31,61] [] 0 0 (by decide)),Z310,Z310⟩,⟨Z1202,(zp false [23,57] [40] 1 0 (by decide)),Z1202,Z1202⟩,⟨Z2155,(zp false [20,53,57] [] 0 0 (by decide)),Z2155,Z2155⟩,bk109.2.2.2.1.2.1⟩,⟨⟨bk43.1.1.1.2.2.1,(R (R (R (zp true [14,22,55] [] 0 0 (by decide)) u56 56) u87 87) u120 120),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨(R u92 (R u90 Z1450 90) 92),(zp false [3,30,51] [] 0 0 (by decide)),(R u92 (R u90 Z1450 90) 92),(R u92 (R u90 Z1450 90) 92)⟩,bk45.2.2.1.1.2.1,(zb 14 4 (by decide))⟩,⟨⟨(R u78 Z807 78),(R (R (R (zp true [22,28,55] [] 0 0 (by decide)) u56 56) u87 87) u120 120),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨(R (R Z1675 u94 94) u128 128),(R (zp false [15,18,39] [] 0 0 (by decide)) u16 16),(R (R Z1675 u94 94) u128 128),(R (R Z1675 u94 94) u128 128)⟩,bk113.1.2.2.2.2.1,(zb 42 2 (by decide))⟩⟩,⟨⟨⟨Z141,(R (R (zp true [37,55] [32] 0 1 (by decide)) u56 56) u120 120),Z141,Z141⟩,⟨(R Z1089 u87 87),(R (zp false [3,29] [40] 1 0 (by decide)) u94 94),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z2026,(zp false [18,20,23] [] 0 0 (by decide)),Z2026,Z2026⟩,(R (R (zl 54 0 [55,52,62,38,22] (by decide)) u56 56) u63 63)⟩,⟨⟨Z359,(zp true [11,19,28] [] 0 0 (by decide)),Z359,Z359⟩,⟨Z1241,(R (zp false [3,6,29] [] 0 0 (by decide)) u94 94),Z1241,Z1241⟩,⟨(R u43 Z2225 43),(R (zp false [24,29,53] [] 0 0 (by decide)) u94 94),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R (R (zl 61 1 [60,63,53,45,29] (by decide)) u94 94) u128 128)⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R (R (zp true [14,47,55] [] 0 0 (by decide)) u56 56) u120 120),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1490,(R (zp false [6,15,54] [] 0 0 (by decide)) u16 16),Z1490,Z1490⟩,(R u45 bk43.2.2.1.2.1.2 45),(zb 20 2 (by decide))⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (R (R (zp true [22,55,59] [] 0 0 (by decide)) u56 56) u87 87) u120 120),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1782,(R (zp false [15,23,39] [] 0 0 (by decide)) u16 16),Z1782,Z1782⟩,bk113.2.1.2.1.1,(zb 51 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 63 5 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨(R Z983 u87 87),(R (R (zp true [28,37,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1873,(R (zp false [15,39,53] [] 0 0 (by decide)) u16 16),Z1873,Z1873⟩,(zu 51 1 [59,35,19] (by decide))⟩,⟨⟨bk1.2.2.1.2.2.2,(zp true [7,11,59] [] 0 0 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1128,(R (R (zp false [15,29] [40] 1 0 (by decide)) u16 16) u94 94),Z1128,Z1128⟩,⟨Z2062,(zp false [18,30,57] [] 0 0 (by decide)),Z2062,Z2062⟩,(R u90 (zu 57 1 [59,61,25] (by decide)) 90)⟩,⟨⟨(R u70 Z393 70),(R (R (zp true [11,28,55] [] 0 0 (by decide)) u56 56) u120 120),(R u70 Z393 70),(R u70 Z393 70)⟩,⟨(R u90 Z1342 90),(zp false [3,17,53] [] 0 0 (by decide)),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨bk43.2.2.1.1.1,(R (zp false [29,53,54] [] 0 0 (by decide)) u94 94),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,(m.conC 1 (by decide))⟩,⟨⟨bk109.1.1.1.1.1,(R (R (zp true [19,47,55] [] 0 0 (by decide)) u56 56) u120 120),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1575,(R (zp false [9,15,20] [] 0 0 (by decide)) u16 16),Z1575,Z1575⟩,bk113.1.1.1.1.2.2,(zb 29 5 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zp true [19,28] [16] 1 0 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨(R Z1015 u28 28),(R (R (zp true [31,55,61] [] 0 0 (by decide)) u56 56) u120 120),(R Z1015 u28 28),(R Z1015 u28 28)⟩,⟨bk45.1.1.2.2.1,(zp false [17,20,39] [] 0 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,bk113.2.2.1.2.2.2⟩,⟨⟨(R u70 Z285 70),(R (zp true [7,22,38] [] 0 0 (by decide)) u87 87),(R u70 Z285 70),(R u70 Z285 70)⟩,⟨Z1158,(zp false [20,30] [40] 1 0 (by decide)),Z1158,Z1158⟩,⟨(R Z2096 u120 120),(R (zp false [20,29,39] [] 0 0 (by decide)) u94 94),(R Z2096 u120 120),(R Z2096 u120 120)⟩,(m.sepC 59 (by decide))⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R (R (zp true [11,55,61] [] 0 0 (by decide)) u56 56) u120 120),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1397,(zp false [3,23,53] [] 0 0 (by decide)),Z1397,Z1397⟩,(R u45 (zl 44 0 [45,46,40,36,60,12] (by decide)) 45),(zb 9 0 (by decide))⟩,⟨⟨Z756,(R (R (zp true [21,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z756,Z756⟩,⟨(R u127 Z1614 127),(R (zp false [15,17,20] [] 0 0 (by decide)) u16 16),(R u127 Z1614 127),(R u127 Z1614 127)⟩,bk49.1.2.1.2.2.1,(zb 37 3 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zp true [26,47] [32] 0 1 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z1031,(R (R (zp true [41,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z1031,Z1031⟩,⟨(R u70 Z1985 70),(R (zp false [17,29,57] [] 0 0 (by decide)) u94 94),(R u70 Z1985 70),(R u70 Z1985 70)⟩,(zu 53 1 [49,37,21] (by decide))⟩,⟨⟨Z330,(R (R (zp true [7,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z330,Z330⟩,⟨Z1207,(R (zp false [29,33] [40] 1 0 (by decide)) u94 94),Z1207,Z1207⟩,⟨Z2178,(R (zp false [23,29,39] [] 0 0 (by decide)) u94 94),Z2178,Z2178⟩,(R u127 bk109.2.2.2.2.2.1 127)⟩,⟨⟨bk107.1.1.1.1.2.1,(zp true [14,26,59] [] 0 0 (by decide)),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨(R u92 (R u90 Z1454 90) 92),(zp false [3,39,51] [] 0 0 (by decide)),(R u92 (R u90 Z1454 90) 92),(R u92 (R u90 Z1454 90) 92)⟩,bk45.2.1.2.2.2.1,(zb 17 2 (by decide))⟩,⟨⟨(R u78 Z814 78),(R (zp true [22,31,47] [] 0 0 (by decide)) u87 87),(R u78 Z814 78),(R u78 Z814 78)⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (zp false [15,18,57] [] 0 0 (by decide)) u16 16),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,bk113.1.2.2.2.2.2,(m.conC 4 (by decide))⟩⟩,⟨⟨⟨Z161,(R (R (zp true [41,55] [32] 0 1 (by decide)) u56 56) u120 120),Z161,Z161⟩,⟨(R Z1094 u87 87),(zp false [6,9] [40] 1 0 (by decide)),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z2034,(zp false [18,20,51] [] 0 0 (by decide)),Z2034,Z2034⟩,(R (R (zl 54 1 [55,52,50,38,22] (by decide)) u87 87) u120 120)⟩,⟨⟨(R (R Z375 u6 6) u16 16),(zp true [11,19,61] [] 0 0 (by decide)),(R (R Z375 u6 6) u16 16),(R (R Z375 u6 6) u16 16)⟩,⟨(R (R Z1250 u87 87) u120 120),(R (zp false [3,15,17] [] 0 0 (by decide)) u16 16),(R (R Z1250 u87 87) u120 120),(R (R Z1250 u87 87) u120 120)⟩,⟨bk107.1.2.2.2.1.1,(R (zp false [29,30,39] [] 0 0 (by decide)) u94 94),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,(R u127 (zu 62 1 [60,58,30] (by decide)) 127)⟩,⟨⟨(R u92 Z599 92),(R (zp true [19,22,31] [] 0 0 (by decide)) u87 87),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨Z1510,(R (zp false [6,18,29] [] 0 0 (by decide)) u94 94),Z1510,Z1510⟩,(R (zl 47 0 [46,45,43,39,15] (by decide)) u16 16),(zb 23 0 (by decide))⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (R (zp true [26,28,55] [] 0 0 (by decide)) u56 56) u120 120),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨bk107.1.1.2.2.1.2,(R (zp false [15,24,30] [] 0 0 (by decide)) u16 16),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,bk113.2.1.1.2.2.2,(zb 53 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(R (R (zp true [7,55] [32] 0 0 (by decide)) u56 56) u120 120),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨(R Z988 u87 87),(zp true [28,47,59] [] 0 0 (by decide)),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1877,(zp false [17,18,23] [] 0 0 (by decide)),Z1877,Z1877⟩,(zl 51 1 [50,49,59,35,19] (by decide))⟩,⟨⟨(R u70 bk65.2.2.1.2.1.1 70),(zp true [7,14,59] [] 0 0 (by decide)),(R u70 bk65.2.2.1.2.1.1 70),(R u70 bk65.2.2.1.2.1.1 70)⟩,⟨(R u70 Z1137 70),(zp false [17,20] [40] 1 0 (by decide)),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨(R Z2074 u56 56),(zp false [18,39,57] [] 0 0 (by decide)),(R Z2074 u56 56),(R Z2074 u56 56)⟩,(R u90 (zu 57 1 [61,49,25] (by decide)) 90)⟩,⟨⟨Z397,(zp true [11,35,41] [] 0 0 (by decide)),Z397,Z397⟩,⟨(R u90 Z1353 90),(zp false [3,18,39] [] 0 0 (by decide)),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨bk107.2.1.2.1.1,(zp false [33,39,51] [] 0 0 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,(zb 0 4 (by decide))⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R (zp true [21,22,28] [] 0 0 (by decide)) u87 87),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1583,(zp false [9,17,39] [] 0 0 (by decide)),Z1583,Z1583⟩,bk113.1.1.2.1.2.1,(m.conC 11 (by decide))⟩⟩,⟨⟨⟨(R u70 bk65.1.2.1.2.1.2 70),(R (R (zp true [19,55] [32] 0 1 (by decide)) u56 56) u120 120),(R u70 bk65.1.2.1.2.1.2 70),(R u70 bk65.1.2.1.2.1.2 70)⟩,⟨Z1019,(R (R (zp true [35,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z1019,Z1019⟩,⟨bk109.1.1.2.2.2.1,(zp false [17,23,30] [] 0 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,(zl 52 1 [53,54,60,36,20] (by decide))⟩,⟨⟨(R u70 Z289 70),(zp true [7,26,59] [] 0 0 (by decide)),(R u70 Z289 70),(R u70 Z289 70)⟩,⟨Z1162,(zp false [20,53] [40] 1 0 (by decide)),Z1162,Z1162⟩,⟨(R Z2100 u120 120),(R (zp false [20,29,57] [] 0 0 (by decide)) u94 94),(R Z2100 u120 120),(R Z2100 u120 120)⟩,(R u92 (zu 59 1 [58,51,27] (by decide)) 92)⟩,⟨⟨(R u78 Z498 78),(zp true [14,19,59] [] 0 0 (by decide)),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u92 (R u90 Z1442 90) 92),(R (zp false [3,29,30] [] 0 0 (by decide)) u94 94),(R u92 (R u90 Z1442 90) 92),(R u92 (R u90 Z1442 90) 92)⟩,bk109.1.2.2.1.2,(zb 11 1 (by decide))⟩,⟨⟨(R Z772 u111 111),(R (R (zp true [21,55,59] [] 0 0 (by decide)) u56 56) u120 120),(R Z772 u111 111),(R Z772 u111 111)⟩,⟨(R u64 Z1629 64),(R (zp false [15,17,30] [] 0 0 (by decide)) u16 16),(R u64 Z1629 64),(R u64 Z1629 64)⟩,bk49.1.2.2.1.2.1,(zb 38 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zp true [28,47] [32] 0 1 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨(R u92 Z1035 92),(zp true [41,59,61] [] 0 0 (by decide)),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨Z1996,(zp false [17,30,53] [] 0 0 (by decide)),Z1996,Z1996⟩,(R (zl 53 1 [52,55,49,37,21] (by decide)) u120 120)⟩,⟨⟨Z341,(zp true [7,47,61] [] 0 0 (by decide)),Z341,Z341⟩,⟨Z1215,(R (zp false [29,54] [40] 1 0 (by decide)) u94 94),Z1215,Z1215⟩,⟨Z2204,(R (zp false [23,29,57] [] 0 0 (by decide)) u94 94),Z2204,Z2204⟩,(m.sepC 61 (by decide))⟩,⟨⟨bk107.1.1.1.2.1.2,(zp true [14,28,59] [] 0 0 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨(R u92 Z1459 92),(zp false [3,51,53] [] 0 0 (by decide)),(R u92 Z1459 92),(R u92 Z1459 92)⟩,bk109.2.2.1.1.2,(zb 18 0 (by decide))⟩,⟨⟨(R u78 Z818 78),(R (R (R (zp true [22,35,55] [] 0 0 (by decide)) u56 56) u87 87) u120 120),(R u78 Z818 78),(R u78 Z818 78)⟩,⟨Z1755,(R (zp false [15,20,30] [] 0 0 (by decide)) u16 16),Z1755,Z1755⟩,bk49.2.1.2.1.2.1,(zb 47 3 (by decide))⟩⟩,⟨⟨⟨Z166,(zp true [47,59] [32] 0 1 (by decide)),Z166,Z166⟩,⟨Z1099,(zp false [6,33] [40] 1 0 (by decide)),Z1099,Z1099⟩,⟨(R Z2044 u111 111),(zp false [18,23,51] [] 0 0 (by decide)),(R Z2044 u111 111),(R Z2044 u111 111)⟩,(m.sepC 57 (by decide))⟩,⟨⟨(R u70 Z381 70),(zp true [11,21,59] [] 0 0 (by decide)),(R u70 Z381 70),(R u70 Z381 70)⟩,⟨Z1254,(R (zp false [3,15,33] [] 0 0 (by decide)) u16 16),Z1254,Z1254⟩,⟨bk107.1.2.1.2.2.2,(R (zp false [29,30,57] [] 0 0 (by decide)) u94 94),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,(R (R u127 (R (zl 62 1 [63,60,58,46,30] (by decide)) u111 111) 127) u128 128)⟩,⟨⟨(R u92 Z610 92),(zp true [19,26,47] [] 0 0 (by decide)),(R u92 Z610 92),(R u92 Z610 92)⟩,⟨(R Z1516 u94 94),(R (zp false [6,23,29] [] 0 0 (by decide)) u94 94),(R Z1516 u94 94),(R Z1516 u94 94)⟩,(R (R (zl 47 1 [46,45,43,63,15] (by decide)) u111 111) u128 128),(zb 24 0 (by decide))⟩,⟨⟨Z906,(R (R (zp true [26,37,55] [] 0 0 (by decide)) u56 56) u120 120),Z906,Z906⟩,⟨Z1833,(R (R (zp false [15,29,33] [] 0 0 (by decide)) u16 16) u94 94),Z1833,Z1833⟩,(zu 51 0 [59,35,19] (by decide)),(zb 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(m.conC 2 (by decide)),bk1.1.1.1.2.2.1,bk1.1.1.1.2.2.1⟩,⟨(R u90 Z927 90),(R (R (zp true [26,47,55] [] 0 0 (by decide)) u56 56) u120 120),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1856,(R (R (zp false [15,29,57] [] 0 0 (by decide)) u16 16) u94 94),Z1856,Z1856⟩,(R (zl 51 0 [50,55,59,35,19] (by decide)) u56 56)⟩,⟨⟨Z186,(R (R (zp true [55,61] [16] 1 0 (by decide)) u56 56) u120 120),Z186,Z186⟩,⟨Z1108,(zp false [9,20] [40] 1 0 (by decide)),Z1108,Z1108⟩,⟨Z2050,(R (zp false [18,29,30] [] 0 0 (by decide)) u94 94),Z2050,Z2050⟩,(zu 57 1 [56,59,61] (by decide))⟩,⟨⟨Z386,(R (zp true [11,22,59] [] 0 0 (by decide)) u87 87),Z386,Z386⟩,⟨(R u90 Z1283 90),(zp false [3,17,20] [] 0 0 (by decide)),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨bk43.2.1.2.1.2.1,(R (zp false [29,39,51] [] 0 0 (by decide)) u94 94),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,(R u64 (zu 63 0 [61,59,31] (by decide)) 64)⟩,⟨⟨bk45.1.1.1.2.2.1,(R (R (zp true [19,31,55] [] 0 0 (by decide)) u56 56) u120 120),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1534,(R (zp false [6,29,33] [] 0 0 (by decide)) u94 94),Z1534,Z1534⟩,bk49.1.1.2.1.2.1,(zb 26 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zp true [11,61] [32] 0 1 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨Z995,(R (R (zp true [31,37,55] [] 0 0 (by decide)) u56 56) u120 120),Z995,Z995⟩,⟨Z1883,(zp false [17,18,39] [] 0 0 (by decide)),Z1883,Z1883⟩,bk49.2.1.2.2.2.2⟩,⟨⟨bk65.2.2.1.1.1,(zp true [7,19,47] [] 0 0 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1151,(R (zp false [18,29] [40] 1 0 (by decide)) u94 94),Z1151,Z1151⟩,⟨Z2080,(zp false [20,23,39] [] 0 0 (by decide)),Z2080,Z2080⟩,bk43.2.2.1.2.2.1⟩,⟨⟨bk65.2.2.2.2.2.1,(zp true [11,41,47] [] 0 0 (by decide)),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨(R u92 Z1387 92),(zp false [3,20,33] [] 0 0 (by decide)),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨bk107.2.1.1.2.2.1,(zp false [39,53,57] [] 0 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,(zb 3 1 (by decide))⟩,⟨⟨Z724,(R (R (zp true [21,28,55] [] 0 0 (by decide)) u56 56) u120 120),Z724,Z724⟩,⟨Z1601,(R (zp false [9,23,29] [] 0 0 (by decide)) u94 94),Z1601,Z1601⟩,bk113.1.2.1.1.2.2,(zb 33 4 (by decide))⟩⟩,⟨⟨⟨(R u70 bk65.1.2.1.2.2.2 70),(R (R (zp true [21,55] [32] 0 1 (by decide)) u56 56) u120 120),(R u70 bk65.1.2.1.2.2.2 70),(R u70 bk65.1.2.1.2.2.2 70)⟩,⟨(R u92 Z1024 92),(R (R (zp true [37,47,55] [] 0 0 (by decide)) u56 56) u120 120),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨(R Z1967 u6 6),(zp false [17,24,30] [] 0 0 (by decide)),(R Z1967 u6 6),(R Z1967 u6 6)⟩,(R (zl 53 0 [52,55,49,37,21] (by decide)) u56 56)⟩,⟨⟨Z300,(zp true [7,31,47] [] 0 0 (by decide)),Z300,Z300⟩,⟨Z1167,(zp false [23,33] [40] 1 0 (by decide)),Z1167,Z1167⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [20,39,51] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,(R (zl 59 1 [58,57,63,51,43] (by decide)) u128 128)⟩,⟨⟨bk43.1.1.1.1.1,(R (zp true [14,22,26] [] 0 0 (by decide)) u87 87),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨(R u92 Z1447 92),(R (zp false [3,29,54] [] 0 0 (by decide)) u94 94),(R u92 Z1447 92),(R u92 Z1447 92)⟩,bk109.1.2.1.1.2,(zb 14 1 (by decide))⟩,⟨⟨(R u78 Z804 78),(R (R (R (zp true [22,26,55] [] 0 0 (by decide)) u56 56) u87 87) u120 120),(R u78 Z804 78),(R u78 Z804 78)⟩,⟨(R u92 Z1657 92),(R (zp false [15,18,24] [] 0 0 (by decide)) u16 16),(R u92 Z1657 92),(R u92 Z1657 92)⟩,bk113.1.2.2.1.2.1,(zb 41 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(R (R (zp true [31,55] [32] 0 1 (by decide)) u56 56) u120 120),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z1065,(zp false [20] [40,46] 1 0 (by decide)),Z1065,Z1065⟩,⟨Z2021,(zp false [17,39,53] [] 0 0 (by decide)),Z2021,Z2021⟩,(R (R (zl 54 0 [55,52,50,62,38] (by decide)) u56 56) u63 63)⟩,⟨⟨(R Z351 u87 87),(R (R (zp true [11,14,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R Z1225 u56 56),(zp false [51,53] [40] 1 0 (by decide)),(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨bk43.1.2.2.1.2.1,(zp false [23,51,53] [] 0 0 (by decide)),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,(R (zl 61 1 [60,63,57,53,45] (by decide)) u128 128)⟩,⟨⟨(R (R Z586 u16 16) u28 28),(zp true [14,37,61] [] 0 0 (by decide)),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1471,(R (zp false [6,15,23] [] 0 0 (by decide)) u16 16),Z1471,Z1471⟩,bk109.2.1.2.1.2,(zb 19 2 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (R (R (zp true [22,47,55] [] 0 0 (by decide)) u56 56) u87 87) u120 120),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1779,(R (zp false [15,20,57] [] 0 0 (by decide)) u16 16),Z1779,Z1779⟩,bk113.2.1.2.1.2.2,(zb 48 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(m.conC 1 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z953,(zp true [28,31,41] [] 0 0 (by decide)),Z953,Z953⟩,⟨Z1866,(R (zp false [15,33,51] [] 0 0 (by decide)) u16 16),Z1866,Z1866⟩,(zu 51 1 [49,59,35] (by decide))⟩,⟨⟨Z191,(zp true [7,11,41] [] 0 0 (by decide)),Z191,Z191⟩,⟨(R u70 Z1124 70),(zp false [9,57] [40] 1 0 (by decide)),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z2056,(R (zp false [18,29,53] [] 0 0 (by decide)) u94 94),Z2056,Z2056⟩,(R u90 (zu 57 1 [56,61,25] (by decide)) 90)⟩,⟨⟨(R u70 Z390 70),(zp true [11,26,59] [] 0 0 (by decide)),(R u70 Z390 70),(R u70 Z390 70)⟩,⟨(R u92 (R u90 Z1335 90) 92),(zp false [3,17,33] [] 0 0 (by decide)),(R u92 (R u90 Z1335 90) 92),(R u92 (R u90 Z1335 90) 92)⟩,⟨bk43.2.1.2.2.2.2,(R (zp false [29,51,53] [] 0 0 (by decide)) u94 94),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,(R u64 (R (R (zl 63 0 [62,61,55,47,31] (by decide)) u56 56) u63 63) 64)⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(zp true [19,37,59] [] 0 0 (by decide)),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1572,(R (zp false [6,29,54] [] 0 0 (by decide)) u94 94),Z1572,Z1572⟩,bk113.1.1.1.2.1,(zb 29 0 (by decide))⟩⟩,⟨⟨⟨Z35,(zp true [14,61] [32] 0 1 (by decide)),Z35,Z35⟩,⟨Z1002,(zp true [31,41,61] [] 0 0 (by decide)),Z1002,Z1002⟩,⟨Z1887,(R (zp false [17,20,29] [] 0 0 (by decide)) u94 94),Z1887,Z1887⟩,bk113.2.2.1.1.2.1⟩,⟨⟨(R u78 (R u70 Z281 70) 78),(zp true [7,21,47] [] 0 0 (by decide)),(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨Z1155,(zp false [20,23] [40] 1 0 (by decide)),Z1155,Z1155⟩,⟨Z2088,(zp false [20,24,51] [] 0 0 (by decide)),Z2088,Z2088⟩,(R u127 bk107.2.2.2.1.1 127)⟩,⟨⟨(R (R Z484 u14 14) u26 26),(zp true [11,47,59] [] 0 0 (by decide)),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R u92 Z1393 92),(R (zp false [3,23,29] [] 0 0 (by decide)) u94 94),(R u92 Z1393 92),(R u92 Z1393 92)⟩,bk45.1.2.2.1.2.2,(zb 7 2 (by decide))⟩,⟨⟨(R Z749 u16 16),(R (R (zp true [21,37,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u127 Z1608 127),(R (zp false [9,29,39] [] 0 0 (by decide)) u94 94),(R u127 Z1608 127),(R u127 Z1608 127)⟩,(m.sepC 49 (by decide)),(zb 35 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(R (R (R (zp true [22,55] [32] 0 1 (by decide)) u56 56) u87 87) u120 120),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z1028,(R (R (zp true [38,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z1028,Z1028⟩,⟨(R u70 Z1979 70),(R (zp false [17,29,51] [] 0 0 (by decide)) u94 94),(R u70 Z1979 70),(R u70 Z1979 70)⟩,(zu 53 1 [52,37,21] (by decide))⟩,⟨⟨Z320,(zp true [7,35,41] [] 0 0 (by decide)),Z320,Z320⟩,⟨Z1203,(R (zp false [24,29] [40] 1 0 (by decide)) u94 94),Z1203,Z1203⟩,⟨Z2175,(R (zp false [23,24,29] [] 0 0 (by decide)) u94 94),Z2175,Z2175⟩,bk109.2.2.2.1.1⟩,⟨⟨bk43.1.1.1.2.2.2,(zp true [14,26,28] [] 0 0 (by decide)),bk43.1.1.1.2.2.2,bk43.1.1.1.2.2.2⟩,⟨(R u92 (R u90 Z1451 90) 92),(zp false [3,33,39] [] 0 0 (by decide)),(R u92 (R u90 Z1451 90) 92),(R u92 (R u90 Z1451 90) 92)⟩,bk45.2.2.1.1.1,(zb 14 5 (by decide))⟩,⟨⟨Z809,(R (zp true [22,28,59] [] 0 0 (by decide)) u87 87),Z809,Z809⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp false [15,18,51] [] 0 0 (by decide)) u16 16),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,bk113.1.2.2.2.1,(zb 42 5 (by decide))⟩⟩,⟨⟨⟨Z158,(R (R (zp true [38,55] [32] 0 1 (by decide)) u56 56) u120 120),Z158,Z158⟩,⟨(R Z1090 u87 87),(zp false [3,33] [40] 1 0 (by decide)),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z2028,(R (zp false [18,20,29] [] 0 0 (by decide)) u94 94),Z2028,Z2028⟩,(R (R (zl 54 0 [55,50,62,38,22] (by decide)) u56 56) u63 63)⟩,⟨⟨Z360,(zp true [11,19,41] [] 0 0 (by decide)),Z360,Z360⟩,⟨Z1244,(zp false [3,6,39] [] 0 0 (by decide)),Z1244,Z1244⟩,⟨bk107.1.2.2.2.2.1,(zp false [24,30,51] [] 0 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,(R (zl 61 1 [60,57,53,45,29] (by decide)) u94 94)⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R (R (zp true [14,55,59] [] 0 0 (by decide)) u56 56) u120 120),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1503,(zp false [6,17,18] [] 0 0 (by decide)),Z1503,Z1503⟩,(R u45 bk43.2.2.1.1.2.2 45),(zb 20 4 (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(R (R (R (zp true [22,55,61] [] 0 0 (by decide)) u56 56) u87 87) u120 120),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1784,(R (zp false [15,23,53] [] 0 0 (by decide)) u16 16),Z1784,Z1784⟩,bk113.2.1.1.2.2.1,(zb 51 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(R (zp true [7,22] [32] 0 1 (by decide)) u87 87),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨(R Z984 u87 87),(zp true [28,37,59] [] 0 0 (by decide)),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1874,(R (zp false [15,51,57] [] 0 0 (by decide)) u16 16),Z1874,Z1874⟩,(R (zl 51 1 [50,49,55,59,35] (by decide)) u120 120)⟩,⟨⟨(R u70 bk65.2.2.1.2.1.2 70),(zp true [7,11,61] [] 0 0 (by decide)),(R u70 bk65.2.2.1.2.1.2 70),(R u70 bk65.2.2.1.2.1.2 70)⟩,⟨(R u70 Z1131 70),(R (zp false [15,33] [40] 1 0 (by decide)) u16 16),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z2064,(zp false [18,33,39] [] 0 0 (by decide)),Z2064,Z2064⟩,(zu 57 1 [59,49,41] (by decide))⟩,⟨⟨(R u70 Z394 70),(zp true [11,28,59] [] 0 0 (by decide)),(R u70 Z394 70),(R u70 Z394 70)⟩,⟨(R u92 (R u90 Z1347 90) 92),(zp false [3,18,23] [] 0 0 (by decide)),(R u92 (R u90 Z1347 90) 92),(R u92 (R u90 Z1347 90) 92)⟩,⟨bk107.2.1.2.1.2.2,(R (zp false [29,53,57] [] 0 0 (by decide)) u94 94),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,(zb 0 2 (by decide))⟩,⟨⟨bk109.1.1.1.2.2.2,(zp true [19,47,59] [] 0 0 (by decide)),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1577,(R (R (zp false [9,15,29] [] 0 0 (by decide)) u16 16) u94 94),Z1577,Z1577⟩,bk113.1.1.1.1.2.1,(m.conC 5 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zp true [19,28] [32] 0 1 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z1016,(R (R (zp true [35,37,55] [] 0 0 (by decide)) u56 56) u120 120),Z1016,Z1016⟩,⟨bk109.1.1.2.1.1,(zp false [17,20,51] [] 0 0 (by decide)),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,bk113.2.2.1.2.2.1⟩,⟨⟨(R u70 Z286 70),(R (R (R (zp true [7,22,55] [] 0 0 (by decide)) u56 56) u87 87) u120 120),(R u70 Z286 70),(R u70 Z286 70)⟩,⟨Z1159,(zp false [20,33] [40] 1 0 (by decide)),Z1159,Z1159⟩,⟨Z2097,(R (zp false [20,29,51] [] 0 0 (by decide)) u94 94),Z2097,Z2097⟩,(R u64 (zu 59 0 [57,63,51] (by decide)) 64)⟩,⟨⟨(R u78 Z492 78),(zp true [11,59,61] [] 0 0 (by decide)),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1403,(R (zp false [3,24,29] [] 0 0 (by decide)) u94 94),Z1403,Z1403⟩,bk109.1.2.2.2.2.1,(zb 9 3 (by decide))⟩,⟨⟨Z758,(R (R (zp true [21,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z758,Z758⟩,⟨(R u127 Z1617 127),(R (zp false [15,17,23] [] 0 0 (by decide)) u16 16),(R u127 Z1617 127),(R u127 Z1617 127)⟩,bk49.1.2.1.2.1,(zb 38 0 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(R (R (zp true [26,55] [16] 1 0 (by decide)) u56 56) u120 120),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨(R u92 Z1032 92),(zp true [41,47,59] [] 0 0 (by decide)),(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨(R u70 Z1988 70),(zp false [17,30,33] [] 0 0 (by decide)),(R u70 Z1988 70),(R u70 Z1988 70)⟩,(zu 53 1 [61,37,21] (by decide))⟩,⟨⟨Z331,(R (R (zp true [7,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z331,Z331⟩,⟨Z1209,(R (zp false [29,39] [40] 1 0 (by decide)) u94 94),Z1209,Z1209⟩,⟨Z2201,(R (zp false [23,29,51] [] 0 0 (by decide)) u94 94),Z2201,Z2201⟩,(R u127 bk109.2.2.2.2.1 127)⟩,⟨⟨bk107.1.1.1.1.2.2,(zp true [14,26,61] [] 0 0 (by decide)),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨(R u92 (R u90 Z1455 90) 92),(zp false [3,39,53] [] 0 0 (by decide)),(R u92 (R u90 Z1455 90) 92),(R u92 (R u90 Z1455 90) 92)⟩,bk45.2.1.2.1.2.1,(zb 17 3 (by decide))⟩,⟨⟨(R u78 Z815 78),(R (R (R (zp true [22,31,55] [] 0 0 (by decide)) u56 56) u87 87) u120 120),(R u78 Z815 78),(R u78 Z815 78)⟩,⟨Z1731,(R (zp false [15,20,23] [] 0 0 (by decide)) u16 16),Z1731,Z1731⟩,bk113.1.2.1.2.1,(zb 47 0 (by decide))⟩⟩,⟨⟨⟨Z162,(zp true [41,61] [32] 0 1 (by decide)),Z162,Z162⟩,⟨Z1095,(zp false [6,20] [40] 1 0 (by decide)),Z1095,Z1095⟩,⟨Z2038,(R (zp false [18,23,29] [] 0 0 (by decide)) u94 94),Z2038,Z2038⟩,bk49.2.2.2.1.1⟩,⟨⟨(R (R Z377 u6 6) u16 16),(zp true [11,21,41] [] 0 0 (by decide)),(R (R Z377 u6 6) u16 16),(R (R Z377 u6 6) u16 16)⟩,⟨(R (R Z1251 u87 87) u120 120),(R (zp false [3,15,20] [] 0 0 (by decide)) u16 16),(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨bk107.1.2.2.1.2.1,(R (zp false [29,30,51] [] 0 0 (by decide)) u94 94),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,(R u127 (zu 62 1 [60,54,30] (by decide)) 127)⟩,⟨⟨(R u92 Z605 92),(R (zp true [19,22,47] [] 0 0 (by decide)) u87 87),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R Z1513 u94 94),(zp false [6,18,30] [] 0 0 (by decide)),(R Z1513 u94 94),(R Z1513 u94 94)⟩,(zu 47 1 [43,39,15] (by decide)),(zb 23 1 (by decide))⟩,⟨⟨Z883,(zp true [26,28,59] [] 0 0 (by decide)),Z883,Z883⟩,⟨bk107.1.1.2.2.1.1,(R (zp false [15,24,51] [] 0 0 (by decide)) u16 16),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,bk113.2.1.1.1.2.1,(zb 53 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(R (R (zp true [7,55] [32] 0 1 (by decide)) u56 56) u120 120),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨Z989,(R (R (zp true [28,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z989,Z989⟩,⟨Z1879,(zp false [17,18,24] [] 0 0 (by decide)),Z1879,Z1879⟩,(R (zl 51 1 [50,55,59,35,19] (by decide)) u120 120)⟩,⟨⟨bk65.2.2.1.2.2.1,(zp true [7,14,61] [] 0 0 (by decide)),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨(R u70 Z1140 70),(zp false [17,23] [40] 1 0 (by decide)),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R Z2075 u56 56),(zp false [18,53,57] [] 0 0 (by decide)),(R Z2075 u56 56),(R Z2075 u56 56)⟩,(R u90 (zu 57 1 [61,41,25] (by decide)) 90)⟩,⟨⟨Z398,(R (R (zp true [11,35,55] [] 0 0 (by decide)) u56 56) u120 120),Z398,Z398⟩,⟨(R (R u90 Z1358 90) u94 94),(zp false [3,18,51] [] 0 0 (by decide)),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨bk107.2.1.2.2.2.1,(zp false [33,39,53] [] 0 0 (by decide)),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,(m.conC 4 (by decide))⟩,⟨⟨(R u78 (R u70 Z708 70) 78),(R (R (R (zp true [21,22,55] [] 0 0 (by decide)) u56 56) u87 87) u120 120),(R u78 (R u70 Z708 70) 78),(R u78 (R u70 Z708 70) 78)⟩,⟨Z1584,(R (zp false [9,18,29] [] 0 0 (by decide)) u94 94),Z1584,Z1584⟩,bk113.1.1.2.1.1,(zb 33 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zp true [21,28] [16] 1 0 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨(R u92 Z1020 92),(R (R (zp true [35,55,59] [] 0 0 (by decide)) u56 56) u120 120),(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨Z1939,(zp false [17,23,39] [] 0 0 (by decide)),Z1939,Z1939⟩,(m.sepC 53 (by decide))⟩,⟨⟨(R u78 (R u70 Z290 70) 78),(zp true [7,28,35] [] 0 0 (by decide)),(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨Z1163,(zp false [20,54] [40] 1 0 (by decide)),Z1163,Z1163⟩,⟨(R Z2101 u120 120),(zp false [20,30,51] [] 0 0 (by decide)),(R Z2101 u120 120),(R Z2101 u120 120)⟩,(zu 59 1 [57,51,43] (by decide))⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(zp true [14,19,61] [] 0 0 (by decide)),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨(R u92 (R u90 Z1443 90) 92),(R (zp false [3,29,33] [] 0 0 (by decide)) u94 94),(R u92 (R u90 Z1443 90) 92),(R u92 (R u90 Z1443 90) 92)⟩,bk109.1.2.1.2.2.2,(zb 11 2 (by decide))⟩,⟨⟨(R Z773 u111 111),(R (R (zp true [21,55,61] [] 0 0 (by decide)) u56 56) u120 120),(R Z773 u111 111),(R Z773 u111 111)⟩,⟨(R u64 Z1634 64),(R (zp false [15,17,39] [] 0 0 (by decide)) u16 16),(R u64 Z1634 64),(R u64 Z1634 64)⟩,bk49.1.2.2.2.2.2,(zb 38 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(R (R (zp true [28,55] [16] 1 0 (by decide)) u56 56) u120 120),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z1038,(R (R (zp true [47,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z1038,Z1038⟩,⟨Z2006,(zp false [17,33,39] [] 0 0 (by decide)),Z2006,Z2006⟩,(R (zl 53 1 [52,55,61,37,21] (by decide)) u120 120)⟩,⟨⟨(R Z347 u87 87),(R (R (zp true [7,55,59] [] 0 0 (by decide)) u56 56) u120 120),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1218,(R (zp false [29,57] [40] 1 0 (by decide)) u94 94),Z1218,Z1218⟩,⟨Z2206,(zp false [23,30,39] [] 0 0 (by decide)),Z2206,Z2206⟩,(R u64 (zu 61 0 [63,57,53] (by decide)) 64)⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [14,31,38] [] 0 0 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨(R u92 Z1464 92),(zp false [3,53,57] [] 0 0 (by decide)),(R u92 Z1464 92),(R u92 Z1464 92)⟩,(R u109 (R u78 (zu 45 1 [44,47,13] (by decide)) 78) 109),(zb 18 1 (by decide))⟩,⟨⟨(R u78 Z819 78),(R (R (R (zp true [22,37,55] [] 0 0 (by decide)) u56 56) u87 87) u120 120),(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1756,(R (zp false [15,20,33] [] 0 0 (by decide)) u16 16),Z1756,Z1756⟩,bk49.2.1.2.1.2.2,(zb 47 4 (by decide))⟩⟩,⟨⟨⟨Z167,(zp true [47,61] [32] 0 1 (by decide)),Z167,Z167⟩,⟨Z1100,(zp false [6,53] [40] 1 0 (by decide)),Z1100,Z1100⟩,⟨(R Z2046 u111 111),(zp false [18,23,53] [] 0 0 (by decide)),(R Z2046 u111 111),(R Z2046 u111 111)⟩,(zu 57 0 [59,61,41] (by decide))⟩,⟨⟨(R u70 Z382 70),(zp true [11,21,61] [] 0 0 (by decide)),(R u70 Z382 70),(R u70 Z382 70)⟩,⟨(R Z1275 u26 26),(R (zp false [3,15,51] [] 0 0 (by decide)) u16 16),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨bk107.1.2.1.2.2.1,(R (zp false [29,33,39] [] 0 0 (by decide)) u94 94),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,(R (R u127 (R (zl 62 1 [63,60,54,46,30] (by decide)) u111 111) 127) u128 128)⟩,⟨⟨(R u92 Z611 92),(R (R (zp true [19,26,55] [] 0 0 (by decide)) u56 56) u120 120),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨(R Z1517 u94 94),(zp false [6,23,30] [] 0 0 (by decide)),(R Z1517 u94 94),(R Z1517 u94 94)⟩,(R (R (zl 47 1 [46,45,39,63,15] (by decide)) u111 111) u128 128),(zb 24 1 (by decide))⟩,⟨⟨(R Z907 u26 26),(zp true [26,37,59] [] 0 0 (by decide)),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1837,(R (R (zp false [15,29,39] [] 0 0 (by decide)) u16 16) u94 94),Z1837,Z1837⟩,(R (zl 51 0 [50,49,55,59,35] (by decide)) u56 56),(m.conC 9 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 59 2 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨Z932,(R (R (zp true [26,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z932,Z932⟩,⟨Z1858,(R (zp false [15,30,51] [] 0 0 (by decide)) u16 16),Z1858,Z1858⟩,(R (zl 51 0 [49,55,59,35,19] (by decide)) u56 56)⟩,⟨⟨Z188,(R (R (zp true [55,61] [32] 0 0 (by decide)) u56 56) u120 120),Z188,Z188⟩,⟨Z1110,(zp false [9,23] [40] 1 0 (by decide)),Z1110,Z1110⟩,⟨Z2051,(R (zp false [18,29,33] [] 0 0 (by decide)) u94 94),Z2051,Z2051⟩,(zu 57 1 [56,59,41] (by decide))⟩,⟨⟨Z387,(R (zp true [11,22,61] [] 0 0 (by decide)) u87 87),Z387,Z387⟩,⟨(R u90 Z1286 90),(zp false [3,17,23] [] 0 0 (by decide)),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨bk43.2.1.2.2.1.1,(R (zp false [29,39,53] [] 0 0 (by decide)) u94 94),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,(R u64 (zu 63 0 [61,47,31] (by decide)) 64)⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(zp true [19,35,41] [] 0 0 (by decide)),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R Z1541 u26 26),(R (zp false [6,29,39] [] 0 0 (by decide)) u94 94),(R Z1541 u26 26),(R Z1541 u26 26)⟩,bk49.1.1.2.1.2.2,(zb 26 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zp true [14,28] [32] 0 1 (by decide)),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨Z996,(R (R (zp true [31,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z996,Z996⟩,⟨Z1884,(zp false [17,18,51] [] 0 0 (by decide)),Z1884,Z1884⟩,bk49.2.2.1.2.1⟩,⟨⟨(R u78 (R u70 Z275 70) 78),(R (R (zp true [7,19,55] [] 0 0 (by decide)) u56 56) u120 120),(R u78 (R u70 Z275 70) 78),(R u78 (R u70 Z275 70) 78)⟩,⟨Z1152,(zp false [18,33] [40] 1 0 (by decide)),Z1152,Z1152⟩,⟨Z2082,(zp false [20,23,51] [] 0 0 (by decide)),Z2082,Z2082⟩,bk107.2.2.2.2.1.1⟩,⟨⟨Z455,(R (R (zp true [11,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z455,Z455⟩,⟨(R u92 Z1388 92),(zp false [3,20,39] [] 0 0 (by decide)),(R u92 Z1388 92),(R u92 Z1388 92)⟩,bk107.2.2.1.1.1,(zb 3 4 (by decide))⟩,⟨⟨(R Z746 u16 16),(R (R (zp true [21,31,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u127 Z1602 127),(zp false [9,23,53] [] 0 0 (by decide)),(R u127 Z1602 127),(R u127 Z1602 127)⟩,bk113.1.2.1.1.2.1,(zb 33 5 (by decide))⟩⟩,⟨⟨⟨(R u70 bk65.1.2.2.1.1 70),(R (zp true [22,28] [16] 1 0 (by decide)) u87 87),(R u70 bk65.1.2.2.1.1 70),(R u70 bk65.1.2.2.1.1 70)⟩,⟨Z1025,(R (R (zp true [37,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z1025,Z1025⟩,⟨(R Z1969 u6 6),(R (zp false [17,29,30] [] 0 0 (by decide)) u94 94),(R Z1969 u6 6),(R Z1969 u6 6)⟩,(R (zl 53 0 [55,49,61,37,21] (by decide)) u56 56)⟩,⟨⟨Z308,(R (R (zp true [7,31,55] [] 0 0 (by decide)) u56 56) u120 120),Z308,Z308⟩,⟨Z1172,(zp false [23,39] [40] 1 0 (by decide)),Z1172,Z1172⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [20,39,53] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,bk45.2.2.2.1.1⟩,⟨⟨bk43.1.1.1.1.2.1,(R (zp true [14,22,28] [] 0 0 (by decide)) u87 87),bk43.1.1.1.1.2.1,bk43.1.1.1.1.2.1⟩,⟨(R u92 Z1448 92),(R (zp false [3,29,57] [] 0 0 (by decide)) u94 94),(R u92 Z1448 92),(R u92 Z1448 92)⟩,bk109.2.1.2.1.1,(zb 14 2 (by decide))⟩,⟨⟨(R u78 Z805 78),(R (zp true [22,26,59] [] 0 0 (by decide)) u87 87),(R u78 Z805 78),(R u78 Z805 78)⟩,⟨Z1659,(R (R (zp false [15,18,29] [] 0 0 (by decide)) u16 16) u94 94),Z1659,Z1659⟩,bk113.1.2.1.2.2.2,(zb 41 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zp true [31,61] [32] 0 1 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1067,(zp false [3,9] [40] 1 0 (by decide)),Z1067,Z1067⟩,⟨Z2022,(zp false [17,39,57] [] 0 0 (by decide)),Z2022,Z2022⟩,(R (R (zl 54 0 [55,52,50,62,22] (by decide)) u56 56) u63 63)⟩,⟨⟨(R Z352 u87 87),(zp true [11,14,59] [] 0 0 (by decide)),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R Z1227 u56 56),(zp false [51,57] [40] 1 0 (by decide)),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨bk43.1.2.2.1.1,(zp false [23,53,57] [] 0 0 (by decide)),bk43.1.2.2.1.1,bk43.1.2.2.1.1⟩,(R (R (zl 61 1 [60,63,57,53,29] (by decide)) u94 94) u128 128)⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R (R (zp true [14,38,55] [] 0 0 (by decide)) u56 56) u120 120),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1475,(R (R (zp false [6,15,29] [] 0 0 (by decide)) u16 16) u94 94),Z1475,Z1475⟩,(R u109 (R u78 (zu 45 1 [44,37,13] (by decide)) 78) 109),(zb 20 0 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (zp true [22,47,59] [] 0 0 (by decide)) u87 87),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1780,(R (R (zp false [15,23,29] [] 0 0 (by decide)) u16 16) u94 94),Z1780,Z1780⟩,bk113.2.1.2.2.1,(zb 51 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(m.conC 7 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨Z959,(R (R (zp true [28,31,55] [] 0 0 (by decide)) u56 56) u120 120),Z959,Z959⟩,⟨Z1869,(R (zp false [15,33,53] [] 0 0 (by decide)) u16 16),Z1869,Z1869⟩,(zu 51 1 [49,59,19] (by decide))⟩,⟨⟨Z192,(zp true [7,11,47] [] 0 0 (by decide)),Z192,Z192⟩,⟨Z1125,(R (zp false [15,20] [40] 1 0 (by decide)) u16 16),Z1125,Z1125⟩,⟨Z2058,(R (zp false [18,29,54] [] 0 0 (by decide)) u94 94),Z2058,Z2058⟩,(zu 57 1 [59,61,49] (by decide))⟩,⟨⟨(R u70 Z391 70),(zp true [11,26,61] [] 0 0 (by decide)),(R u70 Z391 70),(R u70 Z391 70)⟩,⟨(R u92 (R u90 Z1336 90) 92),(zp false [3,17,39] [] 0 0 (by decide)),(R u92 (R u90 Z1336 90) 92),(R u92 (R u90 Z1336 90) 92)⟩,⟨bk43.2.1.2.2.1.2,(R (zp false [29,51,54] [] 0 0 (by decide)) u94 94),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,(zb 0 0 (by decide))⟩,⟨⟨bk109.1.1.1.2.1,(R (R (zp true [19,41,55] [] 0 0 (by decide)) u56 56) u120 120),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1573,(R (zp false [6,29,57] [] 0 0 (by decide)) u94 94),Z1573,Z1573⟩,bk113.1.1.1.2.2.1,(zb 29 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zp true [19,26] [16] 1 0 (by decide)),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨Z1005,(R (R (zp true [31,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z1005,Z1005⟩,⟨Z1888,(zp false [17,20,30] [] 0 0 (by decide)),Z1888,Z1888⟩,bk113.2.2.1.1.1⟩,⟨⟨(R u78 (R u70 Z282 70) 78),(R (R (zp true [7,21,55] [] 0 0 (by decide)) u56 56) u120 120),(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨Z1156,(zp false [20,24] [40] 1 0 (by decide)),Z1156,Z1156⟩,⟨Z2090,(R (zp false [20,29,30] [] 0 0 (by decide)) u94 94),Z2090,Z2090⟩,(R u127 bk107.2.2.2.2.2.2 127)⟩,⟨⟨(R (R Z485 u14 14) u26 26),(zp true [11,47,61] [] 0 0 (by decide)),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨(R u92 Z1394 92),(zp false [3,23,39] [] 0 0 (by decide)),(R u92 Z1394 92),(R u92 Z1394 92)⟩,bk45.1.2.2.1.1,(zb 7 3 (by decide))⟩,⟨⟨Z750,(R (R (zp true [21,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z750,Z750⟩,⟨Z1610,(R (zp false [9,29,51] [] 0 0 (by decide)) u94 94),Z1610,Z1610⟩,bk49.1.2.1.2.2.2,(zb 37 0 (by decide))⟩⟩,⟨⟨⟨Z88,(zp true [26,28] [16] 1 0 (by decide)),Z88,Z88⟩,⟨(R u92 Z1029 92),(R (R (zp true [38,55,59] [] 0 0 (by decide)) u56 56) u120 120),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z1981,(R (zp false [17,29,53] [] 0 0 (by decide)) u94 94),Z1981,Z1981⟩,(zu 53 1 [49,61,37] (by decide))⟩,⟨⟨Z323,(R (R (zp true [7,35,55] [] 0 0 (by decide)) u56 56) u120 120),Z323,Z323⟩,⟨Z1204,(zp false [24,53] [40] 1 0 (by decide)),Z1204,Z1204⟩,⟨Z2176,(R (zp false [23,29,30] [] 0 0 (by decide)) u94 94),Z2176,Z2176⟩,bk109.2.2.1.2.2.2⟩,⟨⟨bk107.1.1.1.2.1.1,(zp true [14,26,31] [] 0 0 (by decide)),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨(R u92 (R u90 Z1452 90) 92),(zp false [3,33,51] [] 0 0 (by decide)),(R u92 (R u90 Z1452 90) 92),(R u92 (R u90 Z1452 90) 92)⟩,bk45.2.2.1.1.2.2,(zb 17 0 (by decide))⟩,⟨⟨Z811,(R (zp true [22,31,38] [] 0 0 (by decide)) u87 87),Z811,Z811⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (zp false [15,18,53] [] 0 0 (by decide)) u16 16),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,bk113.1.2.2.1.2.2,(zb 44 0 (by decide))⟩⟩,⟨⟨⟨Z159,(zp true [41,47] [32] 0 1 (by decide)),Z159,Z159⟩,⟨(R Z1091 u87 87),(zp false [3,53] [40] 1 0 (by decide)),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2029,(zp false [18,20,30] [] 0 0 (by decide)),Z2029,Z2029⟩,(R u127 (zu 54 1 [52,62,38] (by decide)) 127)⟩,⟨⟨Z363,(zp true [11,19,47] [] 0 0 (by decide)),Z363,Z363⟩,⟨(R Z1248 u87 87),(R (zp false [3,9,29] [] 0 0 (by decide)) u94 94),(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨bk107.1.2.2.2.1.2,(zp false [24,53,57] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,(R (R (zl 61 1 [63,57,53,45,29] (by decide)) u94 94) u128 128)⟩,⟨⟨Z596,(R (R (zp true [14,55,61] [] 0 0 (by decide)) u56 56) u120 120),Z596,Z596⟩,⟨Z1506,(R (zp false [6,17,29] [] 0 0 (by decide)) u94 94),Z1506,Z1506⟩,(R u45 bk43.2.2.1.1.2.1 45),(zb 20 5 (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(R (zp true [22,59,61] [] 0 0 (by decide)) u87 87),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨bk43.1.1.2.1.2.2,(R (zp false [15,23,54] [] 0 0 (by decide)) u16 16),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,bk113.2.1.1.2.1,(zb 53 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zp true [7,47] [32] 0 1 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨(R Z985 u87 87),(R (R (zp true [28,38,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1875,(R (zp false [15,53,57] [] 0 0 (by decide)) u16 16),Z1875,Z1875⟩,(R (zl 51 1 [50,49,55,59,19] (by decide)) u120 120)⟩,⟨⟨(R u70 bk65.2.2.1.1.2.1 70),(zp true [7,14,31] [] 0 0 (by decide)),(R u70 bk65.2.2.1.1.2.1 70),(R u70 bk65.2.2.1.1.2.1 70)⟩,⟨(R u70 Z1133 70),(R (zp false [15,39] [40] 1 0 (by decide)) u16 16),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z2067,(zp false [18,33,51] [] 0 0 (by decide)),Z2067,Z2067⟩,(R u90 (zu 57 1 [59,49,25] (by decide)) 90)⟩,⟨⟨(R u70 Z395 70),(zp true [11,31,41] [] 0 0 (by decide)),(R u70 Z395 70),(R u70 Z395 70)⟩,⟨(R u92 (R u90 Z1348 90) 92),(zp false [3,18,24] [] 0 0 (by decide)),(R u92 (R u90 Z1348 90) 92),(R u92 (R u90 Z1348 90) 92)⟩,⟨bk107.2.1.2.1.2.1,(zp false [30,33,51] [] 0 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,(m.conC 2 (by decide))⟩,⟨⟨bk109.1.1.1.2.2.1,(R (R (zp true [19,55,59] [] 0 0 (by decide)) u56 56) u120 120),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨Z1578,(R (zp false [9,15,53] [] 0 0 (by decide)) u16 16),Z1578,Z1578⟩,bk113.1.1.2.1.2.2,(zb 31 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zp true [19,47] [32] 0 1 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨(R u92 Z1017 92),(R (R (zp true [35,38,55] [] 0 0 (by decide)) u56 56) u120 120),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨bk109.1.1.2.2.1,(zp false [17,20,53] [] 0 0 (by decide)),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,bk113.2.1.2.2.2.2⟩,⟨⟨(R u78 (R u70 Z287 70) 78),(R (zp true [7,22,59] [] 0 0 (by decide)) u87 87),(R u78 (R u70 Z287 70) 78),(R u78 (R u70 Z287 70) 78)⟩,⟨Z1160,(zp false [20,39] [40] 1 0 (by decide)),Z1160,Z1160⟩,⟨(R Z2098 u120 120),(R (zp false [20,29,53] [] 0 0 (by decide)) u94 94),(R Z2098 u120 120),(R Z2098 u120 120)⟩,(R (zl 59 0 [58,57,51,43,27] (by decide)) u28 28)⟩,⟨⟨(R u78 Z496 78),(zp true [14,19,47] [] 0 0 (by decide)),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u92 (R u90 Z1440 90) 92),(zp false [3,24,39] [] 0 0 (by decide)),(R u92 (R u90 Z1440 90) 92),(R u92 (R u90 Z1440 90) 92)⟩,bk109.1.2.2.2.1,(zb 9 4 (by decide))⟩,⟨⟨Z764,(zp true [21,47,59] [] 0 0 (by decide)),Z764,Z764⟩,⟨(R Z1619 u87 87),(R (zp false [15,17,24] [] 0 0 (by decide)) u16 16),(R Z1619 u87 87),(R Z1619 u87 87)⟩,bk49.1.2.2.2.1,(zb 38 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(R (R (zp true [26,55] [32] 0 1 (by decide)) u56 56) u120 120),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨(R u92 Z1033 92),(R (R (zp true [41,55,59] [] 0 0 (by decide)) u56 56) u120 120),(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨(R u70 Z1989 70),(zp false [17,30,39] [] 0 0 (by decide)),(R u70 Z1989 70),(R u70 Z1989 70)⟩,(R (zl 53 1 [52,55,49,61,37] (by decide)) u120 120)⟩,⟨⟨Z333,(R (R (zp true [7,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z333,Z333⟩,⟨Z1212,(R (zp false [29,51] [40] 1 0 (by decide)) u94 94),Z1212,Z1212⟩,⟨Z2202,(R (zp false [23,29,53] [] 0 0 (by decide)) u94 94),Z2202,Z2202⟩,bk109.2.2.1.2.2.1⟩,⟨⟨bk107.1.1.2.1.1,(zp true [14,28,31] [] 0 0 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨(R u92 Z1457 92),(zp false [3,39,54] [] 0 0 (by decide)),(R u92 Z1457 92),(R u92 Z1457 92)⟩,bk109.2.2.1.1.1,(zb 17 4 (by decide))⟩,⟨⟨(R u78 Z816 78),(R (zp true [22,31,59] [] 0 0 (by decide)) u87 87),(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1742,(R (zp false [15,20,24] [] 0 0 (by decide)) u16 16),Z1742,Z1742⟩,(zl 49 1 [51,53,57,33,17] (by decide)),(zb 47 1 (by decide))⟩⟩,⟨⟨⟨Z164,(R (R (zp true [47,55] [16] 1 0 (by decide)) u56 56) u120 120),Z164,Z164⟩,⟨Z1096,(zp false [6,23] [40] 1 0 (by decide)),Z1096,Z1096⟩,⟨Z2041,(zp false [18,23,30] [] 0 0 (by decide)),Z2041,Z2041⟩,bk113.2.2.2.2.2.2⟩,⟨⟨(R Z378 u16 16),(zp true [11,21,47] [] 0 0 (by decide)),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R (R Z1252 u87 87) u120 120),(R (zp false [3,15,24] [] 0 0 (by decide)) u16 16),(R (R Z1252 u87 87) u120 120),(R (R Z1252 u87 87) u120 120)⟩,⟨bk107.1.2.2.1.2.2,(R (zp false [29,30,53] [] 0 0 (by decide)) u94 94),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,(R u127 (zu 62 1 [58,54,30] (by decide)) 127)⟩,⟨⟨(R u92 Z608 92),(R (R (R (zp true [19,22,55] [] 0 0 (by decide)) u56 56) u87 87) u120 120),(R u92 Z608 92),(R u92 Z608 92)⟩,⟨(R Z1514 u94 94),(R (zp false [6,20,29] [] 0 0 (by decide)) u94 94),(R Z1514 u94 94),(R Z1514 u94 94)⟩,(R (R (zl 47 1 [46,45,43,39,63] (by decide)) u111 111) u128 128),(zb 23 2 (by decide))⟩,⟨⟨(R Z904 u26 26),(R (R (zp true [26,31,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨bk107.1.1.2.2.2.2,(R (zp false [15,24,53] [] 0 0 (by decide)) u16 16),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,(zl 50 1 [51,54,58,34,18] (by decide)),(zb 54 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zp true [11,47] [32] 0 1 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z990,(R (R (zp true [28,55,61] [] 0 0 (by decide)) u56 56) u120 120),Z990,Z990⟩,⟨Z1880,(R (zp false [17,18,29] [] 0 0 (by decide)) u94 94),Z1880,Z1880⟩,(R (zl 51 1 [49,55,59,35,19] (by decide)) u120 120)⟩,⟨⟨bk65.2.2.1.2.2.2,(R (zp true [7,19,22] [] 0 0 (by decide)) u87 87),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨(R Z1143 u94 94),(R (zp false [17,29] [40] 1 0 (by decide)) u94 94),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z2076,(R (zp false [20,23,29] [] 0 0 (by decide)) u94 94),Z2076,Z2076⟩,(zl 57 1 [56,59,61,49,41] (by decide))⟩,⟨⟨Z399,(R (R (zp true [11,37,55] [] 0 0 (by decide)) u56 56) u120 120),Z399,Z399⟩,⟨Z1371,(zp false [3,18,57] [] 0 0 (by decide)),Z1371,Z1371⟩,⟨bk107.2.1.2.2.2.2,(zp false [33,51,53] [] 0 0 (by decide)),bk107.2.1.2.2.2.2,bk107.2.1.2.2.2.2⟩,(m.conC 5 (by decide))⟩,⟨⟨(R u78 (R u70 Z712 70) 78),(zp true [21,26,47] [] 0 0 (by decide)),(R u78 (R u70 Z712 70) 78),(R u78 (R u70 Z712 70) 78)⟩,⟨Z1586,(zp false [9,20,23] [] 0 0 (by decide)),Z1586,Z1586⟩,bk113.1.2.1.1.1,(zb 33 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zp true [21,28] [32] 0 1 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z1021,(R (R (zp true [35,55,61] [] 0 0 (by decide)) u56 56) u120 120),Z1021,Z1021⟩,⟨Z1943,(zp false [17,23,51] [] 0 0 (by decide)),Z1943,Z1943⟩,(zu 53 0 [61,37,21] (by decide))⟩,⟨⟨(R u78 (R u70 Z291 70) 78),(R (R (zp true [7,28,55] [] 0 0 (by decide)) u56 56) u120 120),(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨Z1164,(zp false [20,57] [40] 1 0 (by decide)),Z1164,Z1164⟩,⟨Z2102,(zp false [20,33,39] [] 0 0 (by decide)),Z2102,Z2102⟩,(R u92 (zu 59 1 [57,51,27] (by decide)) 92)⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(zp true [14,21,47] [] 0 0 (by decide)),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨(R u92 Z1444 92),(R (zp false [3,29,39] [] 0 0 (by decide)) u94 94),(R u92 Z1444 92),(R u92 Z1444 92)⟩,bk109.1.2.2.1.1,(zb 11 3 (by decide))⟩,⟨⟨(R Z774 u111 111),(zp true [21,59,61] [] 0 0 (by decide)),(R Z774 u111 111),(R Z774 u111 111)⟩,⟨(R u64 Z1640 64),(R (zp false [15,17,51] [] 0 0 (by decide)) u16 16),(R u64 Z1640 64),(R u64 Z1640 64)⟩,bk49.1.2.2.2.2.1,(zb 39 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(R (R (zp true [28,55] [32] 0 1 (by decide)) u56 56) u120 120),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨Z1044,(R (R (zp true [47,55,61] [] 0 0 (by decide)) u56 56) u120 120),Z1044,Z1044⟩,⟨Z2017,(zp false [17,33,51] [] 0 0 (by decide)),Z2017,Z2017⟩,(zl 53 1 [52,49,61,37,21] (by decide))⟩,⟨⟨Z348,(R (R (zp true [7,55,61] [] 0 0 (by decide)) u56 56) u120 120),Z348,Z348⟩,⟨Z1222,(zp false [33,53] [40] 1 0 (by decide)),Z1222,Z1222⟩,⟨bk43.1.2.2.2.1.2,(zp false [23,30,53] [] 0 0 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,(R u64 (zu 61 0 [63,57,29] (by decide)) 64)⟩,⟨⟨bk107.1.1.1.2.2.2,(R (R (zp true [14,31,55] [] 0 0 (by decide)) u56 56) u120 120),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1466,(R (zp false [6,9,29] [] 0 0 (by decide)) u94 94),Z1466,Z1466⟩,bk109.2.1.2.2.1,(zb 18 2 (by decide))⟩,⟨⟨Z822,(R (zp true [22,37,59] [] 0 0 (by decide)) u87 87),Z822,Z822⟩,⟨Z1768,(R (zp false [15,20,39] [] 0 0 (by decide)) u16 16),Z1768,Z1768⟩,bk49.2.1.2.1.1,(m.conC 10 (by decide))⟩⟩,⟨⟨⟨Z174,(R (R (zp true [55,59] [16] 1 0 (by decide)) u56 56) u120 120),Z174,Z174⟩,⟨Z1102,(zp false [6,57] [40] 1 0 (by decide)),Z1102,Z1102⟩,⟨(R Z2047 u111 111),(zp false [18,23,57] [] 0 0 (by decide)),(R Z2047 u111 111),(R Z2047 u111 111)⟩,(R (zl 57 0 [56,59,49,41,25] (by decide)) u26 26)⟩,⟨⟨(R u70 Z383 70),(R (zp true [11,22,38] [] 0 0 (by decide)) u87 87),(R u70 Z383 70),(R u70 Z383 70)⟩,⟨(R Z1276 u26 26),(R (zp false [3,15,53] [] 0 0 (by decide)) u16 16),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨bk107.2.1.1.2.1.2,(R (zp false [29,33,51] [] 0 0 (by decide)) u94 94),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,(R (R u127 (R (zl 62 1 [63,58,54,46,30] (by decide)) u111 111) 127) u128 128)⟩,⟨⟨Z618,(zp true [19,26,59] [] 0 0 (by decide)),Z618,Z618⟩,⟨Z1521,(R (zp false [6,24,29] [] 0 0 (by decide)) u94 94),Z1521,Z1521⟩,(R (R (zl 47 1 [46,43,39,63,15] (by decide)) u111 111) u128 128),(zb 24 2 (by decide))⟩,⟨⟨(R Z908 u26 26),(R (R (zp true [26,38,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1849,(R (R (zp false [15,29,51] [] 0 0 (by decide)) u16 16) u94 94),Z1849,Z1849⟩,(R (zl 51 0 [50,49,55,59,19] (by decide)) u56 56),(zb 57 0 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
