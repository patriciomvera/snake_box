import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1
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
private def s33455 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2007283) (lf 801734202898137130) (lf 57349)) (node (lf 17044242358287) (lf 927848737165393964) (lf 17044242358287) (lf 17044242358287)) (node (lf 64325255864357) (lf 8855220874082240544808) (lf 64325255864357) (lf 64325255864357)) (node (lf 132505178579089) (lf 1071979316391034894) (lf 132505178579089) (lf 132505178579089))) (node (node (lf 110510650499207) (lf 3178773) (lf 882795691481989156) (lf 110510650499207)) (node (lf 1035927981128999046) (lf 684626312492679184) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 35738221977645) (lf 94566456229932) (lf 35738221977645) (lf 35738221977645)) (node (lf 1777817) (lf 14965768248) (lf 1777817) (lf 1777817))) (node (node (lf 96217938911371) (lf 3506497) (lf 8781505959779352690736) (lf 96217938911371)) (node (lf 33538393350181) (lf 8855364976076177129488) (lf 33538393350181) (lf 33538393350181)) (node (lf 125908377215173) (lf 1080976068271767604) (lf 125908377215173) (lf 125908377215173)) (node (lf 15638241477) (lf 1071931485487333384) (lf 15638241477) (lf 15638241477))) (node (node (lf 10268876947) (lf 3416479) (lf 10268876947) (lf 10268876947)) (node (lf 62125695688749) (lf 954846692342661144) (lf 62125695688749) (lf 62125695688749)) (node (lf 114912724082829) (lf 1008919572671742016) (lf 114912724082829) (lf 114912724082829)) (node (lf 1974477) (lf 738668408241160206) (lf 1974477) (lf 1974477)))) (node (node (node (lf 873778601320824964) (lf 16577781943) (lf 114359947362360) (lf 873778601320824964)) (node (lf 10805829785) (lf 107214598045750) (lf 10805829785) (lf 10805829785)) (node (lf 93696104730989123407757334) (lf 1008898681950699560) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1744981) (lf 950356289404665892) (lf 1744981) (lf 1744981))) (node (node (lf 1138699) (lf 3195173) (lf 8560081975002093977638) (lf 1138699)) (node (lf 31338833158153) (lf 7600815242275805528080) (lf 31338833158153) (lf 31338833158153)) (node (lf 69823350956079) (lf 8855446056262632734764) (lf 69823350956079) (lf 69823350956079)) (node (lf 1663131) (lf 7010393326728413020168) (lf 1663131) (lf 1663131))) (node (node (lf 44531361898505) (lf 3440975) (lf 127550328635448) (lf 44531361898505)) (node (lf 34637904994347) (lf 756688308737998872) (lf 34637904994347) (lf 34637904994347)) (node (lf 13893165191) (lf 927841584031465526) (lf 13893165191) (lf 13893165191)) (node (lf 16577847527) (lf 738678309214519308) (lf 16577847527) (lf 16577847527))) (node (node (lf 10671546503) (lf 79169333919760) (lf 10671546503) (lf 10671546503)) (node (lf 62126769446929) (lf 8264916051025648255006) (lf 62126769446929) (lf 62126769446929)) (node (lf 114912858300615) (lf 927851482857455688) (lf 114912858300615) (lf 114912858300615)) (node (lf 110620845065368920025317422) (lf 7674728318260832927758) (lf 110620845065368920025317422) (lf 110620845065368920025317422)))) (node (node (node (lf 11074117765) (lf 2056437) (lf 7674593222366639472676) (lf 11074117765)) (node (lf 88253503491431971867082756) (lf 109964249595968) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 31339772715033) (lf 8855446054063609479208) (lf 31339772715033) (lf 31339772715033)) (node (lf 974871) (lf 116009617293350) (lf 974871) (lf 974871))) (node (node (lf 81000834017446539126980612) (lf 3309867) (lf 7231916403891613597738) (lf 81000834017446539126980612)) (node (lf 128104447385737) (lf 79169132593168) (lf 128104447385737) (lf 128104447385737)) (node (lf 105015642808479) (lf 918829986595995694) (lf 105015642808479) (lf 105015642808479)) (node (lf 123709958062288) (lf 738665109706276872) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 114908697059465) (lf 3375457) (lf 1071971067906097212) (lf 114908697059465)) (node (lf 61026049777679) (lf 83567179104280) (lf 61026049777679) (lf 61026049777679)) (node (lf 110514274869385) (lf 900822184887844922) (lf 110514274869385) (lf 110514274869385)) (node (lf 132506789404841) (lf 747674507984289804) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 119307817394325) (lf 878288798956634136) (lf 119307817394325) (lf 119307817394325)) (node (lf 797232803100295312) (lf 819742002056183838) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 44535523155985) (lf 8855446074954330406990) (lf 44535523155985) (lf 44535523155985)) (node (lf 7584211049) (lf 6567833605142233874452) (lf 7584211049) (lf 7584211049)))) (node (node (node (lf 11208417415) (lf 3260675) (lf 7674638258362913259556) (lf 11208417415)) (node (lf 88859811084653856798556166) (lf 954875284275494988) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 94905178124558541550600218) (lf 1008900880973856812) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9076798002143725928598) (lf 116010288382000) (lf 9076798002143725928598) (lf 9076798002143725928598))) (node (node (lf 25840603766799) (lf 3522871) (lf 801737494722134064) (lf 25840603766799)) (node (lf 102815948431499) (lf 1008885487811166224) (lf 102815948431499) (lf 102815948431499)) (node (lf 11806208975238779568176) (lf 102258876825652) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1876163) (lf 792708304966385672) (lf 1876163) (lf 1876163))) (node (node (lf 7674638247921714299016) (lf 3342697) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 131403384971431) (lf 927825091357048856) (lf 131403384971431) (lf 131403384971431)) (node (lf 7181295691) (lf 954865384040333370) (lf 7181295691) (lf 7181295691)) (node (lf 1925323) (lf 76969840934924) (lf 1925323) (lf 1925323))) (node (node (lf 1532059) (lf 927848736225869854) (lf 1532059) (lf 1532059)) (node (lf 133053390676114) (lf 8855392005370522796062) (lf 133053390676114) (lf 133053390676114)) (node (lf 62128917192721) (lf 1004392886252634124) (lf 62128917192721) (lf 62128917192721)) (node (lf 16174948529) (lf 1098959680723976212) (lf 16174948529) (lf 16174948529))))) (node (node (node (node (lf 155655) (lf 2007253) (lf 1071950180540858410) (lf 155655)) (node (lf 10551960982613777367054) (lf 107214061174830) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 64325524299797) (lf 918826688061014056) (lf 64325524299797) (lf 64325524299797)) (node (lf 132506252353681) (lf 122605479100436) (lf 132506252353681) (lf 132506252353681))) (node (node (lf 92918464454789) (lf 3408153) (lf 1098968476816998436) (lf 92918464454789)) (node (lf 31338833174565) (lf 8855121781696298680336) (lf 31338833174565) (lf 31338833174565)) (node (lf 1423172670715281452) (lf 8855337969871575646252) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 679963) (lf 127558314950712) (lf 679963) (lf 679963))) (node (node (lf 113811198828687) (lf 3260741) (lf 855781789896474674) (lf 113811198828687)) (node (lf 97318390292621) (lf 954842294296150032) (lf 97318390292621) (lf 97318390292621)) (node (lf 8412670172896167502018) (lf 113258154016820) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1876133) (lf 8781505937789120135176) (lf 1876133) (lf 1876133))) (node (node (lf 14295408773) (lf 3441023) (lf 14295408773) (lf 14295408773)) (node (lf 35737416622097) (lf 6346436652957855711262) (lf 35737416622097) (lf 35737416622097)) (node (lf 14027432133) (lf 1080980466318344256) (lf 14027432133) (lf 14027432133)) (node (lf 1876141) (lf 792711603769704462) (lf 1876141) (lf 1876141)))) (node (node (node (lf 2483101701) (lf 16510779624) (lf 107762877497404) (lf 2483101701)) (node (lf 123705863954577) (lf 1080971125167358006) (lf 123705863954577) (lf 123705863954577)) (node (lf 100617327796375) (lf 7600959370658021179432) (lf 100617327796375) (lf 100617327796375)) (node (lf 102762974726248130400632852) (lf 116009483075620) (lf 102762974726248130400632852) (lf 102762974726248130400632852))) (node (node (lf 9597722763) (lf 3326245) (lf 1044926379994841126) (lf 9597722763)) (node (lf 57728186064937) (lf 756683910691487760) (lf 57728186064937) (lf 57728186064937)) (node (lf 69823216705591) (lf 927837185984856110) (lf 69823216705591) (lf 69823216705591)) (node (lf 6510321741) (lf 8781289765007005958152) (lf 6510321741) (lf 6510321741))) (node (node (lf 44533509398541) (lf 3391829) (lf 936853181466918968) (lf 44533509398541)) (node (lf 61026184060967) (lf 774702703086764056) (lf 61026184060967) (lf 61026184060967)) (node (lf 40136939708425) (lf 8265042165009354391606) (lf 40136939708425) (lf 40136939708425)) (node (lf 15503777959) (lf 87970325954572) (lf 15503777959) (lf 15503777959))) (node (node (lf 31337759301641) (lf 878304191582781456) (lf 31337759301641) (lf 31337759301641)) (node (lf 91882494649641645491159056) (lf 6715398556030482104350) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 131405666967695) (lf 1008916276150272072) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507192090799) (lf 87970862825492) (lf 132507192090799) (lf 132507192090799)))) (node (node (node (lf 13221798021) (lf 8523735103) (lf 765702100633337892) (lf 13221798021)) (node (lf 88255274414894044026257412) (lf 123158389325888) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 35737953443865) (lf 6862972516317008347180) (lf 35737953443865) (lf 35737953443865)) (node (lf 1777863) (lf 950357389318963242) (lf 1777863) (lf 1777863))) (node (node (lf 13758472331) (lf 3211569) (lf 7010564482205951082538) (lf 13758472331)) (node (lf 8560081976655523119240) (lf 1080943082922737680) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 105015844126878) (lf 1080959575597252654) (lf 105015844126878) (lf 105015844126878)) (node (lf 1013431976446263456) (lf 6494001586253917896712) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 88520417976457) (lf 3490145) (lf 8560172060188781084734) (lf 88520417976457)) (node (lf 97318524510375) (lf 83571339853848) (lf 97318524510375) (lf 97318524510375)) (node (lf 114912455598217) (lf 1008908577555349562) (lf 114912455598217) (lf 114912455598217)) (node (lf 16175145189) (lf 765688906493804556) (lf 16175145189) (lf 16175145189))) (node (node (lf 972865490711134356) (lf 918841536568459288) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1080961228892078224) (lf 900806791725056030) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 62128917192783) (lf 1080980467258097748) (lf 62128917192783) (lf 62128917192783)) (node (lf 7584161873) (lf 7674638249566820237332) (lf 7584161873) (lf 7584161873)))) (node (node (node (lf 40133852209157) (lf 3547567) (lf 801730897383931940) (lf 40133852209157)) (node (lf 96218610196615) (lf 954876383787122766) (lf 96218610196615) (lf 96218610196615)) (node (lf 105015911211163) (lf 8264961094718503436332) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510288969) (lf 950367285326413872) (lf 6510288969) (lf 6510288969))) (node (node (lf 43432789794823) (lf 3391803) (lf 96761050234928) (lf 43432789794823)) (node (lf 837765199746654346) (lf 7600959357463881646096) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1630403) (lf 109955995140148) (lf 1630403) (lf 1630403)) (node (lf 1990891) (lf 7674638242969750470664) (lf 1990891) (lf 1990891))) (node (node (lf 3422724115) (lf 3457393) (lf 3422724115) (lf 3422724115)) (node (lf 105015105872015) (lf 83571339952152) (lf 105015105872015) (lf 105015105872015)) (node (lf 15772278987) (lf 918844280247222336) (lf 15772278987) (lf 15772278987)) (node (lf 16040943787) (lf 1044912086343712780) (lf 16040943787) (lf 16040943787))) (node (node (lf 12550627475) (lf 107212987940894) (lf 12550627475) (lf 12550627475)) (node (lf 31339638579221) (lf 1080950780444147742) (lf 31339638579221) (lf 31339638579221)) (node (lf 114912858316945) (lf 116007872462860) (lf 114912858316945) (lf 114912858316945)) (node (lf 7852679219) (lf 801730904363253796) (lf 7852679219) (lf 7852679219))))) (node (node (node (node (lf 1204357) (lf 8523800691) (lf 1044931881311469616) (lf 1204357)) (node (lf 88521357582479) (lf 107214597963828) (lf 88521357582479) (lf 88521357582479)) (node (lf 34638441930803) (lf 819747495453573160) (lf 34638441930803) (lf 34638441930803)) (node (lf 8855446076609906966672) (lf 116010289201200) (lf 8855446076609906966672) (lf 8855446076609906966672))) (node (node (lf 110512261177481) (lf 3522841) (lf 9002947946860493013028) (lf 110512261177481)) (node (lf 26940786663433) (lf 7822131135164449013776) (lf 26940786663433) (lf 26940786663433)) (node (lf 35738356244535) (lf 8855355984270085161004) (lf 35738356244535) (lf 35738356244535)) (node (lf 104576584825608356753915930) (lf 122609505796156) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 7600842271574581174410) (lf 3424585) (lf 855781789896507442) (lf 7600842271574581174410)) (node (lf 11611234445) (lf 711652308303462424) (lf 11611234445) (lf 11611234445)) (node (lf 8412670172895966150788) (lf 1080987063388209204) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892455) (lf 8781587002582412951560) (lf 1892455) (lf 1892455))) (node (node (lf 3691192343) (lf 123158389325859) (lf 3691192343) (lf 3691192343)) (node (lf 26941055115281) (lf 8855193846986918133790) (lf 26941055115281) (lf 26941055115281)) (node (lf 936861435992506508) (lf 131949851967552) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 62129856929871) (lf 855761998687207438) (lf 62129856929871) (lf 62129856929871)))) (node (node (node (lf 2483200005) (lf 16376463576) (lf 134151156957244) (lf 2483200005)) (node (lf 1008894837821472912) (lf 918841538850160698) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1107989974220161174) (lf 900812292907139112) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1098997070630109332) (lf 950373881590972452) (lf 1098997070630109332) (lf 1098997070630109332))) (node (node (lf 10403045515) (lf 3260711) (lf 1044926379994873894) (lf 10403045515)) (node (lf 97318121824421) (lf 7822194185559232315408) (lf 97318121824421) (lf 97318121824421)) (node (lf 34638307647519) (lf 6863008546213539004462) (lf 34638307647519) (lf 34638307647519)) (node (lf 1040479) (lf 792721504474628104) (lf 1040479) (lf 1040479))) (node (node (lf 10035389090457605750792) (lf 3359063) (lf 936853181466918972) (lf 10035389090457605750792)) (node (lf 34637770743847) (lf 7822194189957278826520) (lf 34637770743847) (lf 34637770743847)) (node (lf 57729259970569) (lf 8855355989767643299894) (lf 57729259970569) (lf 57729259970569)) (node (lf 13282160193960349040712) (lf 6493992581253686394892) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 10330573028832560988180) (lf 918841536031588368) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 132503030849709) (lf 86865713987614) (lf 132503030849709) (lf 132503030849709)) (node (lf 8191291231262545068174) (lf 8855365009061525962828) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 131407143362735) (lf 6493992585651732906004) (lf 131407143362735) (lf 131407143362735)))) (node (node (node (lf 2617319431) (lf 8523620417) (lf 8560054952304818077732) (lf 2617319431)) (node (lf 125355869667493) (lf 13087260736) (lf 125355869667493) (lf 125355869667493)) (node (lf 1531963) (lf 8264925065921484406828) (lf 1531963) (lf 1531963)) (node (lf 2023635) (lf 950363986388828202) (lf 2023635) (lf 2023635))) (node (node (lf 112711552868493) (lf 3227955) (lf 882798990016872490) (lf 112711552868493)) (node (lf 1400875) (lf 837748699823554576) (lf 1400875) (lf 1400875)) (node (lf 4362592317) (lf 8855392014166615818286) (lf 4362592317) (lf 4362592317)) (node (lf 827427) (lf 7674593206973476683784) (lf 827427) (lf 827427))) (node (node (lf 114909770817677) (lf 3195235) (lf 114909770817677) (lf 114909770817677)) (node (lf 105015240155303) (lf 837753097870065688) (lf 105015240155303) (lf 105015240155303)) (node (lf 8560262142083443769540) (lf 8265042167208377647162) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16175145161) (lf 8781415867995595816972) (lf 16175145161) (lf 16175145161))) (node (node (lf 1269787) (lf 1080971123154092056) (lf 1269787) (lf 1269787)) (node (lf 92487031319406406334308386) (lf 1008893184392560670) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 62127843418185) (lf 950356287525617672) (lf 62127843418185) (lf 62127843418185)) (node (lf 16175194345) (lf 7674647256766074994708) (lf 16175194345) (lf 16175194345)))) (node (node (node (lf 40134926082057) (lf 3195149) (lf 9002812838871671652388) (lf 40134926082057)) (node (lf 127004935774343) (lf 1008922877850550356) (lf 127004935774343) (lf 127004935774343)) (node (lf 855786745484361882) (lf 8855274919476792344620) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 14564368585) (lf 1044957720908464176) (lf 14564368585) (lf 14564368585))) (node (node (lf 87420906365067) (lf 3244349) (lf 1044931877552980016) (lf 87420906365067)) (node (lf 1053944579064422538) (lf 900799098767605776) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 55531042054213) (lf 123151745286196) (lf 55531042054213) (lf 55531042054213)) (node (lf 1876069) (lf 74770817679368) (lf 1876069) (lf 1876069))) (node (node (lf 12013756563) (lf 3228021) (lf 12013756563) (lf 12013756563)) (node (lf 8781505959783715651750) (lf 900803496814116888) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1679437) (lf 1080973869248479296) (lf 1679437) (lf 1679437)) (node (lf 16175161549) (lf 8781505939988143390732) (lf 16175161549) (lf 16175161549))) (node (node (lf 10403094669) (lf 1080971124227833896) (lf 10403094669) (lf 10403094669)) (node (lf 64325524299827) (lf 7822194198753371848744) (lf 64325524299827) (lf 64325524299827)) (node (lf 132506252353743) (lf 950352989393338382) (lf 132506252353743) (lf 132506252353743)) (node (lf 9224480056519836713138) (lf 936838893184614436) (lf 9224480056519836713138) (lf 9224480056519836713138))))) (node (node (node (node (lf 1597575) (lf 2023667) (lf 855781796473192498) (lf 1597575)) (node (lf 8191210140627843104918) (lf 116561319460916) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 34638307680295) (lf 900812289283194920) (lf 34638307680295) (lf 34638307680295)) (node (lf 1745107) (lf 14966587452) (lf 1745107) (lf 1745107))) (node (node (lf 7379454313395251101828) (lf 3473695) (lf 792724797640802342) (lf 7379454313395251101828)) (node (lf 57727112241161) (lf 756683905725431824) (lf 57727112241161) (lf 57727112241161)) (node (lf 35738356211759) (lf 927836089694666796) (lf 35738356211759) (lf 35738356211759)) (node (lf 1728715) (lf 1004417079266902084) (lf 1728715) (lf 1728715))) (node (node (lf 9346855575561) (lf 3391821) (lf 7674701316454277955634) (lf 9346855575561)) (node (lf 11611185293) (lf 6715371531134182948888) (lf 11611185293) (lf 11611185293)) (node (lf 13893181639) (lf 8855274924974350483510) (lf 13893181639) (lf 13893181639)) (node (lf 16040927463) (lf 639588116927201292) (lf 16040927463) (lf 16040927463))) (node (node (lf 10268893319) (lf 711647910458277904) (lf 10268893319) (lf 10268893319)) (node (lf 62125695672337) (lf 7379472335485979164702) (lf 62125695672337) (lf 62125695672337)) (node (lf 100948774286038799349235726) (lf 8855355999663247949896) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 62129856700463) (lf 1071934784022216718) (lf 62129856700463) (lf 62129856700463)))) (node (node (node (lf 10000343173) (lf 2056427) (lf 6494001601647080685604) (lf 10000343173)) (node (lf 417827) (lf 1080971125435793466) (lf 417827) (lf 417827)) (node (lf 35737953558581) (lf 8265069178910537269288) (lf 35737953558581) (lf 35737953558581)) (node (lf 729111) (lf 950352991003951142) (lf 729111) (lf 729111))) (node (node (lf 13624500363) (lf 3162411) (lf 8560226090190170095654) (lf 13624500363)) (node (lf 128104984289447) (lf 783705504295010320) (lf 128104984289447) (lf 128104984289447)) (node (lf 96114251527134608856891438) (lf 8264979110216524578862) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 1826975) (lf 6125057697579801018376) (lf 1826975) (lf 1826975))) (node (node (lf 97316511015053) (lf 3539287) (lf 936856480001851452) (lf 97316511015053)) (node (lf 61027123585067) (lf 6715398552731947221016) (lf 61027123585067) (lf 61027123585067)) (node (lf 99135754491495030974873608) (lf 8855392018564662329398) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 13282160193960348811304) (lf 7674584201973245181964) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 88520954929301) (lf 1008913528579162128) (lf 88520954929301) (lf 88520954929301)) (node (lf 97318390276241) (lf 86869874737182) (lf 97318390276241) (lf 97318390276241)) (node (lf 1712209) (lf 8855446073854818779212) (lf 1712209) (lf 1712209)) (node (lf 1080995317913600174) (lf 7674584206371291693076) (lf 1080995317913600174) (lf 1080995317913600174)))) (node (node (node (lf 11208302727) (lf 3195139) (lf 792723698129174564) (lf 11208302727)) (node (lf 1368103) (lf 1008916280780783688) (lf 1368103) (lf 1368103)) (node (lf 34638576115755) (lf 94562295382060) (lf 34638576115755) (lf 34638576115755)) (node (lf 1826967) (lf 1044951123436044330) (lf 1826967) (lf 1826967))) (node (node (lf 7527046280383705464964) (lf 3359031) (lf 1098971775351881770) (lf 7527046280383705464964)) (node (lf 90068884478223274941366282) (lf 900799095143661584) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 35738222010417) (lf 1080959576537169966) (lf 35738222010417) (lf 35738222010417)) (node (lf 106994141370981130044981282) (lf 7010528434717234380808) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 114910844559497) (lf 3178857) (lf 114910844559497) (lf 114910844559497)) (node (lf 131404458762415) (lf 8855274908481676066840) (lf 131404458762415) (lf 131404458762415)) (node (lf 8560262142083443769480) (lf 8265069188806141919290) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1925227) (lf 7231916387398939181068) (lf 1925227) (lf 1925227))) (node (node (lf 3959644171) (lf 878304192522305566) (lf 3959644171) (lf 3959644171)) (node (lf 133603213631667) (lf 900806795349000222) (lf 133603213631667) (lf 133603213631667)) (node (lf 62127843418129) (lf 950367282642059272) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507192074417) (lf 936830091722686484) (lf 132507192074417) (lf 132507192074417)))) (node (node (node (lf 79791760605869320014209030) (lf 3375377) (lf 1044925280483213348) (lf 79791760605869320014209030)) (node (lf 127005875298439) (lf 123158389571680) (lf 127005875298439) (lf 127005875298439)) (node (lf 1126002723126591642) (lf 927836086473326636) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1843417) (lf 122607492366386) (lf 1843417) (lf 1843417))) (node (node (lf 113809185431687) (lf 3350935) (lf 1044931877553012784) (lf 113809185431687)) (node (lf 26941055131661) (lf 8855355968876922372112) (lf 26941055131661) (lf 26941055131661)) (node (lf 97926681079912863791333380) (lf 1008916274136809524) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852564549) (lf 855758700152324104) (lf 7852564549) (lf 7852564549))) (node (node (lf 46730922074117) (lf 3277175) (lf 46730922074117) (lf 46730922074117)) (node (lf 8781505959233624260750) (lf 7822347312344609701912) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12248998395249496195084) (lf 1008918473160097856) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 15772262573) (lf 792721504877281294) (lf 15772262573) (lf 15772262573))) (node (node (lf 10738679948) (lf 94562496806956) (lf 10738679948) (lf 10738679948)) (node (lf 33538930286629) (lf 783718697629237288) (lf 33538930286629) (lf 33538930286629)) (node (lf 132505178579145) (lf 122605076447246) (lf 132505178579145) (lf 132505178579145)) (node (lf 1675403390463279156) (lf 792724804620124198) (lf 1675403390463279156) (lf 1675403390463279156)))))) (node (node (node (node (node (lf 90117) (lf 16443662549) (lf 93469226270762) (lf 90117)) (node (lf 10551960965571011592206) (lf 1008913530458210348) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 64325255864341) (lf 783718702595293224) (lf 64325255864341) (lf 64325255864341)) (node (lf 132506252353737) (lf 1004392886789505044) (lf 132506252353737) (lf 132506252353737))) (node (node (lf 92919001325703) (lf 3195157) (lf 936838887815741476) (lf 92919001325703)) (node (lf 1035927981531652230) (lf 7379382255796850196496) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 11658630518499585720364) (lf 7600959372857044434988) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 761931) (lf 122608297689144) (lf 761931) (lf 761931))) (node (node (lf 113810124955787) (lf 3547567) (lf 8560226095687728234544) (lf 113810124955787)) (node (lf 26941055082509) (lf 927820696531877904) (lf 26941055082509) (lf 26941055082509)) (node (lf 117111478853765) (lf 112158642372660) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638241445) (lf 7231979435594699227144) (lf 15638241445) (lf 15638241445))) (node (node (lf 14295408787) (lf 3359103) (lf 14295408787) (lf 14295408787)) (node (lf 35737416622121) (lf 8855446045267516456984) (lf 35737416622121) (lf 35737416622121)) (node (lf 13758980293) (lf 1080977167783411776) (lf 13758980293) (lf 13758980293)) (node (lf 1974445) (lf 747675607495917582) (lf 1974445) (lf 1974445)))) (node (node (node (lf 1089541) (lf 16577896681) (lf 127554087092280) (lf 1089541)) (node (lf 10805829777) (lf 900827140072210486) (lf 10805829777) (lf 10805829777)) (node (lf 105015642841255) (lf 1080956277062369320) (lf 105015642841255) (lf 105015642841255)) (node (lf 64327135043605) (lf 1004399484933111844) (lf 64327135043605) (lf 64327135043605))) (node (node (lf 1006739467) (lf 3227941) (lf 7010564480006927826982) (lf 1006739467)) (node (lf 57728185999397) (lf 7822176171160722800656) (lf 57728185999397) (lf 57728185999397)) (node (lf 69823350956063) (lf 1008900882987483180) (lf 69823350956063) (lf 69823350956063)) (node (lf 2056347) (lf 7674476113383164837896) (lf 2056347) (lf 2056347))) (node (node (lf 44533509398543) (lf 3457359) (lf 130849266171960) (lf 44533509398543)) (node (lf 26941189349391) (lf 6420241640352802766872) (lf 26941189349391) (lf 26941189349391)) (node (lf 15503777927) (lf 1008906378532094006) (lf 15503777927) (lf 15503777927)) (node (lf 16040911047) (lf 747685508469276684) (lf 16040911047) (lf 16040911047))) (node (node (lf 12282224791) (lf 107212047810576) (lf 12282224791) (lf 12282224791)) (node (lf 91880723694654925561987088) (lf 8855211861385427648542) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 131405666967755) (lf 8855392028460266979400) (lf 131405666967755) (lf 131405666967755)) (node (lf 110621361578709332567638062) (lf 738678309751390228) (lf 110621361578709332567638062) (lf 110621361578709332567638062)))) (node (node (node (lf 13221601413) (lf 2048244) (lf 8560036937906308562980) (lf 13221601413)) (node (lf 88255274414894044227608610) (lf 112163272884288) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 35737953542185) (lf 1008898683964227624) (lf 35737953542185) (lf 35737953542185)) (node (lf 103367511432038938879508502) (lf 1004407181648838694) (lf 103367511432038938879508502) (lf 103367511432038938879508502))) (node (node (lf 9887797121270329483268) (lf 3326251) (lf 7674638261661448142890) (lf 9887797121270329483268)) (node (lf 128104984289417) (lf 900799095143563280) (lf 128104984289417) (lf 128104984289417)) (node (lf 860289795624386718) (lf 927837185984954414) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1013431976446263456) (lf 7010501413119470108680) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 97317584773263) (lf 3408225) (lf 1098992666072973372) (lf 97317584773263)) (node (lf 61027123585039) (lf 918817891967991832) (lf 61027123585039) (lf 61027123585039)) (node (lf 128106595147913) (lf 918836583665762362) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638257865) (lf 7010510422517748121612) (lf 15638257865) (lf 15638257865))) (node (node (lf 119307817394313) (lf 878301993096364056) (lf 119307817394313) (lf 119307817394313)) (node (lf 1080961229026328744) (lf 837756396404949022) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 53331750412361) (lf 1080977168723214414) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129856913457) (lf 792714902036152340) (lf 62129856913457) (lf 62129856913457)))) (node (node (node (lf 13356032135) (lf 3285391) (lf 8560081973902582349860) (lf 13356032135)) (node (lf 88859811120682653817520134) (lf 1008918479804039244) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 105015911276715) (lf 1080958476085526572) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510288981) (lf 122607358148656) (lf 6510288981) (lf 6510288981))) (node (node (lf 43432789811215) (lf 3178809) (lf 7010564485504485965872) (lf 43432789811215)) (node (lf 129205167038635) (lf 1080943082922835984) (lf 129205167038635) (lf 129205167038635)) (node (lf 1597507) (lf 1008908577555300404) (lf 1597507) (lf 1597507)) (node (lf 1925351) (lf 792708305234821128) (lf 1925351) (lf 1925351))) (node (node (lf 7674638256168252850316) (lf 3244399) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 105015105904783) (lf 954846689523925016) (lf 105015105904783) (lf 105015105904783)) (node (lf 13893214411) (lf 8855446063959214129210) (lf 13893214411) (lf 13893214411)) (node (lf 1925291) (lf 855760899175579660) (lf 1925291) (lf 1925291))) (node (node (lf 10671579283) (lf 954870333990141982) (lf 10671579283) (lf 10671579283)) (node (lf 1089973376620322962) (lf 954849990877544478) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 114912858317001) (lf 950352989259120652) (lf 114912858317001) (lf 114912858317001)) (node (lf 132506789224625) (lf 9002947938064399990804) (lf 132506789224625) (lf 132506789224625))))) (node (node (node (node (lf 77978150488493595035746308) (lf 16443547861) (lf 96767761121328) (lf 77978150488493595035746308)) (node (lf 86441664369572064459407374) (lf 1008913530592428078) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 64324987297813) (lf 1008898681950601256) (lf 64324987297813) (lf 64324987297813)) (node (lf 8855446076609906966728) (lf 116009483894820) (lf 8855446076609906966728) (lf 8855446076609906966728))) (node (node (lf 110510650499205) (lf 3424537) (lf 8560145024297365651492) (lf 110510650499205)) (node (lf 22542605918217) (lf 684626316653428752) (lf 22542605918217) (lf 22542605918217)) (node (lf 1423171021246464044) (lf 900814491930394668) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 1007691) (lf 116011227922492) (lf 1007691) (lf 1007691))) (node (node (lf 6420178585566483398790) (lf 3293509) (lf 936846584397103154) (lf 6420178585566483398790)) (node (lf 11879686315) (lf 8855446040869469945872) (lf 11879686315) (lf 11879686315)) (node (lf 7822338331541218279556) (lf 1008922871206674484) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16443547845) (lf 7674728314962298044424) (lf 16443547845) (lf 16443547845))) (node (node (lf 954846693886673028) (lf 3473791) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 62126769446959) (lf 6862945487022662680606) (lf 62126769446959) (lf 62126769446959)) (node (lf 114912724033677) (lf 116556688949312) (lf 114912724033677) (lf 114912724033677)) (node (lf 1679533) (lf 7010555459613533536270) (lf 1679533) (lf 1679533)))) (node (node (node (lf 4630585349) (lf 16510779608) (lf 114359947362364) (lf 4630585349)) (node (lf 10805780625) (lf 107214598553654) (lf 10805780625) (lf 10805780625)) (node (lf 105015642742935) (lf 7822320299542938452008) (lf 105015642742935) (lf 105015642742935)) (node (lf 134704470204565) (lf 122606552842276) (lf 134704470204565) (lf 134704470204565))) (node (node (lf 10403029131) (lf 3162407) (lf 855775192826740774) (lf 10403029131)) (node (lf 57727649128457) (lf 6420241635954756255760) (lf 57727649128457) (lf 57727649128457)) (node (lf 34638576082975) (lf 1008901980485484590) (lf 34638576082975) (lf 34638576082975)) (node (lf 6241820749) (lf 7674512142180183867400) (lf 6241820749) (lf 6241820749))) (node (node (lf 44533509398537) (lf 3473749) (lf 1044942872669356088) (lf 44533509398537)) (node (lf 34637904994319) (lf 7379472332187444281368) (lf 34637904994319) (lf 34637904994319)) (node (lf 44535120453641) (lf 8855337975369133785142) (lf 44535120453641) (lf 44535120453641)) (node (lf 9076870068535266164902) (lf 936836692819181580) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 31337759285257) (lf 79169132453904) (lf 31337759285257) (lf 31337759285257)) (node (lf 91882494649641645356941328) (lf 6862972508620426952734) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 113813078204559) (lf 1080973870188331080) (lf 113813078204559) (lf 113813078204559)) (node (lf 132507192058063) (lf 936836693356052500) (lf 132507192058063) (lf 132507192058063)))) (node (node (node (lf 7231862348606289805445) (lf 115457101795695841518534718) (lf 7010528450110397169700) (lf 7231862348606289805445)) (node (lf 95119098552453) (lf 131954482479168) (lf 95119098552453) (lf 95119098552453)) (node (lf 94298575369917379513745432) (lf 783720897457799212) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 2023641) (lf 116009885696042) (lf 2023641) (lf 2023641))) (node (node (lf 9731940485) (lf 3244337) (lf 93462515351594) (lf 9731940485)) (node (lf 1044928033423917192) (lf 79173293342736) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 105015575691422) (lf 95665967857710) (lf 105015575691422) (lf 105015575691422)) (node (lf 843877) (lf 747672308692598792) (lf 843877) (lf 843877))) (node (node (lf 97316510998665) (lf 3514795) (lf 8560226103384309628990) (lf 97316510998665)) (node (lf 105015240155307) (lf 819738699360550936) (lf 105015240155307) (lf 105015240155307)) (node (lf 128107668906181) (lf 1080966172667019322) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638241481) (lf 7010528436916257636364) (lf 15638241481) (lf 15638241481))) (node (node (lf 972861642219094152) (lf 927848735823216664) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1466419) (lf 918821190502973470) (lf 1466419) (lf 1466419)) (node (lf 53331750412305) (lf 1080987064327864416) (lf 53331750412305) (lf 53331750412305)) (node (lf 7584161841) (lf 801722101290909716) (lf 7584161841) (lf 7584161841)))) (node (node (node (lf 22541666230281) (lf 3178761) (lf 801730897652367396) (lf 22541666230281)) (node (lf 127005338443943) (lf 1008919579315667022) (lf 127005338443943) (lf 127005338443943)) (node (lf 138001528610987) (lf 819749698637578284) (lf 138001528610987) (lf 138001528610987)) (node (lf 6510288921) (lf 1004410480854859824) (lf 6510288921) (lf 6510288921))) (node (node (lf 43433863667727) (lf 3440955) (lf 855780690384846896) (lf 43433863667727)) (node (lf 1053944579064430763) (lf 7822320286348798918672) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 1663171) (lf 112155286831156) (lf 1663171) (lf 1663171)) (node (lf 1925315) (lf 8560081958509419560968) (lf 1925315) (lf 1925315))) (node (node (lf 10134659219) (lf 3482023) (lf 10134659219) (lf 10134659219)) (node (lf 131404458746023) (lf 7822320290746845429784) (lf 131404458746023) (lf 131404458746023)) (node (lf 13893197963) (lf 927851479636181056) (lf 13893197963) (lf 13893197963)) (node (lf 16846250155) (lf 1071933684510588940) (lf 16846250155) (lf 16846250155))) (node (node (lf 12550627467) (lf 107213658521640) (lf 12550627467) (lf 12550627467)) (node (lf 64325255864371) (lf 774711498374479912) (lf 64325255864371) (lf 64325255864371)) (node (lf 123709085573321) (lf 122604942229516) (lf 123709085573321) (lf 123709085573321)) (node (lf 16577896691) (lf 90170691354660) (lf 16577896691) (lf 16577896691))))) (node (node (node (node (lf 1597573) (lf 7986896951) (lf 1071953479075741744) (lf 1597573)) (node (lf 105014166282383) (lf 107214866432052) (lf 105014166282383) (lf 105014166282383)) (node (lf 31339772796967) (lf 837761893963087912) (lf 31339772796967) (lf 31339772796967)) (node (lf 8855446076609906933904) (lf 122607358967856) (lf 8855446076609906933904) (lf 8855446076609906933904))) (node (node (lf 110512261243017) (lf 3359007) (lf 6494019617145101828134) (lf 110512261243017)) (node (lf 57727649128487) (lf 8855148803294062952464) (lf 57727649128487) (lf 57727649128487)) (node (lf 35738356244527) (lf 918828890439909420) (lf 35738356244527) (lf 35738356244527)) (node (lf 1827019) (lf 130856044576828) (lf 1827019) (lf 1827019))) (node (node (lf 7600842271574581174406) (lf 3457353) (lf 936846584397135922) (lf 7600842271574581174406)) (node (lf 97318390243469) (lf 8855148807692109463576) (lf 97318390243469) (lf 97318390243469)) (node (lf 1630279) (lf 123153758814260) (lf 1630279) (lf 1630279)) (node (lf 7449944167) (lf 9002947931467330224136) (lf 7449944167) (lf 7449944167))) (node (node (lf 3691241495) (lf 131954482479139) (lf 3691241495) (lf 3691241495)) (node (lf 62125695672361) (lf 756691607272882206) (lf 62125695672361) (lf 62125695672361)) (node (lf 1695823) (lf 7600977402648716738632) (lf 1695823) (lf 1695823)) (node (lf 62129856897103) (lf 882783596854083598) (lf 62129856897103) (lf 62129856897103)))) (node (node (node (lf 4630683653) (lf 2056315) (lf 882809991307231294) (lf 4630683653)) (node (lf 303139) (lf 927848738104918074) (lf 303139) (lf 303139)) (node (lf 1107986125593821334) (lf 7822338313941447966760) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 729171) (lf 1004417077119418404) (lf 729171) (lf 729171))) (node (node (lf 11476787339) (lf 3309863) (lf 1071947978161750054) (lf 11476787339)) (node (lf 92919941079177) (lf 8264916043329066860560) (lf 92919941079177) (lf 92919941079177)) (node (lf 69823216672815) (lf 819750793988456494) (lf 69823216672815) (lf 69823216672815)) (node (lf 778271) (lf 87970057519112) (lf 778271) (lf 778271))) (node (node (lf 10035389090457605734408) (lf 3408215) (lf 1044939574134423612) (lf 10035389090457605734408)) (node (lf 25841409253391) (lf 8264916047727113371672) (lf 25841409253391) (lf 25841409253391)) (node (lf 57729796874249) (lf 918834387998048310) (lf 57729796874249) (lf 57729796874249)) (node (lf 13282160193960349040680) (lf 738667308461096972) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 84628054252196339615170568) (lf 927848735286345744) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 97318524493969) (lf 918821190502875166) (lf 97318524493969) (lf 97318524493969)) (node (lf 8781650092566125297806) (lf 8265096220299510841420) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1080995317913796814) (lf 6567779561946705330196) (lf 1080995317913796814) (lf 1080995317913796814)))) (node (node (node (lf 2617368583) (lf 7584096321) (lf 8781415881189735350308) (lf 2617368583)) (node (lf 1026915284316102788) (lf 918844288233209928) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 34638710399027) (lf 8855220876281263800364) (lf 34638710399027) (lf 34638710399027)) (node (lf 1728663) (lf 950367284923760682) (lf 1728663) (lf 1728663))) (node (node (lf 11610988677) (lf 3277107) (lf 936842186350624810) (lf 11610988677)) (node (lf 32438747504683) (lf 7822257235954015617040) (lf 32438747504683) (lf 32438747504683)) (node (lf 35738356228145) (lf 954858786970566702) (lf 35738356228145) (lf 35738356228145)) (node (lf 876647) (lf 8560036922513145774088) (lf 876647) (lf 876647))) (node (node (lf 114910844559501) (lf 3228003) (lf 114910844559501) (lf 114910844559501)) (node (lf 97318524477583) (lf 7379535382582227583000) (lf 97318524477583) (lf 97318524477583)) (node (lf 7969930299079227113608) (lf 8855337977568157040698) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16175145129) (lf 792710503989641228) (lf 16175145129) (lf 16175145129))) (node (node (lf 2080595987) (lf 107212585287704) (lf 2080595987) (lf 2080595987)) (node (lf 92487031301390908245950482) (lf 1080950779504230430) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 44535388905489) (lf 1004399483054063624) (lf 44535388905489) (lf 44535388905489)) (node (lf 16175194321) (lf 9002812830075578630164) (lf 16175194321) (lf 16175194321)))) (node (node (node (lf 79790579942186610048679940) (lf 3293453) (lf 90163980468260) (lf 79790579942186610048679940)) (node (lf 100617059360903) (lf 1080980471888609364) (lf 100617059360903) (lf 100617059360903)) (node (lf 1126004372998078634) (lf 837764097147093036) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1777877) (lf 1071972721602969648) (lf 1777877) (lf 1777877))) (node (node (lf 96216999387275) (lf 3277117) (lf 855780690384879664) (lf 96216999387275)) (node (lf 1417261) (lf 7600977371862391160848) (lf 1417261) (lf 1417261)) (node (lf 46734143692805) (lf 131948912050228) (lf 46734143692805) (lf 46734143692805)) (node (lf 7852597349) (lf 855758700152291336) (lf 7852597349) (lf 7852597349))) (node (node (lf 7748434236364146507923) (lf 3277173) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8781442908838841073806) (lf 7822338305145354944536) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 44535388872717) (lf 109959619084352) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175161517) (lf 666610814203101198) (lf 16175161517) (lf 16175161517))) (node (node (lf 10805747853) (lf 107213659029544) (lf 10805747853) (lf 10805747853)) (node (lf 29140480991253) (lf 8264916056523206393896) (lf 29140480991253) (lf 29140480991253)) (node (lf 123709085573265) (lf 1004396184921784334) (lf 123709085573265) (lf 123709085573265)) (node (lf 2007157) (lf 1044925284241702948) (lf 2007157) (lf 2007157))))) (node (node (node (node (lf 1204363) (lf 2023655) (lf 1098976176351641650) (lf 1204363)) (node (lf 8191210140627843104910) (lf 123158389325876) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 93694038668630720082395158) (lf 918826688061112360) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1728707) (lf 1004393987374891044) (lf 1728707) (lf 1728707))) (node (node (lf 7379454317793297612932) (lf 3490079) (lf 792724797909237798) (lf 7379454317793297612932)) (node (lf 31339370061861) (lf 756683906530738192) (lf 31339370061861) (lf 31339370061861)) (node (lf 35738356211743) (lf 8265096202707324796972) (lf 35738356211743) (lf 35738356211743)) (node (lf 2056403) (lf 6272523563778688778248) (lf 2056403) (lf 2056403))) (node (node (lf 26939175854093) (lf 3457357) (lf 8781505960878864318514) (lf 26939175854093)) (node (lf 792728653582860428) (lf 756688304577249304) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 15503794375) (lf 837769594705231926) (lf 15503794375) (lf 15503794375)) (node (lf 16577798375) (lf 6051198665889813790732) (lf 16577798375) (lf 16577798375))) (node (node (lf 12282175639) (lf 878288798419763216) (lf 12282175639) (lf 12282175639)) (node (lf 35737416572945) (lf 7527046288075924013086) (lf 35737416572945) (lf 35737416572945)) (node (lf 100949364644900102929465358) (lf 918844283602698312) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 69826438324303) (lf 7674701296663068655630) (lf 69826438324303) (lf 69826438324303)))) (node (node (node (lf 11074084997) (lf 2056379) (lf 747687701855387684) (lf 11074084997)) (node (lf 1351717) (lf 102263037575203) (lf 1351717) (lf 1351717)) (node (lf 31339772813353) (lf 927833890671411240) (lf 31339772813353) (lf 31339772813353)) (node (lf 680007) (lf 1004396186532397094) (lf 680007) (lf 680007))) (node (node (lf 1155085) (lf 3195179) (lf 792726996664057898) (lf 1155085)) (node (lf 128104447402121) (lf 7822203192758487072784) (lf 128104447402121) (lf 128104447402121)) (node (lf 105015911309487) (lf 8855274920576303972398) (lf 105015911309487) (lf 105015911309487)) (node (lf 1843297) (lf 6272631650169745866760) (lf 1843297) (lf 1843297))) (node (node (lf 114908697059469) (lf 3359067) (lf 1044942872669356092) (lf 114908697059469)) (node (lf 61026049810447) (lf 783709902341521432) (lf 61026049810447) (lf 61026049810447)) (node (lf 99135754527527676485877768) (lf 8855446061760190873654) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 13282160193960214593576) (lf 8560027917512914272268) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 84122774184073) (lf 1080971122617221136) (lf 84122774184073) (lf 84122774184073)) (node (lf 132503030833321) (lf 6863008537417445982238) (lf 132503030833321) (lf 132503030833321)) (node (lf 44535523156041) (lf 1008918475173527628) (lf 44535523156041) (lf 44535523156041)) (node (lf 1080995317645164718) (lf 9002749779680795328532) (lf 1080995317645164718) (lf 1080995317645164718)))) (node (node (node (lf 13355786375) (lf 3219847) (lf 792723698397610020) (lf 13355786375)) (node (lf 30239724216359) (lf 1080973874818842696) (lf 30239724216359) (lf 30239724216359)) (node (lf 94902964506261946789871642) (lf 900814488306352172) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 2023623) (lf 1071972721200316458) (lf 2023623) (lf 2023623))) (node (node (lf 1171471) (lf 3408183) (lf 7674701312056231444522) (lf 1171471)) (node (lf 90068884532266470469812234) (lf 918813493921579024) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 4362575929) (lf 100059853537332) (lf 4362575929) (lf 4362575929)) (node (lf 1892581) (lf 7231889363602151653384) (lf 1892581) (lf 1892581))) (node (node (lf 114910844690577) (lf 3211625) (lf 114910844690577) (lf 114910844690577)) (node (lf 131403519221903) (lf 837753102030815256) (lf 131403519221903) (lf 131403519221903)) (node (lf 8560262142083443753096) (lf 8855364999165921312826) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7449960491) (lf 7674638245168773726220) (lf 7449960491) (lf 7449960491))) (node (node (lf 1302683) (lf 107212987432990) (lf 1302683) (lf 1302683)) (node (lf 102266796662930) (lf 7822338308443889827870) (lf 102266796662930) (lf 102266796662930)) (node (lf 62128917192777) (lf 950373879711924232) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507191877809) (lf 1098959680723943444) (lf 132507191877809) (lf 132507191877809)))) (node (node (node (lf 79791760605869320014209028) (lf 3440913) (lf 1071946878650089508) (lf 79791760605869320014209028)) (node (lf 819750800968704134) (lf 131954482593904) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 35738222026805) (lf 954857684640202796) (lf 35738222026805) (lf 35738222026805)) (node (lf 15101272217) (lf 1004407182454145074) (lf 15101272217) (lf 15101272217))) (node (node (lf 96217938927759) (lf 3375425) (lf 1071953475719888944) (lf 96217938927759)) (node (lf 33538124898341) (lf 918813497277120528) (lf 33538124898341) (lf 33538124898341)) (node (lf 97926681115941660810297348) (lf 1080973869248479284) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852564517) (lf 882780298319200264) (lf 7852564517) (lf 7852564517))) (node (node (lf 46732801155093) (lf 3449251) (lf 46732801155093) (lf 46732801155093)) (node (lf 1450033) (lf 8855364980474223640600) (lf 1450033) (lf 1450033)) (node (lf 12249052440094493458444) (lf 1080976068271767616) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 1974501) (lf 87970460172302) (lf 1974501) (lf 1974501))) (node (node (lf 10335977612) (lf 107213926957100) (lf 10335977612) (lf 10335977612)) (node (lf 33538930286613) (lf 783718698434543656) (lf 33538930286613) (lf 33538930286613)) (node (lf 114912724066449) (lf 1004407180038225934) (lf 114912724066449) (lf 114912724066449)) (node (lf 13724904574675183108148) (lf 91270203015206) (lf 13724904574675183108148) (lf 13724904574675183108148)))))) (node (node (node (node (node (lf 155653) (lf 16443662549) (lf 855777398426681386) (lf 155653)) (node (lf 10551960982613777399830) (lf 1080971124496269356) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 33538661720085) (lf 819747494782468136) (lf 33538661720085) (lf 33538661720085)) (node (lf 123709085524113) (lf 950352989795991572) (lf 123709085524113) (lf 123709085524113))) (node (node (lf 110511187370119) (lf 3293461) (lf 1044925280483246116) (lf 110511187370119)) (node (lf 1384489) (lf 7822104113566684741648) (lf 1384489) (lf 1384489)) (node (lf 11658630518499585720364) (lf 7822320301741961707564) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 761883) (lf 122608700391480) (lf 761883) (lf 761883))) (node (node (lf 96217938911367) (lf 3178821) (lf 8781587024572645507120) (lf 96217938911367)) (node (lf 33538393350157) (lf 8265096187314162008080) (lf 33538393350157) (lf 33538393350157)) (node (lf 125908377247941) (lf 1008919572671742004) (lf 125908377247941) (lf 125908377247941)) (node (lf 2007269) (lf 7674701293364533772296) (lf 2007269) (lf 2007269))) (node (node (lf 10268876933) (lf 3383707) (lf 10268876933) (lf 10268876933)) (node (lf 26941189333009) (lf 1008889887871205400) (lf 26941189333009) (lf 26941189333009)) (node (lf 112713566560397) (lf 113258154016832) (lf 112713566560397) (lf 112713566560397)) (node (lf 16174915757) (lf 765690006005432334) (lf 16174915757) (lf 16174915757)))) (node (node (node (lf 872488965) (lf 16443580633) (lf 134151156957240) (lf 872488965)) (node (lf 15100813471) (lf 918841538581725238) (lf 15100813471) (lf 15100813471)) (node (lf 105015642841239) (lf 92367432974376) (lf 105015642841239) (lf 105015642841239)) (node (lf 102762974726248130400632900) (lf 116009483042852) (lf 102762974726248130400632900) (lf 102762974726248130400632900))) (node (node (lf 2885787659) (lf 3260709) (lf 91263492096038) (lf 2885787659)) (node (lf 57727112224777) (lf 8264898028930557345808) (lf 57727112224777) (lf 57727112224777)) (node (lf 34638576148527) (lf 1080958477025542188) (lf 34638576148527) (lf 34638576148527)) (node (lf 1126021966727823514) (lf 639585917903945736) (lf 1126021966727823514) (lf 1126021966727823514))) (node (node (lf 26939175837705) (lf 3539279) (lf 134148203708472) (lf 26939175837705)) (node (lf 61026184060971) (lf 6715389545532692463640) (lf 61026184060971) (lf 61026184060971)) (node (lf 8486430125394151096454) (lf 1080963973643763766) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040911015) (lf 765699906978791436) (lf 16040911015) (lf 16040911015))) (node (node (lf 12282159239) (lf 878301992559493136) (lf 12282159239) (lf 12282159239)) (node (lf 91882494649641645491191848) (lf 774706005782396958) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 114912858300559) (lf 954873080621727816) (lf 114912858300559) (lf 114912858300559)) (node (lf 110621361578709332299202606) (lf 801728704534691860) (lf 110621361578709332299202606) (lf 110621361578709332299202606)))) (node (node (node (lf 11074183301) (lf 8523833455) (lf 6494019616045590200356) (lf 11074183301)) (node (lf 88255274378863047984037892) (lf 113262784528448) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 35737953542169) (lf 1080956278002286632) (lf 35737953542169) (lf 35737953542169)) (node (lf 1777875) (lf 950356289807319082) (lf 1777875) (lf 1777875))) (node (node (lf 9731940491) (lf 3457327) (lf 8560081977201117233194) (lf 9731940491)) (node (lf 792726454291169416) (lf 954842291477315600) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 105015844192430) (lf 954858784151830574) (lf 105015844192430) (lf 105015844192430)) (node (lf 123709958062240) (lf 7674584199774221926408) (lf 123709958062240) (lf 123709958062240))) (node (node (lf 114909770817679) (lf 3440993) (lf 1071984262045827132) (lf 114909770817679)) (node (lf 91277957943850287122169894) (lf 1008889885857579032) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 119311039013061) (lf 927843783054721082) (lf 119311039013061) (lf 119311039013061)) (node (lf 15638257833) (lf 6494019602851450667020) (lf 15638257833) (lf 15638257833))) (node (node (lf 720660063086346376) (lf 878304192119652376) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1080961229026328720) (lf 8855274911780210950174) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 62127843434569) (lf 8855446078252865290324) (lf 62127843434569) (lf 62127843434569)) (node (lf 7584211025) (lf 792714902304587796) (lf 7584211025) (lf 7584211025)))) (node (node (node (lf 7305658333200028598407) (lf 3293443) (lf 8781442902787499622436) (lf 7305658333200028598407)) (node (lf 88859811120685952352403462) (lf 1080976073842098252) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 105015911276699) (lf 94566456131628) (lf 105015911276699) (lf 105015911276699)) (node (lf 5973385289) (lf 950363986791481392) (lf 5973385289) (lf 5973385289))) (node (node (lf 43433863553039) (lf 3211577) (lf 7674647272159237783600) (lf 43433863553039)) (node (lf 102816082649227) (lf 79173293441040) (lf 102816082649227) (lf 102816082649227)) (node (lf 565315) (lf 1080966172666970164) (lf 565315) (lf 565315)) (node (lf 1990887) (lf 7010555456314998652936) (lf 1990887) (lf 1990887))) (node (node (lf 7674638256168252850312) (lf 3285391) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 131404458746027) (lf 1008889885857677336) (lf 131404458746027) (lf 131404458746027)) (node (lf 15772262603) (lf 1008908579568877626) (lf 15772262603) (lf 15772262603)) (node (lf 16846282987) (lf 882782497342455820) (lf 16846282987) (lf 16846282987))) (node (node (lf 10671579275) (lf 1008913529518686238) (lf 10671579275) (lf 10671579275)) (node (lf 33538930286643) (lf 8855446048566051340318) (lf 33538930286643) (lf 33538930286643)) (node (lf 123709085573325) (lf 950356287794053132) (lf 123709085573325) (lf 123709085573325)) (node (lf 1085498367650955440) (lf 765702107344224292) (lf 1085498367650955440) (lf 1085498367650955440))))) (node (node (node (node (lf 1106053) (lf 16443547861) (lf 96767761154096) (lf 1106053)) (node (lf 88521357615247) (lf 1080971124630487086) (lf 88521357615247) (lf 88521357615247)) (node (lf 93091568025198314593337364) (lf 1080956277062271016) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8265082710607389065360) (lf 122606553661476) (lf 8265082710607389065360) (lf 8265082710607389065360))) (node (node (lf 92919001391241) (lf 3473689) (lf 8781505953182282924068) (lf 92919001391241)) (node (lf 57727112241189) (lf 6346391609265000529936) (lf 57727112241189) (lf 57727112241189)) (node (lf 1423172670715232300) (lf 7822338316140471222316) (lf 1423172670715232300) (lf 1423172670715232300)) (node (lf 614427) (lf 122608297689148) (lf 614427) (lf 614427))) (node (node (lf 7600770206283894702214) (lf 3375433) (lf 1071954575231483954) (lf 7600770206283894702214)) (node (lf 95119232770189) (lf 1008885489824694288) (lf 95119232770189) (lf 95119232770189)) (node (lf 8412634141899923931268) (lf 1080980466318344244) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443547813) (lf 8781532959386884407304) (lf 16443547813) (lf 16443547813))) (node (node (lf 1237015) (lf 3506559) (lf 1237015) (lf 1237015)) (node (lf 62125695688721) (lf 756691603112132638) (lf 62125695688721) (lf 62125695688721)) (node (lf 14027432077) (lf 1080987063388209216) (lf 14027432077) (lf 14027432077)) (node (lf 1080992568731861164) (lf 8781442890692871716878) (lf 1080992568731861164) (lf 1080992568731861164)))) (node (node (node (lf 2483134469) (lf 135256306680024) (lf 127554087092284) (lf 2483134469)) (node (lf 15100813465) (lf 107214866481210) (lf 15100813465) (lf 15100813465)) (node (lf 855784546461073558) (lf 8265042157312772997160) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1098997070630109380) (lf 950363985986175012) (lf 1098997070630109380) (lf 1098997070630109380))) (node (node (lf 11476770955) (lf 3211559) (lf 882796790993616934) (lf 11476770955)) (node (lf 57728185999369) (lf 774698304234946576) (lf 57728185999369) (lf 57728185999369)) (node (lf 69823216705583) (lf 1080959575597154350) (lf 69823216705583) (lf 69823216705583)) (node (lf 794719) (lf 738678308946083848) (lf 794719) (lf 794719))) (node (node (lf 10035389073414974177288) (lf 3490133) (lf 1098992666072973368) (lf 10035389073414974177288)) (node (lf 61027123601455) (lf 7527046284777389129752) (lf 61027123601455) (lf 61027123601455)) (node (lf 57729796874309) (lf 900819989488533558) (lf 57729796874309) (lf 57729796874309)) (node (lf 1908841) (lf 1044923083876270092) (lf 1908841) (lf 1908841))) (node (node (lf 10330428896601853558792) (lf 79169334018064) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 97318524526761) (lf 783713200876404766) (lf 97318524526761) (lf 97318524526761)) (node (lf 131405532717199) (lf 7822347340931912024140) (lf 131405532717199) (lf 131405532717199)) (node (lf 132507192058031) (lf 1098966279941685268) (lf 132507192058031) (lf 132507192058031)))) (node (node (node (lf 1105927) (lf 8523751521) (lf 7231889378995314442276) (lf 1105927)) (node (lf 125905692598437) (lf 8456241187) (lf 125905692598437) (lf 125905692598437)) (node (lf 11511056563710617616424) (lf 7379481350381815316524) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 1777815) (lf 116009885728810) (lf 1777815) (lf 1777815))) (node (node (lf 11611021453) (lf 3162419) (lf 855777391849963562) (lf 11611021453)) (node (lf 1044931881915957384) (lf 819734301314039824) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 35738356260921) (lf 8855337970971087274030) (lf 35738356260921) (lf 35738356260921)) (node (lf 876645) (lf 747672308961034248) (lf 876645) (lf 876645))) (node (node (lf 114908697043081) (lf 3539297) (lf 9002947961154144174142) (lf 114908697043081)) (node (lf 97318524510351) (lf 8855256894083166552088) (lf 97318524510351) (lf 97318524510351)) (node (lf 128106595131529) (lf 102263037624378) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638241449) (lf 7231889365801174908940) (lf 15638241449) (lf 15638241449))) (node (node (lf 972865490711134344) (lf 954870333587488792) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 32439284441139) (lf 927828389891932190) (lf 32439284441139) (lf 32439284441139)) (node (lf 62127843434513) (lf 1004392885984198664) (lf 62127843434513) (lf 62127843434513)) (node (lf 7583965233) (lf 801722101559345172) (lf 7583965233) (lf 7583965233)))) (node (node (node (lf 40133852274697) (lf 3211529) (lf 7674647265562168016932) (lf 40133852274697)) (node (lf 100616656707719) (lf 1080977173353726030) (lf 100616656707719) (lf 100616656707719)) (node (lf 102816351084699) (lf 837764092986343468) (lf 102816351084699) (lf 102816351084699)) (node (lf 5973286937) (lf 950373882396278832) (lf 5973286937) (lf 5973286937))) (node (node (lf 81604190059559036492267526) (lf 3473723) (lf 882802288551723056) (lf 81604190059559036492267526)) (node (lf 1053937981860438154) (lf 8265042144118633463824) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1613893) (lf 113254932676660) (lf 1613893) (lf 1613893)) (node (lf 1990851) (lf 8781442887394336833544) (lf 1990851) (lf 1990851))) (node (node (lf 12013707411) (lf 3178869) (lf 12013707411) (lf 12013707411)) (node (lf 131403384938639) (lf 8265042148516679974936) (lf 131403384938639) (lf 131403384938639)) (node (lf 15772246155) (lf 954873077803057216) (lf 15772246155) (lf 15772246155)) (node (lf 15772246187) (lf 1098955282677465100) (lf 15772246187) (lf 15772246187))) (node (node (lf 10805797013) (lf 927848736896958504) (lf 10805797013) (lf 10805797013)) (node (lf 33538661834789) (lf 6862963506918730334248) (lf 33538661834789) (lf 33538661834789)) (node (lf 132505178595529) (lf 122606285078542) (lf 132505178595529) (lf 132505178595529)) (node (lf 16443662515) (lf 90170691387428) (lf 16443662515) (lf 16443662515))))) (node (node (node (node (lf 1138823) (lf 8523800631) (lf 97867272749106) (lf 1138823)) (node (lf 105014032031887) (lf 13086752820) (lf 105014032031887) (lf 105014032031887)) (node (lf 34638441930791) (lf 8855274917277769089064) (lf 34638441930791) (lf 34638441930791)) (node (lf 8855446076609772716176) (lf 14966587448) (lf 8855446076609772716176) (lf 8855446076609772716176))) (node (node (lf 6198790635083801870468) (lf 3408159) (lf 765703200144965670) (lf 6198790635083801870468)) (node (lf 31338833174537) (lf 711647914417700880) (lf 31338833174537) (lf 31338833174537)) (node (lf 35738356244511) (lf 7822347323339725979692) (lf 35738356244511) (lf 35738356244511)) (node (lf 2056415) (lf 130856849883196) (lf 2056415) (lf 2056415))) (node (node (lf 7600842271574514024582) (lf 3539273) (lf 1071954575231516722) (lf 7600842271574514024582)) (node (lf 11879686309) (lf 711652312464211992) (lf 11879686309) (lf 11879686309)) (node (lf 5302198343) (lf 131949851967540) (lf 5302198343) (lf 5302198343)) (node (lf 7047274535) (lf 720654015100207116) (lf 7047274535) (lf 7047274535))) (node (node (lf 10268893331) (lf 13087260707) (lf 10268893331) (lf 10268893331)) (node (lf 35737416605713) (lf 6420241643651337650206) (lf 35737416605713) (lf 35737416605713)) (node (lf 61028331806735) (lf 7822338331533634011208) (lf 61028331806735) (lf 61028331806735)) (node (lf 69826572574799) (lf 936826793187835918) (lf 69826572574799) (lf 69826572574799)))) (node (node (node (lf 4630814725) (lf 8523833403) (lf 936856485370658884) (lf 4630814725)) (node (lf 319523) (lf 954870335869190202) (lf 319523) (lf 319523)) (node (lf 1107989974220062870) (lf 8265060171711282511912) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 729159) (lf 1044951123033391140) (lf 729159) (lf 729159))) (node (node (lf 13624270987) (lf 3326247) (lf 7231979452087373643814) (lf 13624270987)) (node (lf 128104447402149) (lf 8855211853688846254096) (lf 128104447402149) (lf 128104447402149)) (node (lf 69823216672799) (lf 819750798149206062) (lf 69823216672799) (lf 69823216672799)) (node (lf 1843423) (lf 882793497022201864) (lf 1843423) (lf 1843423))) (node (node (lf 79724190736521) (lf 3424599) (lf 1071961172301299772) (lf 79724190736521)) (node (lf 61026049810471) (lf 8855211858086892765208) (lf 61026049810471) (lf 61026049810471)) (node (lf 99135754527527676485877828) (lf 8855364996966898057270) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 108807456308923179341512744) (lf 738667308729532428) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 10330573028832560988168) (lf 954870333050617872) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 132503030849705) (lf 1008893184392462366) (lf 132503030849705) (lf 132503030849705)) (node (lf 8781650092566125265038) (lf 8855392030659290234956) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1080995317913796782) (lf 738671706507608084) (lf 1080995317913796782) (lf 1080995317913796782)))) (node (node (node (lf 9597689991) (lf 3162371) (lf 9002776810074652622884) (lf 9597689991)) (node (lf 125355601207428) (lf 927851487487967304) (lf 125355601207428) (lf 125355601207428)) (node (lf 34638710399019) (lf 783720901618548780) (lf 34638710399019) (lf 34638710399019)) (node (lf 1827015) (lf 950373881993625642) (lf 1827015) (lf 1827015))) (node (node (lf 13758472325) (lf 3391797) (lf 1044928579018129450) (lf 13758472325)) (node (lf 90067113590792198824411146) (lf 8855274904083629555728) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 4362592313) (lf 8855446057362144362542) (lf 4362592313) (lf 4362592313)) (node (lf 942183) (lf 6494019600652427411464) (lf 942183) (lf 942183))) (node (node (lf 97317584773257) (lf 3260771) (lf 97317584773257) (lf 97317584773257)) (node (lf 131403519221927) (lf 7527109335172172431384) (lf 131403519221927) (lf 131403519221927)) (node (lf 8560226109437932765320) (lf 900822188511789114) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638012073) (lf 792710504258076684) (lf 15638012073) (lf 15638012073))) (node (node (lf 2080595979) (lf 878296495940796446) (lf 2080595979) (lf 2080595979)) (node (lf 92487031319405306755432466) (lf 86869874835486) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 62128917192781) (lf 122604673761288) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175194289) (lf 81367887446036) (lf 16175194289) (lf 16175194289)))) (node (node (node (lf 79791760605864921497911300) (lf 3162383) (lf 855774093315080228) (lf 79791760605864921497911300)) (node (lf 127005875364007) (lf 116561319805012) (lf 127005875364007) (lf 127005875364007)) (node (lf 1126004372998078618) (lf 900814488306450476) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 14564368537) (lf 1071979318672736304) (lf 14564368537) (lf 14564368537))) (node (node (lf 113809185431691) (lf 3211583) (lf 882802288551755824) (lf 113809185431691)) (node (lf 26941055131685) (lf 7822338300747308433424) (lf 26941055131685) (lf 26941055131685)) (node (lf 55531042086981) (lf 8456241204) (lf 55531042086981) (lf 55531042086981)) (node (lf 7047258181) (lf 936823494652919816) (lf 7047258181) (lf 7047258181))) (node (node (lf 1220629) (lf 3309941) (lf 1220629) (lf 1220629)) (node (lf 8781505959783715651726) (lf 8855355973274968883224) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12249052440094493458500) (lf 927853678659469376) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 1925325) (lf 738678309348737038) (lf 1925325) (lf 1925325))) (node (node (lf 87971266199692) (lf 878304193461829676) (lf 87971266199692) (lf 87971266199692)) (node (lf 64324987412517) (lf 8855211866882985787432) (lf 64324987412517) (lf 64324987412517)) (node (lf 132505178595473) (lf 1004399483456716814) (lf 132505178595473) (lf 132505178595473)) (node (lf 64329148440629) (lf 1098968479770247204) (lf 64329148440629) (lf 64329148440629))))) (node (node (node (node (lf 1597579) (lf 2023607) (lf 10737909816) (lf 1597579)) (node (lf 8191210140627843072142) (lf 131954482479156) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 93696104730989123407855654) (lf 927833887450071080) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1990867) (lf 950352990869733412) (lf 1990867) (lf 1990867))) (node (node (lf 7379454317793767399558) (lf 3522847) (lf 7010555472807673069606) (lf 7379454317793767399558)) (node (lf 26940786647049) (lf 7379454313390888255504) (lf 26940786647049) (lf 26940786647049)) (node (lf 69823350956087) (lf 8855392013067104190508) (lf 69823350956087) (lf 69823350956087)) (node (lf 1728667) (lf 6493884492663606050824) (lf 1728667) (lf 1728667))) (node (node (lf 44531361898509) (lf 3359055) (lf 104457765879864) (lf 44531361898509)) (node (lf 1433647) (lf 7822176175558769311768) (lf 1433647) (lf 1433647)) (node (lf 13490512007) (lf 900819985864589366) (lf 13490512007) (lf 13490512007)) (node (lf 15638257863) (lf 6272559594774731063308) (lf 15638257863) (lf 15638257863))) (node (node (lf 10671546515) (lf 878296495001272336) (lf 10671546515) (lf 10671546515)) (node (lf 62126769446953) (lf 7600833264370896437278) (lf 62126769446953) (lf 62126769446953)) (node (lf 100949364644900102929432590) (lf 8265069196502723313736) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 69826438291535) (lf 8560145012202737745934) (lf 69826438291535) (lf 69826438291535)))) (node (node (node (lf 13221568645) (lf 16846315707) (lf 747687702123823140) (lf 13221568645)) (node (lf 29140078370853) (lf 102263037648954) (lf 29140078370853) (lf 29140078370853)) (node (lf 31339772813337) (lf 8855392010868080934952) (lf 31339772813337) (lf 31339772813337)) (node (lf 974919) (lf 1004399485067329574) (lf 974919) (lf 974919))) (node (node (lf 24740152582149) (lf 3244331) (lf 792726996932493354) (lf 24740152582149)) (node (lf 97318121808009) (lf 8264925050528321617936) (lf 97318121808009) (lf 97318121808009)) (node (lf 105015911309471) (lf 837765196658720814) (lf 105015911309471) (lf 105015911309471)) (node (lf 12986944728738600517712) (lf 6493992579054663139336) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 88520417992841) (lf 3391835) (lf 1071964470836232252) (lf 88520417992841)) (node (lf 34637770711055) (lf 7600842268271616311320) (lf 34637770711055) (lf 34637770711055)) (node (lf 99135754527527676485861384) (lf 1008906380545622070) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16175145191) (lf 8781388846397831544844) (lf 16175145191) (lf 16175145191))) (node (node (lf 88520954929289) (lf 79173293465616) (lf 88520954929289) (lf 88520954929289)) (node (lf 132503030833297) (lf 819741997895434270) (lf 132503030833297) (lf 132503030833297)) (node (lf 53331750412365) (lf 1080976069211586636) (lf 53331750412365) (lf 53331750412365)) (node (lf 1076488969238724782) (lf 6494019607249497178132) (lf 1076488969238724782) (lf 1076488969238724782)))) (node (node (node (lf 11208351879) (lf 3227907) (lf 7010555471708161441828) (lf 11208351879)) (node (lf 88858040197222780681601030) (lf 109964250038344) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 94905178124558541550665770) (lf 918828887084269612) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1630359) (lf 1098994318964588586) (lf 1630359) (lf 1630359))) (node (node (lf 17043571204107) (lf 3424567) (lf 8560145027595900534826) (lf 17043571204107)) (node (lf 90068884532267569981440010) (lf 927820693310537744) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 4362575921) (lf 1008906378532012084) (lf 4362575921) (lf 4362575921)) (node (lf 1925349) (lf 7674611221371986198536) (lf 1925349) (lf 1925349))) (node (node (lf 6493974569610265067656) (lf 3228009) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 105015105904807) (lf 900803493190172696) (lf 105015105904807) (lf 105015105904807)) (node (lf 1663051) (lf 927843786276061242) (lf 1663051) (lf 1663051)) (node (lf 1958123) (lf 8560081960708442816524) (lf 1958123) (lf 1958123))) (node (node (lf 1269907) (lf 900827138461597726) (lf 1269907) (lf 1269907)) (node (lf 133053390700723) (lf 8855355976573503766558) (lf 133053390700723) (lf 133053390700723)) (node (lf 53331750363153) (lf 1004417075240370184) (lf 53331750363153) (lf 53331750363153)) (node (lf 16175145169) (lf 855765297222090772) (lf 16175145169) (lf 16175145169)))) (node (node (node (lf 84122371432583) (lf 3457297) (lf 1098968476816965668) (lf 84122371432583)) (node (lf 1035927981531660455) (lf 6198790635077291409424) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 35738222026797) (lf 1008900880973955116) (lf 35738222026797) (lf 35738222026797)) (node (lf 1777865) (lf 5570527288) (lf 1777865) (lf 1777865))) (node (node (lf 113810124972175) (lf 3408193) (lf 1098975073886765104) (lf 113810124972175)) (node (lf 24741897609229) (lf 7822347307946563190800) (lf 24741897609229) (lf 24741897609229)) (node (lf 97926681115943859833552900) (lf 109959619084340) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 6778560549) (lf 936823494652952584) (lf 6778560549) (lf 6778560549))) (node (node (lf 10182836929063844724740) (lf 3187075) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 35737416622125) (lf 927825094578389016) (lf 35737416622125) (lf 35737416622125)) (node (lf 12249052440094493409292) (lf 112158642372672) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 16175112397) (lf 936836692953399310) (lf 16175112397) (lf 16175112397))) (node (node (lf 10738630796) (lf 900827139401121836) (lf 10738630796) (lf 10738630796)) (node (lf 64325524332597) (lf 7379481348182792060968) (lf 64325524332597) (lf 64325524332597)) (node (lf 132506252353741) (lf 1004417075643023374) (lf 132506252353741) (lf 132506252353741)) (node (lf 13724904574675183108148) (lf 1071947981517602854) (lf 13724904574675183108148) (lf 13724904574675183108148)))))) (node (node (node (node (node (lf 90119) (lf 2007269) (lf 936842191719497770) (lf 90119)) (node (lf 10551960982613777399822) (lf 107213927465004) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 64325524299813) (lf 92363272126504) (lf 64325524299813) (lf 64325524299813)) (node (lf 132505178546321) (lf 122605479067668) (lf 132505178546321) (lf 132505178546321))) (node (node (lf 84122371432581) (lf 3375385) (lf 1071946878650122276) (lf 84122371432581)) (node (lf 26940786663461) (lf 8264825971336519286800) (lf 26940786663461) (lf 26940786663461)) (node (lf 1423172670715281460) (lf 8265042159511796252716) (lf 1423172670715281460) (lf 1423172670715281460)) (node (lf 680011) (lf 116012436029496) (lf 680011) (lf 680011))) (node (node (lf 113810124955783) (lf 3195205) (lf 97860561862706) (lf 113810124955783)) (node (lf 33538124849165) (lf 8855391997673941401616) (lf 33538124849165) (lf 33538124849165)) (node (lf 117111747289221) (lf 1080977167783411764) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876165) (lf 8560145008904202862600) (lf 1876165) (lf 1876165))) (node (node (lf 14295441557) (lf 3408255) (lf 14295441557) (lf 14295441557)) (node (lf 62125695688745) (lf 1080947481909264408) (lf 62125695688745) (lf 62125695688745)) (node (lf 13758980237) (lf 1008922871206674496) (lf 13758980237) (lf 13758980237)) (node (lf 1876173) (lf 8560054940210190172174) (lf 1876173) (lf 1876173)))) (node (node (node (lf 1409359877) (lf 135256306680024) (lf 104464342564924) (lf 1409359877)) (node (lf 123705863954585) (lf 1008913531129298998) (lf 123705863954585) (lf 123705863954585)) (node (lf 135802505322675) (lf 7527172394363048755240) (lf 135802505322675) (lf 135802505322675)) (node (lf 102762089264516544363790356) (lf 122606552809508) (lf 102762089264516544363790356) (lf 102762089264516544363790356))) (node (node (lf 2885804043) (lf 3309861) (lf 936839987327336486) (lf 2885804043)) (node (lf 31339370061833) (lf 8855193839290336739344) (lf 31339370061833) (lf 31339370061833)) (node (lf 34638576148511) (lf 95661807009838) (lf 34638576148511) (lf 34638576148511)) (node (lf 6510321749) (lf 7674485120582419595272) (lf 6510321749) (lf 6510321749))) (node (node (lf 44531361882121) (lf 3375445) (lf 882809985133166648) (lf 44531361882121)) (node (lf 26941189316623) (lf 6862963498122637312024) (lf 26941189316623) (lf 26941189316623)) (node (lf 1646665) (lf 100064014368822) (lf 1646665) (lf 1646665)) (node (lf 16577781927) (lf 792721504743063564) (lf 16577781927) (lf 16577781927))) (node (node (lf 1253401) (lf 837748700024881168) (lf 1253401) (lf 1253401)) (node (lf 91882494582086001678942224) (lf 783713200071098398) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 114912858267791) (lf 8855446071655795523656) (lf 114912858267791) (lf 114912858267791)) (node (lf 132507192090831) (lf 87970862792724) (lf 132507192090831) (lf 132507192090831)))) (node (node (node (lf 13221666949) (lf 8523800687) (lf 765702100364902436) (lf 13221666949)) (node (lf 88255274414891845003001860) (lf 116561319460928) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 31339638497305) (lf 783720896652492844) (lf 31339638497305) (lf 31339638497305)) (node (lf 1827033) (lf 1004399485335765034) (lf 1827033) (lf 1827033))) (node (node (lf 11610988683) (lf 3178801) (lf 8781442906086034505770) (lf 11610988683)) (node (lf 1044931881915957412) (lf 1008885487811067920) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 105015844192414) (lf 1008901980485582894) (lf 105015844192414) (lf 105015844192414)) (node (lf 123709957996704) (lf 8560027915313891016712) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 114910844559503) (lf 3473761) (lf 7674728344649111994430) (lf 114910844559503)) (node (lf 91277957943850287122169870) (lf 1080947480969248792) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 128107132035269) (lf 954865381221597242) (lf 128107132035269) (lf 128107132035269)) (node (lf 128108608430249) (lf 765688906225369100) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 7969714099905612644488) (lf 107212584779800) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1080961229026295952) (lf 837756400565698590) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 44535523123217) (lf 1008922873220038740) (lf 44535523123217) (lf 44535523123217)) (node (lf 7584210993) (lf 7010555462912068419604) (lf 7584210993) (lf 7584210993)))) (node (node (node (lf 1122313) (lf 3318163) (lf 9002803831672416895012) (lf 1122313)) (node (lf 100617059377319) (lf 112163273293900) (lf 100617059377319) (lf 100617059377319)) (node (lf 138001528610995) (lf 819749694476828716) (lf 138001528610995) (lf 138001528610995)) (node (lf 5973385241) (lf 1004407182319927344) (lf 5973385241) (lf 5973385241))) (node (node (lf 43432789794827) (lf 3277113) (lf 8560090987698906873904) (lf 43432789794827)) (node (lf 129205167055019) (lf 7527172381168909221904) (lf 129205167055019) (lf 129205167055019)) (node (lf 1614019) (lf 102263037575220) (lf 1614019) (lf 1614019)) (node (lf 1892547) (lf 7231916385199915925512) (lf 1892547) (lf 1892547))) (node (node (lf 7674638256168252833928) (lf 3342703) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 131403384971407) (lf 1080947480969347096) (lf 131403384971407) (lf 131403384971407)) (node (lf 13758980235) (lf 1080966173606936634) (lf 13758980235) (lf 13758980235)) (node (lf 16040943819) (lf 936825693676208140) (lf 16040943819) (lf 16040943819))) (node (node (lf 12550660251) (lf 1080971123556745246) (lf 12550660251) (lf 12550660251)) (node (lf 31339638579237) (lf 1008893186406088734) (lf 31339638579237) (lf 31339638579237)) (node (lf 132505178595533) (lf 1004399483322499084) (lf 132505178595533) (lf 132505178595533)) (node (lf 7986913395) (lf 792723705108496420) (lf 7986913395) (lf 7986913395))))) (node (node (node (node (lf 1138821) (lf 2023543) (lf 855780696961564720) (lf 1138821)) (node (lf 105014166282395) (lf 107214061682734) (lf 105014166282395) (lf 105014166282395)) (node (lf 1499191) (lf 92367432876072) (lf 1499191) (lf 1499191)) (node (lf 8855378520966094717072) (lf 116009886548010) (lf 8855378520966094717072) (lf 8855378520966094717072))) (node (node (lf 110511187435657) (lf 3490073) (lf 8560226089090658467876) (lf 110511187435657)) (node (lf 31339370061863) (lf 711647910256951312) (lf 31339370061863) (lf 31339370061863)) (node (lf 1564735) (lf 8265060173910305767468) (lf 1564735) (lf 1564735)) (node (lf 1007643) (lf 116012436029500) (lf 1007643) (lf 1007643))) (node (node (lf 7600842263877932630150) (lf 3408201) (lf 1098976173398360114) (lf 7600842263877932630150)) (node (lf 11611234469) (lf 1080943083862753296) (lf 11611234469) (lf 11611234469)) (node (lf 8412670170696942895236) (lf 116556688949300) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15369543845) (lf 8560226073697495678984) (lf 15369543845) (lf 15369543845))) (node (node (lf 2080579607) (lf 3539327) (lf 2080579607) (lf 2080579607)) (node (lf 35737416605737) (lf 7527028273677414498334) (lf 35737416605737) (lf 35737416605737)) (node (lf 13758931085) (lf 123153758814272) (lf 13758931085) (lf 13758931085)) (node (lf 1957999) (lf 78069352562702) (lf 1957999) (lf 1957999)))) (node (node (node (lf 4630618117) (lf 16510681304) (lf 130852622024764) (lf 4630618117)) (node (lf 15100813457) (lf 900827140340645946) (lf 15100813457) (lf 15100813457)) (node (lf 1107989974220161190) (lf 8855337967672552390696) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 972894631594852500) (lf 1004407181514620964) (lf 972894631594852500) (lf 972894631594852500))) (node (node (lf 13624254603) (lf 3227943) (lf 936839987327369254) (lf 13624254603)) (node (lf 89464347826477860678565896) (lf 774698305040252944) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 69823216705567) (lf 95665967759406) (lf 69823216705567) (lf 69823216705567)) (node (lf 778319) (lf 765699906710355976) (lf 778319) (lf 778319))) (node (node (lf 10035389090457605750796) (lf 3539285) (lf 882809985133166652) (lf 10035389090457605750796)) (node (lf 61026184060943) (lf 7600833261072361553944) (lf 61026184060943) (lf 61026184060943)) (node (lf 44535120437257) (lf 7822338321638029361206) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129453998121) (lf 6272631652368769122316) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 10330573011789929414664) (lf 107212047908880) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 97318524526737) (lf 783713205037154334) (lf 97318524526737) (lf 97318524526737)) (node (lf 8781650092566125297862) (lf 8265069198701746569292) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507191861423) (lf 6272631656766815633428) (lf 132507191861423) (lf 132507191861423)))) (node (node (node (lf 1006706695) (lf 8523751489) (lf 7674611236765148987428) (lf 1006706695)) (node (lf 94569275629700) (lf 8456265792) (lf 94569275629700) (lf 94569275629700)) (node (lf 11511056563710483300376) (lf 7822203208151649861676) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 1728711) (lf 122606955495466) (lf 1728711) (lf 1728711))) (node (node (lf 13758505101) (lf 3195187) (lf 855777391849996330) (lf 13758505101)) (node (lf 1044931881915941000) (lf 8855256889685120040976) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 35738356260913) (lf 918829989951537198) (lf 35738356260913) (lf 35738356260913)) (node (lf 942181) (lf 7010510420318724866056) (lf 942181) (lf 942181))) (node (node (lf 97317584773261) (lf 3162467) (lf 97317584773261) (lf 97317584773261)) (node (lf 131403519221931) (lf 819738703521300504) (lf 131403519221931) (lf 131403519221931)) (node (lf 128107132035209) (lf 7600959380553625829434) (lf 128107132035209) (lf 128107132035209)) (node (lf 128108474212521) (lf 7674611223571009454092) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 972865490711117960) (lf 1008913529116033048) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 92484965266054652776169490) (lf 954849988058808350) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 53331750395977) (lf 950352988990685192) (lf 53331750395977) (lf 53331750395977)) (node (lf 13577312605488242360368) (lf 7010564470111323176980) (lf 13577312605488242360368) (lf 13577312605488242360368)))) (node (node (node (lf 40134926016521) (lf 3293449) (lf 8781451909986754379812) (lf 40134926016521)) (node (lf 127005875314855) (lf 113262784921678) (lf 127005875314855) (lf 127005875314855)) (node (lf 138001260109995) (lf 8264979109117012951084) (lf 138001260109995) (lf 138001260109995)) (node (lf 15101272277) (lf 1004417077924724784) (lf 15101272277) (lf 15101272277))) (node (node (lf 81605370723245044522893318) (lf 3178813) (lf 936845484885475376) (lf 81605370723245044522893318)) (node (lf 1053944578930204810) (lf 8855337954478412857360) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 46734412161093) (lf 116553870213172) (lf 46734412161093) (lf 46734412161093)) (node (lf 1089999768121016514) (lf 7674647250169005228040) (lf 1089999768121016514) (lf 1089999768121016514))) (node (node (lf 12013723795) (lf 3195253) (lf 12013723795) (lf 12013723795)) (node (lf 131404458745999) (lf 8855337958876459368472) (lf 131404458745999) (lf 131404458745999)) (node (lf 8634004080183119200394) (lf 1008916274136809536) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1974507) (lf 8560145011103226118156) (lf 1974507) (lf 1974507))) (node (node (lf 10805797005) (lf 1008913530189774888) (lf 10805797005) (lf 10805797005)) (node (lf 33538661834773) (lf 774711499179786280) (lf 33538661834773) (lf 33538661834773)) (node (lf 114912858284177) (lf 1004393985898496014) (lf 114912858284177) (lf 114912858284177)) (node (lf 16846315699) (lf 855774099891798052) (lf 16846315699) (lf 16846315699))))) (node (node (node (node (lf 1204359) (lf 13798732086116386390070) (lf 97867272781874) (lf 1204359)) (node (lf 8191075032088930599054) (lf 109964249595956) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 65425170178103) (lf 837761898123837480) (lf 65425170178103) (lf 65425170178103)) (node (lf 696403) (lf 14161281084) (lf 696403) (lf 696403))) (node (node (lf 7379382255801213173892) (lf 3440927) (lf 7010528451209908797478) (lf 7379382255801213173892)) (node (lf 57728185999399) (lf 6420223621556246741008) (lf 57728185999399) (lf 57728185999399)) (node (lf 69823350956091) (lf 8855364991469339918380) (lf 69823350956091) (lf 69823350956091)) (node (lf 1826971) (lf 1071979319612260414) (lf 1826971) (lf 1826971))) (node (node (lf 1187857) (lf 3375437) (lf 1098976173398392882) (lf 1187857)) (node (lf 11879686285) (lf 6346436649659320827928) (lf 11879686285) (lf 11879686285)) (node (lf 5302181895) (lf 837769590544482358) (lf 5302181895) (lf 5302181895)) (node (lf 7449927719) (lf 6493893502061884063756) (lf 7449927719) (lf 7449927719))) (node (node (lf 10671562903) (lf 684626312694005776) (lf 10671562903) (lf 10671562903)) (node (lf 62126769446957) (lf 774706001621647390) (lf 62126769446957) (lf 62126769446957)) (node (lf 100949364644900102929465414) (lf 8265060189303468556360) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 69826572574767) (lf 1044913185855340558) (lf 69826572574767) (lf 69826572574767)))) (node (node (node (lf 9463472261) (lf 2056435) (lf 1098992669026058320) (lf 9463472261)) (node (lf 352291) (lf 1008913531397734458) (lf 352291) (lf 352291)) (node (lf 9076653868811560468630) (lf 918826691416653864) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 974937) (lf 1044957720103157796) (lf 974937) (lf 974937))) (node (node (lf 11476885643) (lf 3522857) (lf 8560145025396877279270) (lf 11476885643)) (node (lf 97318121824393) (lf 774698309201002512) (lf 97318121824393) (lf 97318121824393)) (node (lf 69823216607263) (lf 837765192497971246) (lf 69823216607263) (lf 69823216607263)) (node (lf 1827023) (lf 936836692550746120) (lf 1827023) (lf 1827023))) (node (node (lf 88520417992845) (lf 3490135) (lf 1098982770468175932) (lf 88520417992845)) (node (lf 34637770743823) (lf 774702707247513624) (lf 34637770743823) (lf 34637770743823)) (node (lf 99135164195684672269221896) (lf 927841587252805686) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 13282128667113555558440) (lf 7010501415318493364236) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 10330573028832560971784) (lf 1008885487811190800) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 132503030849681) (lf 1080950779504132126) (lf 132503030849681) (lf 132503030849681)) (node (lf 8781650092016033906830) (lf 954875279644983372) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8855513644349823500462) (lf 738671706776043540) (lf 8855513644349823500462) (lf 8855513644349823500462)))) (node (node (node (lf 10134560903) (lf 3187075) (lf 6567833613938326896676) (lf 10134560903)) (node (lf 125355869642884) (lf 954873085252239432) (lf 125355869642884) (lf 125355869642884)) (node (lf 33539064487979) (lf 819749693805723692) (lf 33539064487979) (lf 33539064487979)) (node (lf 2023647) (lf 1004417077522071594) (lf 2023647) (lf 2023647))) (node (node (lf 13758734477) (lf 3506485) (lf 1071950177185005610) (lf 13758734477)) (node (lf 90068884532267570048622626) (lf 837748703984304144) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 4362592305) (lf 1008901982499110958) (lf 4362592305) (lf 4362592305)) (node (lf 942187) (lf 765686707470549000) (lf 942187) (lf 942187))) (node (node (lf 114909770817673) (lf 3309923) (lf 114909770817673) (lf 114909770817673)) (node (lf 105015240155279) (lf 7822257240352062128152) (lf 105015240155279) (lf 105015240155279)) (node (lf 8560262138234951729288) (lf 918836587021303866) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 8855486620552901755048) (lf 7010555458514021908492) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 3959676955) (lf 107212987334686) (lf 3959676955) (lf 3959676955)) (node (lf 102816619585683) (lf 8855337962174994251806) (lf 102816619585683) (lf 102816619585683)) (node (lf 53331750395921) (lf 116007604027400) (lf 53331750395921) (lf 53331750395921)) (node (lf 132507192074449) (lf 855765297222058004) (lf 132507192074449) (lf 132507192074449)))) (node (node (node (lf 79791760605869319544422404) (lf 3293455) (lf 936838887815708708) (lf 79791760605869319544422404)) (node (lf 127005338427527) (lf 1080987068958376032) (lf 127005338427527) (lf 127005338427527)) (node (lf 1126004372998013082) (lf 918828887084367916) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 15101272265) (lf 122607492333618) (lf 15101272265) (lf 15101272265))) (node (node (lf 87420906365063) (lf 3244351) (lf 936845484885508144) (lf 87420906365063)) (node (lf 33538393350187) (lf 8265060158517142978576) (lf 33538393350187) (lf 33538393350187)) (node (lf 46734412128261) (lf 927851479636181044) (lf 46734412128261) (lf 46734412128261)) (node (lf 7047258149) (lf 1044909887320424456) (lf 7047258149) (lf 7047258149))) (node (node (lf 46730922074131) (lf 3252619) (lf 46730922074131) (lf 46730922074131)) (node (lf 8781505959783715618958) (lf 918817895323631640) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 100344237589254090412032012) (lf 954875276826345536) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1925293) (lf 747685508603494414) (lf 1925293) (lf 1925293))) (node (node (lf 10738679956) (lf 94562295316515) (lf 10738679956) (lf 10738679956)) (node (lf 64324987412501) (lf 774711503340535848) (lf 64324987412501) (lf 64324987412501)) (node (lf 123709085556937) (lf 116008006680590) (lf 123709085556937) (lf 123709085556937)) (node (lf 64328208916533) (lf 765703206855852070) (lf 64328208916533) (lf 64328208916533))))) (node (node (node (node (lf 1597587) (lf 16577880247) (lf 104464342564920) (lf 1597587)) (node (lf 8191210140077751713934) (lf 13087260724) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 93696104730989123407855638) (lf 954855485616947240) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1728659) (lf 1004396186398179364) (lf 1728659) (lf 1728659))) (node (node (lf 7379454317793767399556) (lf 3178789) (lf 7674638259462424887334) (lf 7379454317793767399556)) (node (lf 57727649128485) (lf 7527028265980833103888) (lf 57727649128485) (lf 57727649128485)) (node (lf 35738356146207) (lf 954857687458938924) (lf 35738356146207) (lf 35738356146207)) (node (lf 2056395) (lf 630578718649188360) (lf 2056395) (lf 2056395))) (node (node (lf 26939175854089) (lf 3408207) (lf 114354578489400) (lf 26939175854089)) (node (lf 26941189349415) (lf 8855193843688383250456) (lf 26941189349415) (lf 26941189349415)) (node (lf 15503843527) (lf 918834384642506806) (lf 15503843527) (lf 15503843527)) (node (lf 15638257831) (lf 6493920523659648335884) (lf 15638257831) (lf 15638257831))) (node (node (lf 12282159251) (lf 878297594512916496) (lf 12282159251) (lf 12282159251)) (node (lf 62125695639569) (lf 7822194193255813709854) (lf 62125695639569) (lf 62125695639569)) (node (lf 100949364644899552838074382) (lf 8855365006862502707272) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 69826438094895) (lf 8781505941087655018510) (lf 69826438094895) (lf 69826438094895)))) (node (node (node (lf 10000375941) (lf 16846250171) (lf 7010510435711887654948) (lf 10000375941)) (node (lf 55528894308389) (lf 107214866989114) (lf 55528894308389) (lf 55528894308389)) (node (lf 35737953558553) (lf 954855488435683368) (lf 35737953558553) (lf 35737953558553)) (node (lf 581655) (lf 122606687027238) (lf 581655) (lf 581655))) (node (node (lf 42334217707533) (lf 3260715) (lf 7010555475006696325162) (lf 42334217707533)) (node (lf 128104984289445) (lf 8855220860888101011472) (lf 128104984289445) (lf 128104984289445)) (node (lf 105015911243935) (lf 900815587818078254) (lf 105015911243935) (lf 105015911243935)) (node (lf 123709622460577) (lf 738665109437841416) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 97316511015049) (lf 3318163) (lf 1044949469739221052) (lf 97316511015049)) (node (lf 61027123585063) (lf 783709906502271000) (lf 61027123585063) (lf 61027123585063)) (node (lf 128106595147973) (lf 1080963974583681078) (lf 128106595147973) (lf 128106595147973)) (node (lf 132506789404873) (lf 9002749775282748817420) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 88520954912905) (lf 107212048416784) (lf 88520954912905) (lf 88520954912905)) (node (lf 132503030800529) (lf 8855256897381701435422) (lf 132503030800529) (lf 132503030800529)) (node (lf 62127843434573) (lf 954876379156611150) (lf 62127843434573) (lf 62127843434573)) (node (lf 1974385) (lf 7010528441314304147476) (lf 1974385) (lf 1974385)))) (node (node (node (lf 13355835527) (lf 3252619) (lf 7231916400593078714404) (lf 13355835527)) (node (lf 88859811120685952419553314) (lf 927853686511222860) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 94905178124558541550665754) (lf 927836086473228332) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 2023575) (lf 122607358115888) (lf 2023575) (lf 2023575))) (node (node (lf 17043571204103) (lf 3506487) (lf 801737494453698608) (lf 17043571204103)) (node (lf 102816082665643) (lf 954842291477413904) (lf 102816082665643) (lf 102816082665643)) (node (lf 4362543153) (lf 1080963973643681844) (lf 4362543153) (lf 4362543153)) (node (lf 1990885) (lf 8781415865796572561416) (lf 1990885) (lf 1990885))) (node (node (lf 7674566190327676371080) (lf 3309929) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 96218744414351) (lf 918817891968090136) (lf 96218744414351) (lf 96218744414351)) (node (lf 5302231115) (lf 8855392020763685584954) (lf 5302231115) (lf 5302231115)) (node (lf 2056427) (lf 9002803818478277361676) (lf 2056427) (lf 2056427))) (node (node (lf 1269899) (lf 918841536971112478) (lf 1269899) (lf 1269899)) (node (lf 133053122240658) (lf 918821193858514974) (lf 133053122240658) (lf 133053122240658)) (node (lf 62127843385361) (lf 950349690724188172) (lf 62127843385361) (lf 62127843385361)) (node (lf 16175145137) (lf 936830091722719252) (lf 16175145137) (lf 16175145137)))) (node (node (node (lf 92918464454791) (lf 3522833) (lf 855774093315112996) (lf 92918464454791)) (node (lf 1035923583082487942) (lf 6346364587667236257808) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 33539064504365) (lf 1080958476085624876) (lf 33539064504365) (lf 33539064504365)) (node (lf 14564270233) (lf 14160461880) (lf 14564270233) (lf 14564270233))) (node (node (lf 113811198713999) (lf 3440961) (lf 7674701315354766327856) (lf 113811198713999)) (node (lf 33538124898317) (lf 8265069165716397735952) (lf 33538124898317) (lf 33538124898317)) (node (lf 117111747322053) (lf 1008918473160097844) (lf 117111747322053) (lf 117111747322053)) (node (lf 1908965) (lf 1044909887320457224) (lf 1908965) (lf 1908965))) (node (node (lf 10182981059645083369476) (lf 3219847) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 26941189365777) (lf 8855392002071987912728) (lf 26941189365777) (lf 26941189365777)) (node (lf 14027432139) (lf 954876376337989696) (lf 14027432139) (lf 14027432139)) (node (lf 16175112365) (lf 1071944681774759950) (lf 16175112365) (lf 16175112365))) (node (node (lf 1302559) (lf 918841537910636588) (lf 1302559) (lf 1302559)) (node (lf 31339638464533) (lf 8264925063722461151272) (lf 31339638464533) (lf 31339638464533)) (node (lf 123709085556881) (lf 1071972719321268238) (lf 123709085556881) (lf 123709085556881)) (node (lf 1675403389523623988) (lf 792727003643379754) (lf 1675403389523623988) (lf 1675403389523623988)))))))
set_option maxRecDepth 524288 in
private def p33455 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xfec1fe8eab1e2605b48e587ed05c20b8c231846f08da09e28facef504723bbc11b8edd23ea3aac02282570e1a47f290ec2371dba486e384830f04a1486617991c8a42f01243878254a42b217c4575213801e4752908c3e907d63aac9068f1289131224777920f9dea0f9477e520d808a482e3868256a3db16b43524489a3da3aac02291d51dea47b4755848922a21fb48fed1fd1e2512261878edd05e6121c8fd91ef1172215c47784891df948263af92078ec21a92244c48709123ba28f7c48723de3ba2902c8c9074a1efc3e18f1124071d743da51fb9dba47ec7745201a3da3aac0b691cb1e2647fe77a91fd87fa3bf28fdd1a30642108c78251f9915625f44634279a2a205b40228ddb1bba09e48fbc4eb0d4909e6377802104f21bbc0108821034a10d28fad1f70e1a47d28fbc257001e00448fb83e10dd20bba8fbc257008205d423681faa3eb3c4c2018ef4a3e71c343f6825700220f7a244c4dd091147be8f791f186323a8a8f6d1ed1de947be05282f905a947663ae8f10890f3bd48ec8eab090e47b61fd8efca3d322b48eec97f1175121e24391bf85621fea47bc34905d51fee18a91c8890f121c77e433d86620cf476e44878ff63c142438f130e1a0c5447b845108a646fc77748f7862a3b443fd8f0523ba3b7419e8ef5099a105411a91e923ca0d3c1a68f111d4e1c5c0298265115e217c47b91eb909212e28f4c315090e3c4c386800f04ad218e43188d2a3cb1d8c17651bd83c211d219ec31d067e0cf48de51dd862a3bd43fd8f05099a3b442438f130e1a08d419884551212476e05282ff12db120c16a91df11dd1fee77e87fb062a376c6ee896d1dba1d8c1a582eb05da11a423591ac92db121c789870d062a0bfc484cea31107010412b47fba3660c5462c44879da2476475583151106121c78782bf0e0647141298f0b004601043118ea30fbe477227ec35723b5121e77a86f323b23aac14b871512da1cdc29391e50ffe25cc431890912e2217c47887330ff63bbc3f9848709f9479e27380490e1e143227ec3150f7e1c243c6875d0f823c42243d1d91d5615c42438f0b09ca00cc27e4487862a121c3f78842a3cb18843118f0b12df139c024870f0a1d25b618a86f323b23aac4ad885b12de25b43ff44879dfa103c2c78ea32366121c246845105fe0f8c76e801b23c71d8c1774883a3b23aac18a888312db188c4b648839da20c54441896d9e162216024870f04ad220e44282bf1e1e1c543798285046a4764755803312da1efc399895912b6215c42d88ab1106156c004817e92db221415f8f0f0e2a0c54142823512da215c455825f0ab60c740298ea723b7476c75b496d8de625b43ff4885a3b23aac18a8ef5238a3c2c37c862323c63c3c8f287fe90cf219c44251e5852e1c5411a896d12de215c42d88ab12b6097c399831d0f7e0f0a8f1c31523c31c0c12851df92fa22e28eecefd0df213948d987ff12e225cc42f886311e2242424684fd05fe15c476e87630f191fee11a91d91d560c5477a81690fd2104c1e988cd10ae25b48ee91c51e161be431187faa3bb0c5477a8413046a1fa48ec8eab02d20f4c467885b115a233442b8959050a0afc78786f30e2a156c399825f00a63adc3df831d1d4e476e0a183c4a3b30c548ebc04523ab1c2412b51d3915a25fc46751d1829e3ada8e7c64d086947368c481fa90e724fc43951cb8fda0f828e4c70904a1471e1a582e8a38b01243878252a3871db405c82eea3831c348dfc7ed07c2004412b495390be254c36c51bd9d4e3c44059876905d91b0e33786c2a37708dc029833304c146e643c91b7930a224a089c1e1107611da088c111002a044a8d7cec51dfa10147554f09a296134489f4ae995d246bc78485d10b762c02574d1b71e122bbc2df8ae8a36f46dc6cc85c11b3d46de2ec85cd1b2546d68da912909a2447a8dac4d509b644c28d9cefd09b63bd28d8c1dd03c20f828d7c5df0ba6171c6d84f0995e62be42e28ae69ddb014438a82609dbf3b7c7848ee506723bb2784c32506423c2276fced51dbe0cb476c51ad81721a928d5c6470c8a02c405a86a4a35302cc8d3c76305e1469631f81b2922725ac48951a39da23ba418f8edc81ef03dc8cb51a18d6a18643378660a33f0a4c1438ec6a33b1ad48cdc6790d89466635a85e50ac616c28cbc1db042d152e35b91768a7f152c29f8660a32b39ac7348660a327118c1f186e905e1464623c918f907e20f4377518da2d2087c0f280208ab71c5413145558ab619242aa476789ce18ac38585108ecb1d9c3b286a4a31715a435287650b6d46260ee81df0041461e33f81cca30b250c39dc98112511ce639d86cb0e71460e2af8576a30315ac2db517f8cee1ad42f586c0a2fb1adc28c85630bc616c28bdc83b22f30b7c23b51778a3216d28bac6b50bee1b028b9cec91dc20a5c77547bb8ed20bc23dcc7bb0dc61ee28b8c1b522df224c4c28886a2db1a040e6516b9136252c4c641cf85d20bb40f0876b0eda1a920e2c1cf0c9a0712239c0b705dd11c623986a308e145a60ce81e3043d459e1b68282a2cb1b8c36d80cf019a1e328b1c7750f0e1bba8b0c7770f121bba8afc1e70431457621c8491079a107a8adc49b22ad45660ed8218a2af064c10240ab815602bc3525155808a095a8a9c2370672115416b515182da0f7a8a7c2330489) (ReplayFast.packedGroup 6 0x6c14186e507c53aae18e8eab0506005c02e83e31d4e1ba419191ae9d570c74371872505e23c441928edc8a231c141268ec5004600d4018802d1e163aac75184e70c5614428ffc2330df6101c12151fb914625dc4788482a3e308cc17a82d4a35f0bc476e4857814a09347628f050466215c16a84551df9217e774829b1de9216e00b83da90af227c1268ec5005a08cc45e885f11a2215c768885b23de090242dc8bd10be234442b8ed11176216c456889f049a3b140168f05049a3b1411991ff1e2647c48a786cb04be103c20c8eef0fda45448d751f1849a3b148f7c2891de9215e44f824d1d8a00b478288571e1e1c7c8f78eef0a7e47ec8a791f1241e0a143f687830dfe1d5c412855309d245828f8c71f049a3b148f8920f9e26100477a52058fa21d5a8fdc24d1d8a1bec37e8f131e1647c63f684e722c114fe38f824d1d8a08cc6ed8ddd0492090437886fb0dfa0a147898f0b0fda139c37787730eae208c29f842900c20a028f7c89f049a3b14016823308b2483c12486cf12130f44477c4111de923361f68efc90af227c1268ec5005a1bdc8a782a31de91d9e031828089131ca43304487808e1d9a236c7ed22a109362438ee909120a14484922f1dba08dc91b82b51dea3c3c924824d1dfa13642368f0508aa47bc45c88bb10ae216c46383a507461f0c788872506323a8c08d8ea706da4812236d24923e2121c7748489246e3bd477e84d9049a0ad4787922f1dba242414280a5248a09349249237245e3b7411b8909248247bc16c8eef08a21d6c21183db07ba3c4400b86e506d60a0a126d22f1dba121c92391fb1dde11b49298487245e491c8fd8eef1dba103c11b8909049a48ec36b83d1119a215c4778efca477494c91792491dba08dc484824d06323bf475180a524760b6a929c4871dd2137c77a48299052192c41852459172215c4639244a493492477e524d919625764bb895ca48f48dc9178edd090e491c774524b83d607a40105249890e3ba477a84d91212093462c5247864a0c8c7888ea722cf1c9402e9166a48b1f2c1d2523789120a1477a8ed1246e3c1420a824d090e3ba4269922f1dba08dc8d1924504be491c45552378912121c1668703245e468c484824d2492492c623825706de010491b524b9e22121c774922f23463bd4244924b12120a1476e8ed1248a1d6c9288857118e4932928c237115622e4130924f800e0b62925c48709be3ba2924d2451dea48bc24391a31da23b7411b890909120a1477492491e221d6c9258261000e0b6445c8857118e49449178f110912121c8d18909050a3ba4926c7c70749492e9178edd1e221d6c11b8909115a216c45d924ca493121c77a824d1dd2492c75383191dfa3a8c0b084d902362b02438c97f10e149162438ef5245e468c77486d3248a493c45c8857118e4924928c4d91df9493e9178edd046e2424926d24d05b1492677a8ed1249210547828489248a1c5c788922f090e468c4848285049a3ba41d1924f1d4e046c8f8524f86de329a924d245245e3b74924924d814a47c2924c4891da21c5c78886d31dea48bc24391a31dba08dc4848285049a3ba416c88b91176215c42d88e3115a09740298ea724964924782524ba45e121c8d1824d1dd20dbc26f8ca6a493134c22652459da21c5c78886d30912121c77a922f23463b7411b8909050a0934774924500823a8c91b8c47014a0dbc16c8f051172134c20a924790ae238c22652458912121c166870304ad490e788836f1d4d49069178edd046e11b48f7523f907611e291ec75b1e2148ee45c923990ae23be4778482a46b1ba43da485590aa002a918c32d074948be1878ef509120a142438ee9246a48bc15a87031da2095c020923706c63c1426991db1156215c3b188ef246224241268451090a3bf291bcea3121209342438ee91d4e058408d8aaca45f48d41878909091209342438ee91e1e0b341b08f110f8648ba91ac30f23ca48ce1879212a4530c748ed80531e0a48a4130485990b2002a918c00f05dd48be3f28c62a45b084c75b522b846a0c7412f82610832014c78283631d4d242638482f3090e3ba477e8305121148a638b83651e21476e18e8235082a097c12e871700a63c441b38ea692eb139c288c58f0a2122462c186a4891348642448ef490d325f44664867836a1ff6434889082ff1ff40bf886712e91ffe38482548da30dac78244899dfa476c78984871dd213649118ea30ffe1b3436886f91e1647141878edd0912029416c88b910ae23bc77e824d09191ffe38487ff04a925c627385108fff121c7748efd09b2476c789824d009201147858eab0c461234478885f12e21ffa913c7190ead48964b28972a447010418c824ea3b7476c18791f4a443017413f521f92fe232290ecf111d4e02cc3dd52118e3e3c3a8fac70d04a1476e38682511dba1c3477e91db08a2115c77791cb00220952244cedd090e3ba48d183230912017475351db86323a8c77e8edd046e1c3412684871dd20954006848909ba476a244cedd090e3ba418e91a3064a09fc3928f10849b0934244845123ea3bd49088eef23823c4c2018eab008a05b412b86df07c147d677a91f51dde093424484511dfa0fec1fe8eab1e2647f60b691caa3eb093418784891dba11b622b8efc84f325f4455424d846e08e476e8eef243a3bd48fa824d1dfa)) (q (ReplayFast.packedGroup 6 0x3be19e80ef23fe3bf2077c00300460cf42378edd01de3bf2237c0ad238d03be472833d240214fc44f897d1172008c077846786b248f423340ef91ca0cf4900853f113e25f4011846f02721edc788875b24a23b44211805d01dd1ede09c80030faa0f12237c8e5067a480429f889f12fa22e40118003049a3b141198ddd1d4e029c9238ed1084649dc16d8f110e4a1f5414187b7002e018c1f185b10dbe161c3c64467849a3b14119831d06ae0b640538ea688cb1c9442d433d8046118c76e824d1d8a3bf417d84511dea0fe4472853f113e25f445c925b08ca119c00182331bb6377492c833d05aa0284053846f1d4d23960118ef5049a3b1414482a31da221d4787433d9bba376c011846708ca49642318edd00060c7419e801501523a9c19d83331e223b44392842305050cf618e846f1d4e0cec8ec833c88df04e493480d8867b0cec78887d524e21e3219bc0ad05d9008e19b833d24c23a8c1268ec51bb637740f08efd05f63b74237925923a20cf49308ea300063bd41268ec5046602b477e80d907f2008c0218f0b0ec61bf4176834924e63b44455828924dd238e18e834924da3b72226cef5049a4a2c76244298a7e3bf219ecf0500063bd41268ec51dfa0fe42668c58866f3c140018ef5049a37749008337050a0cf41658efd099a47fc29f889f12fa22ac63689fb08aa3b7493988f705d2312c9078015001e02cc2558429231a2e5a19ec2852402000c77a824d1d8a0ae47688415067a238c26a844c866f239478280031dea0934762823317da0a2415191531da23c3c76e84c31d4e0cdc0538efd099a47fc22a8b2705aa312422088bb06aa25fc78888f523d52fb6782800323e23b7477e91ff08aa2fb28f8d2412402000c5f5515380063bd41268ec505120a8c7688f0f0e3e454a4b6c05d0505239677e91ff1dea3c142669201000631b422a8edd23e20a1429f889f114225f44bf88ab11ca25b28f8cef5099a000c8ff8c6d08aa3b741268ec517de47c414482eb1da21b8c8a951ff849a494c76251f1899a09347628bef18da0a2422a8ed106923b72471c23311c6239c4be89651156229412f825d0d960004123515386920ba400a827e92db069c9008f0500063bd46ee927305d20bac00a800f0036007405986e90ed20f8c7538f11081e066c1a1844b231a312424a8b9490eb108c38f82b906a209f242bc75b24a112367888ea705b71d6c19d80a705b103be16d82828007000c76880ef09863c3c02e8353091a0c2c76e82f31dea09347628efd07f2215c1dc82db0506103c2118f05099a4a1216dc05d10ae123477a824d1d8a0fe429f889f12fa22e4372826f0e4a3c443ad91531e0a0b6c00d922c85b70934762823307c6114416d80a12459215e2468ef5049a3b141fc853f113e25f445c827f04f61c9421191f089870d4c38f82b92441123677a824d1d8a0a14151921104fd03be0018ed106163b7475380ef066e0cec7828f110e4a49ec1428efd05e63bd41268ec507f214fc451897711e2136c24640ef86163b7405380031da249e41798ef5049a3b141198efd07f225b442b8351084614fc44f897d117221d416c82d50eb6114478887d50e4a1edc1418593009a03bc0ff84c28a7f093476282330a7d215e179824d1d8a08cc782845505aa22e44be8857250125b677a824d1d8a3bf41fc80031da20c2c76e82f304660a141518f0f0e3e49ec78284cd08aa25b2001c30b1dba0bcc77a824d1d8a0a248ff80031d4e4a2c923c053066608cc92382610d961b4c121926724fd491e11988ab115a25f44bf889f1176090c366927ea3ff0934762828905e608cc78284151dfa0fe4923897d113e14fe8ff82410a223c4a001cef5049a3b14144928906163b740018f1106ae49e41798ef5049a3b1477e91b307f24a1478787d9250d000e77a824d1d8a0a2417982330eb60cd438b925104be25f4456889f12fe22ec16c80030a7e4a2e1fc8efca513103c1ab8eb70426132a479c96511e54a1e38c87b4a50b08cc37b824325071134450897f11c949e693c9281862e3a8a93fc0a706660b62928c3350e2e494293ed1b3090949ee1a8842304f949de3ac824d1d8a08cc16d82d908aa0c7493b8f04a4f31d641858edd05e63bd41268ec5046600b4052875d1dfa3c441fc853f113e25f445c82db05b2454c228831d066a3c1476892778846483a29fc2f31dea093476282330492090437b82891e1e14fc7685275903a19f43aa882ca327108c1f191930dca00541415273849a3b141a4834b1da23c1414491daa4bf02cc92f52718e0a210a937c97d113e091a923c8ab1172491a936c24d1d8a0bec119915305aa3c44053835b1d4d49ae3698264a4d30034916d22d0215499e8ef889ea4cb1fb41ef52638fde0f7a485c93f121549861268ec5060e3bf292fc34d05d9497613c889ea4b709347628233063a0d6491e82d6a4b3161c35252578a36156292ac28d1da116162c286a4a4833bf41268ec5060e49047515253860e0bec7518edd248302b43b19240a493014c13252478662115416b82d50da6001c13252458e361bba920c30905dd48ee28e8020a46f139431184faa45f005c1ef485b90b60a0a907c6e30dd20a0c00b83e28da3029c36851f19e223c148a9c75b22a51b461268ec5060208cc16c91f10eb611543688f109d570c7475591af802a) (ReplayFast.packedGroup 6 0x3bbc0778f130fd2093476283f500463c1418e8233047e3b740038ed106a6119475380a705ba22f44bb88d11211001e11f8edd00063bbc0778f130fd2093476283f500463c1418e823308320f444698965116222fc16b8ea706b63c443ad8717000d0b5e053805324d60b7211fc0031dde03bc78987e9049a3b141fa80231e0a0c74119834d06920d3c7538ed11e221064029871707a2474c13240ef80463c1418e80031dde0934762823306d603bc37886cb0dfa1bdc7858f0f0fbe08fc1a6834906161d8c7538ed10f1a1064029858f04ca3a8c77e88ab060e114c1f684d1247108fe1b580ef00463c1418e80031dde09347628edd08b20b5c75383531da2123420c88bd12ee08fa246c0231e0a000c7778459063a123211fc6cf0d9608cc45788d104be08fc1e842d780463c140018eef1dba116425c8f11049a3b141b5831d0466029c16e88bd117625dc4bf8ef5115e23d442482d689730dac07786cb00463c1418e80031dde09347628233069e0d541ad8edd1da23a9c22c841900a6029c13291e905b90dae0118f05063a000c777824d1d8a08cc36984651da210641b58f11069e0d6c76e8ea708b2014c13288ad12fe22ec246d26d1df90dae0018eef00463c141b584531df90dae18e824d1d8a08cc2328ed10da6000c77780231e0a10643ad8edd069a3a9c0298265115a25fc46786d706d511961a48355247a3b72077c0231e0a000c77780ef11de008c782831d00063bbc1268ec504661194788834f06aa0d6c76e8ed11d4e116402980a705ba22f44bb88af23de0972232c6d500463c1418e80031dde093476282330e2e3b441a483531dba3a9c22c80a705ba22f44bb88d106d723341e842d780463c1418e80031dde104493984d51dba116425c40ef8a220b5c7878efd00463c140018eef049a3b1411983ed01de0bec76e834d06923a9c768805308320a342ad925d048d0b5e28880231e0a0c740018eef049a3b1411987df1dfa0fb407782fb060e3b74751834d06923a9c768805308320994455897d113e0bcc12391d1050a0f22077c0031dde093476283ed00463c14229831d0466092444f897d115622e416b88e31dba3b441a6841924923a9a003c265000e0b72011c023049a3b14077835123de3b42077c023049a217c762402380063bbc1268ec5046603bc768835106ba0dac1b48ee91dba3c4475382f505b622f44bb88a3004503be77e80ef1dba000c777824d1d8a0fb417d80ef1dba09347628429248e227c753897d06de215c78840ef80063bbc1268ec506960d947748f110e2e48ac455897d113e1b440018eef049a3b14011c8cd0851000e1268ec504663bd40018ee90536008c90088e508ca227c4be88ab01de3b44246853f1e0a1b3476e836324523a9a366c53f1e0a12340778ed1004648044728465113e25f477a824d1d8a000c774829b10ae491c921453f891a0c740778ed1004648044728465113e25f445c88ab1dea093476280031dd20a6c119841523b6097c12e8edd0da6493a246cef5049a3b140018ee9053603bc162848d2346008c9008bf8891b123429f8ea6891b03bc768802324022394232889f12fa22ac77a824d1d8a000c774829b04660c9c92380531dba098438b8f110f7602b475184df10e903be011920111ca1194452896512e6227c4be88b900063ba41268ec5046603bc78284231d56123490791af12da0bc47538edd014e0b6c16c8f110d9a1b5c3928283002e0f8c3f687f91e2512360778f05004648044728465113e25f445c824d1d8a08cc1ae836b06d2123476e496d80ba119c167827a91cb000c774824d1d8a1b461808efc81df3bd40018ee909a6008c077831d0da23b741af8ea710ea216c75148758046480477a824d1d8a000c774829b10e9216e3b180ad06220bba368c0ef063a3bd40018ee909a6008c900824d1d8a0a6c17a8465113e22844be897f117223241d2885b06da3a9c3688efc90b7239477440ef9dea000c77484d3004648041268ec5053603bc76e82f506421194450897f11920e9442d88e58f8e3c4242dc72500063ba40778edd06423bd4269824d1d8a0bd414d802324021194450897f11920e943df920281df3bd40018ee909a6008c900824d1d8a0a6c077853f1d4e216c0568ea310eb0c0c08d846509fa0e8a42dc023234d14fe01191a889fb487c45040ef8046000c774832d06564872011cef5049a3b140018ee908a2008c78284d31dfa0fe418091fb01dd119e38f896c88cb3bd41268ec500063ba414d842881df3bd41268ec500063ba414d83f90a7d008e22884631dea09347628efd07f2000c7748edd05ea136414d91fb0a7d000e77a824d1d8a4a2c1268ec501de3a8c01688e50466000c22892610482228c4bb88f124fa3bf2001cefd23fe239429f889f12fa22844bf895b1156216c76e88751e22119c3ec824d1d8a119476892471d4e008c00184fc88cf119477e91ff11ca46cc001824d05962fba232cefd23fe239429f889f12fa22844bf895b1156216c76e88751e22008c45c84670846119243ac0231172119c472824d1d8a08cc3ad925105b63b44753842310ea01741418f0f0e221bdc47bc7c10e65216e472802300060934762823306960ba4175801b01661ba43b483e323263a9c788840f1da20d04029825c8f6f1c943da446f816e1a9219ec76305d5))) (q (q (ReplayFast.packedGroup 6 0x45a2445c22b0196031420cc0210f7606540e341b7836e1062362c6b5045e3c2a0dbc6b516521b3433c88ef0d8a1b0455782250b7201ac5cb86b3036e403c75185f118ea31dc63c866d0a2a157c0718599123a26144868879110e14ec09882a9111506de59486cd254a1b3435a867911de2abc63f839f165201ac1e486c10d8a08945cb818f036e1acc2dc91750bd631dc63c855f01c604c443c898511262474104859b10923202445c225254606d2418c72d105118b60ba81f48c4f033c0fc441996521b3431392a518fa4a2c59486cd155e01ac4fd883118ea177420c881d1036206463381910c621a9c63d88091bb910664188c750cd61ab43168631083218fc4a2897b1222222c29d81ad0e5a20bc339929f18f518b64fd86a718f619cc31648318cd619f43a8882f106220746338191036a22244c08c5912522342945d28b18fd4aa60d184c1043f1ae410f462798fa1b3431392a5888e3162313c9fb251631fc9528c7500e2189c953cc7b0ce618b4404881b103237766ee88288c4f4a9463a929f0c4d4a964fd867d0ea2181c41788310cb6206c40c85510e16376a951c18f172d4a8628d8660a53f05ec62c529d8d7203dc0628135004206748cb529b819e07d294cc9fb02ea06240c181b1031a063c5cb86b9044603dc942529784061a342cc52958a3217bc2ac52938072026c948c01703152fb60c886318cd61ab40da8bed083118b630c88090c6218b441381890e024a3e3c0850c8c4f1a9c30b866b035a22244c089290c4e13bc90e524982ea05ec924528d8ede12e2945c84d19014a2633e8751104d234633587f3101231ec30b86a711a14a160788020a50700dc04a51ef8c3220348f75281819606240fa527d83ee07e40c4818324f7031401052798d6e146433052778806102c83940f18d7203c2939c5430cc13a8e35a8ea2a4df1c0c3ab526d8d66063c102526b8b8648f2934c839106e1bba933c85110a63292930c97b1221496e37784b91032209a929c4e1240206d2928c77b1bb545de3d79176a49f207441752498c6231ea114c6b504523c2a923d205121945de35c810922ed490e30b8626a48318b44b985010f1948f628a853aa47319cc318522d873e04c2915d15719012196005893f10c948a60c781b0a43f01ac0da51578d6612d48ab521d8f0231da496c94b125921fe481887ea4232fac43d5205930a24728a9c39d07362ad20dbc6cd013a3b84035806f165506b60db8639035910862598420844f1ad41139152a4032fac47f46318c3218c24b9c61912e525a64b58968a3ff193432f882aa3f7206c39e8826a3e30a2c77051ef8a0218b28edd1db105518c64048630a3d7213c6505173a1420ab48b951db8ef61dbc5c4442184b610828ecc5ed0a9523164b588c4a3a71ae40d181e7043d10be2b186a4885b10b432f842ea3a3063c361485f8d72217a8e3c08f230d46ce8c481f4a34f021c03e8020a347075c8cdc41f08be236c474c98111d1464e30b84ef0c4945be01b80d891b3261446c51538cf61b1281ac515126326144988642a03f0f2c20f500f8d6a180c33b86c09f370fb47f54f139316248e4b589229e2301b40da4f0b8c121b1a77ac17b035d21d68c788749ddf18743524875897611d423b83d910e93ba638f87569dbb03140fc4ed1906e210a755c5f50b693a9e40e882a9d4717f43604ddd8e92376e3b786ee97ef01b40d74bf589de40d25f9c6690bba1af244ec90311392fbe80e903108023fb2366cbef0d9a20a45fb8851109e2fcc5fa86b50cf21f743604bf98d46210a5f8c897083e23764bd88dc97db25145f5c97b11152e2640d88190ddd2c9e41d88429137226c4494b17867643ea4c1c6190c6125ce27f862c92db033c4a4c5e90ac61642487d01f09b2403a484c6190c5923d64a5894891df08bc36240078eba1f4400348e5a2de06c204fc18f0dad027604e800d013d238e38c86ff24092386396882e91a701b429b48d182f618a2467c3cd2221233634081c88d9b1b345fb48bf887a107a44dc985128114fe340853e81ef068407b40f183ca03c410b46cd91362c5c3668bee9137226c5c48bef094620245f886b10fe62fac458c44511611b0e33386170d8522ee48188e08d9b1b3445cc6b5045a466a458c6170cce063c0bd81b1110e22244c28981112624a410286850c5122be40e88ab8cfa1d4441748a3930a260a44dcbef113621441128bf291371ae48cd8bf310a22fba447c1b507f606ba43ac2e70ddd217e25e81a322bd215e13a84368f7706140c080208ecf1ad436246f18a32156236bc6b3092a075c10246d18a7a1b3e4948981121d1b364288bf28d8718a40d8856d92522604444455b9252260444a453f83360722288c0e3026112e640088070ddd12364a5889a8913224c4c288fa88cb15b435244298d6a1b0a20cc66b0d79091601a824486d719c431742dd86463e6a16bc7690f69099639487668493206c244423f8dd205c41f040ef8dc6001602c827e8007093476280051dd21b4400140239296223a001c44d000a3ba40118f0500063bbc1268ec51dea104414d84d3250610a2003c6ff0f1900160118f05063a000c777824d1d8a08cc0778f1307ea1bec3f4800708a2116476e834d06920d3c7538ed11e22014c20c871704ca22ac456897d12fe227c46783d3000a490412440078006) (ReplayFast.packedGroup 6 0x31d463c851517d93ade07b81a325092fb64b280db01d62fb40ae4bf58ce6465c3548c7710121624484479182be105c0db89fb0f2201fc044814d23651e463c88567965219ac0af81b70d4e1af44a1873b0c52490c3f984ed17ea31d4277856718ed2fd633e875513ee155a4c2c175130a1e4691c8c7a8acb06340c7915f172d057e20b86c70aca105c7d5815f18f64084594818918b210f4633881d0f22202c12b8ff107f240aa3c8c673206e242441684010e02095c7f84565836e105c5949021035605d475b8091011201fc0af8c7b13f619cc8c4862f13064a6c294c70b0a19057e63e815f17ea1a9c594866b082e06dc75b86bd0122250c4a28c750e7649845f58629035e1fcc31f879082bf31f43538b290cd61af40db806717ea250c39d92430aca31dc4a09205236e105c0af8529172d2fd63109021082e06dc59489fb02ea06ac75b807f011202448c48c7525362fd2920c5630b5d453e3cc859c97eb31dc2858bf48757453c27e83aaa33f1a342cc486d83c207da0afc9411286481439d924309da159427a8c7718ea033c4b6859110da057c63c855d01b61662810c4172041463633b86c0a31715b40d74eed84ce10d2625c66f0d812fce5fc81fa93f3157c2cb49f78cb620b24c0c65b105d25ee023850c90db144c28a8c7901fa205e2b185b08fcf15b49214791906214ea2b2c4ed09de13d463a44f78afe1a9227ac7550aa9105e5948223045e2e5c63e818f0cd615940ab84f518f6105c8c644f58aca056c0ab8b29045e31f41118b97031e19cc27a84f70db3202448444f7965231dc3549197128a2fac3359153036e1d542808503231513d62b2822f0ace31f220bcb290cd631ec35391971282250c4a2873b17d6159c63b86d9082e312c63a4417a40a46dc30b8b29031e1acc08b81b7050a27e44fb85270c0e17bc33e87550aae31fc63c85130abe25944988597009e039c43692430c5206c427a84f70fce105a36ccc7b165213b45f945678c024a2a20bc7930f2a1e4436c88171276105c43281d324d91596594822f18fa19ac1118b97031e06dc4c0919f0ce631642b28c770d52465c318894517d606bc0ba83ff130618bc762880b007a02442864565965208bc63e8223172e063c3398c591dda19ac0db89fb019e159409e807f011202444bd862f0b22060c2b380209ddb19ac48a87fd249206ba2b2c1b71dda1d4c1df8564a33f2ca41178c7d0cd6088c5cb818f18f646363539197128a2fac94f81ae930308bc63e8223172e06dc0338eed0ea60efc4c08c7b0ce615948c6919f121218bc40581892315467e0db83bf0ea6479c167518d8ce6156432d88aa8acb19cc0db89fb019e4634484862f0b22200c4058189030615942b382570dde008413882c8a31b06dc28385052317095c1674981965219ac4c0515398b219cc0db8b291012492491c81b1031210f42868c670e9a20744164eed845e3aae9458c7c93031a9c8cb8941128646dc902873b130231d42948c77189713bc5f9d29f248514a6594898118ea019c0c781b7019e261492184ed0a5225b463c896501b603ac0b08bed8766312a4c2d29f165126060338b29031e045c0db828513f227dc293867d0eaa4a542ac855518f2144c27689652486039c074886d804e05dc03a885910d925fe28c855092fb11045f6497b98ea13b401e87070a6e143428985150b0616c463c497980b619824bbc19f004125ae2ba859712cf481448b49658d5e4a5a4b0c6192481255e111929c92ab1ae48c64421902a1082458c6b31161254635b918a929f102493b438f871e454a4a5c6b71d55240e3568bf2848b1bf412248ef8d6a23ba27cc23524fd0f56148919e87a70a6477642078d66081a12ec23504b908e611c83d287a308e41e843cf84720f5216cc239079d098611a826084bf08d412f4237846e0b6216ac23705a9139627284f889f7139427d42438466090a2ccc6af0b3118a630b86288c4b185c312420b8d66082a101c6b304050826359820890971ac4425459f8d5e167a2cec6af0b39165e35785968b371abc2cd42478466091a120c233048122de48188b69267252c499485d92ee217249cc97f127121664bf8858920f25fc48348a192fe228248dc96b123521f64b5887c926b25ec49a4937930224da48cc981123123564c088d48d23261434848f991f2259a49fc8f912c121de49f887690df24fc437481792ca205a473c96511cd24f64be893c90ab25f442a481792f2205a36cc9550db124f64a786d89277255c36c493992a21b62348c93b0d2124de49e86908c8724e43214935926a190a499c9370c852186499864280172184005485d90ba002a951c71504c708d413151d3832608163598204a32f19ac35ec6ad0d7925ce3388972a303076c1109177832e08628adc6b322b545d6340924ea2d317b48bb436b8c320daa16dc23705b503de35c80f6a2bf1ae48cb51598d6e4602284c4e70a11143e273850e8fe318743f841738c3e05ca363c6b50d8d1b0635a86c08c5f1864317456f89d615ba285c4e70a151436273850c8b631adc2d846c98d6a1b22292c4e90a4916ce35b85b28b5f1adc2d745b58d6e16d22dbc6b70b6d3b161268ec49e17066c8b6421d8d7208726eec6b922b1085e35c821692531ae48af42198d72086210dc6b90435247625e91d2922319dc8ba48938d72)) (q (ReplayFast.packedGroup 6 0x3d22822c7830ef6095a798c2fb05fa3d52797cf2f20b63cc417f90449e5f4d1c797830520914d1e17c82f71e694a460069290a68b003c00d818aa6870f3480c51d18d4e47429a0c18f11ca49b299fc04712e131fe0368c7ea67b1aac314471b8e3a1c6c330533b8d4e18a299cc5d10da14cde48c857aa66b1e043c180d8a6631c2499853338d561b0a998c31904ad4cbe0c881b0a65b13bc921532b907611e48eec31123c924b601f818a91af24b446b4503a3ba23221b5c50303120daa994c89b26054c9e03581ac8ab7156c10253258cfa1d442a853238c020582990c00f012d2fd63328bf4a63f01ac098531d8eaa322a98dc1090b6d4c661c68130a62f1d5430a445f8f02323a0d7c1af111e06d41f4845ea62b05ec989c43d03614c4646c8886a61f1ebc986c5e70b654c2e3ef8828a61345441ef81fb0036004406c530780de04c2982c4ed0b214bee25b92faa6071a9c35e530189de44e297fc3d700414bf625892fb81c208228abc4ab040d1d3e0c7817b087a06c436188870d0a46dc8ab47478e8e1d3c37752f9a36e2cc297bc70525eb1d74377493b9276242c27252f3801e03248e6524981c649242cd52f18eaa20ba977c2e708ed4bb6071812ca317038c1014b3183ae462a4fdc9fb166219ac64d49fb8cce198c599415f93f6057c33d876702be08b44fd52eb8e0e14320f2c1e50206085a974c0e31d6d261631289850af94b9e3559183130a18924b3c9670af53aae94f82029bb71c2c28449fb82be27ec63ec187247131ee28c85ae8cbf020c0cc92c888cb061434092e525ba201c32f86510cae206c0e684b924d2020c3dd918908c931de2af869098eb010c28541c98d024b7432f81c893f731ec6ed8c7518fa3aac3c08c7709de1a9c33185cf0d7a250c39d86250fe6057c4fd92e58d02476a971c70b0a1d4b860718206a5bf14544fc52dd8d024b6e3a9882ea5b303e401052d78e0e143a96ac101020a008295ec51525794b4e44d86bc838b02340e252d1832e03c407b87ba87b30f643f852cf8c9219740e5474d8e9a1bba966c7f3164d4b2e2b185b6a5931a040e5470f8e1e25c26edcddb1d554b1e2eb86bc9bb727ec3a8882911562004403881b1bb54b1632f81cca587248c4a352b3a56618a295dd24325671cec953c9430d794a7e31f8598a517129c0eb91d28833066420c52858f2a16742cd863f24931a34101522b8a32184290ec75d0f1947ee02c82c6a3df1d4c414415f82be467494246d189de1aac3689242a31712bc9364c8180861432316c0bb0c5931fe0c780e3035e31e65f58920820f041c8af4c59815203625cbc5ed2439234628a80e311a22482594d18b0c512abe0d1915e91a3498429d46bfa4c214da0afcc7f18b227ec9538c59253e16e4468815f18f906de31f81b482bf31640db87530c2e2ca463f8c750cda4a7c2dc815f155e1afc2f88225105e31e45cb880f0d5e1454071818f251531fe62c929f0c0647ea636c26f10421caa633c67123dd3166755822518b24a7c75586bf18ce31ec40489092566210a633cb29172e057c62c8c77253e3aac35a8c7f0b722abc33386ab249231d403684ef25761944407881d18ce320425a92c118da075c41a922b112e1234930898d0a7a1f0442552c183c220ec95a52bb9652057c557806d0cce4a7c35f85b9105e1cb494b87f31055492662c8c771652063c94f8eab0d7e31fc2dc815f155e06dc2f5875518f220bc2af80e3103a319c64084b50f2a4aea62cceab044a4a7c75585f718ea179463c8515165219b40af8aaf00da1afc2dc8b97031e038c4908beb035e492462c52bf80aa025a95ec0e312c94aee104859b2573248c44c52b782f61b0a95ac8430d4a1c143b0878ca56720e4383878ca563163406c52af9302155a956c56d03593bb62608eeca5570b9423b52a58156036294fd03725094a7601c8096a53300dc2c852978a7a1b3e3678624a51724d4490c89712422592942c15f155e2ca463e866b23f631d403685dd1d564a1463b86a9120625149308beb251649fc63d528b82be2abc2ee88d0a50b1e0475548d1836e1d4c468527f8ce648e44048175121206bc276863f0a6d49de01b80d9002a025a468c8d118b149d63b285ad0add487628c85b0a3f7057c63e8aaf036e27ec3aa8eab18b247ec63d88d10bae48728fdc67d23de20248d9d1fb22a749a442148d1965219ac35386bd1052250c39d88d09d6f14542cc49398e6624e44ad415f82be16e475b91530d8d25de0d28976a2a708bc75b50378cf21b02810c6490d813eae38389709d6f31f40af81b71f5631fc3a9878118ee173c2de8c751d6e31e27d5c5db0b9231d463c80910cfa1d5494a4eb7812219f494a4bf589de490c5f6c575130b246c495456581ee04ec06280cb0ac91e4606581fc82bf057c2b3c67911dd15968af8417833a00820afcc7d130a057a0d4c21703ce13120afcb2902be159c4a28beb0cd6105c0d48067028215940d74567a32e1a9c5fa8c7a83531e44594866b02be105c4fd856718f606240c18c5917ea25145f59299087a319c75b8b970352063c0d741a993f6105c0c4818316523164335815f17ea25145f59299087a319c75b8b97036e250490291b70ce606a47d58bed1012454c4844bed8ce617bc3aa927518f2202c31582570aae0b3c289815317d93eae2fd85e9019e) (q (ReplayFast.packedGroup 6 0x17cc11786c692ff17b44bf4e1f84ce12ec21a462b8c56143a22ec809164d116e22e868f08b51d363a2874c8ed302cc3b493b29beb391c6fa8e4f0602387a6fac2f71be9391e7318e2305f6391aa10c00d002a03624bac0430e0e25d2a0fc5d31add3a367178e8d0602399a3d4c7ad0f521bbaa0ec4c904ce10caa0dc85b06ba11d2a0cce331caf395c17d8e90a73b1adc35a939ca81b1adc35c91dd801a003c08a4e198e3e0ac43818253001a09fa700c0eb0f3e380270ac4771c2702b48ee4e0da81a38521e9ce131c320c047064235846a0f4aa0bc4cb08e9505602c8094a6d34da4399541385de1bac0104df585ea38aa6f5cdf51bd5504605682e8a81f1c0c0208252a81b137c709540b858a1b326f5ce8d1cce13647414de782860d5c0884de1a812379c6f583011bc15026a048e23060a38aaa04c303060e398aa03c9ef234d50160eb926ca8071c0c160803b04a54fd615d93f4a803229c4378072a7ff1d5c9fec6e30f19140e17c85029cbf0b0c3f183c89bab1f7c1e44dd38e4a0a026e6cdd51b9a388c1508dd29b9b0a9c14d8dcc9bab397c713829d1ba94fee2a7809884ef1b9c13b8020a7f31c7c14053f780b201541b953e78d7228b452884af13b537b60718dec9c7f1ae49f38e3f27ba390e7218bd49c7f4f9c35c8bbd1a4e38f62578d169c37386c72f8e23051238f270dd3f71c360a6c71f53f7851e0a1c71353f58e3e016414053f38d724f4c9f984b7095a2f0a9f9c6b917aa12ac6a653ed829208c271dc72504f937ce06681f89bdf37bc1a083351be537be6f7833b1c754f4e9e993eca7e312dc6a64cc39986038c55c53ef894612d465953ed8d724fb465e84a317554fb635c8495092e2eba92ec71f04fd3a0608c804f00e537ee92e93ce9beb3a0473184cd1cbd0cb69f68dfb065a37d26fdcdfb1ccd4fb67008e97065639d29f5c6691ad94f9e35c93e727d3128c24e849717754f9e35c93e71a3612545e053e78d72124424d8bc68d2b1a5c34a86b9098e132c9f2c2df08f14f8e70c84db1c294f864f9885113dd4f7e2578c249727125c5c953dd896a12a45e153db8d7232dc5d684af19954f6654d93d7954a21445544e8980a24f22721c4a71a9937d618e8343067e37d47448e3c9bf70c7419783291bf63a2472153d58e4a09fa9e9c6b90942127c2498bc6a77f0144131536b8d6e1ae4054936a9d03133c2698e80a6d704d49df47c38dee1f0c389936b04854f463e187130e694f3e029834127914f362518c16a7971c6435b875d0fa21eca9e4c71704c130a62648430984f30b461485bd184d4f1e4a093038cc64c0a9e2cc21183a16f460d53c384c21cd49e0c93f11694efe02a810ca77b1c9491053bb805a0902744c6b70d7202cc02e8114883b10747448e5f053e389a9dcc681105d39c61fd83ff2111107620e8e710546388a20ec29b055238da20dc41d0c82106a9dbc67d0d02026a9dac0b306be0bb292fc7630616497a281c0a50eb60c941d38503046d47e602991f8a7670d9c17651f98e2a0c9c1d391f904c13f2e9d98fcb080a41a29d9c3ef07da3ed29d8c5150b861662885cfd11fb241dc1f9910aa7574eac6cc85c31b6141b61ff83e920ad3f469d88fd107fe41b29d8c3e707d23ee29d7c16f084a0f7a6c9c5d51b254eb62df85c51b2d364e2e485db1b254eae2de85cf1b3d4ea602b81bb27451b6633986d8a74f1eac28f85ae8a9b1534380803d0a1d4bb62e092ec930b19944c2529b8dfe1c14413489b8c6a18fc35e889b04094a0606b81fa83eb061c33a862f13061c2c94081f525360314286808f0832071a9d2c22310d94e3e01e87010a9a1432862c7630e120c3c3c65051830e18ba763d05120f2410c14a8ec6a0a3414414482a11da5414677b828b21513b26764829f05260aac75c4ec9a0a20a941468ec8a0a34e3c75e4f5fa0ce0c1c7af4f5d9eba435484282f521f13d767ae82f7060241427aed06305f6431279dcf3b210a3da418190f89e774e947ae83011e754e96183830520c54e8e01c809aa7434e8484182fd1ecd4e8617f82fb1e713d3e8698f4f060e413a9cfc28d0526416a058c20d0162042a9cec58d0c214e6e85f905d05f643ca9ccc7c90e694ace33192b2a72f21fc4a653298cc64ca29cac5e50d814e4e79282fb1e414e463b482eaa71f0a6481c538d857a093a9c5c59b27131a0c35e538785a640129c2c1e103f54cde99b89428d0f226449188970d66038c28a89350d0e16629c1c1e103f14e06135872aa6ff19740d085b126fb15ac010537b8ec215ba9bcc6710ab14dde1938ffca6eb00fc021862e8f2306243c8537383b607e293ed18924f94dc60ef81dd26df022403f8020a6db02a4087495782c605940658956a6d71cd49b4c93f11514d9e0f3821aa6cb148407c85b0a6c701040fe5361819a07f27a2d3611e8a0fcc1f78feca6c33e9480b84051fd14cc60209330a6bf226c8cb527b819649ea9aec815083d4d6e1ee87ef0fda210a9acc19d1bb94d5e0ed81f6a6ab1bdc1d5535390de257a9a8c5a90c214d3e2af859aa69b20ec23a534b83d20f7a20bc1a1082d4d2607d821aa06b1abc81a53478bfe1b1a7d1c6e90f19261635584ef13093d167d483ed1f4523960c988e523a531fe28a8c7e91af18a446b840c9e63478c797cf2f268e3cc485e83071e894d1e17a83030602) (ReplayFast.packedGroup 6 0x360a315c0470c5532c624d8cb0aa1311f42408ce6916b23e445a53cd892a4f32292c5250cc151ee25d8cac96af12eca3d424f808a093a5aacb5716a9541e0c9849b0411541667e84811915540e0ae816701b616e42cc53e989464fa2a80c49509463552a7fc3010f8553f61488e88a9f7127c2518b3e89a71334269900ca9f3133c81354f781fe1ebc4a554f58a2a16ec29b54f380ba0a02a78c925113a080a40bc5e9102d53be2558cca9a9f353c2ed85c31ab5353e6a785c91aa553b635081f8a29f14548a754eb80aa0082a74c029048d31d696b85908b17162c63a5463a37204c2a0ed41d0861517e37080209963127c658438f871e518ca2f8aa6a5c3075c97054e7815615baa72c05d02154b7e2dd92de89ff13fc82854e3a5224a72a70c64f0d49537e2f286c88a0b1414a2246bf8d7e2512a6ec0d703f1536e28a94cc9c7b12d471e544983c25122a6cc6a10b5d535e25d8267076a0ddaa66c0e30abe5332a6ac39b18810c3618692d886d70bcc95241f58336072a0e3c67f0456061c1b581c720a2139c0fa54d3897645e20fad18903e92cf607080e3167953462ae8936a99f246c2ba54cd84124ae4a6354cb8eda15baa64c0e3025d531e2e08598a5d3174c2af92e8a98b08bca3349838cde260aa61c6770a3217ac2a9523b89d248ea173c83b08ee45ec173878ca6eb21e409845298cde4dd429454c18946127c65e54bf818e25daa5ec5d9017e15ea31dc6b30abe038c2e09461040618ec8d6c9371129073e8d681cea977157c29a4d3d8946126c69e54b9a97233541ce8bfea9730e0c1c58c4097e34ae49a748e5831e23948e983ef17e152de2f7854aa96b03341dc831aa9671a8c0fd54b1a24a101483e4fcb9f9641cc88383f31fa952be275856b0f7552b61628467059d52aea2c87baa85b1b9c27486eb09d650b2a54c0ff0c15529e05480550215529658e806f15091c3e2a48547059e0126024870ea947142c63a804703f95286285850923ce00f438082ce96af13bc5ab549f8e0e1422a4ed2110261526e0228254a93343fc9a89100a92f02a4085549582da0f82317cdf5015514a633789830a5218ba341c1f10d4915f605c82f08af315e4341857ca92743a41f790dea923192c3268432a91f03841c68f8aa91b01140c5548b8c961934218548980aa0252a43cb8109de2dc20cfc42d086a067c1f0548584e610d2a41c70b008625c2212c427084a1982a40c6470d493d168e58f44a8ff499499552d9815a036207ac0f525b151f63868254a8f70b7c1ba54798f5e03fc2d94a838b9e175c54151fba3f60b3aa3bc4ab28091dce3b986eea3f747ec04b5475817e51ce070837f025d51c60718d5ca89f17b4a27546f8b7a360a0d0c1db1bba086c05481a0a8db28a4010522b8aae48ac2aa546b8e0e4cfaa34c5b30b6e146430a544d8b9e2bba33ac675289951460eb8d1892c30c5c06c451d8a3a5142230c47f05a61182338c67112c13e8e8a886df1f45519e0f08df2a7d3126c24a8d1a97834fa45e08bc68f331e649a75465801a003c0855463871e0e5436654618abe038c10192b90b31517e1ce83970d994f960f0883b27c9060e0c18189004151760f084bb22f5516e0fb892d03f145e60f09178a8b3077c06381f8a8af13a430d86608833193420c4173832a05caa2ac6510c3a0f8421954539fba44bc3119136978312545e054518ab2154c380897095ff015401b80988d9f17642ea85bf15fd14d630b86ab126d01ee367853480f301e4000807aa89f1ebc63d41c7833202140e3544d830e260a9b3c4bf26cd24a625f8928a8972fe46f9544990da4e0c01f93f3907645ec23b82e501b108760d184c104394fbe3508216a65b1aac99641a1834205ac0104bc18922125c5e047c3853e1f0a0fac22b03e947e614991f8a673199499c456582a21592968c22325a11b4633286d09cbf056472f53dd893a4f729edc4b727dd4e369c693daa757364c9d553ad8b924eb2959c6a7256539c62018e70a5fb064c97e462b8e1618aa9c6c31d27e5091601d938c846708cc12252bb8cc61a9c95d462f8cde18ba07bc22301ed4df62da85b30a424df293ac1db044207da2cbc5c30a2a165a2a0c6a5016a49d2292c05b0a8214924b5c55f12d550c62eb857d28624c0a98cc06d2631243e2af93b0899f243c26684cf20154d2611181db2691511e2db860a921319cc48454458cde2422a21c0bf1309510635b943aa85b1ed42db42bd857a094a764c607285d0f56764942d07aa410c14e8ed2a743139c274867f0aad3d3e9d08f4ea87f01ac31852f9a5f2249a78bc0e11e2d11a623486a4a87b174c4c2543b89d6186ca11543990761a92970c4af25c150de2dc93250f0250d6a1a85bd0b9e2952a1aca5f0b86294a828c67520a150ce275861b03b61a9299bc6a90b7a157c99b9302a863246c4a3542f89ce13a4047867f0aa54c062dd9300a85b3b24775906305164282992c4e709d24c92a07c2bf281d50ae0eb9328a21b4434a14c84d10a6294437754278d02186c274881d03361982994d3290409443688686eea84b139c36c54239076381e0f086a49c07380c70483f91c0d445633e92f0a21b29244278a78a0df41bc886907b07da448a886c3e707ca421a837d06f221a0fe488a53b3948613bc5234e4f94ce29742778a749c8f03d42b585b08be7))))) (q (q (q (ReplayFast.packedGroup 6 0x4e24aaa85072762157408b933b27a61a9c331881d091e066c21a89430e7631f434086bb04ce09cc2928613260a072c2879299013113fe2578495094e362c27f8d26a7a713fc6b084a31a8d4e3610482070c72548a907d205236e549a292c9412aaa038c4a6887f0a4a4f3433ac39b260d14964a6887f0f0a304a283d5011a8113fe40e848f033610d421886810c32414433a84ff030e141c40183e10396005c04c826704de483c292533ba7d238f46a6532d9132546c49186350b391e16037813107221e140af47998b7e1e625e0d3e9178107a6331933a82e707a40b943d9903e0f62984c66526592bfe09a8afea41f4f4c9c6457d8eda15f28d7c42306ba118c8d7920f05e111968d89308839311940e4527d811a501a343c5c70d0d1e463c8927ca6ff06749bf52bd8b8e4af294bc665252d1d3e333874e9653199c59451cfa39e20baa0bc06d035d4e260ff86bb022e08c2942c09d000549263a18826a43f20ac777c81b24d124163348904930318f442549058bba038c9c4470b81c6172c9818941240a4924abf863f0e15240633988091d4d23d6223921e90ab19244c040bd817a558411587810a2f145c4288853161d145e572884d15c5032632b881b103250ec8b140bdaac203245938781017a21444298a7b1002458c40d8719277102f63ba8b27017a45d438c93cb287612e205ecb27100231f40f0883b03fe02f435b842f28765594a0b83638f62458a064d56104562c9c3c087750f160324428885314f6329463e880122c60e546e48d1510361a9c24083631a7e45d4482874d078a311422190e886c7126c21c84e111f62404abf88f51b86178caae40c990761e2c3ba87870f022c9c0f086bb03fe057c63e880106c6066c40e91750a2e37ac35b8563085e5384a1d8eef0c9e03243a6871f24820f1442a91c9086616342318f2e9bd755dc42685e11b0a4a146c5451783361dd43c38781091e145c21a871f22190d8e41d81e103fe02f435b842f06c6538205ec781017a21346f595779b0636249edc5cb250b55fc9e340bd9b0a362c6c885cb260625044a6887f017937ae42684b51a4924160cd84bb28ba387c06483c91bd650ea42ac477086a02cca724363aaca075623a847906c6132a064c19b03c220ec25d80c908ee075421a45178336123c21a81e1107611dc6c88a4b096e332406481d585ca09cc3dd9384817b17843539205236e07842b880e32afe4a1424793db149e2934693917b0326057cabb820312ca0e640ea81d30a2e532405d80bd270a21540ba8cf5120a4acc95d87f709c953c607194f10b355576429955ca71314549c4470b90921672287c54d007a143c385882caaff172caaa528183c24a029edd3db1a4e12c4665556f8e86146c2a85561aac21e04ab78b8710a62da2ab7d5610f0221344288b66aad319f4ab45561aac2078435d81ff0f0208c4067883b164e4e143f9878b23ae55fc22e88012ae25604ac188531b165454223956f1849560e6c88dc9088a5452ac0d15108ea123cac088531b16349c21e9514ab0336444588dc8aaff1e043c5956103fe1aec11880cf270a475c59387f30cd62134428950d08ba20046c4874f2a2a3494223956f184555f68868a7aaaf71ec42db557982f64acaabbc5cb01c619a4481851512824e249028964aaeb1ffc18d5473929a21fca395573903620baab8c01f0026062aab7c77522c61d3413782c702aa0b2aab6c16d291930ae3a682ce95472a8c0368c2aaad709ac16655698e8620baab3c1cf08ed559630f861d07bd5586ab0878110a2214c68a5563893e128c657554b81d6552aab0c78119ea2134679555f8a3e16c2924c5cb236e4814aaa8849249110862208420aabb240c6d55513a2fa0d6c2f1550baa26542c6b855138bb6544aaadc74d07720b3aaacc06b2ab14bfe3a885548193032406a8977086a10c413992fe92fb01c44be4e699cd21a92aacc4410369555e00c801d09d2042c2d847498e9220a2aaad205236e038c8cfc209040e18fc8cf5553831e0822aa8d27b2399553e0ba9384aa5712eca958874aa9b19142a8430d80820c32aa5c49f041155260669384895712ac68b5547893e0e240708f8aa3ef186c8fb5545872a04baaa1cad92a83172c6b5553baa762b642f08d70aa7f3a3c17d8e54aa7b17742e18adcaa7717742ed8ae282e70f5c0b945e981fe17a42b185b2a9c3158ca7085b6a993172ca6455398b963612a9bc39507361b32a9ac06703954c362b1930c885f1adc2174eab8b96038c90291b70d1e1a2c755530f8ac64c3a942c0e3250954ce0ba80bb270954c69a29384aa5f09ac163552d8b1a161c2d7530582ea07cc9829242aa5709d41bb5529920e256a924c5cb2491549e07192490c7e16728abc1d722ad5496037853a8bc7158c2f18c7aaa4301b40985389913246dc4918941271216621a3c4ab068d4b1e2e586a90d7a25048db92052a41463e35492c69ddf1bbc8c78eeeaa471a1435e55218abe547e0718eaa868f0dfc1698346aa3b25048cb551b913246dc49189412715455e0709156aa33147c4a555178f0233aaa8ac17b23a1542e2ed950a9e1f3c3c847828b217103ce07987baaa2717246b555118a3e19828b5d16b0415543e1d7815ea8df1754a3752c58c964b12955d24b2556008242bc4bb10ad540e05d9502aa1b1e04525550b8b86) (ReplayFast.packedGroup 6 0x225c8db8beb11f63c442708c4d0742403c6294c4f88ba2c9c62a8c4f0fe6461e25188b095d74b7c33486a915d5085e0a78139042d45c633988c0a2cb22ac04c506980d6199c8b894049cfb0a8414a903c929f42bc14490828edb1db44a794b09bcf101c8344c3b87e241f21fac3f507d6100483543f5a0e60fd48834b09857e4782583c5d309de4a5a582c22b22ca4e0a57ec2131bcd13ee01386f30a62188c27d95290e6d068601f81a08863066c2184adf95ea2b7a569c1e715a52bd62fe8b0510a22c22575d2c30d792b162f890368bfb2c2456285fd23392b4e25f917a958b213c5834abb8cf22ac61128766954712f48c04a91834630ea542c83b03c249649c149b589825402460d21f108502160cc8085230d05ae0dc816b0315219643288c08bfb08941168a9115be4ddc2fe8ad30f021e0c57a8ab10ede2c9c8078aeb150a19b4548818f136a40dc25c85f10fa61f843ee8ac516122bf422284a31cfa2a8c55d81110f3e0df40758f8c9cfb1454336818f0d66221c3fe91b7240a49b496f8689108e190a551c1b1036a05d40338aa3270a09ac99882c88bfb403c5758a850cda063c35986d71132227449190370bfa17c45628af515fa111496f85151612211c73e8642a6ef2b7c3c18ab109022b123bec77d0ddd1afe33485150b861afc35e501382f610f495644d38dfe20a2267d4f9099e134c80e4fad86be1c7c9104b6b96d63ea4818840320392dae5b58fa707fa3eb25b5c3fb08124092551cb6b154601c40358aea96d752945b5467b8cf61b227fcc2f30f193dfe2ca87c51b8511666fd902708a611648014dc39b0637044288dc29ef31b8c3ab4dfb88a6115c802406184ca0a040308660848f37ec12341a98352132a7bbcf7720264ddc7bf4f779eee0cbc1a08ff89eef3de41948f76a83f507c570555d9ade171c6c05117861e500a838d00d050e3fea7e9d071222e557420383ed1fa541c6ab0907121120fdc835507187de102483855619f663edc1f88fbaaabb445c7e683f51fc1445e205840507e6445aa9dd0f521020a1c8565535a91201548c0810caa4f1bdc1234239882608e2a92c289048d4cbe21f932eaa47064c1044f118cda3c422bbc9190e7615da0f1c1e3042d548673986a4aa37088c8af550183460424a51c1db043d3ad62b8862109de528c75a52ada55a4c220bec16902f948aea2f922b0c29532628d8556a983007400980d8a90f1d7c421545f8cfa19e430a54338ad216daa15d42b07360e7c664542b957e0e7455c53bfa42e09543818556a72f4e5c097500b859e0b1c02c82829fb73f6c805423984f221a49df86d50471501ea2f8254a7d302cc174462d8fda0f722bbc4ef261218b42bb41a183e606829e9c04f004a046403a44e58dea08d427289071159293637e88a1120e293412351259fda0bd4801510f898a37723b5c76b05dd41f683e9071222e0fe4887507da0fa42241f39124a0fb0f941f6907ca763064ca1553898b724ca299dc6b928654c6640e8e1e8e93206c40c86ef09721d22982c7630ebe11da94cc681105548b601d90238e060952051c0a30181404682c9079052640ea805cfe71fd60aa47f9421b83b6086a7edcfdb053e0a6c8114fdba0220a8c8054fb58ed60baa789c1db044637ca755d205236e547a63bc6af0d5231da6f5d48716ed36fe2ef93189a6f1774a90463f8cba085a2cfc209040e18fc320868d0d1e167c789884a9a4325049c64c3b844a3772527c011001a0f7c3728280949b05ec27d493b8a62139244dc30f23a91e1608b953b1ade177c6c6476d9faa3f6c2038fb48d231db417645079076559a1b1c1d7092a081a1a3c3630406045c05e93890d22075c63e878b02be1e0429d93030bc254ec6c8917d0bc620d425780db0f1e081c44c889d118a263c1a3884b1992203c40a87930336141a29dcd8b109a36221b1d389128246dc3c2928b22ae1a044a6887f128a498410186b7022e02f463e878b02be1e043c9819b103a509c8ba882b0e5a1fcc400853b2a760d8a29dc81d22fa49e428387550e86187c910945486c7158c44d884d0732332c6b98d8b0cd24acc0ba81cb00ce14ec098851301b60d8c2db489b83ae36446c48d71095e198c35392b3113605d4a9a853a8f27349c4268d248f0b02f4348cd4d109a1e046a54507a2fa178c1b6836f0869080e10185cb0bc2141c42885e10b961e046e1463988721382283c7811b05080e9c482030a0e4c0c31c885118fa36fa31ccc7d1afd141e05e9389040613fc4a08945236e498428381d72516081431c863f0d22214469b885322ea370c39687530ea230eca928da08d2346dc9458d851a4221348ba8d830e5a1d4c3a88c1d2a4a35aa283c0bd040635144288d5c89ff13fc25784951b0913fe6a284a31ab9080e9c48117017a31f410193030a0e13fc3c08deb10a2143e4298dc88a0f35844288d468407038c9c48681022e02f43598571128225348db95551d56483c43f848f0a0e075c27f928b22ae4b8424a82030c2e1a9c6938a4d149e332c0c68691103a10d42b08267184a143c6b988ab1b221e4c1cf94c90262009403381cb02ea4acc95d893b19e9143e3c2806f245a3642283c9412aaa483c05e933b103a143c28388ab0a4a128c4298d6692771be43fa893a8a4b35343ca8d4a8a1f53044248d4c8a0f250490280e3017a)) (q (ReplayFast.packedGroup 6 0x62633986d9101248e44138701251206249474c938cd64a246458071234a324a472c4b5102a064441a83cd11c955460c89558a3671b6440487072365428e25290a2aa6b17b463d4b0780de2c1a7a2c03f03ed2c1e3558b068d4721b40fb86a303ba3d144214e159c2a4e0aa94c0e3241e4dd20d9c56d03654e2e335806b070a172c072813110f221f490289472715324e3c08c92aa072cdc6328c9f18e653a63338b4ca34720540c9849b08f620d41e691a299671b643838cb291cb075c472549d80da527478853d58d521af2980c17502f648e464d519b82ea05ec91c8c9e91cb23948cd51bb8a4e527c9804877809e14c403a93530e7103b61998053237603b443b88b2a7871d743ea878ca46f332466a885119b148961aa93d4846b1c4c39a895904f20cd411a4585808616149524aff806e052c0548aff06b648942f180d8806700cc91b423985e622120b4c169047148961ab953498930a3438a805327851fe637d8531054a312445288a9244a24fc3fc86d50e6d29364ad895f149a21bc03b54e58e2a0982a28c85115954bc61798250857b00ec15e52d3807a4baa398c6f30e614b465768ad910a22bc2957d2af1fca0c1c80152af85fe0bf47f652078e6e4d4c03b51d7a3ae07f2792c2f323ad1fa61fb87e91e4a0c1417c90029e4b3ca417b8f24a4030bcc8ea47e987ee1fa47ff5125aa521ce23f4cf2705fe40321fbd33107ee53a417b912487ef4cc47ff8fe50602400a0bfc623006605a43f483f702fd255696a8954a38f03dc93d519f81260b2a8c1c19b1c3d459690084e0969b12540eb9588930f0d4ca72467b845a19ea347c987112a12dc97d8b4d0f2e1904347884a9a7f247c44a919e9a7719f49574d398cfa20749784d35909e344a0c1c1832471087607d821c839314542af95032305061e45c8187039233c250bc5150b8e16720e4d2751172061c50d92d10442065c8af8181030a4b548c08d13109e34440e48d3b098a3c2c40e805522c9061e50b9275030e343c50b8d3524ea287c9688aca9a6b285c69a8d3924ea06040c281750442065c8af91810b96287c69f885325661fcc67e8d1525aa2c9c3a89175098934fe67a8a179a7249d40c081850442065c8af918110a2285c08b8a1519d24b544268cf30ea245d42628d3ba70602a499a4a179a7249d469d8a1725a22b0a69dc8511582065c11091c69a6b34d469d8d089a7334d469c8d091a6a34e469dc85119d934e693a8181030a08840cb915f1a7e214469c8a1525aa329a69ccd3f1a72170c28a927502ea08840cb915f01b61e7c69d859d1066247c39d81e922af1fcc4214d3f9a72170c93a8221032e457c06d8a1f25a22b2c67a88531a2a4c0c0e4894d181e21fc33a4d3b9a72170c28a927502ea08840cb915f01b64604247879f0b3a247c491873b131607a442587f3101e4a6269cd275030e343c4288cee9a6b22e48c08221032e457c0848107020634e469a8a1b0f7634ea69acd350442065c8af8103020e214469f8a150f7534fe69c8221032e457c08491811a7721b42624d399a7634d4110819722be040c08388b910a2286c69c4d3b8442065c8af8103020e285469cc7bb0a7d34d650f8221032e457c08181070f7608840cb915f021208848c0886d0a7e1312698c49b094e352a040c08101165542695d15108e934962f285909a331d54ab34cdf873604c25dfc79f10952d3607084b7040d2b3e8ab85d725a512262708489013d28a60f0920692a334fc6929585177e214469284a31a7625448ce81ed247234e4a288cde92a334ec2b38acf2b02196c328864b1a4a28a469880db01c634d44a888b90d822d342f5881b1a5612e43368b271a32027c44b8beb2b0534c669d958b045e08b45678b4d2b1a34c469284a3031e082444c887d112e2facac0864b0d8216e4ac78d2b0bd634d4a7c86352b07560c66f558f80da3c4426f8130ab1b3494251818f04125604407864b12224e546958d350cda1a1aac5d19d1a755616ac28abb1a755606ac08d3b2b0b56146925589888a561e0bd9340ab0b214469f55839a4a1114914817502f648e469c558199be2aec5df8d251a7e128ca288d390cde202441554519a4a22e45a68445116205ec33387f326822c9ca28536781f64d9a834c18f089241a28d3c701104d233634080c50196560403e91a70f760654466558188320732abbc4ad0f3e20d442551a589de173c984892b125e244c3fe91a50a6d559e33e8558aac31c34a4d493b8dea24ea8efc6d504c513e613c91df23761b4c27c45438caa192432e864f0e360b0c2a18756aa03540482082991e1d540611d82a51e1d4f06110915e84c309849e08732a9f3128c0c794cca9d33ffc80682fb1fcd538635b94e0a9bb173c98154b1aaca45443f786a4a94b559435253779e5e487e18d815e820f06640834cb3a4721b640c4850c9963470c3b1846f05dd25ce30889730c25315630e83e0989f065ca8d4bbb83c253721c7c38f02be2eec611839915352eee1c8839315c502d605a810e9753313c62a8bbb09262ea262ac49109322eaa629c1db13b64622628c19912f1313e24a8cb0989b539c3524c498df653a2591ccb7175a129c6594aab98a22aac45c8b2295572aac6284c4783c211ac0e74b958fe622c2555d19d044a2e540c7822f1556057c6238445189e312424a86d708f6) (ReplayFast.packedGroup 6 0x29c2519c3cd092244224f6c81d1731278641d8b9e9397088c0fb49b3948a26cc5d08a6a93672e6c4e58a4509ce004c00c86b514de213c53686c5201e46743c0943b0db226cc52a8097044a297c5198a6900da278424b906909de27b4781899d098d2e8e0f084c697372e6c5228ba190a229ba5cfc6b903ce47da5cec6b528752e6e45c8a6a97331ad433c9456966b0b049164b33903a1ae40d19456965f1bb437086eb0dce4432596c66924d52cae3b193b4964b0f1413383c88f4b4e5c35e47a399ae124c6b246d38f461b4c3d24ab7892a359a3bfc18f156d1dce3bf8772956b23e44614aad83224c4a0d9c66503664c22555c51509de157ca7a92470b312a46a1291b2951b3b04148903c94ff20244214a0789822a42500c06d1401281614490f0933b20744ce49ff903a4b6a4fec2230c4d22fe0c883cd117d234e27788d293ab03f4a8d499d8cf24b6a468c35b078918960cb93c08bfb065c494420984122aec59944ed83462074776420989da08242fe88d1174517f61048b330cf23a8c8078b991736275481b91db236616e430485f10fe62e7c5468b9d0d5613bc332855f0a2a189497389271256481448994c7023253d2104c4ed166619e410485fd1d4627fc0af84a323b646cc3f98c8d18ba22c445c8b2c8bfb13b410485fd11a3213c0af45fd974213b43588b330cf22cd4648818f12224e543608c89192e16e42ff866d0a2a2ad403680e311a22484396882f101e1a1c49a86892315082610485fd02be13b4599884f0ace2ad22fec20909da2ccc33c815f09462e844fe8c65133a476c8d987f30bfa22c455649fd8d8a29fa1b1c6891269082659982090ae2045c1b1900f19650d8e1b185931666312c276860f18ce057c4278a05124b20248b8436382be2ccc62584ed109e0d8c2938cb2841308242768b33206e057c427892506c601b4599903709da057c427836313fa32746318a01888a46924fec4ed166619e40af84a3206e17c45008c9523b62e5462f436396660d8c503492589da2ccc33c815f094640dc2dc81170ae2164ca7c8c6b2aaa18d4443892513fa321430791db172a316a492c4ed1666057c427900f193a318c33ac44502f648a21b1d00f0be2320a104c4ed16660824807815f1666213c45c8b3484132ccc10488b91655082610484ed166640dc45c8b2f02be17c44278b348413174c9748925113a21fc0af80e309da2ccc33c86bb109e128ca83867506c608242cf86cd031a1e7c5558b25103a387c417875318e12c9659988b916492fde3368bf698d71454a7c4c658d8a2cca5d2c0e30b8e14540c78c791e21082e0c780e12372082a5d0c8b916650c86190832306564372190cf9d06423e1a59bc5c711a12ade336806d11a1281e5998c8922fe325a276cb330cf22ac45d288b9166e063c0af88ef156e281c5d084ed164e20ac8ed8c73103a329424a809f18d6131c1d08897087e43ac5f583c91e224c72276cba1166619e45588ba51172057c59b9037140e1ad43f98809193e3194a8188b1088a20ec0f084d11cfe13b427b92b497432ccc33c8ab1174a22e4503815f0d6a20a44178809100e2004328881b2a061bbc9348a2880f7199427785bb0a2a01ea599cc8703121a045598ba102be21445038b32990f2e84933815e98df0fbc1fd841e98d3175c9944c618a9e18525d0c15f1946213c650818914061a045598b33a51a476a482c0e3120a55fc6904ab390361cf441748e59036206447249fb93f643bc853828720ed27ee4fd9061051e41024fdc2890536427a472d2f70fc9117e35b86608843064421041b1887a23920c4c1b102be328c4278ca11666280c630844508be47bc8ed864b0311117e0af880703622ccc651884f19423184980844523d627ec63488ab190e117c41d8ba118de11ec80e8fd504464a4494e8ab300da3bc222fc80718d2328c8f58c9b109e32846308445260222ac6438c8b105e191c322845f03c21e043528c8f1bb6157435584ef255a2fd4299912a88bf47ac651884f1942201c63488ab193631842229301190e1fcc5d08c6f08f6324c559806d035a222439d845e9927088c80e4c8b940613b2634cca3109e32845018c612602194432b880f103a206c3a48c6924d206449978a29110e31bc46c915c89db1cf494641b182be47ac4288853166e327c65281b118ca11148cd84ed156e322c3f992b32b12172c33e875112fe3262645ca0718ca466c8f791db0d9a192c64944ed90a22cdc632919b09da2e9422282231f4e4d146458c7308f64072645c22303b62c9c9b3938310be20048a8932a89db2cdc6328445193e474496695028363057c4288b3710a632948f58c9f13f613b499f86a718ca11148cd92bb248624bc3fe932f036231ac0c6881d1156322cac485c32a3603f464c533f82be21448f58ba52a06057c4288853194a47ac3838781267e25c40219384a3d71b6427391eb10a2214c8d98ca4a3d71b642738ca3236647aa380c6d9101220a4273870122e13e6e80a8f9b2039562655b85dd191546e68dc8dbea36719cc8d9493b805624eaac2c43f22ca3c42ac1d0a9053e4262ac0ce7d1d99556684d8f89066642f2851c25b21454d0630f86190d3a516a947c1d726812e866308c6f17422d3464d51a582f64ab222fcca1267a117a0c4ca030312326c98086cd2512321c03892ad08bd))) (q (q (ReplayFast.packedGroup 6 0x553c959490590a2276a44ec6bb0dd61bb437386e1221a227246bc85114112356397923c917b1bb437086bb0dd61b9c8868781113b29ec4288a4a90c301ac66f47f78dd61bb437386e128511fd60c993288f3b434c8618301209d16763c182088aef075c0c79460844f03942cd41d98dd61bb437386e103b1080e8138dfb2031062607188350b9a06220c6c66d282d01ee101818d00f62922101c22700f6271c1018227003e004c27386d9031626cc03d8a470b962854abc91570b9655e43f9801f08a21bb41f094b326623f4a10eca7314d2295a101c20300f62942101c227031a01ec4d98a49138e26bc335820313b608745108191102a276c52489b300261bac37686e70dc200641118c5313fa290c8868a4b14d250d435784e70abe1aa44268a4b0db2291c30b8a69148214542bb8860843b292433586eb0dda1b9c37081a3166619f452085150b86088c8af821d01b628243cf910d0b3a54349028a430f3725045294203844e01ec4e3818d04062922398c6ab1489080e0c784af03ae07fc0c689b30dd61bb437386e10cd649b48db894114a64434101463b8c82212a319d10d13cd16668868a1c894f41f42538de707e9129e83e83fd07e9089e2cc8227031a01ec4d980130dd61bb400e86e70dc200644d784a713b6314c110910d14964cd40fc44a79492172c27381d70326129c9949051148d16661138681031a01ec22889b3003a006452489af1442509c5998a5127ce276c08688351bda16641a38a428127024c3aa93a08b331aa42af85cb0d5e075c0718d3f258e18cc49b4227831a01ec11389b2881b139c36c89e2844f1bac37686e70dc2103411345359492170c9e38a46881b29242e184e70db2291c35386eb0dda1b9c370910d2a1a290c9d9855f081a245c2ba440d89ce1b645238617240a243c06d8c4f14a2276c41a81d718ed089e5208ec903b34434525418d917201ec0c68abb13b5063603d89b3031a271c0ec8567135d076627386d9148e1aac0eb81d9106a29420ecc18f0c7506360eb807b136607640718a4314d6271c525818f0b9a462c44c892310fa24440c641d9948619e420689ae831b290428a806d0b3a1f1c0984189913a263c44c89230f2a12bc4c0859c80f726cc273818903b2241403d8599044e270c36c89ed139a063436b88950a6a1cc44e4453583ae1abc2af8535106a274a398c7810c8727044e84599936606240ec890500f622e40eb86af09ce1b644e689d3251620d444a884f13a229aca5d89c8881b17fc3604227917201ee0ec89050c8606244d989cf044e29e452288350abe075c35786eb0dda1b9c37086ab0a6a2254886915b25c229dc51389b9103a45d476492990e5a29643f9807a844f190c5318b2f0f0229da0ecc643031226cc52a822714c2088455d8a7703b21e0453141d99576065c9e086b9284e11448c084c501f626e45138a1b079a10e423d831d06ae036c273905114e2076c53c883513221a04a2b880f003e1bb41f186af09c6157c2e0898910961e743cd840d0fee1fd449e895312b222f40ec891f11b629b20ecc6ab14ee23a429a857708b6076452c8731046e1d441ca90e6881b139c8288a710d56157c0cb93c101b6286c46b8599123e23544c5840c91af139c8288a710c6a235c4c5c17524e926264c4898b11ba248c536d29f22b9298655d89ce94ab125c2488a54844f062411389c1909e274a113c6eb0dda1b9c37082272219266e42789e8920b190c4f2818911722702321c643120a21444f44905920a114424a81d710a2214c4cd8a5f00261bb400f86e126524c0c0c9894314561cec53d9427103a4b7494c83e1143e09544f987f3088607a473b83f31c4d266e4d985b90b86172ca1b8a5b285e26ea482c189117721444e9464390a21ae40c484510dda007c4e9942704420f8c5158a1f08720f3480a418989ce1bac37686e70dc2266c55d910d031219ac4288a5f14f61b64a1b9303128a2fac32192b325764cbc3f98a2b103a4a243c08e4e8c8705ec50f418993362aec52286ed0dc21bac373899b1576443453b86170cce29e453089b314b2145437686e10dd61b9c8868a77034e1abc00980190c86289c0c489b9012e171c03688bb00061e0430648bb937229e44d986eb003a1b9c00c8a0b0f7a043c3cf80e51d51062653c845113661bac00e86e704463c4c10e818905de282c3de82d30f3e4022321ca79092e064440a864311762412530c49709ce13a433e87511666155c5138067032210fc40a81b5110e2364482c8bf143517e627386d914e5164630193248407139c36c820314ca17e4530420389ce1b642758203120a1e040678a7327121642482c4e70db226ec56f85f9a86e4ca2101c9b3003a006408b85cb01c62414101810d26063df452b85f914e5294e2de93d49337294c4d9899b14be26cc4cd8667169a287a529c9b313d2266e428884f106a266c04f81d7112a225c44c8beb10fa294c5228667169a286a529c84f0d5e139c33c903711de16e452989bb0db229b45398a5b122252ec5324a538d5e139c8078a6b14a629b44d8855f0db214d457a4a6d831e038cac74a538d5e139c52986d90abe14d452b499b89ce27944f386d90ace1e0480789e31336277c4ee8a0113ad29ae33c8ea294d3181c9924a5f89ce1b6453a4a4589ce291252aca791456068c4f64a458db2) (ReplayFast.packedGroup 6 0x84c264835702860f14185821306ae267c4ca81ed02860f1c1e2946515fa1adc37f81c10ad611ac32785af262e187430d87790e9915ae0f6822d0ad6187c30c818a8ad71adc23541c184260d5c26581ed0286519457e86b70d3213ac34f856b0ad216ac23c8977103e05b421281c1046246840c544a79876129a4cfc3570e32480a4cac357042613240a18357078a0c5c9c249918eda39c41fc83fd1f75263e00a801d01524732235c6a51076132211bc75b066a3a248f4823688d311ac2344609856e182240fc81f248926264c48389074233524c4cabd07162c2a4b2c5091bb6469a46bca0f12ca235c505496592ca25f6562800a92cb2824506884f141d25664ac8a4b14120e344d7495992b228341c489ba92b30e2c1d0899e92af2ea459144e58056139237cc0251d0105fe37c817e81cf19b407349538872468a41ec61f1079251e00e92f28e631aa439841078442041a487c135294d00ce37c80328f3713ac3cd4905a85a002a45ec313281d02e605c94ca8d2302e4348415f87120dfc0af489d8cda49fa431c5c128c12166111895690af1aa4a18470f8e1e528241ec65328a9204e3558bf48f37555c00546bf9042215a35ec4a31c791a5640d871f27711a2643c887d236e251c9c6466984ea10d21ecc83d07b118c626b923080ef06ac03b460980b248922c8c04312ea163c9bc92ea8a6b0db49de417182e2472a23ad079053240ea20ec41d08ea4184149908e88eb0a341439102883b42e484f829f2081106e20d841d22e60aa41538ed2883b106c7659099055642a220dc41b083a0a441498ef6883b106c770829921e1106e1478297052a3baa206c41b081a4044147829720c5106e20d958305360a8c850441ba07640e41549042881b0a1c1468a04843b16f458041d395062a1c2e98b6c839323241d240e981d23ff41928ff681d30ca418f900881cf171c63f407b844a217a005c0e700f6002c07489d88017002c5ce81c900f628b20e4c07b039203a451f41c980161ad40e4807b109e50ec35a942709ce271451c86d9206e29ac2c88a350c12284c5188a2f140226a20e4c00b1366004c00f801d003207240e9946d109e28aa0e9ca2b14d628942c88a230d8a269428a94f91172270a0e4c00b00f626cc0c9849b01d240dc0e48a6b0b2218245188a2f29b626a20e4c07b147e213c51c40e9973a002e0058a790016292400580e713ca01ec51b89b30dd60074373801909460724522943b01d250ec50d862103c2007c4e7957128b605ec9c282311c1203342408a028393078400986ed003e1b8441d943b14360f7c23a847909961a541a58a0304ae0f4c2408de11c5639e40f983f31c1103a60748a0b022a1ef470040e9903a12eca1391831d0627bc2218a1a81cf2aec03d800b0d7250ec51b400b93661bac37388bd081a002c3cd80e70392074c07487bd043a0f3e111885e843b03a437380190506088c35485bd14d2297433480e9141e1bac00e8aeb0d7a2504902890f01b60cec1a08f771fee0ef417641d38d761bac37686e70dc255f20e4c07b147d039e03d8953117a1034005879b1366214407388510f3e2824074c4bf2691039e37686e10d761bac373910d09ce292c36c8a6914824b7c902853480172274005890513d1002e4d9807b117a10345349435043a26243578959083a002c5208a4314a2288428a8669032612d440a8a53128246dc498868923a5002e45e840d14d250d403d89b30d5e138c4288a67132a297451586a90a2a19a40c9849b0d7a25044a291b711b248145f5954b12ca474c50780e901ce1a240e983b71262204c0e489d312fa10fc99781b5004e216400588ad10c64f2420d83cf02f6297a0e4ca5d0cd2299c35486bd128624644a0920509ce08ac8288e4f0392019c35f441d94d21074335818f131e18c44288a6714ba294c28a8941236e4814aa58965141e036ca6b4631831e21445338a5d13e61aa403884490c61263e0c7866b034e004c37080191482290c52885150d52294c2cf8941128a28248db920524c20edc4b280db29ae2d5c4f5809b04a601c491e863105520a8c75e441d94d2004c370898f1482290c52889c70cd2167ca13819b14a6282498c8945076e27ac93082551b9a1074033872d2479263e40e8a6909ce21444e986d9284e4b747278a1f13e6110c742498994d2262452e885114812626575879a843b08743cdca6710a2290a10eca69286a26cca12878f14d21efc3cd8989240a250452993030cd208724c4c78f14d24b7c3fbc85114b91e6e5208a4725be4b0c98146338cd24b7c902879a881b22f44c486330032007408687f70d7601ec4d984e709d21034306867d0ea2155c033840d131e26444ec412d929a21fc096498f89ce1b644c7899180260074370943b0f06095c99a87e11bc208224c7c5cb146228d4981894d10fe4bb405f878313e9103627386d90b964c9420680e31f4237f4a1d8a31146a13bc517440d89ce277c4ec840d13ba13bc74c943a8c6726cc3fb86bb0dd61bb437386e1131e038c319498f8d76184400c801d021a26cc3fb85cb00f61bac37686e70dc237f4886943b147126264f08988931719f42a8498980f6256651f895390a228b249ec67d0aad1fde4d887f7127a26ea2cfc0eb0f3e12dc996859e927b26cc03d89a90b7a139c36c8adf0026007459387f3266a)) (q (ReplayFast.packedGroup 6 0x14438a86f309f6394c4b78527240d02860398dcf0356000470e86990c32193c8e28e530c462c7414a82ad1c72396470c84c306aa1f7c72d85b717022dfc3ca8b7880e7000470e824500020c5470e40018002392a032c03d1f5500ce293809c80530ca4a7e40098a621392000c23b000238e40048e4d0052391426c8301053600cc38f8065114a228447388c900e60e8c18e80a11be20cbc060ce5b0c3a186c37f92f481431c7c7268e4509b2119c910840f0576112c6e781ab1c0a383c0f9921e80e7383c72280a11be2017472684d900e60c741b683a50f8e396a050c1170236047c0918de31b9e395401b805905764fea039c71f04fe0a0c15d840f1b9e112c09281ab0186378a032c0291c8a0a6c726830100120f44120403387a2383c0008e3900ca373c02c80291c8a0a6c0048e4d0602396437b8243114e21cc30d86190c3e00cc01e80730a923eac4ba80211caa15c46f180a102520302019c0651b9e00a47228e4d0602396411d8e53006600d618d82088067000471c80590052391414d80091c9a0c0437b8243114a239c01b814903e638140198527012e069c01a40338052391414d80091c9a0c0437b8243114e242c0008e390c3a186ca7f80331cb6397439292f680cb39640148e4505363934180823b0c32019c16786cd048e097418d40298012000471c861d0c3600a472d87250c12373c3ae86ef0dfe1c143838e591cba1fe4729402980ca00a412f80011c72194432282d9000a1c7c41742d99c9a136c6e782a1184900a600480011c720a1415b82b91b9e396401486f70e26549c454893f11ed019616c825f1c9a000471c84db00ca105438f82b9000a373c1508bfb0f3e307220ac6510c8a20ba032c78f0d32193c03285b685b32124728425f9c9a000471c83511ca2133434e869b08ee194c1a9821f1be2193c34c83550b6e396c12f82d910922f5216cc4ff095e383c2ca80e31caa056c572425f9a8a2f0c29280e3076e2b4212ec5270a6214cc729858b1ca9091e014800905360904453886f000238e43e1804f1cb614d46f8404f809e047c03a40c383e63812039c03d0c324b5a01ac4df089d0006000800987f23932000c0010512186416c88a710de002437e86fb0dee394c72e8e5912ea15346f18dcf005a0144365807500e6149c0d5862b1c0900260008009006a01960e08e0e806b0b6412e84131c921874207861f07c6393422888a511e60192004c4151bc6002401a81491c1d00d616c825d0826392430e840f0c3e0f8c7268451114a23cc01a80659c8a13641808482806b002414482d90186394c01a8df1048e396c000825d0826392430e840f0c3e0f8c7268451114a23cc1ac84851349002614482d90186394c01a8df1048e396c029825d0826392430e840f0c3e0f8c7268451082a378c45288f3113e21a413c82590c9e194c6e780650a160024090811f1caa383c722825f0fb60f14242c2f3090900264ca80088a17186c30f927a84bb393470784151bc60b640618e53006a2294473889f04f20a2426d844b03e638140d58dcf029226c46f88053048e4a8c12e8e5b1cb20c741938e450fb20b0c1e34415882a02ec34e86190c3e07ec0fc8039037e062a229c0390c36186430f818b180a315c0df80832955105616c80c31ca600d4453886f10e6000414482591b9e014436580751c1e373c2978e550d9602ec01a823b0c323934183841502b6070456f8df109de028a20ac31b2815030e454893f114e21bc43980010512186420a8de3005a1b54726830708a6373c02886cb00ea149c28585710185114e30c854d1cb21c5437c8e5508a6149c9cc44538d32186422946f98c3215242c4850a8d97046436546d580020a2401e80471b9e381402881ab132a1be4365c1251be2383c0e08e4488a731d428540098012381220ac61912e90b6620a82890c321b2a000c28904b218643288653086a0b6400088ad1142114c365c6fd1ca625d46f193bb060e3932229c001115a2284328865304b210d416c8415aa4a0f46018802d1c0a378c004c1f31c1d0006328865304b210d416c8e51082a0a2430c800910d2227c00092a304c639643659525006a00a4729854d1b9d0006144861900020144a9295271b9e1bf472c854d1ca50b661f395651c9100267268e51082a19443298259086a0a2434e869b0c3a187c1fc847707c6392422982d907a200248ef425f84b21a7434d861d0c3e1944329831d136611dc21a8e5107c61054724825f08a61b541e849b383820d646f893cf1cb526c601b861b0c3e02a4a75448589b612124d2c3c1078a0b0c72c86f70e2a1efc14493692a4d267e3229480932b0a2c01483ff03565004a92498f8e2e4f3c45ac8b50f41261e36d86dd0f6925862ee85e11b311db630c86a48b4b006400e810a88d719948c941c186ae084c26481e115fa25842d286b703821864a1c41c192c21f841098357099207040a19465078a0f1c3b6846b270a263c4878313130e0b2a235c21302860d5c2359465031526464c885d90baa2bb24c8cae70bc2365a4b0c3570286084c57e84c90eda08c462586c106ae11aca32818b0c8a078441d9385235610bc4b0476d84260d5c26581c122e916ae35b864f0b561a922b5c689025d07063ef81c0894f1db44c88e711f6e10047f043f5894e0fd483e446b802e006c08541c186ae) (q (ReplayFast.packedGroup 6 0x229e0728a1685c70c6c1718c2a8b7f16fc9a74867850e420a0e6c8a700e2219c48a4199833207324e4c5f528f11ef628d87bc938b00dc2ab49c38c1e1b024e0c447264d26cea348610934b1a7c421499daaa24c4421049958f160822282c1d7106a12bc282477d94ea00823b8c037012d14ee3b8877c8a1f14ec28749838b6e002a29dc8510a75143e2878d8a92af35dc6db895717b6214455d8db292af255c6d988511b6d255e6db88b916e6260c6da867912ae1d9c81b900f1a5e08bc2f88d95087e2b7c5d28dac9307213c6db495792ae159c56f495795762f6c4ab83a1072a16746da4957894640dc2dc884f1b6a403c4ce85f11b2a30cc6d6806f01c655549ba494b92324a9a49fc28d1d95235605c8468914f19b403888d4816b02e4352405f80be193c35285ab0169229633e809691174cc4445816502c1058e111816291174cc49b781608d9b3cbc18d86cc8c7f1eaca8c416580761ffa0b1c0fd0bea18fc0b287d502c5059607e87790bea222a0b1c165006e058a21cc8a5088a10e458c48a5982210f458d463f81fa17d42d9894b0d4218fa445c0fd00424dfc9f793648ff31fe4143828b127d1e763ce888b06020c0c7b6488b9ebe43f23ced08920ce0c1479f467f927243f417a90d88a3b3ec42049066838f1e740e382fb1149071e4539082811f032c047867f1116071c28e493f9dc60bec76a493985f60c042028fbc8c971924325872a9217435c1978f8491ef3c7c74e81ab1ea521de01588768ef313ac3bc48f3a1ea3d6417f90c091cf1eb43d58114916749341d440299dae435c0149094915b3a7c7b580291e8122a615a871f29e5229e3ce82f720c1229686982f521ed227e439889f05f60c047ff489f9fce0bdc7f248739fda400c17a900c90d713a427585af00151cfe3d6873f0fc921a605682ee905b19244fb446b8d5611aa408cb5516a5202e405907321960bd4874480b901642ec180904690170bec17b9058900b20dc40288428ff31fe484a82f521351fe618082fb21251de6274877900151ea63d7800b0f511abe35794ba8fb31d0493447c38fb21f0c7e147d9a9261f0e3e183fb07d243823e1cfc507ca3f02193c32721291de62fa85b08e1b1a0455984b90e924a6237dc0ad28250cb68e193e905d24e4419680b72a411be616984ad217d1bce01d9403241620a236dc75d0fa24a1a36ac5d7186d0fce36a86db1f860fcc86f46db87fe0f9c7e046d5a0b241b47d846cb8e7a12e2351c70d1105188e15a91e088b313bc2e792ba85bf0b7c1044435954e2aa44268aa487d70fac21a845923fa1a8a21ac43507d71b2c1f590170c460fe41fe8fe92ac2406a1f5c3e707d60f941f490311fda55847d446cba03a40547cd83ef07e23e9cab090248c47405480b83fb1f49040e08191588b171b9491a454d88e2498c23b445997de116420383fd1fd5116681283f91fe910d621a8b6b23960044a3e4435808a525436f82548407080c22c843508aa40022a4d11d20fe152420083ff226e47f47ee4549a23a41fc1f391108a1730045ff884d180514162d785b10f1e036c8b5884a825b04b49814501887228ca27fc2ed0d220bac0f586a489572ea44ab84ab094a12c45e144ab89562ef227dc74d105106de336926117d606dc29b44e595e236840718bd889b3212426a8d26899b0bf417f8e28894f1b6c9fe4237814a0a2c17e8236890b369c2778dc4890735a46cb88511b35119e40087f088a719f42a9444fa88a1414280860e8897129ca4a83f4886b116480b42618e2a1bdc130425d84ba3b3220ac2a51fd90f46137843485a30b4405d82fd2a1e4dda061c43d01850e961de820887470464766425d84ba42c216cc80b13050a6e022902284f30ccc19d90b284c70c6c797820884bf3b8c14c90f884bb0a9481e42478c3e3152121d441001509063408ea681870f3488340c18932127466c40a1902224e203bc30f041101ce30c864f0c8a3eaca4f803d0ab1000672680731c8a000470e869d0d36187430c861f0ca61914060847708f20f7c20784231c72392c26c82411bc6090c0ba8247008a062c6e787ff039a08ac09280c3059a08b456f83fd01422b8472992b30a5e01da123c69d0c32187c01d818b048b06fc0fc42438d3a09040fd40c18c3a187c1f080c10482392c6f18e491c9a000470e86510ca60f9421980c31b9e00ec15987fe818303046f1824180024cc470e40c18c3a187c1f08e491c9a000470e80c11b9e00ec3ff82b31c72392c20983e50002387403980bb00761ffc1428e451c9a0c1434e845303f5030630e861f07c2392472680c1018701cc722812500ce02ec72680011c3a1a7472584d903f6186430f86530c8a01140c581cd04562b02060c3e51c9501de0398e45024a009403b8e590522014403a886b04f2098c0148711018102860008e1d0c3a186c30c804912de221490b87790e8d01de0398e45052201440008e1d0c324a8c459886f00ea149c298896f1ca501ce0008e1d062a000470e80a123ea01cc6e780011c3a02849068e05004e0a1415882bf1c72392c72c80510e2a030c729853100ee21ac13c8263081e104c8f98e48818700044428e1c8143000470e86510c8a397405080c3057e20b2061c001049e3872050ce4b00e6373c70280270002387430c86530c8a06ac0e580a1050a0ac415f8e391cb2) (ReplayFast.packedGroup 6 0x42ba697cd2f1e0137366d9913b1b6f14cc77d4db5984e36ce296852f1dfd36b689f9083054a3bf26cccfed1ff60a348164d95980641ac1f48fb698070f9c1ff8fcc97ff365439a47d98dfe1f62150c2a1210a3b0415690728543366415082a31dfd2fee5fd8c0310a22ffa6ccd121054a3bc26cbd14521aa0cec7cb4d95852e0a348394d779ed63d2419d8f189ab33dac7a083351e91353e13c893d867e070449e4d3f82323b025bcd0871f020d0c83f425d84ba2de414682991d8134f655982829a632e244174d2f9dae0b6c7524d219dae3c0419d8ea496f3421477f828b216124f65bc8ffa867f24f419f90b30662435a49ed0cf226a0cd48554735a16240f415190a4867f0cfc19c909480631bdc298805100621cd2306c5b7127a183268dcf41023a3e0a66fd0af1d9a04847c1427984f242cc84a833b1f0509e666f8279066a3e6266fd0d706823e1266bc5d70b823672661d14106823e5265cc8771dc532d61458ee2969b2d347aa4c9382423e220e1c14d059106f60e181bd0cc1026e00a800f013504960928c929953443453b4b2396460a1c1499084964740f414f90b0954f2a9c1c1942b070a2b8a553caa71646308a652c0cd0411328e26b8d3117a5328689f90af22721bd4a7246878d0e038caa94c9fa2763e4c8fc90ac993b173c89c4327882e457a191c99f0ca220ba18fd4e70c6104ae0958f85063e3e0a095c323064d049609581251ecd2abe1128aae98d731ac77e81231d49326e16387252015320e6418f7a8a5307cc294482190420b3a64cc84921e529de5258a7b10a229da64bc03b282925de4bb8432992b08bc9a34075a5224eda012c02500e9324e74f81290499047e08f8e9f02363a9208fc11f024a3c62648c1dd0315323e25c8b89191b20bc324872a98a3026404e868118a1322e155829121613226095902a990f19244134c85842608c2641c11f1d650aa61548eff054e4482154c2ab05523bc263fc1ab1ee5242e485832506463e6263cc8491b210a7614e8ec10556421214ec29f053a3bfa546ca8d053a0a1c7664c7582924032639c5270c1d072626f81c898e3035c104450d8a4e1432015c531005531ae095811f1f2922d638b88b51d1118c60f786a482fb06ac0be44fd9f263e247cc8f91046613f43184c67867a20ec27f433789720f6211ac53304690c26184833698c71bfc709805927ea318c01b885b249654aa631c2bb1f5931862a78c5f8fae318a027c7dd18c100ae01586f5009e4d4c9e847e38fc6153c62f4c65806e05349fd4ae795ce25862eb8960843b087457c42bd8e120c5415e4c638e320b049374ae795ce1754a264c5f82b21852573caf90bb62b9a62ec70719010e0e1c1942a8b4316843304c5b8cce19d262bc03703f53156a5c8c211b1a0e1c6634a559af2361c2778d6e93bb277452a8d8d073e30824eecb0b13ba2b82629cd3d1b1e12d46914c4f85e60362624c037291130ee17983c898674eb46ce85d11b5d30ae2e88af6982335e42ec8ae0980b2a045ae806f163530066008cc301c203ac56e4c01951e2f340728bac96db01c45764a87950e01bc5b64bf982f6199c99e4bf58ec615f423782f0847f08fc3524bef806e4a9248fc55f123d2ade5fa8bef156e36425facbd317d2125c5e24bef894612bc6a5493783ae46b248fc6b3126e225448f951e97b70c0c7f64ba99ec241cc17e90ca904300dc8fd4669904219a25d3cceb09de33a25d2cd7109de35ea5d0d0871ed60bf486b45bf8f2a16fa5cfcb9d153601c456c4b9d80da01ac60c45258a4a35125cdcb9b195a1e546544b9b8f2e1e7c68348cf898a332c67a8d271a9a12944674b99a1d20c0c83943d190420f425bcd02f066a400a5b9d563177212845d34b6b853e3fb25abcbf922f52d5677190f70a5e43d25a9c00b01fa1de44824b4d9dc604647c44b398942125c5d547478eee45843a394c896470e246004aeb95d6226258ec0c112a12c66036806f16412b3e3548ace962f21ac9be40ed87d203b2511c4e91445119e40c8466928f00544a34a4d8ae246ea506c5271d69141e0f08506806300c45264235853208d2466c6672b0d1e8e11588cc8aef17042bb4169941a1e8a076c29502d1029e05380ec95fb1bdc6244af580ce5402514c83f14511dfe24a90688b8f171c3bf498f8b2a0d044c74aeb9246298255ec06d1df92aae22281ac914f1e7c4534a838d6e2084a884a758b4e1982530c55f14c1288e37086ed144529ce1dc8208930713a4275898294df448c865833b1f1d09b60d2826d086529b64288d1494d7002c2fa886a94c316ec75b4a5f88e24d2c23b49d193a240aa52bc06b089206d252ac3a129a9058e7238162946b16c40054a338e7a1f92518c5fb2add28be33285bb1555078e0f18162944b43cc26f911c8ee7206c40c87728923124468d84931969124624c84911979288e3d484eb2636002a50ec3bb041101e639c935300f1285e3a8897e941f1d4433e897e941b128424b8cb89417213c5054431903a10c2505c85319ad2826a19860e843313040d18218940b019c9ba4a038942127459c49f784de0b1a4fac72f0a7927ce39d930893df224c1ef49ed9f122c5c85e45818b021a924f1d01d09be40324f0c2a120b5277e1d6820893bb0e841ce8aa493a3353c6b18d4f1aa2353c2e28d58939b064421f849d24a5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa1416186ff0e8a029c8b1898e814f39046eb8df700023a4c74787170242029a3adc031050a1d6a586c6510cae0324960475ba05e3fec801875b20552bfe4008ed0925b47fc0fb880912592ad63c68761136502ae05586310ec2161c2b74a8d8fc221ac3ef80310ede1dec64791ee94173d1499a49dd90820c7a4c7c78d03de48224bfce291cc20bd400044d38e0a134a4b1c7c112bb42147b482fd21a924f683f90cf05fa3d8a3adc75b0f8a263c7bd48c390521c143b78c8e90cf4abc79446cda0561f14817437d89722302026d0711fd900c601882db009a098c0188373067e0dc409a833486e704ac1b9854286e301549fb812b0a850cd636a833f18ca1f8c0af89dd071e1f3428b85d70f1638620afd09b1c7a416a018c04d00620cd4366815f14d61dbc3bd8bfb025604ec3fc87e482bf1e0c1048bfb046a057c1be8a9a866b013436a87dd0dfe1dbc43587f8846b426c85e833521f500c60268373046a1b340188a6b02761f94096c6ff0ede1fe2018c04d06e608d436680a90176036c1b887bf0f021dbc3c1877b266a5304a108209008600fc01b8a910ff21f947ae85b9025a219c55295372136416c87d90f51dc63f1438b803090cf21445548c37187e54dc35486630f4904b62dc80db1842306c54d8c1f0fd2084c0968857021a14c42f68c188ff31cf436591528fc743dc43390ae8dab2c8c84d939f21f10cfe65a8a8d213508d602683730f021e0c1048f2f015208d409a916e846b32d43fc903c809b013411a833f127a150a19fc04d046a1b5419f47a1862e04e41e0433f8f060f0409c814317f60cfc9c181f903b6132236ac7df046a013412e813f0f060f0211ac2350daa0b6c02687e305b60f243c587a10f121e2c3bb85b910d6230c37b895d129e1cd24aec84f0bb236ea4a7ce190ba6369c3a188f98972454a37bc8530ded08d636a82db009a08d43f1c143027e37b211ac2db07921e2c11a87a19c72253a11ac2350f42178460847a19b1a1bde2eb8e188dab01341ab831d0f7e1f7c3f083b1076e082472a87810da64f5c28c913f1e9e42bc84186f729ca2bfc0288efc8a331e0436a8c351522174c2e08c2d18721464ab3867d00ca25fa36ac8510da91b4e6108a9b183630942eb91311092450213cc1fb03b608c2026c279009a0a261448543a46e0b465058cca85132fec3ef825d0f0636641e0404d809a0b6c1688f831f020a247c742db9c0a0b6c429884f18850b6e620885118890b461688e0905a20ebc104804d04c236dc0a581590da63dfc5d042d18e6a01341e4831705e60b444618db70a86253c08e82db0f8a3daa2a1c6ff0a861f8a16dc279023a346c7b58f490e2e16543ad82db156a1e82461c3a310a617a64278b0c8747145c58542d18e6a0b4485990870512448a168c04d05a2045c1e486ff07461f146db85430fc6253a1d1c317022e1bfc1d185430bd21f8e3f1854f0afe38aa2f4c5b50bd2253a1d1c11704f233641d188c31a7e3cd21d1c3a31e81230e179871705163b5c697875b118623e43d085930f161842168c04d046a25746d9908721ae052c1688f6a92bb013411a83af04c208242f486d31cbe383a369cde302963d3a2f4c7c51ca1098637f85e9296e4ffa11ac51715c1013613c89830f7e1f7c3f083b1076e08241308df91f0637dc7c28f991f023e547cb82fd0dee0a3478c82351d4a00dca7287810ede1dec0268b89254a4edc420882684c30edc3f087df0f7e09e472a8e5927ae09848599145210e450457e85dd0ba61e0461a42618f7e09e413087bf0b2a1b4c61c930f23b230d42e98c2c8da7165442885dd0da6258c4ae92150e724f3c8584e598f7e09e46108a9b1cb209868579083227e014c1304e598bae172c60d930d1839392e7258eb29cab1f7c39a4e518b2a360a4f6c1371ca10b5e392836105ad242e48589ec9ca71c7c3938695222a2082728c05d0426525a154c2a921f243a41568ee2853b0a7482d8ee3054a43e243bcee31f1243d443b90f8992721dc7bd44ab8956409a635cc6b19263b8a722c4ad1b1d373e43b8f9499b339146e7434386863362726c2930481105620a8eb29c973dec090902a969b45d434a828292f33b5c4bc8f00882b10548164979867225e208fc11f1699324e64990f69907320c8064e498a62449449d4e47a262049c7b1497992f23be2722ce451ece04647ca4e45824e048478c497983823aca02bc05712f104ae095955898a300eca3e41bd9cc639840de42958756420a149c823104a49cc628425f84be0a4c1488efe851f0a54148828f1de10a56771829521d106f60de900c9c7b0a2414390e8996b2a3465a905a804b01440124e399b6e1f8c39a4e2b8b6e184a70fceb31e52049c8154cd99092336270ec6730cfa25ba665cccb109a331a70ccdbd1af621446dc4e0f82b637b2704c25d1b3305546cc4e05984630844268c248f7b19f4ab386f10f79380611593449bfb1a546fdc82f0cfa02724a7c94f223d37c630a87432455378e6f18efc9bdb3fec759828b1fd926462ef89909b6f36dcac090a49b6f36dc1458e7d20e536de76082891de1104e55b8951223a42ac20991109b6742cc843828b1e01346642a8d1897ff36cc6db47358e6a2ffc89082892109379e7c0828b1f05378e841828b215d0d0689e90ad06823e4a6e7cefd1d3e04747524cc39986) (ReplayFast.packedGroup 6 0x1b4c9eb8519215e32840298f9482531f8412e8cd927ae1b4a028ca9124be1f843c187bf1c2604a44ba831d06960edc12e86d327ae146466f8efd00a23282094c14b06e500c6004803102521e0418786ff051e1d1490d4129837a00240189117061e1bfc86287dd02524cc40b080b323c645549c24129801200c4862830d0ea60c3c37f8128837b0024018830f0dfe0afc45e812984a6003c022811ba70a478a026c12902363e52018c25f0dfe00243b181c9009a1d140de8141006106f63a286ff046901360e4825f04f206f43c5938f00120c2c18882db2a760a1c1198157009908ce10887e30ae638620e4c25f04f206f43c5938f00120c2c17986ff0ec6013c43582110746178c3f1908321ee4504857913904660ca445081c9223d178e70c85d7129d06f613c825f0dfe00243b1878d051e1d143a1881b0e3a178c0de865f8ec6033c1d4822b0136478c9c2845d252506f61c781bd0139178e13c80090dfe0a3c3a2876304be0f240a58155075111ce74a8e911efe37e21d4c1f9270611ca143cf551e820a1c79a4373815a45ba181ce291cc20c0c6f442c58dda32a212fc25f04f20cfc16282da851f1d8c3c68aff1952458a13cc0090ec61f7443586ff0ff1097e00487630fbe0c2c57f925f13061d341e483c305b609846d9825f1efe383c6f1425f9bce3a92074c5e30cbd00c64c188f880530c6405492b0801300c43848029001200ec82288291002482c3bb8c8f0dce32a2004c029001203a410782cd05b5083e12f83a92135070e0a281fc81d300240188029059a05fa053c27903f900a60048031014e0dcc014878b03860b043aa820f051e051430580ff01d2150a147c0310052070c3a287770e1208d643588f8841f1e2c18c861503eb049410883a2838700c459a80a705b60024147410d821a083c8868df103e904361d18a77024a37c437740298012029c1b980310e120824a018aff046a0a143aa8745021a045c99881c30a8603fc005892522c6012430582110c16386436686f700520be426f90ca8def43d42b990f68d9b182c7b28f6727561212086c709021a1b34107910d0eea18540fa46cd874629dc09291630c29043602086cc814f00c43a9817e801300c400486f7021a029a37bc315077e4722004c031014e0afc42a8829062a082415e870904764cc48ea8885002634ec647876f0eea1d841e286150b5e0c745748ec51ece44fc8579141227200243e080bf07451b3618c80a901b2163443591628cbf43ec3e090f88bc71f1c3e591448753097c1d4402980521f1c86b82f91ed5169e17c8ed68753322c766402983860ea44659215115a0be4014428f851e3b3485282a72135049e59a8125824a3b8c7aa812721ed08d68e48030838708d46ac82f90bc505fe3c191c8814f1fec018c031014e098c0bf81c30b4e0dca068c0d104c5070e3a981c30fc90de60a687e481a303441bc45e3a12a0ca486b40e981d208d22d3c13704c603341bc44139ade16ec6c0437990e608221b8c13710e508de01b93348423083c0fa417f82fe029c13180310b1a1dd457f886b0e9a0b1a107c7c50f9a43ea0fad0f70f8e45020bfc17f0062029c1318373015207d43c48777058a0b1c1b88037009e1d543a2886b012e1a041be41f584c6036401b82c482ff029c13180310f021e0c3bd817f04125084a60800f1bea25fc95288410fb249a497282c910364a2404b417f814e098c0189335006e1d4c16440a78062029c1df810d87660432053c0a7151a04366a78542814f029c1ab8031075a08245468aff021a2e8455a893d109205fc7a781f50afe1dd410784d510ce084411b8231277245d40648bc0846f1ae4084820d00163042108c2c31ec23bc48529073046e432a107cd9114a21d344b141f58c221854084875510ce467c118417f8f8a0e8c6c88dcb0dee17742e58dab0bc6370a086ca8d0062029c1d680a9021a1634308861528be03642d3875500862712086c0a701522a3401883ad03ea05fc118868103e6134c32f810d0d6e083c2c3924108260b0c967420f81b2263c01b8653039505fe43580a9075a2bfc1ab8109020a13b4108820d02fe1dd4107886b15fe03541bc44f58f921f148a243798d722554591861f10824962107c86b0e9905fe35c8aff094e03640d08043006e119427a8ae91d1e44e47ef9113241205fc25c914283eb029c0548a8d00620d5c0fa820f06f2161c209c2cb10aa01542d7810c86f35124813902f20561f1455b420f90d606849ab41f590d602a41d68aff06ae1d148b181f515fe0364a24801107c210b4366841283eb076c9ac8ddd230224b2053c031075a08240538ab506f2260c5468aff03ea1c5c090857f0eb6083c11893b922ea0324263420f8d72083c608c6a510822c8e3ba878722c62e24586cc870e552ad600084cd1bd11d6e3ba89830e991c5e5468031075a08240538ba113063d3c3e283a319b20b0c2698855105216d46478dc30eea0c8e2e08e1883eb00c41d6820910ce029e01883ad151a029c2c6812193662ad434f9270814f2a3401883ad15fe0de43ad80a7046207cc0f78121058645d49dc8b0d098d048634092c903ea065426383df247d029e0188a8d075a2bfc3ad80a706f2083c35c862503e648e44ba82cb09a6215441488410242161c19192588243263caa69276814f1ae40ff8983075a)) (q (ReplayFast.packedGroup 6 0xad414489830eee0af625c882885130ad4384826b02df1d744148801066904ae3c092a4816b17042eb8d8080ff01342a7811e80a70ffc88f403b86220dca017d3ab1b4e36e42dd8dc0801307743524007816a0c3401d800700a600243ae84d3059a0b1c414823700fe02440448841101220044b786f311360cd4179878b0dce1c8441786450c8e19340b7815f1c320a24017923702564dc42a0402f8dce045c142831d0f620e9c36688c7119221c4017836f01f615041e882872496328c4a8402f993e15cc0178f9482df02d4186800700a60b3416388290de61e2c004875d09a6200419a803b0112226c048814102ae182c09587b105a2278c664404f82de0f6a01dc00700a602d4004875d009e1b6c3da8721057a0b34163882f277200ec33e92be857b002402786db000e014c16682c7007602d43ae87b50e42445415e86f311361e2c0958615009a057c55f42bd8012013c36d8007046e014a027c00700a602d4004875d0236013c1b382bd04c61c241ac805500760b044148801066a1c8441793b911490d663ae81250b524d443d986130b121c641a0c67d29910cfe53b88f8809f02d408d800700121d7415e811f009a0cfc3c4878b009e517c30887b1058a496a19fc007016a046c15e804d023e014c00484d3067e1bcc163433f8e321d5462f828f04c50af60048053000e02d411b871909a61d7457f8202846f4cc4163400780a602d4004875d000e0d6c36d87b90f6a1c8411b83b9027e04e42538949105e387416542798236070470f4237816a002400388d1062a0c5c3ae835b0f6a1c8437389870db609e40294007801202d43ae80070f6a1c843918905130e1ee436d8053046e0c5c18a83b904f3249441793b90cfa0b2ca7180a6846f09e41e2400780a602d400483b3075a001c1868aff0412046c1ac834f0eba134c9e18237067e0af419a8cd90f62184a19fc4d302361d7449e8ba909aa1e147a786130f620cd665488f8861b02d40298aff00121d7437f8719040732a43a64007816a014c1d683b30236002400383ad15fe0d641a7875d09a620a442a93c31082161c2c682370b621ecc390882f0c8a191c326899f07a2297c31891b104062742003c75d05864f2c38c80070f66161c2c685b10c92196c327882b108218c4725420f9c0e32c2093c841133d028e77e85312271014e051820f016a002416d830d00a6488c3ae86db0e321ecc07f85a9024e046a186c2db0eba1b5419f86db0e3201541b387b304c603fc19a40a3816a028c16d415f861a1f343e490f88147057c10780a2865349a43f89160861b43dc3e5913e8613364c619415f82be02d4004875d0dfe1c6447187b3024717bc09142c9823e320c635858d245625d40f9923882bf083c05a82db014602d408d820f0012057c911811f18c201320afc0090eba02d438c87b311c645f437f811b05b6083c19f804f02521f8c2f187cd02bd09e640b84a6846f19f4a898237105d095676b82fd1d8108de40d87b2841f083c05a87fb046e382416d423785b60f2418a8734841f02d4004875d0db61c6447187b32a260b6c00486db0dfe4f0c18a875d0e320d6c71c8123825223e2051c6d500a71c24107402f805e028c2b990d309f242ba026c123009a014a107c6d5041e00ec12a420da1aa0be47b440b58f0602d400487d50ed208dc00482790eba082405a876905921c249989045001a003c009804503fa23e40fd820d11cd0b263ea87d1041e1f4c3ae82631eba071c16487810f7a31745ff82ef983230c44288c2c84f31e0c00480b506ce1f5413c82378de6098c0548135046d09e610480090f5e002c3d6875d04ba09e2144c6f71ea90a1e8988f630ae644ba13cc0090faa1f4410787af016a0d9c3e98263038e0b243c093c50a320dc49ec40b58f0602d212fd21305d902d605a86f3016a1c2400487d302521f443ea875d041e41149988b89008a047c0b093d925ba029a12ec70911f1094e3398803104d08d60ed8ba284670bd4868412989d213ac51a40b580121f443ea82c70169048e0918f18816b00243ea8783016a08cc3d7800b025108ce1048e130d220cf46f08303284504a63bd875d0f5a23e205ac0090fa21f5436a877b0eba04ac5fd87af0f5a002c47c40539f12047487b40518ec6319a018c85b0ec602d2004c0090ec600c409480e900a229dc02941c983c234aa091cf5502463d9a0ded29d014d04a6004925f130600c43b1805389a6014a08dc3a30a2e17a457040b58f1a1c1459340518012014418787092662226c8aa800f023501463c0805080cb00549904051806201443f28783041200243b18a9100ca17d405c80b51bc20c0ca1183a905de02dc70081fa816b1d8c3bd8a6b17121f942fa885b1c2604ec41d837708c6119c928872b0c9e195446a40658062014400487830412019405991e3025237841818243001200c43c180650166478c59387630ef62e2441d84b90e56078428f80b482531e0ca6088c280cb260c46140518f061dec00487630fc221ac5488b8900a20ed496e830923ca54c419e4053991e20a2028c7e110d600243b1877b00622e24548925f0f0601441db869123ca0cf414485b3002a003c41d8cc312e20d0402993b7104e12e4395864f0caa13fa029c25d0aaa36d2028c00900620144548925f0fc21e0c3df83c1063a0d2c09480651caa) (ReplayFast.packedGroup 6 0x31ac2a5805918c600dc9fa928308e60dd4215824102b20a4c1c78e60829b260c2c6812113661ddc09140cd8e3e1bfc3ae82c504a102de3a98079800e0aec15c80610eaa046c03c811e81370dcc771407998d6018e2c6861480c301840a687d5000e01e404d8153029604a406680631c26053c9118a9112ea10543df811717f6365c6908c93016d0536003807900c2033404d831705fa054c0a5812900c6384c0a79223029a45d440e8901105220bc15087f30cfa142c6cb82d107550536709922304ca09f42c884a70ae210542858d971a4202dc1688e4880c71c7c37f925d0fbe1d5c0318453029324944ba40cd813601840a7814b00f2488c1db82db082a026c0308317076e001c1aa8153029e01e4130902b205e3dfc7bd406180f2026c9118061019a097c709890b02921f940a6829d17f5097e06680610ef2026c00381490fca18042fa877b0ede2e2406580c511f215bc13b81dd024f049c414414980c21de4096412389722692066c0070656018604d80611c26001c48282c106190186003807901360334104806124460522030d2230e3e1bfc3ab867d15fe048c4c186ef24d21d8c3b0897f1bea0184139835880c31c7c0308823290d048e37f871f0eba048c3d940cd819a026a0a4c2db053a31d40a48b6b205905663bb878905ad048e392812311c5026e0ac876f0f0201e412f809b077a0edc8e482090fc21f7c4c18a910e920af4414882f115618fc4208ddb0c8a191c27f8f4f065e05544334377874e35e2197c2a11b9a309a015c29d065e00ac1bb84d711650df62d38e9e8137056412f807906fa026c3f286010bea472413180b90412378418188291082083a1ecc76f0579026e1be815904be260c03c80070e3e1f740b0940327ea098c37f87630dde1bfc3b1881f0e1a22ac365809b07b2478a1bec78302b10a7e55b828682b30a7c12f898300f2001c16d84d302b20f0c2a1830b062a1ddc53782511b2e0a8c209908684a31c7c3ab867d06f90566269835106920ebc104815904a22ea45d0895d127a1f0426a8c7882b30ebc104834906a2134c38f875723922ea45d0893d09aa21246c887c51e9e05640ad84df1e1633d42238b6889bf349c9fc8441010a2da2209cf81067641221d5c2a10a1630bc6208b1f181a30f469085332af10a7e03c82db04be260c00384d3075603a44148855055231441318763171220bc33e829f0cbe1e3214fc2a90f160a7c0ab8fda853f0a7c2da802e8757134c4c1871f0eae19f41be87770ec6188c131429fa1ee420c14f913e85af1c7c47c425f80f2001c392825f0faa1f4c0b0800506c20594131425f800e1c943ae82d704bd0bf6392875d05af0d543da425f800e0b5c392875d04c61c2416288f880f3001c142825f05720adc1df83b300f2054c70983ab0a8634846cb82d105fa15c42c78e49016d0bf6003825f057201e40a983ab0766384c1df85431b2e0b441dc82b7022e129c6cb8d2102520a1426988551a320af46409433016e00bc6e742d189ea1f048a040b785fa44f203cc25f077208241d983bf000e0adc15c82b1050a045c1d589830a860b4405b80790bf6346205bc76305da1a4405b84d310522e24093c127105d01e62b88d2117522e844ae87c11c920bf42c485831e9e16cc2998d9f105201e42ca862b18fd0bf67c9833b21a10b4612f83b3077e0eac2a189830772082400382b705720ac414284131a422e844ae8d770f820b44293873912be21bc9e98f8505fa3e02168c00704be0ae41df83b90756260c20982d10e0e25ec91c949e8827129c1edc76305790b4612f83b9077e129c1d58209000e0adc15c82b1174225743e08983057a21543b0943305a200bc7a743ab84be0ecc1df800706f31d743db425584aa3a7a197ccb91f1100ae89a8f9100563be2144cc9921f5097e1978289000e097c1d582bb06f10eae12f83ab26620b3a1d5c75305110e9e20985cf0b7a35aa1b9ced705ea3b02119d081046643d212fc373065e0a24003825f05660aec3f2815704123cbc3b183a884bf0a24197837304121de43df8285022e058499187dd0c0e0b3c8f383a30ec6097c3b1800704d60af21d1c877121608341a1837109be22cc1bbc6f50e721ccc29887131e010d0e1a18f64805b3d94840913b005a43d21b9c78305110dc68918f610a06432a1a1d13d0a064342197c289000e0cae3bc872506531d743bd88f8861f1bf41d5402d805a4d52175cba51b110a260038289120a0b041758e13061b242c2a142eb800e0a2448282c10a86242c3b1830f061a0bac8f286910e3e1c9c41d80b7133e20ba187c00705122414160854312160c3c3c4878b05e61d8c142832b16f223e4372871f2ab603a404892d3065213f2195c7630f1246bc163826f1e26132a194c32921f60d0c8794329865e0cac89a42c7971212e419442c18eba1c944c3858b0ddd0a26003826904d60b04104828913060c3499882c70ec61d843af8df512fe0d66004927a861b0c3413184d3051d0c364c18aff22c61c2415a82b30dde05843b0888505a334ec42a9446858f0a244c1800704d62bfc25c84fa8513001c135875d15fe0a243708ca88513001c135875d0f660b0416b828904c62bfc10484b90dde269416385b102a221ca163c6490cb64a6a160c0cd000e09ac16082630ec60d844c184b90f12454a160c00704d6))) (q (q (ReplayFast.packedGroup 6 0x150c1bc80e90246049c137895102560304512412b9b222d9c67984b3087a4472093ca77056a20a44208801050612e440e8761105e267c8d8948a8247001c15a88292662013401581230e4e09bc41784cb0cfa03f4109821502ce049c2bf860a8247001c15a804d06f203a453b88410056017414184b9249e1d843228647133e0854032ca2909910136015800706be0db4135804d00ca0aec15980e904c64dac01b80a9136220a499a807f94ee2004420916102550196003802b06d20db4026835f00ca0b3c13187550ea6018c08d886b00fe133c3c28efd191243da03fc02b000e0d7c13184d300fe1ddc10481ef12fe04866fa920880ff09ac47c4065800e09ac15a806500f30f64009904480cb001c15a882900560db4074804d04d629dc40493311002458c01d81f4809b001c015835f009a018609a82b304c501661a190f4809b001c015836906da03fc00580fb04d6099c1af84d324d2013407482cf10520f6415e933110021dd43bb8a5f110a386455b8d3b0c160a1a026c0fb01fe099c1b4836d06be22a43aa875304c604ec09b8211099e25446c68d9117a6542c25a9130800b0014393805924ba2d346fd402b800e01e402682b7005618244c1805924ba03bc03080b6809b001c03c805900560184026800501de497437380b6809b001c03c80590056018415d82b3169a047c4c1804d0f061dbc3a480af04be0194090404d800e01e402c802b05762d341598061009a394c4108d390505013603c800700560aec030811f0246260c26982b304c601343b1807f17124452091c0610235047e02c82bb169a20a4159875d0e4a326c25c8d390026025a051c1e108ed01e60158061000e01e43bd87810f061dbc54882090146047c7099223284253044ba925d04fe09ec5c487250e5204b43f085b5105220bc09188410c8a191c18f8e4a825b0564485829d115e2ff208fc0a300f21e0c548876f0f02018408f87df0faa1f848e48cd902472b7c4c182a110aa02bc54f8a9d0b6a2934550411f814601e40158007023e048c92e814c82471e0c0068015208a04868f28262814701e43b787830f021dec0158061000e1d4c05194c1171223e4392872904de048498587e1105e21042da86450c8e1934952831f007e06a46ee886d0955048603c877b0ede01843c08783014653045c493310ea6097a051c007005601e43a9878304122a443b7878100c2028c3ea82b126161f844c180af07b233646ed8ab30c8a191c0288f4f1b9a4b42051c0790ea6001c05181290fca1c941ec40a380f21d4c3c1800715221e043df802b00c21f4c0918729023e0a14104870f0c1a1a441d14079805601840038079078e24142a1811b0582047c709890a80f300ac03080a300f20c5c1e2407980f20184635811a80f3028c03c80610b1a48ac27387070291028e03080a319b2046a051c0790056018409080a307890486030811f0235028e3c587890eee48aca2f84e71a6101fe42a86150c261dd42bf87b70b6d00ee387922a805700ac0518007056e0d544c1807f00c200ec015800701460adc1aa898300fe01841e48777016d028e096802b00c204843c0876f0ef6001c1da92230fc20d544c1835100fe2a4447c89750e5215542da80a31b5a373424183a719ae2bc44288aec814715543c093d90da60bbc28c80a31e110486015812d062e001c1aa898306a201fc03083c9164a09ac0908aff10aa34648b185b508ca2ba488991412262447c20884d8825b001c015835506920d4403f8061025a1f841da83b119b208249ec91c919b225747a78255127a2e84152853310923e04578859523b22c0a096c007005601fc030811b19b2048416d83c9062a0a82090c355130609ac1d682bd0eea0482095d163254902be2698b89115500ee3b780b68057001c030807f007600ac02c80af250645d434a8280815f001c030807f007600ac0b280af1306098c3b180b789a60af45c48dfc815f01641b08dd322ea4a0c64b8262805701fc01d802b24460a7409680b70fca16344c18061000e1dec3c1876f152205341048975190607bc47c872904ea183434c86930d3e02bc2b7812b23b2293c177941b02b3026c7ae853104650536030878327b2472414e402b823e01fc09680b70fca16e4074898300760c7403080070ef61e0c3b7817f152208245c4829d04c62b7c54c8f3b27722a941ae802b14fa05ec95d412d807601fc03080070e4a04b43e9812918d64f6414e87090eba23e2096c0070e4a1d7409686e1058904b601d807f00c204b4911829d059210d2096c00706c21c943ae825d04c500ee03f8061000e04b415984d3029a05644c187e502de163401d825f0ca2195c3b98b8904121d843af86310fd1097e96e88ab104105be003806100fe04b40a68159130609ac15983db04c5056641482b304d21f4c1b0812911ca098c96e88ab0ee1053603f8007025a215441484d3056609ac030814d13060af4934880122c2458c3b1943304120484131847312fe2fba0a6c4d302dd04b6003826b00fe018405b812d02471f944c1877b0f021dbc548812324b6192433e949f0c1904b605b800704d61f4c0948328816f01fc03082c9023501fe03f87d1130604b203fc0b70dfe001c38f806100fe0d544c183c90eee23e2066c21d161501fe05b80070e3e1bfc3ab8061019a260c08d807f029a) (ReplayFast.packedGroup 6 0x206c95040f18bea03c432e819d02c503c607e80f103c5086e40a84b3177d085635d8e19109a35f2109c84d1a9904fe2eb813e84231e7c9c5420d8b82048a047c0cf011d080e0948858823f16ec08f402f861200ba09dc117132100a609d80288013187c00441f587f2300a0e9c67d1461073640c8252838720dc23341bd8252222a0dacfb5065906a633681cc811f50bc047417f889e25ca0bec10900164b520b7c83f25dd059e3aa8d1882bf173c56c41598b9635d20a6c7250fc901e624b807880b3088ca8d80590435052633193ea8283172c098413f8d5202fc3d241358bba175c6b4412d92a201ac69c8b9082571254244411f89de1aac08f4127923a27ba092c44100e2108498881b481a303445444027804e05f2091c0e32aaa21e405f9544821f19b4087411f8a2a25aa087c6ab02f613bc3f38674821b40842da40ef903a066c21940e983224ada068cad5159253a454940c391c2171a060c18f0936561205bcda329d2354a02ecbc100b902c690788492aa9026e3338ef481231ec49c0408989462ce203fc5cd0a2101e625784ad175901a65c693df182501860a983c480bb01747218d26805b2b940168a8e80bf2f3c2578d4680bb1af49ee8bbc80b3068c262404d968e2edc5988ce480772b2ca748ade805b12bc568402b918a0d12003cb1918610016003802b005a00ec09f8353056e001201dc03b005600b492f800706a601343c1820900b21e8402f83c080b3013401683bf000e1f543f0886b0f021dbc3c1803b0056497c1a984c300ba47bc02c8a910e1a02bc1ec88011082376c13791ab021e4e9c350806101b2282c008803f08ca07042a680691b9a120c0e992d10bae34a46a880c319f101a677e8fdf223e3f448da81ab168101861048ba110ce070452f893d08ca212424888ce809b00ec003802b005a0d4c261804d078e050c20a82da809b001c026826f005a00ec015925f06a6130c41484d310020cd43bb8060809b001c016803b0056497c1a984c300ba459c1418727105e0134030c209078a04e402fc14310cd013633e854324be0ee418b878b0236517c13c89791c8e013427a8b1d0f0901368a0833921a500ee00391bf005b001c016802b009a00ec0b292210dce03bc02e925d00be098c8d49383027a02da026c03b000e00ac016835f009a098c02fc135189226c401b936b00be066c726917480bf04d4624869529e5013601681650077001c016802b0076017492e8535009a488c709829d05b61e0c54887e5041225d409d815926da17b4177404d800e00b4015803b00ba49740268263053a2cac3c182da809b001c016802b0076017492e804c8077001c02f8275005a00ec911802b06be14d402e80610f021e0c3b7877b041201a4a6088f880d337d44bf80a901fe29ac2b7926906b10186030800700be09d4016803b244600ac16d829d0dfe1d5c33e881d06be20ac40083350eee08241c7809b13c2202a030c02d0076488c003802b0a6a0b6c14e86ff01760d7c09b80ff0276002c10880d11b86386449289e31b1a4cdc6c4405f805a00ec911800700560d7c02e94f327f20a7416d8a910f0625d4104815906820bba01dc02b0076001c1af826304ea1c2402f86ed0dd6004c8228ca880bf00b40bf802d000e0b6c38482a904a21ddc8e4403b8056001c1af8263005a53cc37286e3007605fc003802b005a14d438491c9242e1e2c086403b8056001c1af8263005a01749fc853500be1f943c1803a80bf00ac07d800706be098c016870900ba4fe41b4949b0a6a03a4132923900be559c4b791c90ffe1e2c5278e1908e20a7a02fc007005600b41af82630e12526c0e1404d805a0aa40bf82da807705148eb402d800e00ac016803b23de0174026805905661e043c18841165646ac131806122dd01664ff8d3c807700b48f78753059e001c015805d009a2d3414287810f061dbc9988a91208a01e4400884100920824595920d00221c941378ab31a7600ec1ef8645014e1f94a06800f0f7e045c0a285f500b2278c8ee856f0d4a08540f388cf05120dc410685311a3a33a421e8b5c80770df4771402d800e00ac026803b056600b402e82bb169a20a408f80e914ee017c9b580370152243c4d88821082e01fc33e824880bf001c01d82bb005a013408f80e900560acc53b84d300ba2d341318763171220bc33e81bc805b001c01d84d3057620a415982850056045c0308141026a0244044813d0ec62cac0af89e305e6292c6b88b89205a20bc33992e31b1200b427984f10a5a0a5487b403b809a00ac01d94ad1a72001c13782cf00d2134c02e80c10db6150c08d812704c63b7c9b68063042221ac492926912ea017c4f18c8916aa35c202fc4d301621adc02f833f0ec216ba060c04d005600eca568d39000e09bc167806909a61b6c08d812704c627b40318f0b13c608443c28d71157a2d9a01dc0070056017402682b5169a20a403493311012029c08d920d024a1e2c01d4069809a00ac06094ad1a72001c13782cf022e134c14286db0a86048c211812704c63b7c09d8137042221ac78584cf16ce35c4492806912ea2d547f68873061e40a2093c7632352080c16283368247134c015812304c604ec09b821110d6278c6c68d71124a49a4287897508ce458c70c8ba51939048e3b1828f058a0b1a060c0070056017402682b5169a)) (q (ReplayFast.packedGroup 6 0x271a052c0e105890256097867915620294273800b025e0254a61825d01b226bc520806d0bbe000c2f289db031e139c00594c3148219b452886d904864ecc5168efb1662225c5f5888f14290366052812f012a036442789be81b3139c00594c3133603644278a5c81b30364222829281b3063c00586b709d6186c4278f11110e46dc04f9423147d0296273800b025e0254a6180d905e6138c52589931376296c03681bb13e240dc1cd84490b7217945328a7b0bf213bc50692ad1dce06dc112817902ee0f1c186889710f6279c18e8edb166204cc09880a505aa037c43241bb9376139c005812f012a530c52d806d149603640dd88d712b24674112903713ce16e4070849f058906ee81b83ad0bf2002c2f28a6509ce530c52d806d09de3bec26e8ee6833314b478340958cf2024c00580130032025404b85eb0eaa06620bec17b155504be5978a7681b3082437586e10f1a03642c6903703b2090c59780991471036637586e10f1a509404980d92ae2029a04cc47d0009024e049809900161adca139383025e065c0be910e825f1bb400f800b0d6e509c049809927060f8c8ce84e70db20174263812f145628fc9a18a1e825f04bc0dd8851144d06ee09781bb10a227920ddc12f0376214451b41bb8326205400584eb09d2075c4a985050b7206ea097c00b09d613a44ed8a21145a0d540c988150b721412049c221012504a626e8004812708b404c800b0d6e509c009801f003a1b8400c82430252024c1a2805d098e1e2c1048257282624f423e8481142504a600584eb0dd613a400e86e70032042c3cd85b70fa61ed2049c22d0132004c00f801d003204a409781bf280e024c3c18614837f002c11686b7284e0264094812f0b721bb400f83df09ce414434084eb0c3613a43c18359037e06e40f6922b0cc21a9441182d686b3090c0fd81d10dda007c1ef805d098e0da40ddca1b142228643fa89d6825f004c37586e104ae04bc3f0878c825f090c00e8f31041104a609481bb10d5036600584e709d6349204cc00b0d6e13ac30d94230131035e00585e70f5e21aa04cc6e101b2035c00982570032007c37d812f0016082404c817d0d6e509c02e84c7204e0c267f782fb20090b5e1fa86eb0dda1b9c37082d6825f002c34080d9025e1adca138308868b26bc524834713b50c2630d84eb00161adc31881f301ae1bb400f83df0dc2004c12b834510823f4a097c22d29bd036645c812f013205f406c898301b621ac2dc801d002602ec00f80190612285450d80051346134426e856a825f02640be80d910d616e427390510176002c35b94271172090c02e8355025e00121aaca4913b6288452393b1145904be4c180db10d616e426e835908f604bc51b868913b105f6009801f02fa1892149c84f143d0366376800b0d6e509c00f83df0132007400980d927ca22e404c800b0d6e509c263805d052604a4376801f07be1ebc30a83450126007400f80190026501c2a481f503e60faa149c0990377002c2d4867b068a0dbc3d786b7284e090c02e86ed00161adca13801f07be1a0427380130c3613a41aa8361027606642a98093052606ec59a836983ea15221b0d13106bf44641f2912886ab1bb400586b7284e007c1ef8013003a00641fa9407012604ec8a6913107e244621a2ca1b142a214450f4343944e205453c4333801624142f38128846f42fc84e83331f15026604c800b0dd613a437382370f6a54b211bc7810133004c340800b0d6e139c30d84e900320d0c50b823701320d141aa879a846f002c00e801301b20d0c35b94270dce00641418753077608da1acc9a308f626a21a2c00b0d02139c00e80130686285c45c86e700321adca1382830c36007c274940701320d141aac19704424b1433043458032004c04c800b09d613a400e810b0b6e1f6c3eb83d527c227aa1a1c00b0d6e509c275861b04ba4604a1184c486830d045d58cbd094632da1a0c341093e4fc21a0cbc709422f0a0e5c49509262eba0b9c681033605cc25d81cb006e4aaa05ec1e1017a189a19fc1db13950cee30392fe8673064498a4337897619a443a4335906a20540c981d729a2141207bc0f70f210cbe57a8f0f24aa3b120cec19d06ed0cb63718a830add0cae137949086530bfc85f431b9e4e3ca41808f20861f4abc9c98866861b0d3c1a68982800f001c554412583220492184c9d7004107ae0f582e1247d0bf6008801f02da25da177c4e712da002a09dc13b15ce2bb46158b0a85af166493442d18e8a55aa0facfcb03ea0fec1f28fb285933f747e783e51fad0b1e0c494048277258409d42c5a8c6554a160c1a7050a01ac942413b8276369c2e98db8857b034ca5f42bb99763054070931e8573038c2df42b782f205dc42e42b58e7609a2154d1ef05431fcc128429f896e523a14ed205114d0a56359893728090a3e3a29572833313a427385508107020c0cc42898ada2fda143c8290836314420640fd8cfa03f2140c81b2ad1094e2ef825284ff1aa4353895684fb1ddc8b08b89249109ee03886d084f342fc880833b1f1509ce02392ea84d3199c314426784fa09ec372922e84cb4e14aba80450635098635485d7287d097e709938484bb169448242558b9e36f2129c39f260d0946a6e918508d5092603789f48467213467a41e3a2d233b20ced53d2a85058e2e58d8281fb) (q (ReplayFast.packedGroup 6 0x335424c8b830322103c222817b0cce076c2068989265e2fac47f863908f607dc1f88d62881b335424c8b83081a358c23d83cd1e260824169845b11d6237445f88151b9510364368b830322103c222817b03b60fc659387f30c422e0c9a2846d247e47943c593331b710fae2368e13247d0f8e25d948487b7078441d8e1487b300041ec82f705ea38a21ecce6105f638821eac03f03e2496495243c9a68a0c8a0b9d00f02e50ef61e483bd060a0bdc74d43c987aa0c1417f83c887ab23dc17b8f4703563c721e4d0bb03563ef21dece9d05fe3b520b9c9110f19002e0058172866f002c19b43bb8016471a07bc00b01ed0af600582bc84fb002c13e40af801602ba1dcc00b24b50c9e0058326875b002c3a342e380160b8a1d5c00b0d950e8e005853a871f002c386437d80162e221bcc00b09f50dde005925081eb002c07a4081801602021bac00b082d060e005818286e7002c3d1437180164aaa1b7c00b0e910db6005927a86d3002c9b841a1801606821b0c00b08310d66005874c86ab002c2b243458016476a1a1c00b24d10cce00587ba864b002c25c432380164732186c00b23110bbe005919085af002c8b142d580164582149c00b0ddd008600580208507147482d425d887210ec2218447169501e603c94ef17a9096ea858d6f1b0217146c6424391262474932423f8016105c6ee422d848e08fa10ed053060e3d420efce311c661a92066c21d03be0c8c066821d8d9e08742e485cd15ed08763678af30bc236ba0efcdc1043a175c6d840fd801603f425c41c59e2608220dfc7e1206d06ee222847b025505de23d8004824707d46ca40f3a8b20822026c04d176e04bc55d8d10809b04bc688817719e606ec56480f3031e04bc6888d15094607fc81b85b9038a013467d917f122206fc6838d010c6a038c091855f2aaa554c1048887112e226452b88dd124630342cd8d391736254426393e5087e407a026c1c5025e344433c8cf303762b240c78d15094619b40268d01272a1a1c683404d83762b24036812f1a2240dc2dc804d112a225c39d926117d6227468681d988d61fcc00e404d99e604bc68890370b72069c68a84a303fe01349368b2708ba1a1434687f31a1a13bc5f6846a838b33cc0978d11206e16e433c81bb159203cc0c781a703fe345440786370c7a20540df895119f6030c68393951a0207148db804d25f651ea0e2c06d121a221c469889d1a1906fe67981bb1592063c0978d111a2a128c8bf89111a0e533468041bb825e159c68840f3837604bc07941bb9a2a128c0978d11045e2b240dd87890e0e1e1c3828209288a34045938d0d017e339423e945303e63d8a0ddc00b1a2a128c0978d11045a2d1c0c7822f159206ec0df8679206e200440485b91a1a199c0e281e1260a1bbc0ec8887236e555497d8d07195a4e5417341d9825e344433c8a57051e30320e2c00b025e34441168b47045e2b2468a81bb037e202468688010cf2210425186b519ca1dfc606828f0972458c8b087611a02082405f847d1ec63a2c31841bf825e344433c882a8377002c0dd8eef108506ee0058651094604bc68886b50fd6207440d8b8912a24584514843f0412339423e911c836f45e41044179844a4d5a0bbc8b9168d035e11580d682bb134c42092590f1904be5368cf281e7467468840d9a6c2082206bc00b0766023434087a3038a020c079815c812b20ec7da409383be3b7200fc00b04561e8c9c1401d8016134c33c88c0803311fc002401383b608940fc400b80160064097400b802617cc005401980162b14049801f003a0064274800b002653dc46b877901b62d4c1778a4913b6290c25b87310b9e4d7caa940938032294200fc0191492007400c84e90016004ca7b88d716a617d435b84e705de007ca1390510996288452193b30b9e451c25889da803f00644e3401d8032004c5348a408033004c53480190fee296200cc4e90016004ca7b88d716a629a435b84e7012600644e989e9284e0bbc1159051093e132c72790328033024c274800b002653dc46b84a110a21ac4274800b002653dc46b8a6b0f1e2d4c2fa86b709ce007c00e86e70032273c4f2942720a20bbc04a8a2706860a0c2658a7114c6064c425861709de19944c690b5228e24cc12d852b24fa3c0a049c4e90016004ca7b8b53012621444f282ef14c629140878a1a812b20d41218a36812713a4005801329ee235c3bc80db16a629e44f482ef093e554c53391b70e62173ca8e40138016004c00c8093012a03640bc809702ee06dc0dd8a59149201b40ec85e701ae0ccc53c886b11ae1f540df41d9812a05e40bb81bb14b206dc53180d9149229145008a1a837f0e242508eb1190a3b920ddc97d012906de0bb809500162b144dc417782ee26fc06c809502ee1e040bc84e70026007c00e80190db21df452e8a6714a2280450f417790a205da0bcc00b09ce283a0bbc17701b219ac04a809309ce1bac00e89af13b6288c36c878111ae291c52182430bae463c99d8a2d05e225044a28833095a228c93081790f1e212c31e881514422ccc33e88d3148105e64d7866b231e253443f800b09ce004c2758019130654d406d8097148201b42778d371db60c94786417781b219ac04a8851135e1e04521918f128246dc59882431459036604a80930016271c56288bb139d025604980950c86) (ReplayFast.packedGroup 6 0x57a29dc53b15c217640bb453b8bae175457141638a6a058c571420381f6080a29ac5351b02173457045358bc2172456e452b8ede0e3a28ed1fd1f8d14663ef917487730edc33e87510c0e1cfc3bd876f0771145e69a8cf08a231e047d5450ba31e545a113c5cb0f3e089a26cc1871682240c8cb8ce90b96078a24ac7811a05120e251849519cd110e6528a96866343fc84f83312185079e0f3923f08ee12f493243eb83ce12fc9a6420d8e560a4a103d0f31ec60be4867412f844603c208ccb8708862d9c5938801009a0834240812f07e20a045b38443164e20245bf8b750d5621440bb90370b72136411786b50fe603440f083eb1626128c5b7949f09de50f423580bb124e24ac0fd91b71236538c2ba868d0aba081ca1181191bb1110e5b38b59009a11ec106cb6710a205dc0238b7f206e16e433c84d9045e03441f58b13094600743f9880108860fc416b8b75017e08344c2848288870a041478b6f013a2c7c03784431de113665b3919d10a205da241cb7b0bd62dba1e7c22326ce0f3c0ed86b908764e941ed93410c4e120c26c923e87d72d9c4288abb02ed0d1e2238c22866b22e401841058442041214ac481033711fc6a5412f89022652082c85f066900c60bb80311b2204bc0028c7d1b9211ec2408d67132a2c9c6de87f310020fc412882811b5500c6018817710a231f46c4403182ee214408281e1164e00140cd833517a60a54571822b087602f4436938308da00c491f433583c208842fe927507d64dca17ac46d247d0a564a88815164e1fcc6798663032612d49ed8d83052a35ec8c785d712824acc46c8c6e852b1adc0ff883b03c20d1c2b18a8503f2163443694b10c9e07542d8419b964e201c3f9883b03c2007c0cd917515460cdc5718bd319921b6c25b93db1b061adc14a8d7b068e2a14a7081f913623c2a14ac0e104a2175c6b8868928ea0822082c17710a2352c0028295020a11fc67941059a96254425482f501e626546bd810517a6075c0c984a9102a1a9c33186170d5a4a2c9948895112e16e4a3789350a260cd2082c1db22ee189493a84c5020a0cca17ac22b04422b8c5e983470326075c6348d7a852b352c12087f319e611fc4ca82091af609446b84209852a082213ec27d04110bce17982f480630bcc0184507a96a08221eac2f307a905ce17981728a0b0bcc434409585e60252281d4d304110186179806082bb0bcc0ae41eb83d6082215ec2bd041106560ca820884cb099410444ff85e6316227ec2f32841083e179820e80a30bcc02843a985e60ea227dcb5704110eb61d6820885c70b8c10441b585e606d2253c2f3094d13e617986a289eb0bcc37944f385e632c2278c2f3282113ae17991e289d30bcc592424f85e6093a273c2f323c1138e179921c89bf0bcc2c244dd85e62c2226cc2f3188d135e17991f489ab0bcc44144c39776082225cc2f30ed512c61798fb489570bcc9f4449785e61a42249c2f30a0d1236179920a89134a041044485aa920822241c2f31f4511ce179950488e3531410441cf85e6073a19ec2f30679119e17992d888cb4f94104445ba8ce0822227d44b04111106a2e8208887737cc104443985e6375221ac2f323c910ae179920c88430bcc232441b85e64b0220cc2f32381105617991f2882345ec104440d8eee082218cc31904110c5618a82088497092c104425785e6095a189c31304110c5e18b820886230c4410440d381a60822185c30b0411031e063820887830bcc1e043c385e60f0a174c2f305d10f1617983c487630ec410443af875e0822176c2f305d90b863c4820885ab0b84104429584820a0440082d484fb20dc4208194808f312c337923910121b6440282951086011c41c858925d609f433843f185aa082214ac707101a51120bfc55d0af503460bb80d10ace2aec54940d181a2159c58740d18ace2b8c251903702fe034456f85890db1034645c8a8907e207fc068417fa06e2b8c45c8a8915f205fc58085eb15de32cc56f810f009905fe57c90370cf2164c2af860f052a2b7c404817f100a210c13e88390ce10a5625188b91512185c355829515aa0fc65938b9500990a5641a829481eb03d458b42f5950a4b020cbc2f905ea3d8c998907e82ef05dc6e541958f1209f20bbc1951ac601340bb8d8c832b36340ca8d8d032e2e0c0268445082a08245698f1319aa262425083f1081a25421f8cd8d032e10541048ad307e211746e24197882a08246c6841103b646040cb8221009a001423d81f928b2358c43684bd12522c9c0c0947e832b06545f24411809a2f946c681950821105e24e935c882b01346c6841389020012208c4111b190656026845d1b8a00142688b270fe612044588209170606541159466832b001424082090eee1e2c2688dc5164e1fcc4588b8302522c2c0ca8cd5161636e46e28b270e0a1fcc192837d0826254497e88950e7611ac1408da688271a046dc819b22ea0a3c140871d078e527c2429194832b001424082090f1636e43bb84d1164e1fcc4588b8309b61c1441d94d327ca372c4a883cb2aca499440a868106fa064c20f819511b6237c39d848d08d6541c6d380e324f2370a208c1771ac5103625e883b0146247492f90ea87e32e0c0bd866719aa12641f88223265e26244448beb0e7623fc31c847b0902358c1048b270f161fcc99e8db887e3))))) (q (q (q (ReplayFast.packedGroup 6 0x1e046758679010e016408b8457158a40dc45c8bb11802403c67685b916821acc674818f0a2a19b4061892110c6203c1b1408780b2045c046808719e21e0422b88b919d62ec48078b4119d2063c03685d30cda022c67680e3166e14540738a2f0b0a1cb4431857702ea33bc24781cd0cf22acc0e88ce105b205bc149408ba01e22e42f887af0d82000c086864929b2153a043c08d010e2ec402c8cf50b3a2a44677808b0e1633b2045c6a70cc60164046878119d6175c05f918f128624640bf944f174e215a043c18703b601640468087152233bc35384d90116029e05381370e7a1eb40a6836c814f200440383770f5228ca045c94d10fe25145f5808d168219ac02c837b076a301c035955119b626d49548ced01b60502043c5b9011a061c5a0866b03b601645488cef260625144a68beb10fe021c1bd83b5180e55440358cdb0262036c9544087811a2a44677859d0b72061c02c81170d76021c0538175268a159495992cd09d5021e0468a9119de061c5a081db0176021c06a808d19d6016442b933703c62e9a043c0bb0b7202345488cef2606250430b8cf50cd61ab402c8117010e4aa466d8815032224c42898781266a1f4c6758103266e33b2043c059022e040499a4059811a04fc0458bb100b20edc101822306aa4dca02cc08d01162ec409f822919e204bc1118599030e07149b98ced19d6021c065835509e216f402c92010272071a045c08d04c233c40ff813f040233b42fa8cf515221e040458cef19d633a4a4f8ba70b9e0c6c24c84b7228e13241508b26863717d41db89c90f5e1f942b483ab13490806046826119e22a4467a8cef0c2e198c3c08ceb063633a45298633128221144239205206a31dc1008a60863702341308cf1027e1e0467585bd19ea0ee42cf849881171d4433e8a910f024a54507808b1f550986362813f811a2b0206bc77b01720df445540b98dc602e2046c099011a514406b80990d762144002840109a22a44687852b169204fc5dc93db031e34243c0811f1a060984607413f81321aec002885101ae04fc2ce9509039f12f448e8113016702cc21a413f83b6026442886bb1522343c331812901ae4aa42ce80db027e125209bc5731085047e8f7854d0b15035e2ce80d701321aec00288512a11035e54880990d7602340f08781164e2004210923f08ce035c0c383eb086a384c9a280a681af14ac11840998a56026205cc6e906ed02662b8808d0b3a02e411893410132338c9c1886d10764f8c1ea40b98b3a035c0468571017213b4002847d19c60fac3c08b270fda108205cc08d0ae22b1c0c38b45181601ac224839501ae344c5488d0b0cce047c05c8cdd0322205424e89cd2aa211f44438ce311b2407c1f540b981ae1ae42b884c1136a02e404c8ce281731e04a1180b90225047e322861d0ae9035e2b88187168a1ae40468ac71a2612641c484a1000a2a44685866701ae302c4ce8cdd0b3a11f41e08ce3097a399424940d78b3a15c45488d0b080200140c38b4503b60234563847d19c620ec3c08b2719fe1fcc40086ab017e50f467c8d3919ba10840c884790d86384c0ba80a6811b0dcc06b808d0b4e073c3628b450802063c5488781164e20046858cff0fe60ddc35586c30e7a05d49c283e910da0c6ca418137029e1f9419d863f0f1e33e408f8d0486e702342d381cf0d7621442008bb916922a443c08b2710021dbc1bb8d0f1a061fcc1d5825123a233f40ba86070cfa146c1f4855886374e140a8886c849f1eac3d3832481af073c2d8408d8b4e023406b83db04560dcc0fe824f06350f6e115845a81af169c0e783b70a3208ac26583da811b073c1df808d0456035c78584cb099d169e2d485a68b6315c45da45a98d8a001423e859c8b4f339c2b8885119c5073e09781cf0b4e21442cc822303b6339c6848d030b7a07140fc847d06aa40aa2d3c1cf0d8a338c002847d0389073e0c3808784464d9c9a0808703b61ae40e293a51076516c0e7816d247d153e02a854e8b4b088c9b94499994e12642b8804d109e32ba2cdd33107b1126624c8caa88cf07dc0fc803f08cd16660ed89fc8933329c4288cae8803136c00243e990da4fb49c243e389fa4a0a1b6c81b1619065e17b8196865b1a6419642c1822e0b0217ec01b05f909262ef8248824b19b409243398e8a27da0d2c499080106060d283e281ef199c19c4087844603da020c5c5229d009e1f4802680530104014407d8456021c03e830d03ee07e40c0836c8b2b1fb4149458f8b82247a0dac31d036906a62e281a88b1720041bb458595d6554a2a6c7ab0a99160e400857595660dda2b9c83706ed15c681b86790ef61dbc3ee856b86fa20ba22bc179002600fc11287810ece19348af84ff0b39039665b80e51a89115622a845721c50a361468ece8acb3c94797414d8e3e05322a8cb9f1809153e94e8c57012d0c6e2a7831b060a2f6a2a7c31b201a0c1c7f3454d8a3e152e3a08c6c887b254421e8118896739ac73444a5a0563cac1838ff0880701fc43c91b7240a4af21f3ce2f1cf60f9c741404f8346013a133c42304cd100625284b31a9901e603c8340868f0d1c08c43318ba235ba16ed0db05ba0cc20cac67d03290ffe1ff8fb92122100c83b43ff87fe3f8c2008fd887ff0ffc205912c8a9352a430a4541a0ba1f2c3e3908b0e3242320afd41f0bae) (ReplayFast.packedGroup 6 0x12e2039c1bf076e0674118811d076201cc42d8781030d01ce3c083b507620edc08e81bf033a08c43ef87e10ef6001427e83e3011a06c42aa80730b22010c32a851b061a0d0c26f41b1876e0ec41da81e50aa1067605781db0d72068c26083b7037e06c4a51811d04320ed41d8835b06a626d43ef87e1103a10dc02c8261043e209c1b6867d052e1fbc1d1841303390a5e9049259063d098612b8246843f1ae4904878113b907360038b1900e2026208ec1bf023905e66b485c11ad504761d883b704c204742958231061d0476130821f076e0ec418e87bf069e0d341a487df0fc20b9c2958231000a12940e6829702f2149c08e8f151e462bf4790411d860e047214bc3b702e509861d881db06060d5c1a680050402042410f83b70faa1f841308f4f10920a5a181d2a9015d087e10f83b085cf16cc2da86a129da14840fd94af04610b6626880048587207433c882e846b08d40fd42ada69a0d2c91f428d851a42dc1458f06851b0a9414642979b1e54e4572415f82be422a0d8c34b069a528a0afd03f05323b0a057d30b1002201c3d483b5076206c43c08059076e1f7c3f0876f06ee215481b838f06de02bc002872b09020d241a8811302bd087e00281e5890201620afc1ad02be079468f8d7d0952350a0cec19d0359079604e85511de506c61da80590a5609720d6c09d0aa2000a0bcd55d0bba55020b9c02d15c9047608e8f7482df05ec4e04127852e0ab475c404f843e049c02740258a62256c4af890710de24ec05f80248247048c7e54167858620ba08fcb35105d04061c1838b0742110a07bd05923e24262075c051020202e616c8303060a0c1c71040a182f2004a04cc02d1515015602a8020805b00b4050885102360264209859c81430284016852b02350286016811b15222a045608adf02f600b457086a70cd6046c07587f304d224bc3fe80a1151e063c91495791652111c2dc80670f022a6c0b3815f15b502865408ac115be05ec0168ae10d4e046c07587f304d224bc3fe892b1226249c4519205100219ac4d587bf03ca02e41bb83ab0e222acc14088550c9a2b6407b8acd02de05cc2238a9b07a231b408f84ed097a1e3c56e8ab915a2170c2cb85150ac22cb4abb85370dea02820b9ca8115822b7c0bd81ac82df1934033855107a209bc19584bd059a0b2c20c8a1c81d700142ce847f164e2b42016c5710d76034442783e90d7615c4068884f158219e455885710d760344427804715be40dc33c86b5151e063c075802d1076078459387050fe61d3c56684bb088205bc1738173272a13dc56c8add0ca606a498c8a9a805b1aec2b880d1109e2a3c0238adf0cce19e4568802d03ae06c459888cd159a2254223881d0e7600744178a9b0fe620041ac8bf90eea2b6a075c6bb0ae203444278a8f008e2b7c33c8ab9096e03ac568883503ae51dc4668895088e23a400e8a9b08c2200414783f081d71aec2b880d1109e2a3c55c84b70f2e063c0238adf02f640dc33c883b03c22c9c3f9874f159a03ac8bf8d390f7204446008a9b078e0e1c7c640eb95722a3c2dc86b515b203ac56e939515b6204c235868d0ab503ae2c980eb0c1e1ee40888dff09ed0fa645c8a808353111c0d441e5935a26f442883e8820f068c11081070a7e079419943e9936e19e41f48ab113310fa64db89ad1172265c1f4804715be11244d394e9134111264db89ad1172265c1f4804715be2c9c4d087f3230e26f21f4c571136d091630c861f291901261f482450c32265402443e9847209121efc0c700410eb61d6839b073e36221d6cc1f074230f212bc69d0d36187430f847708f212f41ef4245a6621a740fd861d0c9e191402282450aae4efc38182570759091630f8619008a062c998869d04890f6e15f882e86c7133417d8dde84030804825830706c50b6616c8302877352cc9c281fb0d3a13ca100c93d05fe0d8a076d1fd236207ea013c2011f7e433476c90c901da22040134329860a0bfc1dc83fb1f790be647982f9060a4342108c21106510ee618282ff21750e2647982f71e990dce10382111ead0d8e49e8f4b05f63cda19dc37f1e2d0c6e7138e250d490b666f283011bbd0aa61548b99060e0c1482c42a99ea63d841808f32854343dc183906084c32e8410ec21d05fe0bec79e421b9f620bdc7d741f5a39607d2108c30505ee3d2a101c0cd03a1020e19986810105080685582ff212d078e0f185c50bb634120f1ccf90b9233da0e8d00720560bec7f841cd9fe63cb4183902c834301149b1419783fa07e401c830c830f07842334179834205e20a0c761134a1c147fc412f892e11a4097413f8fc2098a098c99f0d8104be24b84b108de0ba2092d3311e4a4e12086c01b0022313a081c1970602412a080d2330869039e9c28a912689023675782fb1d59022e90c8262810f20eca52934c80b3023467a808b19e214ac5a0808709320404674805919b604945488781180e33bc1548cea80b302342958b4100b20404674806d011633c467a80e719da021c24c811715221e04a4f811f19de33ac5d38c07013a09441c287f326163b9a080c08d19ea039c676803d941e1d442f6867d0de200f4548851081cf039c4a088a3240a02342958b41011633c4043849900b2229c108822719d2301c3458d390436336a073c08d011633c42958b410cd6142c02c408b811a)) (q (ReplayFast.packedGroup 6 0x314a015c7bf164e201c3b18ff9064a0df441d81e10032363c0158bd101d610bc0208d810caa1e540ae8c53031646f41b2835d1cea1cac1c9874505b5062e23184151d19057632c8807066d03ae01587bf164e201c3b18ff9064a0df4678883b0032194c30f80eb24ca4c6416d84d7072608f471040eb8c9e194c67881e11b1e46f435f81d506ca0d74965872b1b021d143ca84d720dd010601587bf164e201c3b18ff9064a33c441d81e10032363c179815d085e22449c28d811e4a1e54020846d237a0d94837404197a21efc678801900160ce45b2823105b6063c0e981a91add00ae3df8b27100e1d8c7fc8aff1076078400c8d8f0d7212fc1f58599009e05cc08483670732360429a8795220a39cc27b40198f7e0104015818b0d72076c0ca8b27003206d470980ea836b2c9c91f8415039d06560c581db0d72331c01583810082363c3cb87bf1a920b4c0da84c500320cf486380010eca1ed438c88288317331c01583810082363c3cb821900562c9c41d801901fb132c032c20904be044a015c041198e1efc6c780fd17a200ac5938995081a0c946bc818b040a132c0329331218a4e0c12c826483171efc01582e1081a0df459383251076117407e8041090a2c1410480652ac2092c13782fd031500ae6c78cc701fa2f4425b80411a9213244ca8d79040a32940158bf31086113c0ba8837045606545b28d6f04e65014484889513e6361a102c4b70f2e1efc0b9853b071a526414f402b8f7e33c402080fd081a0c944208801132a13246a48d8f198e2f4425b8005194a081462a8e671cca00ac5fa9561217e07ec8d88454840b35e44048d8719e20c943f98201043d03f66638d8f040a1efc0e28173071a01043cb89951af214ec07e8843106e065430a91050db620a207ec1c5132a35e429d840d0fe6202442083251b0e095c07e80bb130a0a046b740fd9af220246c386ab0fe6076c35c826303f207ec022822102ea062c0b58b65048a09a400480fd1256157452a94ce84af076c70991a905e207ec3129344840b331c3df81c502e60e34020845d164e26540828cf11b0e10343f98d7916ca199c0bd83250a762fe449787fd040a01dc55689c11a460ce416d4205900220ec0ed86b9022648fc12b81e7275e05b407e938500c63f22020c7bf04c2010418581e1164e08140838113247e12f423642618f7e0f14678800508fe35245938205020a0f3a12cc20104610106020831704c22fcc0fd880103b646c412c426182ea331c6c7837b0f2e0b844ca8d7904c2210c41b81951ade25ec2e889091b0e4c24495896910621f3a130c7bf132a35e418b8175198e363c6a484ad106a1e5c3f9880923fa361c6788259038a4dcc0b983c704422d943338bf9124e24bc45187fd10962ab43208d2317ee34e46b742598f7e33c42068325198e363c6a484ad0f2e132412c820108620b6c69183cd214638ec88d425997a226546bc88091b0e33c43f98d8f043f2d9497c8bf8840b363c6638bd1096e1e5c3df88091b0e20043f9883b020e05d4104801907e226546bc82811ade11ac2e88927102646dc451868d0d1618ec1024209899611b48de4107a70a21b418b814f078901966c78cc717a212dc3df880100320fc40028cf11012361c3f9833918aa00ac4ca8d7900ca4e14242886d017605cc118943d041235ba032c0190f7e33c4002880107e2363c6638bd1096e0ce462a802b132a1e5c404946b00ca38848328e2320be508c3dc86db0e4629542d1898a80cb33c440483f905022954876402b899215041f684050a3a438a00ccd8f198e1e5c67883810056041c5e8806500321efc4048005043e384c21a80b327064e149a2822b02e60f1419d421f83c22024089923f08460f5c0e783c50786007ca2d8155029e0b2c36d821c839f078413183d91bea28a40ae406589f20192083c1cf00830064678402b99e20104015891d003300646a4402b8176331c1c08d8f0f2e019401581070433352426481b5836a1be2083c0bb270a50242b280b900a100ae3df8cc7070202ec0328d8f0f2e2024400881d078a0f0c69c8d6f00564e0c00f9385000a056c0aa93450c560bfc1838435209a3aec297904e8057363c6638bd1096e33c46a484c903ae20d41698461033e23b412c802a80cb331c400881d1b1e135c246842b001e00449c283e11a920ba4264948b07b61be2020c0bb198e0e046c787970f7e33c40208bd1096e041c10c8065085600149c2833d065108666c78cc717a212dc1e281432706352425584c9270d019619c832500ca0c1c00240659c4241747118064820f0b6c26b83c3047a388c710906520ba1ee42d694230991010666383810f7e33c46c786b903b6068c0208d3905b6135c1e1823d0432388441c80fc808302ec3df8cf11012361c6b78041020e05d40bd927516c9041e6b7866503b61fcc99e8d790b320f14059856503f501060d180db198e249c495920510fa01046c0810713aa2d946df817284331efc18e87970786419471091ed0f710806340828e83cb09f442141cd8cf20a3c00e81bf90020fc20d8c2011279067671682fb1d15061e1cc839702e506061ce839f02e5057e146815e823b0a847ad400b8976044c172883b103a0604199800b270902be17c838880e70ed41d8921900e5001e00381cd15e201ac5b84073815e1464039408d9076) (q (ReplayFast.packedGroup 6 0x15683083ed21c901266fa83d907a9010e021842b02cd010e02187630649010e215804300920f640538e128093010c420842b14661e0437187ad0f56384c6fa81f11899010e3c08841007e10ac38287d30fba010c02480ad0c5d01263ee87d30dca1b8c01f8c4f03e217d462686570caa37d439585051c2609d41ae81c880871b8c328861f07b2062c05682771c2500de16c80788053103401487630fd2012434e86970ebe10343ba805506d6010c01b80810ede30ec00e80630eaa48aa02ac763081a00a4040815307ed0126040840d0ec61b74024815300aa482426a8df480ab02040248153081a1d8c2cd4049805207dc01f875f0ec2267c0408775081a1d743b784ff0ece26ca014c0810eea1d84206875d0ec61dbc3af815103de04349ce899f24121db44ba80290092015400e89b280ab05441ec8c3b0c9e01543aa85568093054400e86148053193c3ae802900922822040c7610ebe0204047c6c703de04c2040c7750ec210343ae87630ede1b7407a8c7b09aa033410187750ec203d404781dd03e20204065875f018a067491c8fab08a5023e3b7840d0eea1d843ae80f518f61b7426a80cd011e4d04065875f018a06743b1899f03ee48246fa814b0aa6121c42140cd8ec607bc0d580cd029e0f6409041ab8ec21d8c3af81df2a7e395c90440f5a6621dd4002875f0ec21b743b78763081a06ac004875d01ea06c4000863103a106c636e875f0ede1d7420687610ec606ac00481b101eb007407a80cb027503d601780f5027506c617d81df03de07420d5c6b50d6e182c01784d52831067632a80092475059e0f9889e828308c444f407581960314652835503b60c9c1ba821701f610d499881c6807300e403a4127824e3b1c0a0893f1d7d05061528474815317642eb817680ab00dc0548054821720748e74103964e216a057c23d088e0c6a046c7a906fa4e041494061867a06c2012ca071172013402c884f0032159c5a48bb90976088400e804719ce343c3bf81cd181d00660268059109e214c68990370ace00740238abb1596343c5dc8061004a2dcc24184fb08820062030c04d109e214c6898abb177222e42b38acb07420164023801d00c2120c87984db21d5018608981e105be0c4416a81fb09324a440859546804b009467380278616044a012c8b91692063c02686d70efe075c44c8c0f1246277c24c820b01c233f42fb85eb1a061e64684401d803a15c401390370d6a216c012858d0ca2106a013c01d0ec6009c81b919d0ae2011c03088071ff215fc45c88410d6a0ee479281ed268a52c435284eb086a0ab405c4061803a15c402386b51086023445c8060804f00742b880470d6a20740128027108609040468061a68a0ee2013c8070ae2007440e8025206e19e435a876310823fe42ff857f04b230ec97880b9041d009681b8061100e1d8c2c68ff8803b00942b8801d103a018427c8027206e46740a88aff0d6a16344208141021a2aec31883e10ca60f64a0e802a80c340dc33c88430b1a4a6c25383428097040c9cd401d803a009c55d84c700ba00948ce90370ae21ad427c858d10820504318819d0001009e81b919d004a05442b886b51076210c998858d100e3fe40868a2903de073c329923f0056018498c9264804b40dc8ce8571015e056c1e2802510764e1405181e1164e12ec17a4025957615c4057919d206e056c1e2831d00560a1457f8679009601741ee84c7036208e427a8f2509ba0f6c15887091a760df412b87590eba183c2c98025004e3dbc7a18f711d421f0445a402785fe009a012cf63225e3be489980252155012e8ce9037015e056c015857115fe011c33c86b5103a34e4274816707b600741478259107a210416b8761045a48244b2826d03da012c18640af84c613d42b2808b206e16e42b88aff008e19e435d856711722aec9c28bf308321fcc1308d39051e0b5c05781ab0f86061c06883951af63624a218d708357013411081871f8a3b8c7aa90e9035602fc5a140af84c608e42b283bd015e04646f58811109e11fc5a04261846a0174103425f8992067c21641f983fa32440fc419f8fda067c3164259851e0c9212bc82f15fe206c16b4221805a2b2a10fc2bf1051086636f86e50ead01d633980748333066478291470a62452a0ccc1991e0614cc8a441998a5e0662108c5790af6157c6bf84ef1ad508361e986831c1638441808e16840f081c1088372840b2a1c0358b6c83c7078c02641d5a36207dc0b6945a836b102c7e241a99ada05ec5ae41958d6e29d2012c6f50049013e0278a030921062e327861d041902d605a8d78824f3b1c151812682c7058c29a817682d31754198415d82d2331c7228d48822b04542d5845e81d72e4c5c540878d7238fc26383e6809b0164026404f96762d442568b68804b14c438a80250e6d0106959850e80570f040398c3a8033119418b846d2709002e00c87bf03c22c9c57f800b022648fc25f84bb036a11b4932938510da006c008814f187608c4627820105ad002e3df8b27100e2bfc41d81e10032363c3b18ff900560d3c1a5834d055a53840278d8117a21e54020800b010e11b42c393848017363c00c802b069a07843df883b164e201c3b18ff9069e53846c0879515fe0d2c156804f19e2117400583d716ca516c11883b305b6135c11e844720f5010632c8e97066e) (ReplayFast.packedGroup 6 0x20041f881e10402002453989df062e0c2c0839383247e11b40e0891d046100260918007164e20041f8820108ba00240ea846300221214ab6850680232004231840d06b220ec11884bd03ce11b400b8011270a025c18c82ce8013048c0038b2710020fc410081e108ba20ec91f8465062201dc9c2833904120714a7182e2800f048c00380091086103441b83788013001c0668123000a20041f886e3001204ec30a803704b246d432683d126b601144ef835f0a8605740d28792808b048c40083f1006e001c37182590c9a0f440048615027646d4010811b04021d1440480cd008a01740ed94a30a9e0b44226806d009d00de003812310020fc4004803703b608043a286e31012096403e84c513be54bc16894e3063207ea03ec26f292247f41f081fb002e004404b82cb06260b3201bc2010dc620244008231098e075419582588013048c40083f10dc62024a4f8007038a3294004803704d601f4263825901da524203ec007024620041f8881b0e8a2024a4f8009006e0244017826b14e60714022810b00b90116a4f914b21fe451c3e5812905d500de404880107e20804652801514e607143a2881b0dc6132401b82f10a0e092c4208045002e148c13881bd0e5603e43dc404583f2150c00a80cd06460c34ab6824502d6011408f811502c10116a45803500420664159813d046e0b7419087cd0a5a10f489340358252100487540219ae235cc4268d6e80132024003812310020fc41008ca5002a29cc0e2874510361b8c3f980cd0c161adc28f80910a86132401b82f10a0e092c42081f902ae051401a80210012168c636827902520c843e58177023210f405640358e8a09c41664015802a003c1e44007819a048c00282db000e01f430a860b038a011404380351052200440483f11036147c39580ff0f62132401b815e806b048c03e8615194a182c37f8757244e1c7404e8035134a0504227409d82b6051ca7685b6806b033437f9227008a001409182db000e01f430a80870432525483787f312f61b643ab871d194a071401a8841013a10ec0ab822b01b203dc1fc83e520ad036609487c702ee04641a380ad9b1254545e9409d8c161adc34e86a117ea15242db4087994a07ec5f981dd03e90116091807d0c2a3294305800705b60c543ff840d008a06840fd8bf30d420c9428f81410e320a1a03ec00705b60334091807d013a0864043823b062a4cc459a829b1d8a07ec8d887c305220a9c85340878246033416d800700fa027437f87570e3a02b41be8219000a0364a4a8143104a27ec077808702a61c6c74383f91c61054e9d4844d02a60974853828b20ed054e0dc818501e60d82077c2db01de10cc0d1825f075e000c08d41438432112c06640d9a2164d6c1ff910b048e20940cf80531c06109204ec09d062a0cbc18a840d05c20c5c969837d0db2036407fd3b9252503665f981fb02e2442a04ec09d083a0594126407d800e0b6c091813b005e03fc1438ca5038a0c541d784c9006e057c03e815529da03649b293a281ff329437f8757244e1c742da85af01fe1a844d2857d29da07ecab081430069027604e8291055642e204ed1030532427a003c0cd024600140a58007038a329404e81c310520fc440d8695105e19340a9825d098e017488483ed07de41d4ab082c882a709d4614409d905220040764007824604ec30a814b000e06fc414400785b6033434a809d089a081400388510aa1052e37f8ee88007027400141418c1605142db4003858206b4001811910a60812091c005024604c624080cc82470004084c0cd00530424002400195fe001459381e1100e3fe427180290ec64c149c19385247e010c79293af08da0704000821d066e108c5148def0a85048600281e5164e04260848294823b0d0c42140f5864a210a075c25108121162067c1e103f6010c59340ad8dba3de2047cf9f0f823e7202bc42b043d0126091804307e900e602480f5132a3254067800504c6000424087810eea1e1c1be8aff00720b5c187814302b63d3c02b825b0cfa1d0c92b40578ac6557a01cc0cf02aa01f431381fd032e1a5c1b4803900ad01a603493cd01d501264ca80f5023a023c3c08049078a1dd400e8843000a0a540568324823b01244ca808f0f020f143ba884301ea02e40028325023a02b605684bf0145023e4ca801d011e20ec07a8995000a0476240810988fe084c6a4408f81ea265441d8781003a0a54002404981ea26541318109038e161c3c080491076023c3e6801d000a04a40cd408f9082098c08681f30fd101261ec8df500921a94047818715fe46c41f9408f84c60cd40ed808f02810436141867f127206d2024c04904c504262c68262800300041b18ab48123147c04840cd819a013207ac04d0172033606688530465033628b804c817300744ca40ad83c248fc3f6845d039e00ac100823103a9014e029907707f6420a029c40500a5020645c811880c7111402640438856010c05c884100c6378413184f303c2224421784f70ec61e040569037000a02040b18401055102b664a8005064a074c040825b0902078a040c11d06020c1479c40638856010c1318de10172014442084f305ca1d8c3828ff928464dec03180810bea029a040c263158a0ea41c7823080c70fac25f81090485010e382804300c600a47fc4063908210ac2c381f30419)))) (q (q (ReplayFast.packedGroup 6 0x355403d80088063005c0048027002e00c41d0856715e100c6018802711722dc400b81bb19f900c601a8027804e005c8ce8008804f00c40138017009208bc02683a1158500c600b8031008a0022018c0550062014c00b80490ae2011c05b4055802e00240188053002e128c2b8883b008e210c5ca8da280a7005c0328027002e0e8402a804f845e22e404c4027802e213c03880490ae208940298bd7004e25440238b27009a368c3f9874e804f005c0248571044a2f5c251804f199a014c03884bb009a11140138440809f005c027803100c9013e00b804f002e00c40268009002e128435d857101a22f5c0709553112e2fac0238c5b1b4501c600b804f002e01c4018807517ad01c600b807700e2005c000884f00a606ec0264077802e01d62b8800880e3213c6a9406580a60156428802880a715c4040404f844a0022024c009002d011600b8571044a213c5eb404191721fcc00b80311b4a366c3558cfd16e2063c01bc445256d00d655d8bd88063213c00bc017000200c45488d6c806333a400b8029000200c456c80410d4e188401b8b5d0352465cabc89450fe62fac8f789c1183100c600b8001006a088c01840418f0204d201bc0170a56000201ac017000200dc01a8ad91792005c014845d0f0216746b68d69026a02fc008930328e632fa01bcd41002e00045e4803515b200a454881490f0235a45678011197d00d600b8ce9006a3504002800108fe167201ac035179233a401b84cb164e20ec0324037802e00a405e8d6900022c9c2958a910fe620045ae8d6d2af254541bb83a7088e1eac28f854b183100d600b8011000100c69b980170b3201d46b480f1074d005e33c801711de2b6200bcd73017235a4018801711722d7455d8bc9031e05e401a8cbf002200c405c81170cf2270a01ac0e325f61e7c5f840319ae622e45ae8abb1792063c2f98ad9006235040eb8835166212bc44a889711d22fac56280471ada199c674801d035e07345ce4031803a2c9c3f980b91ad222e45ae8abb1792063c2ce840d0cf2011c6b68ce90d564adc2238259183100a60048d6e804f120488e40218b3a000200fc0d307bd005e6b580171b3a36842b8884f1b3d005e6b586bb001100562ca82ee802300442ce92190b3a00440398017002a022c6f083b8802b008403980110b3a005c00f80590ae2001424087f315221e043b78801002a0eac02485b9236207dc0a8817308420e448ba8c21183e55e458d402180b215c40028073002e00841fc84051f85008603980170ae2001402c8fb107f6416200fc57100b2001400f802102060432010c059000a007c18082f7004210240819054804300141808059003e040c10d401f8f3a101c2048283060a3c6a00bc59d00e6005c39e8043026d005e2ce8073008620a200ac073014d00463a9885523de134c3a9876f10020232005c0b50bae0562004c001000a04c42ce4007802e0012001c18f1e21000600089950012000c339867d0c8e19140668001000a1204014883b164e078421792590fe6096c0fd81750081000e002800b0006042423e885310a2359a001c00b0006001a005c005019a1204008800b02ed00460008aff164e11740648775004e004400a801f0062213400280cd090200842ed800110761e1c0f0845d164e486416d872f072608f401a814b008a00dc329861f1c420cdc93282ac808b1ae470d8bd5017a10e201bcb270fe6078441d84f700a6010201ace37211e38d427b403180022c9c3ba8258804f1dd401c82592431004600882ed06b2251c1e18042803f11742878015000a03342408021000220ec3ba8b270fe603240f08335023205ec0f4892b12260cd408c80cd000220bc12c872d09ce0b6c03880af165a158c6e1401580022bfc14082d680230bb470993b9002900260bb80030016001e0148cf0800704c40024001800a00240088177109e000c23e80011ac9000e004801102ee213c0018005002e3592001c003000e2c9a008c01f002200244288853000a0cd46de811910861fcc404850f019a1204abc81c50152046a00fc00910a2214c002883b1ace005e23d80cc80230024428885305b20cd45f4811910861fcc404850f11620332004c0030cfa03340908007000200a2003c80105020fc2001c123000e000c013800905b200d2004c007024620ec00181b7004e028c03b8b2710020fc48de8311270a11b419c845d0fe6005c0ba804118aa527c0f080211af2361c52a88130aba12ca001c0170246001c593880107e203343f981e108ba123c00482db000648fc188938502ea00440e28b05008205dc00f80211af2361c5b2872f04f5007e0bb884f17ce2e144588dc6802f005c00f802f02ee213c6d4402f90a621446d5401f803e214c4288254803f05dc2e8884f1b75005e010801702ee05a46bc40178b9e0852008c0070246000c232854303c248fc03b801100120b6c0668005023604ec30a838500a9000e008800905b6001c5938807024610341be880107e2078441d8463275e09946529331023604ec30a800300621a040c08e6d1cde544462640038006099c4fd401180120b6c0918007164e201c40083f1019a078422e883b000a0c5418b830b27064e1491f81c108da4ebc2208423078e007c0ad8155002a049c913871d104a16d4196802f03be113414583f9214d00260918007164e) (ReplayFast.packedGroup 6 0x13e3a1801680971d2c00b40378a8a005a01ac51b002d008e00e83f08007000c00480d08007007c0258119031e008c0018001006a20cc41d8d4b156e075ca02889511d2011c6c480291af61abc6c1917f002e063402640358096000c08c80350002249c00e8047108626546c487f31af62fe402640359b2204640c7801d236e236459892fb1a96332441d844108ca06dc4a883cb091e205420f843d0099008e0258887236e008c4a8819311b2000c00e804d066a10f497e928b1992352c6c88465102a12d480f402380460cd408c40238006012c0118d4b156e5012011c18f003a364422092fb1991000e025801d00021aec00188b90232034455b80231ace40dc0e680470b72013460a8d5f02de01ac1cd88b1110e223416287f3016221f406d89a51086356c15d82e10686147cabd40238096000435d80d11172046400e809f112e2fac0e68047009a316c1d681ba8007000445c811900c6000445c801d08e2001c08c883b10861fcc4ca804b0006110401184a308ba40dc0e6804d0b722a9c01b8cd1187a038403582c4804722e408c883b10861fcc01140038096000445c8119003a20ec42187f312a2013c2328003004700744ca845d009a00dc6e44003803a000441d884308da4e1406383cb031e11c4003840d132a1ad420b88df0046000c00b917f2aca00d2027c83b01f900de0c788b1006e128c3558dbc80972f4c00e8be9066a04640008851008e03445f0804b132a2c9c0268bdd0fe611143558a01004203a4096801680972fa4000804717c22f4c42880d1066a046400e8bc5156e0134222847b039a2e440b7839b22c9010e16f8478807b1d5400b4039802e181400340318c06005a015c01d0b3900a600e8994804f17dc00b401f9172000200ec01d0001005681b8000801717ac00b40098d760002002c66d0512490a000c005164e00040058582800b007c0008009002a00142ce885b0052010c0089331067e009a014c00100160d1200fc00b00020d140008009002a00a42ce804300220cfc19e801e805300040048015019e1672005c0010012005400286450c8e167400580cf002a16942ce801100a2007e01f84c9040d002e3c0876f002a007c005885b266216740088027807e1324025400b8c8e191400a883b164e078407a8c4d104a00c42fa814c801300042ce800100521e0454880090022001c421880106ee00ac0f081250016362c6c38957198a09fc05f85d701ae052401c86b7049e147c01e8027274e1a942db87e101660f6201ec94b1b0d00e600b82111afe0a7448b400b8052210c00087f30f020024003800b007235e2005c02b0052210c00087810012004402c8007009e33041bf8057026a00f400540578fe64acca9986630d4e1fcc3d2957901c22d7c0828bca809f1fcc01cc0bf287a035c00b402b8052210c3f980010f020164002847f1522002400880071a92351c65b8d4d1a861a9c05f85d7287a005c01e8d450abe259c113402980020164002847f1522002400880070d3e20ec04a8d491a8e013c01580390f0252cc6a185d700ae00a2027c00100b2001423f8a91001220ec6a38d490022025434f800700721594a59403980b211fc65b837f0cc602ec01c8d43009e03ac06d80e5172e005a01cc03901aa480202aca5724222182027c5d70d521e9200fc223003d012658d8c1d171a0b1c6124015809e015408980730092132c027877b0ede1f7c3ea8b27107607841df805508f2005413384271919015602783a500e610d470980930456039a027c04900e600fc1d286c5067a001426483bf243201840a78308807f00fc03c40498446007c9b9403f8112072c1a0400d801a060a01dc557002d00b68bf801680432fe42b6817c803f03140658ca50d720c9c11f83bb01f604e430f812f0fd1001e010919d000e2c9c010802d01e6001c0f09383003e1194995401f800e078401081f708da00ec0b99383005a0af441d850302da007c07984c310121674a2d8681066a020c8b68085078e040402d86150276383473684248077001c010802d27060c44089402d800e078401081f7270600fc41d802d007601241e282ad02da11b425d93f306e2000435a88b925224d042c084288093001c0f0802d0042010c0fb403b80ea05ca016cb27000d00860b98021003a0022010c995000e16740108225009e011c5938adf0fe600b454a8afb1596063c3558036800f00b401d8ad7000e05ca01dc049005a2b5c45c80990ae205cc023803a809300b455d8a94808b19dc00b4041a31a005a01ac56f284500c63d5864a805304fc7a7402782fe02fc2ce4017802e00242b88029004e36aa017c22908ad00a60138045005e00a445c8b71008205d40188489270a21b42948da502f633f2018c02700922bc400b83a1005e00a445c8b71006a07fc0188d55098e014e0dd8018809300bc2b380288083005c013802f005222e45b88035006234b424d843f008a1efc0238da50cce4a3c6aa899500822c9a01ac027005e00d40144045802e002400b802708e6009c2b38af1002e01145ec88b916e200c4696843f09360e5c09584e11aaa23ec47e81e1107646dc48c950722b6036c342868d09ca52f46cd91990c9e10ba022c02f157600a2017c7bf005e005a018c0170012009c0188d55008a2f6441d87bf008e007442189950081011600b80270062)) (q (ReplayFast.packedGroup 6 0x75c8ce8071206e16e433c855f29e23aac00680b110f2017403f40098012001c009919d1b1d004e0048039002a001c6c78cf5117219e455d8047206e01c44218b6917aa362c00687f3031e1aac0bd805d1651001e00f8015003600040238b63206e013c0388617044a2c4400381d7106a1aac2c78b61001613bc006809300ca2d0458d8013006602d4048803b1df60ff494b4007806e001c014c05900b60134001c039006e000401390370d6a19e426980571002000cab2837d275e00f2003c001002a006c45c8b3b003a001c01c802714fe2aec81b86790fe62d8c58880b901c212dc39d846b001600d401f8073001f003c047401b800200740278071044a1ad433c9037001a1b6402480370072009c269805710020df402e8051179e012c66280590086013400d80032aca4ebc0fd80290c61014600a804f00e219e400e9037001a017402484d300ae0df401387f3007200dc04982250d6a1aac028818f00962ca40ba817b03f6126405d805900862614ab2800b01550176033806d0045014633c8bb100be00d44174049802a40dc00686d9009e01c411280510d5601745d8817b00be002c01a804900ca0184414816f0fe60ad4444405f802a05ec03680b720261cb41618bbc80930054027822500ba2ec481b800d0db2014441a807101262f340578049110e4814451898113f101260d3816f00ca012202ed037001a1b640288679009e01c40c78b31112a225c05e873b17d6014c005802319da019c04d405383b20052028c835009e01c41128bcf00ba33bc0c78b3103ae225444b80bd11d22fac6bf818d0015013e8ce8000802b000404180790002005400f80890e02026404b818f00ca028c05a806b009e026c04e404f802a007c04480a70096017c020801d110e22348db887d166204cc01b8039004e016402a80bb003608d2025c04100f6038425b82c4802b000400a8082800f001c038805080770244037866509de2c1c05b80bf0816245445b82ae8047008c01ac0750096013c08e4023807620b401a8801004500f635280298d32168401440158002005403b8679156202a200ac0150936103c45c8077010e011c04c803d004e1fcc45880a4807b07fc059803100a5005600a801f00ee021a00ac001002a00f403b80ac807b02cc01e8065001a1b6404c808500fa111423d808b02de2fac47f84e100ee123c05080a881172aec0464085816606ec3bf808a80fb2aec042402b805601f2024c04900f9023e047807c805300a49bd40bf849201f203fc07f00f902f60c4807c81731a3c03e40b7a67201f201fc03f00f902d61cf807c81670e8403e40b18f8e01f2057c79500f902b60148d32815300a45ef40a7805235f2052c0291a05028e0148c1a813b00a467540998052255a04bc029179502562e8807c8127176403e40918e5e01f2046c029171d022e0148c08811300a45af408780522dda042c029176502061c5807c80f70e3403e405f8052330201ec05900fa00a401e884f199d00f6014807d007a017c4278bde807b01f41d0804101c2127c162806d00d600f4014807d109e30da03bc84f00f90106000807d0bbe16e402040759002013c0114013800222e4037806d1632020458d40038026000a00dc01b0005010e021800280d3140c001406388a24d6a030c45100d1017e03d800280bb114402f405b80c6000a02cc061000501560db800280a34e0c001404d80b6000a01fc7bf0f7100e641d8002806f0784001403188a2131a015c5df04a621ec037872f24c200aa00bd385000500360068707002e00dc417802f80ae0df2007d24f09950036383858900a21434007800c805714e431a853c804f2c9c001401b80b6010c25d846c8027006c9328058800700040018082802301c401c400380020214001805d00d6004400940038026000402e80030023020460b40038002004c1cd8085157640dc2dc802b01022f1c01f818f0022000c0238029004e355c333810f00aa002ca38402b809a213c6734027909e3582009c001206e009c00580131a8600ac27780471a8d00ae042805d0056345c40e8c1300d619e401381a7001600cc5628003073e00bc5e1818f0cda092448a87fd11ea3382017cac5155e281c0d1819500ea3742013c5b9010a0174609806b1a8a009c01880030a4a0e7ca948abb1785009e6a28679002600ac68b881d010a01dc01780c31785004e042805d182601ac000878100060e7c00e8c7100262f0c0c78015004e17942018d44807b00f416140818ae2021a01fccbd010a2f1c01f80a480bb0194000402b8056020402e800300f2213c5e3408180ba01e45e1405d8002020c0ff840f098e01740018085206e16e404483a1109e28f451d801d0052011c6ab8d610102002c6ae9555110e316c00c4081887e0644036810f293a03040d980dd01be02042454089a06e02140ff840f00ba353401480471a86351c0448d45001601b48098ce08113038c15c92b92a4500e60228038810b007c0424087909e000a042c07d16a2213c5ad408380e24672040c2b711e101f60158002807300e43644003800601e655d800080ef045c6394033822e00ca03ac117078d01ce08b8110800f32940034071845e001a032c01d0399011e548804680c700742324061803a110202dc01d0821016600e81ea80af007420640518a4e142200bc547002d) (q (ReplayFast.packedGroup 4 0x1401a8bb9000e1fcc41384d3005d00160058001000600240278071008e2f8c02f8bb88007000c000805709a6011401a856a8007002c000818f009e01c40018049009a00140ba800f00b2225439d8052801f009c00b87f3017601aa001c0010016007481b800d0db200f4027807100da004c021800919a6343c033803900aa01a4001400b80f2007c00580091629002e00088b903fe002c0288015008a00440168073007e2cf401a800e802b40dc00686d9233a01c445c800b00122cfc5c080e1009a00ac0328b208017002c02180828017006400a81d7001200440208045117240dc005800d16fa008c02580e31d56281200cc01511720064012803b233a40dc023806500e20034019800917022c640268efa803322e400d81ff0062018c0308018803700245a74015806e00a2001c00300b5004e00980e100360b12003c0150042001a012c025000d006600c800680d750f400a40678376001a030c501000d017e0038a010029016604f800680a353ec003404d89de0052025c55f002901263558014808702cc003403d812a005201dc47b000d006e24f800680270204003400980ee001e00a8001233a01c400388b916d240dc0048d8500162aec5ea818f008e362c35584ef000a05ec67a4009802a000400388b916d22aec5ea818f0012) (ReplayFast.packedGroup 0 0xf2002c00080090006013c03890370cf2011c0068be300ba)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33455 : (runProg 6 (evenMask 217) (s33455,get4 s33455 0) p33455).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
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
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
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
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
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
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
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
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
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
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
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
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 29] [40] 0 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  intro h16 h64 h78 h81 h90 h92 h94 h96 h118 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u60 := (R u124 Z3052 124)
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s33455 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u126 (R u124 Z2973 124) 126),(R Z7321 u16 16),(R u1 Z3 1)⟩,⟨Z735,Z4344,Z735,Z735⟩,⟨Z1322,Z5336,Z1322,Z1322⟩,⟨Z2091,Z6160,Z2091,Z2091⟩⟩,⟨⟨Z174,Z3412,(R Z7454 u94 94),Z174⟩,⟨(R Z986 u81 81),(R Z4741 u96 96),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1530,(R (R Z5472 u96 96) u127 127),Z1530,Z1530⟩,⟨(R u124 (R u107 Z2278 107) 124),(R (R Z6536 u92 92) u94 94),(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩⟩,⟨⟨Z340,Z3618,Z7664,Z340⟩,⟨Z1106,Z4885,Z1106,Z1106⟩,⟨Z1771,(R Z5628 u90 90),Z1771,Z1771⟩,⟨(R u113 Z2551 113),(R Z6853 u94 94),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u78 Z486 78),Z3875,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1205,(R Z5046 u127 127),Z1205,Z1205⟩,⟨Z1973,(R Z5769 u96 96),Z1973,Z1973⟩,⟨(R u126 (R u118 Z2774 118) 126),(R Z7073 u94 94),(R u126 (R u118 Z2774 118) 126),(R u126 (R u118 Z2774 118) 126)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),(R u107 Z3045 107),(R (R Z7356 u16 16) u92 92),(R (R u65 Z34 65) u81 81)⟩,⟨(R u78 Z804 78),(R Z4476 u96 96),(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1385,(R Z5377 u96 96),Z1385,Z1385⟩,⟨Z2155,Z6302,Z2155,Z2155⟩⟩,⟨⟨Z194,Z3489,Z7507,Z194⟩,⟨Z1003,Z4792,Z1003,Z1003⟩,⟨Z1581,Z5499,Z1581,Z1581⟩,⟨(R u109 Z2326 109),Z6723,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z360,Z3683,(R (R Z7736 u92 92) u94 94),Z360⟩,⟨Z1150,(R Z4951 u127 127),Z1150,Z1150⟩,⟨(R u107 Z1828 107),(R Z5665 u96 96),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2612 113),(R Z6917 u16 16),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u107 Z556 107),(R Z3999 u90 90),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1221,Z5217,Z1221,Z1221⟩,⟨Z2023,(R Z5801 u127 127),Z2023,Z2023⟩,⟨Z2810,Z7152,Z2810,Z2810⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u126 (R u118 Z3189 118) 126),Z7405,(R u65 Z67 65)⟩,⟨Z904,(R Z4556 u96 96),Z904,Z904⟩,⟨Z1421,Z5408,Z1421,Z1421⟩,⟨(R u43 Z2224 43),(R Z6366 u94 94),(R u43 Z2224 43),(R u43 Z2224 43)⟩⟩,⟨⟨Z270,Z3524,Z7571,Z270⟩,⟨Z1031,(R (R Z4828 u90 90) u96 96),Z1031,Z1031⟩,⟨Z1615,(R Z5543 u96 96),Z1615,Z1615⟩,⟨(R (R Z2482 u110 110) u128 128),(R Z6784 u94 94),(R (R Z2482 u110 110) u128 128),(R (R Z2482 u110 110) u128 128)⟩⟩,⟨⟨Z386,Z3758,(R Z7784 u94 94),Z386⟩,⟨Z1167,(R (R Z4981 u90 90) u96 96),Z1167,Z1167⟩,⟨Z1867,(R Z5708 u96 96),Z1867,Z1867⟩,⟨Z2661,(R Z6950 u94 94),Z2661,Z2661⟩⟩,⟨⟨Z604,Z4056,Z604,Z604⟩,⟨(R Z1248 u96 96),(R Z5257 u127 127),(R Z1248 u96 96),(R Z1248 u96 96)⟩,⟨Z2053,Z5843,Z2053,Z2053⟩,⟨(R u64 Z2845 64),Z7227,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3323,Z7428,(R u65 Z128 65)⟩,⟨Z959,Z4628,Z959,Z959⟩,⟨Z1490,(R Z5438 u90 90),Z1490,Z1490⟩,⟨(R u107 Z2241 107),(R Z6458 u94 94),(R u107 Z2241 107),(R u107 Z2241 107)⟩⟩,⟨⟨Z308,Z3579,(R Z7634 u94 94),Z308⟩,⟨Z1076,(R Z4863 u96 96),Z1076,Z1076⟩,⟨(R Z1646 u16 16),(R (R Z5598 u90 90) u96 96),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u113 Z2509 113),(R Z6819 u92 92),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z402,Z3800,Z402,Z402⟩,⟨Z1187,(R Z5014 u96 96),Z1187,Z1187⟩,⟨(R u45 Z1904 45),(R Z5742 u127 127),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u118 (R u113 Z2713 113) 118),(R (R Z6992 u92 92) u94 94),(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4228,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R (R Z1305 u81 81) u90 90),Z5299,(R (R Z1305 u81 81) u90 90),(R (R Z1305 u81 81) u90 90)⟩,⟨Z2069,Z6044,Z2069,Z2069⟩,⟨(R u118 Z2882 118),(R Z7263 u94 94),(R u118 Z2882 118),(R u118 Z2882 118)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u126 (R u124 Z2984 124) 126),(R Z7329 u16 16),(R u1 Z9 1)⟩,⟨(R Z749 u16 16),(R Z4384 u96 96),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1326,(R Z5344 u90 90),Z1326,Z1326⟩,⟨Z2095,(R Z6200 u94 94),Z2095,Z2095⟩⟩,⟨⟨Z179,Z3433,(R Z7459 u94 94),Z179⟩,⟨Z991,Z4747,Z991,Z991⟩,⟨(R (R Z1543 u14 14) u62 62),Z5477,(R (R Z1543 u14 14) u62 62),(R (R Z1543 u14 14) u62 62)⟩,⟨(R u45 Z2308 45),(R Z6552 u92 92),(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨Z346,Z3637,(R Z7689 u92 92),Z346⟩,⟨Z1124,(R Z4893 u127 127),Z1124,Z1124⟩,⟨Z1778,(R (R Z5637 u90 90) u127 127),Z1778,Z1778⟩,⟨(R u118 (R u113 Z2555 113) 118),Z6860,(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩⟩,⟨⟨(R u78 Z503 78),Z3883,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1209,Z5193,Z1209,Z1209⟩,⟨(R u118 Z1981 118),(R Z5775 u96 96),(R u118 Z1981 118),(R u118 Z1981 118)⟩,⟨(R u126 (R u118 Z2778 118) 126),(R Z7109 u94 94),(R u126 (R u118 Z2778 118) 126),(R u126 (R u118 Z2778 118) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R u124 (R Z3100 u92 92) 124) u128 128),(R (R Z7363 u16 16) u94 94),(R u1 Z38 1)⟩,⟨Z812,Z4500,Z812,Z812⟩,⟨Z1400,Z5383,Z1400,Z1400⟩,⟨Z2178,(R Z6314 u94 94),Z2178,Z2178⟩⟩,⟨⟨(R u65 Z221 65),Z3496,(R Z7526 u92 92),(R u65 Z221 65)⟩,⟨Z1007,(R Z4798 u127 127),Z1007,Z1007⟩,⟨Z1585,(R Z5514 u90 90),Z1585,Z1585⟩,⟨(R u45 Z2331 45),Z6745,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z369,Z3708,(R Z7742 u92 92),Z369⟩,⟨Z1155,(R Z4956 u96 96),Z1155,Z1155⟩,⟨Z1841,Z5675,Z1841,Z1841⟩,⟨(R u113 Z2617 113),(R (R Z6923 u16 16) u94 94),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z573,Z4008,Z573,Z573⟩,⟨Z1226,Z5223,Z1226,Z1226⟩,⟨Z2032,(R Z5810 u127 127),Z2032,Z2032⟩,⟨Z2817,(R (R Z7179 u16 16) u94 94),Z2817,Z2817⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u64 Z3220 64),(R Z7414 u94 94),(R u65 Z71 65)⟩,⟨Z908,(R Z4572 u96 96),Z908,Z908⟩,⟨Z1430,Z5420,Z1430,Z1430⟩,⟨(R u107 Z2228 107),Z6406,(R u107 Z2228 107),(R u107 Z2228 107)⟩⟩,⟨⟨(R u78 Z282 78),Z3546,Z7580,(R u78 Z282 78)⟩,⟨Z1038,(R Z4834 u90 90),Z1038,Z1038⟩,⟨(R (R Z1622 u96 96) u127 127),(R Z5547 u96 96),(R (R Z1622 u96 96) u127 127),(R (R Z1622 u96 96) u127 127)⟩,⟨(R Z2486 u128 128),Z6794,(R Z2486 u128 128),(R Z2486 u128 128)⟩⟩,⟨⟨Z390,Z3762,Z7798,Z390⟩,⟨Z1175,(R (R Z4990 u90 90) u127 127),Z1175,Z1175⟩,⟨Z1876,(R Z5712 u96 96),Z1876,Z1876⟩,⟨(R u124 Z2665 124),(R Z6962 u94 94),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R Z614 u92 92),Z4092,(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R Z1253 u96 96),(R Z5268 u96 96),(R Z1253 u96 96),(R Z1253 u96 96)⟩,⟨Z2057,(R Z5859 u127 127),Z2057,Z2057⟩,⟨(R u64 Z2857 64),Z7232,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩⟩,⟨⟨⟨Z156,Z3339,(R Z7434 u92 92),Z156⟩,⟨Z968,Z4652,Z968,Z968⟩,⟨Z1506,Z5449,Z1506,Z1506⟩,⟨(R u43 Z2247 43),Z6466,(R u43 Z2247 43),(R u43 Z2247 43)⟩⟩,⟨⟨Z318,Z3591,(R (R Z7643 u92 92) u94 94),Z318⟩,⟨(R Z1089 u81 81),Z4869,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5608 u90 90) u96 96),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2515 113),Z6823,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3829,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1191,(R (R Z5020 u96 96) u127 127),Z1191,Z1191⟩,⟨(R u109 Z1930 109),(R Z5753 u96 96),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2720 113),(R Z7004 u94 94),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u109 Z663 109),(R Z4252 u127 127),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1310,(R Z5309 u127 127),Z1310,Z1310⟩,⟨Z2079,(R Z6066 u94 94),Z2079,Z2079⟩,⟨(R u49 Z2902 49),(R Z7296 u16 16),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u43 Z3011 43),(R Z7338 u16 16),(R u65 Z21 65)⟩,⟨Z755,(R Z4424 u90 90),Z755,Z755⟩,⟨Z1361,(R Z5353 u96 96),Z1361,Z1361⟩,⟨Z2099,(R Z6246 u16 16),Z2099,Z2099⟩⟩,⟨⟨Z186,Z3439,Z7477,Z186⟩,⟨Z995,Z4778,Z995,Z995⟩,⟨Z1573,Z5484,Z1573,Z1573⟩,⟨(R u45 Z2312 45),(R Z6580 u94 94),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z350,Z3654,(R Z7697 u94 94),Z350⟩,⟨(R u118 Z1131 118),(R Z4927 u96 96),(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨Z1782,(R Z5643 u90 90),Z1782,Z1782⟩,⟨Z2575,Z6871,Z2575,Z2575⟩⟩,⟨⟨(R u43 Z522 43),Z3954,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1213,Z5204,Z1213,Z1213⟩,⟨(R Z1991 u110 110),(R (R Z5785 u96 96) u127 127),(R Z1991 u110 110),(R Z1991 u110 110)⟩,⟨Z2790,(R Z7137 u94 94),Z2790,Z2790⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R u124 (R Z3104 u92 92) 124) u128 128),(R (R Z7368 u16 16) u94 94),(R u1 Z43 1)⟩,⟨(R Z828 u96 96),Z4524,(R Z828 u96 96),(R Z828 u96 96)⟩,⟨(R Z1409 u92 92),(R Z5389 u127 127),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R Z2204 u110 110),Z6326,(R Z2204 u110 110),(R Z2204 u110 110)⟩⟩,⟨⟨(R u65 Z231 65),Z3503,(R Z7534 u94 94),(R u65 Z231 65)⟩,⟨Z1016,Z4807,Z1016,Z1016⟩,⟨Z1589,Z5521,Z1589,Z1589⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6767 u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨(R Z378 u16 16),Z3716,(R Z7770 u94 94),(R Z378 u16 16)⟩,⟨Z1159,Z4960,Z1159,Z1159⟩,⟨Z1853,Z5683,Z1853,Z1853⟩,⟨(R Z2649 u60 60),Z6934,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R Z588 u16 16),Z4020,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1231,(R (R Z5237 u90 90) u96 96),Z1231,Z1231⟩,⟨Z2044,Z5819,Z2044,Z2044⟩,⟨Z2832,Z7190,Z2832,Z2832⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u64 Z3274 64),Z7418,(R u1 Z91 1)⟩,⟨(R (R Z931 u81 81) u90 90),(R (R Z4588 u96 96) u127 127),(R (R Z931 u81 81) u90 90),(R (R Z931 u81 81) u90 90)⟩,⟨Z1466,Z5426,Z1466,Z1466⟩,⟨(R u107 Z2233 107),Z6418,(R u107 Z2233 107),(R u107 Z2233 107)⟩⟩,⟨⟨Z289,Z3557,(R Z7598 u94 94),Z289⟩,⟨Z1042,(R Z4849 u96 96),Z1042,Z1042⟩,⟨(R u64 Z1629 64),Z5573,(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R u49 Z2494 49),Z6800,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z394,Z3767,Z394,Z394⟩,⟨Z1179,(R Z5002 u96 96),Z1179,Z1179⟩,⟨Z1884,Z5720,Z1884,Z1884⟩,⟨(R u124 Z2671 124),Z6968,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z618,Z4108,Z618,Z618⟩,⟨Z1276,(R Z5272 u96 96),Z1276,Z1276⟩,⟨Z2061,Z5982,Z2061,Z2061⟩,⟨(R u118 Z2867 118),Z7242,(R u118 Z2867 118),(R u118 Z2867 118)⟩⟩⟩,⟨⟨⟨Z161,Z3373,Z7442,Z161⟩,⟨Z972,Z4676,Z972,Z972⟩,⟨(R Z1513 u94 94),Z5460,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u107 Z2270 107),Z6476,(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨Z328,Z3601,(R Z7647 u92 92),Z328⟩,⟨(R Z1094 u81 81),(R Z4875 u127 127),(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨Z1745,(R (R Z5612 u90 90) u96 96),Z1745,Z1745⟩,⟨Z2522,(R (R Z6839 u92 92) u94 94),Z2522,Z2522⟩⟩,⟨⟨(R u65 Z449 65),Z3845,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1196,(R Z5028 u127 127),Z1196,Z1196⟩,⟨Z1943,(R Z5757 u96 96),Z1943,Z1943⟩,⟨(R u118 Z2763 118),Z7013,(R u118 Z2763 118),(R u118 Z2763 118)⟩⟩,⟨⟨(R u78 Z702 78),Z4300,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1314,Z5321,Z1314,Z1314⟩,⟨Z2083,Z6118,Z2083,Z2083⟩,⟨Z2942,(R Z7301 u16 16),Z2942,Z2942⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u124 (R u107 Z3028 107) 124),(R Z7345 u16 16),(R u65 Z27 65)⟩,⟨Z773,(R Z4448 u90 90),Z773,Z773⟩,⟨Z1371,(R Z5373 u96 96),Z1371,Z1371⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z6260 u16 16) u94 94),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩⟩,⟨⟨Z190,Z3464,(R Z7502 u92 92),Z190⟩,⟨Z999,(R Z4786 u90 90),Z999,Z999⟩,⟨Z1577,(R Z5493 u127 127),Z1577,Z1577⟩,⟨(R u109 Z2322 109),Z6632,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z354,Z3672,Z7706,Z354⟩,⟨(R u118 Z1140 118),Z4940,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u107 Z1815 107),Z5659,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2602 113),(R Z6892 u94 94),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u107 Z547 107),Z3983,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1217,Z5213,Z1217,Z1217⟩,⟨Z2018,Z5792,Z2018,Z2018⟩,⟨Z2797,(R Z7142 u94 94),Z2797,Z2797⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u126 (R u109 Z3139 109) 126),Z7399,(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4540,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1414,Z5398,Z1414,Z1414⟩,⟨(R u43 Z2214 43),Z6350,(R u43 Z2214 43),(R u43 Z2214 43)⟩⟩,⟨⟨(R u65 Z239 65),Z3517,Z7552,(R u65 Z239 65)⟩,⟨Z1022,(R Z4816 u96 96),Z1022,Z1022⟩,⟨Z1594,Z5537,Z1594,Z1594⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6779,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z382,Z3724,(R Z7776 u94 94),Z382⟩,⟨Z1163,Z4967,Z1163,Z1163⟩,⟨Z1860,Z5694,Z1860,Z1860⟩,⟨(R Z2653 u60 60),Z6940,(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨Z592,Z4032,Z592,Z592⟩,⟨Z1239,(R (R Z5246 u90 90) u127 127),Z1239,Z1239⟩,⟨Z2049,Z5828,Z2049,Z2049⟩,⟨(R Z2837 u127 127),Z7196,(R Z2837 u127 127),(R Z2837 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3319,(R Z7424 u92 92),(R u65 Z117 65)⟩,⟨Z936,Z4604,Z936,Z936⟩,⟨Z1477,(R (R Z5433 u90 90) u96 96),Z1477,Z1477⟩,⟨(R u107 Z2237 107),Z6430,(R u107 Z2237 107),(R u107 Z2237 107)⟩⟩,⟨⟨Z296,Z3572,(R Z7603 u94 94),Z296⟩,⟨Z1065,(R Z4859 u96 96),Z1065,Z1065⟩,⟨Z1636,(R Z5583 u127 127),Z1636,Z1636⟩,⟨(R u49 Z2505 49),Z6810,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z398,Z3793,Z398,Z398⟩,⟨Z1183,Z5008,Z1183,Z1183⟩,⟨Z1888,Z5733,Z1888,Z1888⟩,⟨Z2681,Z6975,Z2681,Z2681⟩⟩,⟨⟨(R u45 Z638 45),Z4212,(R u45 Z638 45),(R u45 Z638 45)⟩,⟨Z1293,(R Z5284 u127 127),Z1293,Z1293⟩,⟨Z2065,Z6002,Z2065,Z2065⟩,⟨Z2873,(R Z7251 u92 92),Z2873,Z2873⟩⟩⟩,⟨⟨⟨Z166,Z3392,(R Z7448 u92 92),Z166⟩,⟨Z982,(R Z4708 u127 127),Z982,Z982⟩,⟨(R Z1517 u94 94),(R Z5466 u96 96),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u124 (R u107 Z2274 107) 124),(R Z6500 u94 94),(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩⟩,⟨⟨Z333,Z3613,(R Z7655 u94 94),Z333⟩,⟨Z1098,Z4879,Z1098,Z1098⟩,⟨Z1754,(R Z5620 u90 90),Z1754,Z1754⟩,⟨(R u49 Z2530 49),(R Z6848 u94 94),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z474,Z3855,Z474,Z474⟩,⟨Z1200,Z5036,Z1200,Z1200⟩,⟨(R Z1966 u54 54),(R Z5763 u96 96),(R Z1966 u54 54),(R Z1966 u54 54)⟩,⟨(R u118 Z2770 118),(R Z7056 u16 16),(R u118 Z2770 118),(R u118 Z2770 118)⟩⟩,⟨⟨(R (R (R u78 Z721 78) u94 94) u110 110),(R Z4331 u96 96),(R (R (R u78 Z721 78) u94 94) u110 110),(R (R (R u78 Z721 78) u94 94) u110 110)⟩,⟨Z1318,(R Z5327 u90 90),Z1318,Z1318⟩,⟨Z2087,(R Z6136 u94 94),Z2087,Z2087⟩,⟨(R (R Z2968 u60 60) u62 62),(R Z7308 u16 16),(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u124 Z2975 124),(R (R Z7323 u16 16) u94 94),(R u1 Z4 1)⟩,⟨(R Z746 u16 16),Z4352,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1323,(R Z5339 u127 127),Z1323,Z1323⟩,⟨Z2092,Z6176,Z2092,Z2092⟩⟩,⟨⟨Z175,Z3413,(R Z7455 u94 94),Z175⟩,⟨(R Z988 u81 81),Z4742,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R Z1540 u14 14),Z5474,(R Z1540 u14 14),(R Z1540 u14 14)⟩,⟨(R u45 Z2299 45),(R Z6540 u92 92),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z341,Z3620,Z7673,Z341⟩,⟨Z1107,(R Z4888 u127 127),Z1107,Z1107⟩,⟨Z1772,(R (R Z5631 u90 90) u127 127),Z1772,Z1772⟩,⟨(R u113 Z2552 113),Z6856,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u78 Z492 78),Z3880,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1206,Z5047,Z1206,Z1206⟩,⟨(R u118 Z1975 118),(R Z5770 u96 96),(R u118 Z1975 118),(R u118 Z1975 118)⟩,⟨(R u126 (R u118 Z2775 118) 126),(R Z7086 u94 94),(R u126 (R u118 Z2775 118) 126),(R u126 (R u118 Z2775 118) 126)⟩⟩⟩,⟨⟨⟨Z35,(R u124 Z3080 124),(R (R Z7357 u16 16) u92 92),Z35⟩,⟨(R u78 Z805 78),Z4480,(R u78 Z805 78),(R u78 Z805 78)⟩,⟨Z1397,(R Z5378 u96 96),Z1397,Z1397⟩,⟨Z2175,Z6304,Z2175,Z2175⟩⟩,⟨⟨(R u1 Z195 1),Z3491,Z7514,(R u1 Z195 1)⟩,⟨Z1004,Z4793,Z1004,Z1004⟩,⟨Z1582,(R Z5502 u127 127),Z1582,Z1582⟩,⟨(R u109 Z2327 109),Z6725,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z363,Z3684,(R (R Z7738 u92 92) u94 94),Z363⟩,⟨Z1151,Z4952,Z1151,Z1151⟩,⟨(R u107 Z1830 107),(R Z5667 u96 96),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2613 113),(R Z6918 u16 16),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u107 Z557 107),(R Z4000 u90 90),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1222,Z5218,Z1222,Z1222⟩,⟨Z2025,Z5803,Z2025,Z2025⟩,⟨Z2811,(R Z7173 u16 16),Z2811,Z2811⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R u126 (R (R Z3207 u94 94) u110 110) 126) u128 128),Z7406,(R u65 Z68 65)⟩,⟨Z905,(R Z4560 u96 96),Z905,Z905⟩,⟨Z1424,(R Z5411 u127 127),Z1424,Z1424⟩,⟨(R u43 Z2225 43),Z6372,(R u43 Z2225 43),(R u43 Z2225 43)⟩⟩,⟨⟨(R Z273 u14 14),Z3525,Z7572,(R Z273 u14 14)⟩,⟨Z1034,(R Z4829 u90 90),Z1034,Z1034⟩,⟨(R Z1619 u96 96),(R Z5544 u96 96),(R Z1619 u96 96),(R Z1619 u96 96)⟩,⟨(R Z2483 u110 110),Z6785,(R Z2483 u110 110),(R Z2483 u110 110)⟩⟩,⟨⟨Z387,Z3759,(R Z7785 u94 94),Z387⟩,⟨Z1168,(R Z4983 u90 90),Z1168,Z1168⟩,⟨Z1873,(R Z5709 u96 96),Z1873,Z1873⟩,⟨(R u124 Z2662 124),Z6951,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z609,Z4076,Z609,Z609⟩,⟨(R Z1249 u96 96),(R Z5258 u96 96),(R Z1249 u96 96),(R Z1249 u96 96)⟩,⟨Z2054,(R Z5849 u127 127),Z2054,Z2054⟩,⟨Z2847,(R Z7228 u92 92),Z2847,Z2847⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3324,Z7429,(R u65 Z130 65)⟩,⟨Z960,Z4632,Z960,Z960⟩,⟨Z1503,(R Z5439 u90 90),Z1503,Z1503⟩,⟨(R u43 Z2243 43),(R Z6460 u94 94),(R u43 Z2243 43),(R u43 Z2243 43)⟩⟩,⟨⟨Z309,Z3581,Z7635,Z309⟩,⟨Z1077,(R Z4864 u96 96),Z1077,Z1077⟩,⟨Z1678,(R Z5603 u90 90),Z1678,Z1678⟩,⟨(R u113 Z2511 113),(R Z6820 u94 94),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z403,Z3821,Z403,Z403⟩,⟨Z1188,(R Z5015 u96 96),Z1188,Z1188⟩,⟨(R u109 Z1918 109),Z5743,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u118 (R u113 Z2714 113) 118),(R Z7001 u94 94),(R u118 (R u113 Z2714 113) 118),(R u118 (R u113 Z2714 113) 118)⟩⟩,⟨⟨(R u109 Z657 109),Z4232,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R Z1306 u81 81),(R Z5302 u127 127),(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨Z2076,Z6050,Z2076,Z2076⟩,⟨Z2885,Z7281,Z2885,Z2885⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u124 Z2986 124),(R (R Z7333 u16 16) u92 92),(R u1 Z18 1)⟩,⟨Z750,Z4404,Z750,Z750⟩,⟨Z1327,(R Z5347 u90 90),Z1327,Z1327⟩,⟨Z2096,(R Z6234 u16 16),Z2096,Z2096⟩⟩,⟨⟨Z180,Z3434,Z7463,Z180⟩,⟨Z992,(R Z4750 u127 127),Z992,Z992⟩,⟨(R (R Z1544 u14 14) u62 62),(R Z5480 u127 127),(R (R Z1544 u14 14) u62 62),(R (R Z1544 u14 14) u62 62)⟩,⟨(R u45 Z2309 45),(R Z6570 u94 94),(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z347,Z3639,(R Z7691 u92 92),Z347⟩,⟨(R u118 Z1125 118),Z4894,(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨Z1779,(R Z5638 u90 90),Z1779,Z1779⟩,⟨(R u113 Z2556 113),Z6863,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z509 u90 90),Z3884,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1210,Z5197,Z1210,Z1210⟩,⟨Z1982,(R (R Z5778 u96 96) u127 127),Z1982,Z1982⟩,⟨(R u126 (R u118 Z2780 118) 126),Z7110,(R u126 (R u118 Z2780 118) 126),(R u126 (R u118 Z2780 118) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R u124 (R Z3101 u92 92) 124) u128 128),(R (R Z7364 u16 16) u94 94),(R u1 Z39 1)⟩,⟨(R u78 Z814 78),(R Z4512 u127 127),(R u78 Z814 78),(R u78 Z814 78)⟩,⟨Z1403,Z5384,Z1403,Z1403⟩,⟨Z2201,(R Z6316 u94 94),Z2201,Z2201⟩⟩,⟨⟨(R u65 Z225 65),Z3498,(R Z7531 u94 94),(R u65 Z225 65)⟩,⟨Z1008,Z4799,Z1008,Z1008⟩,⟨Z1586,(R Z5516 u90 90),Z1586,Z1586⟩,⟨(R u45 Z2334 45),Z6758,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z372,Z3712,(R Z7749 u92 92),Z372⟩,⟨Z1156,Z4957,Z1156,Z1156⟩,⟨Z1844,Z5676,Z1844,Z1844⟩,⟨Z2626,(R Z6926 u16 16),Z2626,Z2626⟩⟩,⟨⟨Z579,(R Z4009 u96 96),Z579,Z579⟩,⟨Z1227,Z5224,Z1227,Z1227⟩,⟨Z2035,(R Z5813 u127 127),Z2035,Z2035⟩,⟨Z2819,(R Z7182 u16 16),Z2819,Z2819⟩⟩⟩,⟨⟨⟨Z87,Z3237,Z7415,Z87⟩,⟨Z921,(R Z4576 u96 96),Z921,Z921⟩,⟨Z1434,(R Z5421 u96 96),Z1434,Z1434⟩,⟨(R u107 Z2229 107),(R Z6410 u92 92),(R u107 Z2229 107),(R u107 Z2229 107)⟩⟩,⟨⟨(R u78 Z284 78),Z3547,(R (R Z7588 u92 92) u94 94),(R u78 Z284 78)⟩,⟨(R Z1039 u92 92),(R (R Z4837 u90 90) u127 127),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R (R Z1623 u96 96) u127 127),(R (R Z5550 u96 96) u127 127),(R (R Z1623 u96 96) u127 127),(R (R Z1623 u96 96) u127 127)⟩,⟨(R u49 Z2490 49),(R Z6796 u92 92),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z391,Z3763,Z7803,Z391⟩,⟨Z1176,(R Z4992 u96 96),Z1176,Z1176⟩,⟨Z1877,(R Z5713 u96 96),Z1877,Z1877⟩,⟨(R u124 Z2668 124),Z6963,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R Z615 u92 92),Z4096,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1254,(R Z5269 u96 96),Z1254,Z1254⟩,⟨Z2058,(R Z5865 u127 127),Z2058,Z2058⟩,⟨(R u64 Z2858 64),(R Z7238 u92 92),(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩⟩,⟨⟨⟨Z158,Z3351,(R Z7435 u94 94),Z158⟩,⟨Z969,Z4656,Z969,Z969⟩,⟨Z1507,(R Z5453 u127 127),Z1507,Z1507⟩,⟨(R u43 Z2249 43),Z6468,(R u43 Z2249 43),(R u43 Z2249 43)⟩⟩,⟨⟨Z320,Z3593,(R Z7644 u92 92),Z320⟩,⟨(R Z1090 u81 81),Z4870,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5609 u90 90) u96 96),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2516 113),Z6824,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3830,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1192,Z5023,Z1192,Z1192⟩,⟨(R u109 Z1931 109),(R Z5754 u96 96),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2725 113),(R Z7006 u94 94),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u109 Z664 109),(R Z4276 u96 96),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1311,(R Z5314 u90 90),Z1311,Z1311⟩,⟨Z2080,(R Z6068 u94 94),Z2080,Z2080⟩,⟨(R u113 Z2921 113),(R (R Z7297 u16 16) u92 92),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u43 Z3015 43),(R Z7340 u16 16),(R u65 Z23 65)⟩,⟨Z758,(R Z4428 u90 90),Z758,Z758⟩,⟨Z1362,(R Z5363 u96 96),Z1362,Z1362⟩,⟨Z2100,(R Z6248 u16 16),Z2100,Z2100⟩⟩,⟨⟨Z187,Z3460,Z7489,Z187⟩,⟨Z996,Z4780,Z996,Z996⟩,⟨Z1574,(R Z5487 u127 127),Z1574,Z1574⟩,⟨(R u109 Z2319 109),(R Z6590 u94 94),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z351,Z3656,(R Z7699 u94 94),Z351⟩,⟨Z1133,Z4933,Z1133,Z1133⟩,⟨Z1784,(R (R Z5646 u90 90) u127 127),Z1784,Z1784⟩,⟨(R u49 Z2576 49),Z6872,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u43 Z531 43),Z3958,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1214,(R Z5207 u127 127),Z1214,Z1214⟩,⟨Z1996,Z5789,Z1996,Z1996⟩,⟨Z2793,(R Z7138 u94 94),Z2793,Z2793⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3105,(R Z7370 u16 16),(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4528,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1410 u92 92),Z5391,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u43 Z2210 43),Z6328,(R u43 Z2210 43),(R u43 Z2210 43)⟩⟩,⟨⟨(R u65 Z232 65),Z3505,(R Z7536 u94 94),(R u65 Z232 65)⟩,⟨Z1018,Z4808,Z1018,Z1018⟩,⟨Z1590,(R Z5522 u96 96),Z1590,Z1590⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z6770 u16 16) u94 94),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R Z379 u16 16),Z3718,(R Z7771 u94 94),(R Z379 u16 16)⟩,⟨Z1160,Z4961,Z1160,Z1160⟩,⟨Z1856,(R Z5686 u127 127),Z1856,Z1856⟩,⟨(R Z2650 u60 60),(R Z6936 u92 92),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z589,Z4024,Z589,Z589⟩,⟨Z1233,(R Z5239 u90 90),Z1233,Z1233⟩,⟨Z2046,Z5823,Z2046,Z2046⟩,⟨(R Z2834 u127 127),Z7191,(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u64 Z3284 64),Z7420,(R u1 Z100 1)⟩,⟨(R Z932 u81 81),Z4592,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1467,Z5427,Z1467,Z1467⟩,⟨(R u107 Z2234 107),Z6422,(R u107 Z2234 107),(R u107 Z2234 107)⟩⟩,⟨⟨(R u78 Z290 78),Z3559,(R Z7599 u94 94),(R u78 Z290 78)⟩,⟨Z1044,Z4853,Z1044,Z1044⟩,⟨Z1630,(R Z5576 u127 127),Z1630,Z1630⟩,⟨(R u49 Z2495 49),Z6801,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z395,Z3769,Z395,Z395⟩,⟨Z1180,Z5003,Z1180,Z1180⟩,⟨Z1885,Z5721,Z1885,Z1885⟩,⟨(R u124 Z2672 124),(R Z6972 u92 92),(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨(R u45 Z631 45),(R Z4120 u127 127),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1278,(R Z5273 u96 96),Z1278,Z1278⟩,⟨Z2062,Z5984,Z2062,Z2062⟩,⟨(R u118 Z2869 118),Z7246,(R u118 Z2869 118),(R u118 Z2869 118)⟩⟩⟩,⟨⟨⟨Z162,Z3378,(R (R Z7444 u92 92) u94 94),Z162⟩,⟨Z979,Z4680,Z979,Z979⟩,⟨(R Z1514 u94 94),(R Z5463 u127 127),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u124 (R u107 Z2271 107) 124),Z6482,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩⟩,⟨⟨Z329,Z3602,(R Z7652 u94 94),Z329⟩,⟨Z1095,Z4876,Z1095,Z1095⟩,⟨Z1746,(R (R Z5613 u90 90) u96 96),Z1746,Z1746⟩,⟨(R u49 Z2524 49),(R Z6840 u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z455,Z3847,Z455,Z455⟩,⟨Z1197,Z5030,Z1197,Z1197⟩,⟨Z1956,(R (R Z5760 u96 96) u127 127),Z1956,Z1956⟩,⟨(R u118 Z2764 118),(R Z7044 u94 94),(R u118 Z2764 118),(R u118 Z2764 118)⟩⟩,⟨⟨(R u78 Z708 78),(R Z4312 u127 127),(R u78 Z708 78),(R u78 Z708 78)⟩,⟨Z1315,Z5322,Z1315,Z1315⟩,⟨Z2084,Z6120,Z2084,Z2084⟩,⟨Z2946,(R Z7302 u16 16),Z2946,Z2946⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u124 (R u107 Z3033 107) 124),(R Z7351 u16 16),(R u65 Z28 65)⟩,⟨Z774,(R Z4452 u90 90),Z774,Z774⟩,⟨Z1381,(R Z5374 u96 96),Z1381,Z1381⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6296,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩⟩,⟨⟨Z191,Z3465,(R Z7503 u94 94),Z191⟩,⟨Z1000,(R Z4789 u96 96),Z1000,Z1000⟩,⟨Z1578,Z5494,Z1578,Z1578⟩,⟨(R u109 Z2323 109),Z6718,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z356,Z3675,Z7709,Z356⟩,⟨(R Z1142 u94 94),(R Z4942 u96 96),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R u107 Z1818 107),(R Z5662 u127 127),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2603 113),Z6902,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u107 Z548 107),Z3984,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1218,Z5214,Z1218,Z1218⟩,⟨Z2020,(R Z5795 u127 127),Z2020,Z2020⟩,⟨Z2801,Z7146,Z2801,Z2801⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u126 (R u109 Z3141 109) 126),(R Z7401 u92 92),(R u65 Z64 65)⟩,⟨Z883,(R Z4549 u127 127),Z883,Z883⟩,⟨Z1415,(R Z5402 u127 127),Z1415,Z1415⟩,⟨(R u43 Z2216 43),Z6352,(R u43 Z2216 43),(R u43 Z2216 43)⟩⟩,⟨⟨Z247,Z3519,(R Z7568 u92 92),Z247⟩,⟨Z1025,Z4820,Z1025,Z1025⟩,⟨Z1609,Z5538,Z1609,Z1609⟩,⟨Z2435,Z6780,Z2435,Z2435⟩⟩,⟨⟨Z383,Z3733,(R Z7777 u94 94),Z383⟩,⟨Z1164,(R Z4969 u96 96),Z1164,Z1164⟩,⟨Z1862,Z5698,Z1862,Z1862⟩,⟨(R Z2654 u60 60),Z6941,(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨Z593,Z4036,Z593,Z593⟩,⟨Z1240,Z5247,Z1240,Z1240⟩,⟨Z2050,(R Z5831 u127 127),Z2050,Z2050⟩,⟨(R Z2838 u127 127),Z7200,(R Z2838 u127 127),(R Z2838 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3320,(R Z7425 u94 94),(R u65 Z118 65)⟩,⟨Z941,Z4608,Z941,Z941⟩,⟨Z1487,(R Z5434 u90 90),Z1487,Z1487⟩,⟨(R u107 Z2238 107),Z6438,(R u107 Z2238 107),(R u107 Z2238 107)⟩⟩,⟨⟨Z300,Z3574,Z7606,Z300⟩,⟨Z1067,(R Z4860 u96 96),Z1067,Z1067⟩,⟨(R u64 Z1638 64),(R (R Z5588 u90 90) u96 96),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨(R u113 Z2506 113),Z6811,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z399,Z3794,Z399,Z399⟩,⟨Z1184,(R Z5011 u127 127),Z1184,Z1184⟩,⟨Z1889,Z5734,Z1889,Z1889⟩,⟨(R u49 Z2694 49),Z6976,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z4216 u96 96),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R (R Z1301 u81 81) u90 90),Z5286,(R (R Z1301 u81 81) u90 90),(R (R Z1301 u81 81) u90 90)⟩,⟨Z2066,Z6006,Z2066,Z2066⟩,⟨Z2876,(R Z7255 u92 92),Z2876,Z2876⟩⟩⟩,⟨⟨⟨Z167,Z3394,(R Z7450 u92 92),Z167⟩,⟨(R Z983 u81 81),(R Z4720 u127 127),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1520,(R Z5467 u96 96),Z1520,Z1520⟩,⟨(R u107 Z2275 107),Z6504,(R u107 Z2275 107),(R u107 Z2275 107)⟩⟩,⟨⟨Z334,Z3614,(R Z7657 u94 94),Z334⟩,⟨Z1100,(R Z4882 u127 127),Z1100,Z1100⟩,⟨Z1755,(R Z5621 u90 90),Z1755,Z1755⟩,⟨(R u49 Z2531 49),(R Z6849 u94 94),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z475,Z3861,Z475,Z475⟩,⟨Z1201,Z5038,Z1201,Z1201⟩,⟨(R Z1967 u54 54),(R Z5764 u96 96),(R Z1967 u54 54),(R Z1967 u54 54)⟩,⟨(R u126 (R u118 Z2771 118) 126),(R (R Z7059 u16 16) u94 94),(R u126 (R u118 Z2771 118) 126),(R u126 (R u118 Z2771 118) 126)⟩⟩,⟨⟨(R (R (R u78 Z722 78) u94 94) u110 110),(R Z4332 u96 96),(R (R (R u78 Z722 78) u94 94) u110 110),(R (R (R u78 Z722 78) u94 94) u110 110)⟩,⟨Z1319,(R Z5330 u96 96),Z1319,Z1319⟩,⟨Z2088,Z6140,Z2088,Z2088⟩,⟨(R Z2970 u60 60),(R (R Z7311 u16 16) u94 94),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u126 Z2978 126),(R Z7324 u16 16),(R u1 Z5 1)⟩,⟨(R Z747 u16 16),Z4356,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1324,(R Z5340 u90 90),Z1324,Z1324⟩,⟨Z2093,Z6182,Z2093,Z2093⟩⟩,⟨⟨Z176,Z3418,(R Z7456 u94 94),Z176⟩,⟨Z989,Z4745,Z989,Z989⟩,⟨(R Z1541 u62 62),Z5475,(R Z1541 u62 62),(R Z1541 u62 62)⟩,⟨(R u45 Z2301 45),(R Z6544 u92 92),(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z343,Z3632,Z7675,Z343⟩,⟨Z1109,Z4889,Z1109,Z1109⟩,⟨Z1774,(R Z5633 u90 90),Z1774,Z1774⟩,⟨(R u118 (R u113 Z2553 113) 118),Z6857,(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩⟩,⟨⟨(R u78 Z496 78),Z3881,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1207,(R Z5050 u127 127),Z1207,Z1207⟩,⟨Z1976,(R (R Z5773 u96 96) u127 127),Z1976,Z1976⟩,⟨(R u118 Z2776 118),(R Z7098 u94 94),(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u124 Z3092 124),(R (R Z7360 u16 16) u92 92),(R u1 Z36 1)⟩,⟨(R u78 Z807 78),Z4484,(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1398,(R (R Z5381 u96 96) u127 127),Z1398,Z1398⟩,⟨Z2176,(R Z6310 u92 92),Z2176,Z2176⟩⟩,⟨⟨(R u1 Z200 1),Z3493,(R (R Z7522 u92 92) u94 94),(R u1 Z200 1)⟩,⟨Z1005,Z4794,Z1005,Z1005⟩,⟨Z1583,(R Z5505 u127 127),Z1583,Z1583⟩,⟨(R (R u109 Z2328 109) u110 110),(R Z6739 u94 94),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩⟩,⟨⟨Z365,Z3688,(R (R Z7739 u92 92) u94 94),Z365⟩,⟨Z1152,Z4954,Z1152,Z1152⟩,⟨Z1833,(R Z5668 u96 96),Z1833,Z1833⟩,⟨(R u113 Z2614 113),(R Z6919 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u107 Z558 107),Z4004,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1223,(R Z5221 u127 127),Z1223,Z1223⟩,⟨Z2026,(R Z5806 u127 127),Z2026,Z2026⟩,⟨Z2812,(R Z7177 u16 16),Z2812,Z2812⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u64 Z3213 64),Z7411,(R u65 Z69 65)⟩,⟨Z906,(R Z4564 u96 96),Z906,Z906⟩,⟨Z1425,(R Z5414 u127 127),Z1425,Z1425⟩,⟨(R u107 Z2226 107),Z6402,(R u107 Z2226 107),(R u107 Z2226 107)⟩⟩,⟨⟨(R u78 Z275 78),Z3540,Z7573,(R u78 Z275 78)⟩,⟨(R Z1036 u92 92),(R Z4832 u90 90),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨(R (R Z1620 u96 96) u127 127),(R Z5545 u96 96),(R (R Z1620 u96 96) u127 127),(R (R Z1620 u96 96) u127 127)⟩,⟨(R (R Z2484 u110 110) u128 128),Z6787,(R (R Z2484 u110 110) u128 128),(R (R Z2484 u110 110) u128 128)⟩⟩,⟨⟨Z388,Z3760,(R Z7788 u94 94),Z388⟩,⟨Z1170,(R Z4986 u90 90),Z1170,Z1170⟩,⟨Z1874,(R Z5710 u96 96),Z1874,Z1874⟩,⟨(R u124 Z2663 124),Z6959,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R Z612 u92 92),Z4080,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R Z1251 u96 96),Z5264,(R Z1251 u96 96),(R Z1251 u96 96)⟩,⟨Z2055,Z5853,Z2055,Z2055⟩,⟨(R u64 Z2848 64),(R Z7229 u94 94),(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩⟩,⟨⟨⟨Z139,Z3325,Z7431,Z139⟩,⟨Z962,Z4636,Z962,Z962⟩,⟨Z1504,(R (R Z5442 u90 90) u127 127),Z1504,Z1504⟩,⟨(R u43 Z2244 43),Z6462,(R u43 Z2244 43),(R u43 Z2244 43)⟩⟩,⟨⟨Z310,Z3582,Z7637,Z310⟩,⟨Z1082,(R (R Z4867 u96 96) u127 127),Z1082,Z1082⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5604 u90 90),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2512 113),Z6821,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z404,Z3823,Z404,Z404⟩,⟨Z1189,(R Z5016 u96 96),Z1189,Z1189⟩,⟨(R u109 Z1924 109),(R Z5746 u127 127),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2718 113),(R Z7002 u94 94),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u109 Z659 109),Z4236,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1308,Z5303,Z1308,Z1308⟩,⟨Z2077,Z6054,Z2077,Z2077⟩,⟨(R Z2891 u128 128),(R Z7294 u16 16),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u126 Z2989 126),(R (R Z7334 u16 16) u94 94),(R u65 Z19 65)⟩,⟨Z752,Z4408,Z752,Z752⟩,⟨Z1330,(R Z5348 u90 90),Z1330,Z1330⟩,⟨Z2097,(R Z6236 u16 16),Z2097,Z2097⟩⟩,⟨⟨Z184,Z3436,Z7465,Z184⟩,⟨Z993,Z4769,Z993,Z993⟩,⟨(R (R Z1545 u14 14) u62 62),Z5482,(R (R Z1545 u14 14) u62 62),(R (R Z1545 u14 14) u62 62)⟩,⟨(R u45 Z2310 45),(R Z6572 u94 94),(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z348,Z3652,(R Z7694 u92 92),Z348⟩,⟨Z1127,(R Z4897 u127 127),Z1127,Z1127⟩,⟨Z1780,(R Z5639 u90 90),Z1780,Z1780⟩,⟨(R u113 Z2557 113),Z6866,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z512,Z3885,Z512,Z512⟩,⟨Z1211,(R Z5198 u96 96),Z1211,Z1211⟩,⟨(R u118 Z1985 118),(R Z5779 u96 96),(R u118 Z1985 118),(R u118 Z1985 118)⟩,⟨(R u118 Z2783 118),Z7115,(R u118 Z2783 118),(R u118 Z2783 118)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u124 (R Z3102 u92 92) 124),(R (R Z7365 u16 16) u94 94),(R u1 Z41 1)⟩,⟨(R u78 Z816 78),(R Z4516 u96 96),(R u78 Z816 78),(R u78 Z816 78)⟩,⟨(R Z1407 u92 92),Z5385,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R Z2202 u110 110),Z6318,(R Z2202 u110 110),(R Z2202 u110 110)⟩⟩,⟨⟨(R u65 Z226 65),Z3500,(R Z7532 u94 94),(R u65 Z226 65)⟩,⟨Z1009,(R Z4800 u90 90),Z1009,Z1009⟩,⟨Z1587,(R Z5517 u90 90),Z1587,Z1587⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6764 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨(R Z375 u16 16),Z3713,(R Z7757 u92 92),(R Z375 u16 16)⟩,⟨Z1157,Z4958,Z1157,Z1157⟩,⟨Z1849,(R Z5679 u127 127),Z1849,Z1849⟩,⟨Z2628,(R Z6927 u16 16),Z2628,Z2628⟩⟩,⟨⟨(R Z586 u16 16),(R Z4011 u96 96),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1228,(R Z5225 u96 96),Z1228,Z1228⟩,⟨Z2038,Z5817,Z2038,Z2038⟩,⟨Z2820,(R Z7186 u16 16),Z2820,Z2820⟩⟩⟩,⟨⟨⟨Z88,(R u64 Z3272 64),Z7416,Z88⟩,⟨Z922,(R (R Z4585 u96 96) u127 127),Z922,Z922⟩,⟨(R Z1435 u60 60),Z5422,(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨(R u107 Z2230 107),(R Z6414 u94 94),(R u107 Z2230 107),(R u107 Z2230 107)⟩⟩,⟨⟨(R u78 Z287 78),Z3553,(R Z7589 u92 92),(R u78 Z287 78)⟩,⟨(R Z1040 u92 92),(R Z4839 u96 96),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1626,Z5555,Z1626,Z1626⟩,⟨(R u49 Z2491 49),(R Z6797 u94 94),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z392,Z3764,Z7806,Z392⟩,⟨Z1177,Z4998,Z1177,Z1177⟩,⟨Z1879,(R (R Z5716 u96 96) u127 127),Z1879,Z1879⟩,⟨(R u124 Z2669 124),Z6964,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R Z616 u92 92),Z4100,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1255,(R Z5270 u96 96),Z1255,Z1255⟩,⟨Z2059,Z5972,Z2059,Z2059⟩,⟨(R u64 Z2860 64),(R Z7239 u94 94),(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩⟩,⟨⟨⟨Z159,Z3352,Z7438,Z159⟩,⟨Z970,Z4660,Z970,Z970⟩,⟨Z1509,(R Z5454 u96 96),Z1509,Z1509⟩,⟨(R u43 Z2251 43),Z6470,(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩,⟨⟨Z321,Z3594,(R Z7645 u92 92),Z321⟩,⟨(R Z1091 u81 81),Z4871,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1731,(R (R Z5610 u90 90) u96 96),Z1731,Z1731⟩,⟨(R u113 Z2518 113),Z6826,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3842,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1193,Z5024,Z1193,Z1193⟩,⟨(R u109 Z1936 109),(R Z5755 u96 96),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u113 Z2726 113),(R Z7007 u94 94),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u78 Z698 78),Z4288,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1312,Z5316,Z1312,Z1312⟩,⟨Z2081,(R Z6108 u16 16),Z2081,Z2081⟩,⟨(R u113 Z2928 113),(R (R Z7298 u16 16) u94 94),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u43 Z3018 43),(R (R Z7343 u16 16) u92 92),(R u65 Z24 65)⟩,⟨Z764,(R (R Z4432 u90 90) u96 96),Z764,Z764⟩,⟨Z1365,Z5369,Z1365,Z1365⟩,⟨Z2101,(R (R Z6256 u16 16) u92 92),Z2101,Z2101⟩⟩,⟨⟨Z188,Z3462,(R Z7492 u94 94),Z188⟩,⟨Z997,(R Z4783 u127 127),Z997,Z997⟩,⟨Z1575,Z5488,Z1575,Z1575⟩,⟨(R u109 Z2320 109),(R Z6592 u94 94),(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z352,Z3660,(R Z7702 u94 94),Z352⟩,⟨(R u118 Z1134 118),(R Z4936 u127 127),(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R u43 Z1789 43),(R (R Z5649 u90 90) u127 127),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2579 49),(R Z6885 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u107 Z542 107),(R Z3970 u127 127),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1215,Z5208,Z1215,Z1215⟩,⟨Z2006,Z5790,Z2006,Z2006⟩,⟨Z2795,(R Z7139 u94 94),Z2795,Z2795⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u45 Z3121 45),(R Z7377 u16 16),(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4532,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1411 u92 92),Z5392,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u43 Z2212 43),Z6330,(R u43 Z2212 43),(R u43 Z2212 43)⟩⟩,⟨⟨(R u65 Z233 65),Z3506,Z7539,(R u65 Z233 65)⟩,⟨Z1019,Z4809,Z1019,Z1019⟩,⟨Z1591,(R Z5531 u127 127),Z1591,Z1591⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6772 u16 16),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z380,Z3719,(R Z7773 u94 94),Z380⟩,⟨Z1161,Z4962,Z1161,Z1161⟩,⟨Z1858,Z5689,Z1858,Z1858⟩,⟨Z2651,(R Z6937 u94 94),Z2651,Z2651⟩⟩,⟨⟨(R Z590 u16 16),Z4028,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1234,(R Z5242 u90 90),Z1234,Z1234⟩,⟨Z2047,Z5824,Z2047,Z2047⟩,⟨(R Z2835 u127 127),(R Z7192 u92 92),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3317,Z7421,(R u65 Z115 65)⟩,⟨(R (R Z933 u81 81) u90 90),Z4596,(R (R Z933 u81 81) u90 90),(R (R Z933 u81 81) u90 90)⟩,⟨Z1468,(R Z5430 u127 127),Z1468,Z1468⟩,⟨(R u107 Z2235 107),Z6426,(R u107 Z2235 107),(R u107 Z2235 107)⟩⟩,⟨⟨(R u78 Z291 78),Z3564,(R Z7600 u94 94),(R u78 Z291 78)⟩,⟨Z1063,Z4855,Z1063,Z1063⟩,⟨(R u64 Z1632 64),Z5577,(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨(R u49 Z2496 49),Z6806,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z396,Z3771,Z396,Z396⟩,⟨Z1181,Z5004,Z1181,Z1181⟩,⟨Z1886,(R Z5724 u127 127),Z1886,Z1886⟩,⟨(R u124 Z2674 124),(R Z6973 u94 94),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R u45 Z633 45),Z4196,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1279,(R (R Z5276 u96 96) u127 127),Z1279,Z1279⟩,⟨Z2063,(R Z5992 u92 92),Z2063,Z2063⟩,⟨(R u118 Z2870 118),(R (R Z7248 u92 92) u94 94),(R u118 Z2870 118),(R u118 Z2870 118)⟩⟩⟩,⟨⟨⟨Z164,Z3382,(R Z7445 u92 92),Z164⟩,⟨Z980,(R Z4692 u127 127),Z980,Z980⟩,⟨(R Z1515 u94 94),(R Z5464 u96 96),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u107 Z2272 107),Z6484,(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨Z330,Z3608,(R Z7653 u94 94),Z330⟩,⟨Z1096,Z4877,Z1096,Z1096⟩,⟨Z1748,(R (R (R Z5616 u90 90) u96 96) u127 127),Z1748,Z1748⟩,⟨(R u49 Z2525 49),(R Z6842 u92 92),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z459,Z3848,Z459,Z459⟩,⟨Z1198,Z5032,Z1198,Z1198⟩,⟨(R Z1964 u54 54),(R Z5761 u96 96),(R Z1964 u54 54),(R Z1964 u54 54)⟩,⟨(R u126 (R u118 Z2768 118) 126),(R Z7053 u16 16),(R u126 (R u118 Z2768 118) 126),(R u126 (R u118 Z2768 118) 126)⟩⟩,⟨⟨(R (R u78 Z719 78) u110 110),Z4328,(R (R u78 Z719 78) u110 110),(R (R u78 Z719 78) u110 110)⟩,⟨Z1316,Z5323,Z1316,Z1316⟩,⟨Z2085,Z6124,Z2085,Z2085⟩,⟨Z2956,(R Z7305 u16 16),Z2956,Z2956⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R u124 (R u107 Z3035 107) 124),(R (R (R Z7353 u16 16) u92 92) u94 94),(R u65 Z30 65)⟩,⟨Z775,(R Z4456 u90 90),Z775,Z775⟩,⟨Z1382,(R Z5375 u96 96),Z1382,Z1382⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6298,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩⟩,⟨⟨Z192,Z3467,Z7504,Z192⟩,⟨Z1001,Z4790,Z1001,Z1001⟩,⟨Z1579,Z5495,Z1579,Z1579⟩,⟨(R u109 Z2324 109),Z6719,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z357,Z3680,(R (R Z7733 u92 92) u94 94),Z357⟩,⟨Z1148,Z4946,Z1148,Z1148⟩,⟨(R u107 Z1819 107),(R Z5663 u96 96),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2604 113),Z6904,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u107 Z551 107),Z3992,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1219,Z5215,Z1219,Z1219⟩,⟨Z2021,Z5797,Z2021,Z2021⟩,⟨Z2804,Z7147,Z2804,Z2804⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u109 Z3150 109),(R Z7402 u94 94),(R u65 Z65 65)⟩,⟨Z894,(R Z4551 u127 127),Z894,Z894⟩,⟨Z1416,Z5404,Z1416,Z1416⟩,⟨(R u43 Z2222 43),Z6356,(R u43 Z2222 43),(R u43 Z2222 43)⟩⟩,⟨⟨Z259,Z3521,(R Z7569 u94 94),Z259⟩,⟨Z1027,Z4821,Z1027,Z1027⟩,⟨Z1610,(R Z5541 u127 127),Z1610,Z1610⟩,⟨(R Z2457 u16 16),Z6781,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z384,Z3735,(R Z7779 u94 94),Z384⟩,⟨Z1165,Z4972,Z1165,Z1165⟩,⟨Z1863,(R Z5701 u127 127),Z1863,Z1863⟩,⟨(R u124 Z2659 124),Z6943,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z596,(R Z4047 u127 127),Z596,Z596⟩,⟨Z1243,(R Z5248 u96 96),Z1243,Z1243⟩,⟨Z2051,(R Z5834 u127 127),Z2051,Z2051⟩,⟨(R Z2839 u127 127),Z7215,(R Z2839 u127 127),(R Z2839 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3321,Z7426,(R u65 Z126 65)⟩,⟨Z957,(R Z4620 u127 127),Z957,Z957⟩,⟨Z1488,(R Z5435 u90 90),Z1488,Z1488⟩,⟨(R u107 Z2239 107),Z6442,(R u107 Z2239 107),(R u107 Z2239 107)⟩⟩,⟨⟨Z302,Z3575,Z7607,Z302⟩,⟨Z1068,(R Z4861 u96 96),Z1068,Z1068⟩,⟨(R u64 Z1640 64),(R Z5593 u90 90),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R u113 Z2507 113),Z6812,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z400,Z3795,Z400,Z400⟩,⟨Z1185,(R Z5012 u96 96),Z1185,Z1185⟩,⟨Z1890,(R Z5737 u127 127),Z1890,Z1890⟩,⟨(R u118 (R u113 Z2708 113) 118),Z6977,(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4220,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R (R Z1302 u81 81) u90 90),Z5288,(R (R Z1302 u81 81) u90 90),(R (R Z1302 u81 81) u90 90)⟩,⟨Z2067,Z6008,Z2067,Z2067⟩,⟨(R u118 Z2878 118),(R Z7257 u94 94),(R u118 Z2878 118),(R u118 Z2878 118)⟩⟩⟩,⟨⟨⟨Z172,Z3395,(R Z7451 u92 92),Z172⟩,⟨(R Z984 u81 81),Z4735,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1521,(R Z5468 u96 96),Z1521,Z1521⟩,⟨(R u124 (R u107 Z2276 107) 124),(R (R Z6533 u92 92) u94 94),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩⟩,⟨⟨Z335,Z3615,(R Z7658 u94 94),Z335⟩,⟨Z1101,Z4883,Z1101,Z1101⟩,⟨Z1756,(R (R Z5624 u90 90) u127 127),Z1756,Z1756⟩,⟨(R u49 Z2532 49),(R Z6850 u94 94),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z480 u14 14),Z3866,(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1203,(R Z5041 u127 127),Z1203,Z1203⟩,⟨(R Z1969 u54 54),(R (R Z5767 u96 96) u127 127),(R Z1969 u54 54),(R Z1969 u54 54)⟩,⟨(R u118 Z2772 118),(R Z7062 u16 16),(R u118 Z2772 118),(R u118 Z2772 118)⟩⟩,⟨⟨(R (R (R u78 Z723 78) u94 94) u110 110),Z4336,(R (R (R u78 Z723 78) u94 94) u110 110),(R (R (R u78 Z723 78) u94 94) u110 110)⟩,⟨Z1320,Z5331,Z1320,Z1320⟩,⟨Z2089,Z6148,Z2089,Z2089⟩,⟨(R Z2971 u62 62),(R Z7317 u16 16),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u126 (R u124 Z2983 124) 126),(R Z7326 u16 16),(R u1 Z8 1)⟩,⟨(R Z748 u16 16),(R Z4368 u127 127),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1325,(R (R Z5342 u90 90) u96 96),Z1325,Z1325⟩,⟨Z2094,(R Z6196 u92 92),Z2094,Z2094⟩⟩,⟨⟨Z178,Z3432,(R Z7458 u94 94),Z178⟩,⟨Z990,Z4746,Z990,Z990⟩,⟨(R (R Z1542 u14 14) u62 62),Z5476,(R (R Z1542 u14 14) u62 62),(R (R Z1542 u14 14) u62 62)⟩,⟨(R u45 Z2306 45),(R Z6546 u92 92),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z344,Z3633,(R (R Z7688 u92 92) u94 94),Z344⟩,⟨Z1112,Z4890,Z1112,Z1112⟩,⟨Z1775,(R Z5634 u90 90),Z1775,Z1775⟩,⟨(R u118 (R u113 Z2554 113) 118),Z6858,(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩⟩,⟨⟨(R u78 Z498 78),Z3882,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1208,(R Z5053 u127 127),Z1208,Z1208⟩,⟨(R u118 Z1979 118),(R Z5774 u96 96),(R u118 Z1979 118),(R u118 Z1979 118)⟩,⟨(R u126 (R u118 Z2777 118) 126),Z7102,(R u126 (R u118 Z2777 118) 126),(R u126 (R u118 Z2777 118) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R u124 Z3099 124) u128 128),(R (R Z7362 u16 16) u94 94),(R u1 Z37 1)⟩,⟨Z810,Z4496,Z810,Z810⟩,⟨Z1399,Z5382,Z1399,Z1399⟩,⟨Z2177,(R Z6312 u92 92),Z2177,Z2177⟩⟩,⟨⟨(R u1 Z206 1),Z3495,(R Z7525 u92 92),(R u1 Z206 1)⟩,⟨Z1006,Z4795,Z1006,Z1006⟩,⟨Z1584,(R (R Z5511 u90 90) u96 96),Z1584,Z1584⟩,⟨(R u45 Z2330 45),Z6742,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z366,Z3707,(R Z7741 u92 92),Z366⟩,⟨Z1154,Z4955,Z1154,Z1154⟩,⟨Z1837,(R (R Z5671 u96 96) u127 127),Z1837,Z1837⟩,⟨(R u113 Z2616 113),(R Z6920 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z565,Z4007,Z565,Z565⟩,⟨Z1224,(R Z5222 u90 90),Z1224,Z1224⟩,⟨Z2029,Z5807,Z2029,Z2029⟩,⟨Z2816,(R (R Z7178 u16 16) u92 92),Z2816,Z2816⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u64 Z3216 64),(R Z7413 u92 92),(R u65 Z70 65)⟩,⟨Z907,(R Z4568 u96 96),Z907,Z907⟩,⟨Z1427,(R Z5418 u90 90),Z1427,Z1427⟩,⟨(R u107 Z2227 107),Z6404,(R u107 Z2227 107),(R u107 Z2227 107)⟩⟩,⟨⟨(R u78 Z281 78),Z3545,Z7575,(R u78 Z281 78)⟩,⟨(R Z1037 u92 92),(R Z4833 u90 90),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R (R Z1621 u96 96) u127 127),(R Z5546 u96 96),(R (R Z1621 u96 96) u127 127),(R (R Z1621 u96 96) u127 127)⟩,⟨(R (R Z2485 u110 110) u128 128),Z6788,(R (R Z2485 u110 110) u128 128),(R (R Z2485 u110 110) u128 128)⟩⟩,⟨⟨Z389,Z3761,Z7797,Z389⟩,⟨Z1172,(R Z4987 u90 90),Z1172,Z1172⟩,⟨Z1875,(R Z5711 u96 96),Z1875,Z1875⟩,⟨Z2664,(R Z6961 u92 92),Z2664,Z2664⟩⟩,⟨⟨Z613,(R Z4084 u96 96),Z613,Z613⟩,⟨(R Z1252 u96 96),(R Z5267 u127 127),(R Z1252 u96 96),(R Z1252 u96 96)⟩,⟨Z2056,(R Z5856 u127 127),Z2056,Z2056⟩,⟨(R u64 Z2849 64),Z7230,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩⟩,⟨⟨⟨Z141,Z3326,Z7432,Z141⟩,⟨Z967,(R Z4648 u127 127),Z967,Z967⟩,⟨Z1505,(R Z5444 u96 96),Z1505,Z1505⟩,⟨(R u43 Z2246 43),Z6464,(R u43 Z2246 43),(R u43 Z2246 43)⟩⟩,⟨⟨Z315,Z3585,Z7638,Z315⟩,⟨Z1083,Z4868,Z1083,Z1083⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5607 u90 90) u127 127),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2513 113),Z6822,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z405,Z3825,Z405,Z405⟩,⟨Z1190,(R Z5017 u96 96),Z1190,Z1190⟩,⟨(R u109 Z1925 109),(R Z5749 u127 127),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2719 113),(R Z7003 u94 94),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u109 Z660 109),Z4240,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1309,(R Z5306 u127 127),Z1309,Z1309⟩,⟨Z2078,Z6056,Z2078,Z2078⟩,⟨(R u49 Z2895 49),(R Z7295 u16 16),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z2999,(R Z7335 u16 16),(R u65 Z20 65)⟩,⟨Z753,(R Z4420 u127 127),Z753,Z753⟩,⟨Z1360,(R (R Z5351 u90 90) u127 127),Z1360,Z1360⟩,⟨Z2098,(R Z6242 u16 16),Z2098,Z2098⟩⟩,⟨⟨Z185,Z3437,Z7474,Z185⟩,⟨Z994,(R Z4774 u96 96),Z994,Z994⟩,⟨Z1572,Z5483,Z1572,Z1572⟩,⟨(R u45 Z2311 45),(R Z6578 u94 94),(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨Z349,Z3653,(R Z7695 u92 92),Z349⟩,⟨(R u118 Z1128 118),(R Z4900 u127 127),(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨Z1781,(R (R Z5642 u90 90) u127 127),Z1781,Z1781⟩,⟨(R u113 Z2558 113),Z6869,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u43 Z519 43),Z3886,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1212,Z5200,Z1212,Z1212⟩,⟨(R u118 Z1988 118),(R (R Z5782 u96 96) u127 127),(R u118 Z1988 118),(R u118 Z1988 118)⟩,⟨Z2787,(R (R Z7128 u92 92) u94 94),Z2787,Z2787⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R u124 (R Z3103 u92 92) 124) u128 128),(R (R Z7367 u16 16) u94 94),(R u1 Z42 1)⟩,⟨(R u78 Z818 78),Z4520,(R u78 Z818 78),(R u78 Z818 78)⟩,⟨(R Z1408 u92 92),Z5386,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R Z2203 u110 110),Z6320,(R Z2203 u110 110),(R Z2203 u110 110)⟩⟩,⟨⟨(R u65 Z227 65),Z3501,(R Z7533 u94 94),(R u65 Z227 65)⟩,⟨Z1015,(R Z4803 u96 96),Z1015,Z1015⟩,⟨Z1588,(R (R Z5520 u90 90) u127 127),Z1588,Z1588⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6766 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R Z377 u16 16),Z3715,(R Z7769 u94 94),(R Z377 u16 16)⟩,⟨Z1158,Z4959,Z1158,Z1158⟩,⟨Z1850,Z5681,Z1850,Z1850⟩,⟨Z2647,Z6933,Z2647,Z2647⟩⟩,⟨⟨(R Z587 u16 16),(R Z4012 u96 96),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1230,(R Z5234 u127 127),Z1230,Z1230⟩,⟨Z2043,Z5818,Z2043,Z2043⟩,⟨Z2823,Z7189,Z2823,Z2823⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u64 Z3273 64),Z7417,(R u1 Z89 1)⟩,⟨(R (R Z930 u81 81) u90 90),(R (R Z4587 u96 96) u127 127),(R (R Z930 u81 81) u90 90),(R (R Z930 u81 81) u90 90)⟩,⟨(R Z1439 u60 60),Z5425,(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u107 Z2232 107),(R Z6416 u94 94),(R u107 Z2232 107),(R u107 Z2232 107)⟩⟩,⟨⟨(R u78 Z288 78),Z3555,(R Z7597 u94 94),(R u78 Z288 78)⟩,⟨(R Z1041 u92 92),Z4845,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1627,(R Z5565 u127 127),Z1627,Z1627⟩,⟨(R u49 Z2492 49),Z6798,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z393,Z3765,Z393,Z393⟩,⟨Z1178,(R Z5001 u127 127),Z1178,Z1178⟩,⟨Z1882,Z5718,Z1882,Z1882⟩,⟨Z2670,Z6965,Z2670,Z2670⟩⟩,⟨⟨(R Z617 u92 92),Z4104,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1275,(R Z5271 u96 96),Z1275,Z1275⟩,⟨Z2060,Z5978,Z2060,Z2060⟩,⟨(R Z2863 u54 54),Z7240,(R Z2863 u54 54),(R Z2863 u54 54)⟩⟩⟩,⟨⟨⟨Z160,Z3357,Z7441,Z160⟩,⟨Z971,(R Z4672 u127 127),Z971,Z971⟩,⟨Z1510,Z5459,Z1510,Z1510⟩,⟨(R u107 Z2269 107),Z6472,(R u107 Z2269 107),(R u107 Z2269 107)⟩⟩,⟨⟨Z326,Z3598,(R Z7646 u92 92),Z326⟩,⟨(R Z1093 u81 81),Z4872,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z1742,(R (R Z5611 u90 90) u96 96),Z1742,Z1742⟩,⟨(R u113 (R Z2521 u81 81) 113),Z6833,(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3843,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1194,Z5025,Z1194,Z1194⟩,⟨Z1939,(R Z5756 u96 96),Z1939,Z1939⟩,⟨(R u126 (R u118 Z2762 118) 126),Z7011,(R u126 (R u118 Z2762 118) 126),(R u126 (R u118 Z2762 118) 126)⟩⟩,⟨⟨(R u78 Z699 78),Z4296,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1313,(R Z5317 u96 96),Z1313,Z1313⟩,⟨Z2082,Z6116,Z2082,Z2082⟩,⟨(R u113 Z2937 113),(R Z7299 u16 16),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3021 u60 60),(R (R Z7344 u16 16) u94 94),(R u65 Z25 65)⟩,⟨Z772,(R Z4436 u90 90),Z772,Z772⟩,⟨Z1367,(R Z5372 u127 127),Z1367,Z1367⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z6258 u16 16) u94 94),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩⟩,⟨⟨Z189,Z3463,Z7493,Z189⟩,⟨Z998,Z4785,Z998,Z998⟩,⟨Z1576,Z5490,Z1576,Z1576⟩,⟨(R u109 Z2321 109),Z6620,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z353,Z3671,(R Z7703 u94 94),Z353⟩,⟨(R u118 Z1137 118),Z4937,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R u43 Z1802 43),(R Z5653 u96 96),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u49 Z2588 49),Z6889,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u107 Z545 107),Z3975,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1216,(R Z5212 u96 96),Z1216,Z1216⟩,⟨Z2017,Z5791,Z2017,Z2017⟩,⟨Z2796,(R Z7140 u94 94),Z2796,Z2796⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u126 (R u109 Z3137 109) 126),(R Z7386 u16 16),(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4536,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1412,(R Z5396 u127 127),Z1412,Z1412⟩,⟨(R u43 Z2213 43),Z6332,(R u43 Z2213 43),(R u43 Z2213 43)⟩⟩,⟨⟨(R u65 Z237 65),Z3515,Z7541,(R u65 Z237 65)⟩,⟨Z1021,(R Z4812 u127 127),Z1021,Z1021⟩,⟨Z1592,(R Z5532 u96 96),Z1592,Z1592⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6773 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z381,Z3722,(R Z7774 u94 94),Z381⟩,⟨Z1162,(R Z4965 u127 127),Z1162,Z1162⟩,⟨Z1859,(R Z5692 u127 127),Z1859,Z1859⟩,⟨(R Z2652 u60 60),Z6938,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R Z591 u16 16),Z4031,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1237,(R Z5243 u90 90),Z1237,Z1237⟩,⟨Z2048,(R Z5827 u127 127),Z2048,Z2048⟩,⟨Z2836,(R Z7193 u94 94),Z2836,Z2836⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3318,Z7423,(R u65 Z116 65)⟩,⟨(R (R Z934 u81 81) u90 90),Z4600,(R (R Z934 u81 81) u90 90),(R (R Z934 u81 81) u90 90)⟩,⟨Z1471,(R Z5431 u90 90),Z1471,Z1471⟩,⟨(R u107 Z2236 107),Z6428,(R u107 Z2236 107),(R u107 Z2236 107)⟩⟩,⟨⟨(R u78 Z293 78),Z3569,(R Z7602 u94 94),(R u78 Z293 78)⟩,⟨Z1064,(R Z4858 u127 127),Z1064,Z1064⟩,⟨(R u64 Z1634 64),(R Z5580 u127 127),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u49 Z2499 49),(R Z6809 u94 94),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z397,Z3773,Z397,Z397⟩,⟨Z1182,Z5006,Z1182,Z1182⟩,⟨Z1887,(R Z5731 u127 127),Z1887,Z1887⟩,⟨Z2677,Z6974,Z2677,Z2677⟩⟩,⟨⟨(R u45 Z634 45),(R Z4204 u90 90),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1292,Z5281,Z1292,Z1292⟩,⟨Z2064,(R Z5994 u94 94),Z2064,Z2064⟩,⟨Z2872,(R Z7249 u92 92),Z2872,Z2872⟩⟩⟩,⟨⟨⟨Z165,Z3388,(R Z7447 u92 92),Z165⟩,⟨Z981,Z4696,Z981,Z981⟩,⟨(R Z1516 u94 94),(R Z5465 u96 96),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u107 Z2273 107),(R Z6496 u92 92),(R u107 Z2273 107),(R u107 Z2273 107)⟩⟩,⟨⟨Z331,Z3609,(R Z7654 u94 94),Z331⟩,⟨Z1097,Z4878,Z1097,Z1097⟩,⟨Z1749,(R Z5618 u90 90),Z1749,Z1749⟩,⟨(R u49 Z2526 49),(R Z6843 u92 92),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z463,Z3854,Z463,Z463⟩,⟨Z1199,(R Z5035 u127 127),Z1199,Z1199⟩,⟨Z1965,(R Z5762 u96 96),Z1965,Z1965⟩,⟨(R u126 (R u118 Z2769 118) 126),(R Z7054 u16 16),(R u126 (R u118 Z2769 118) 126),(R u126 (R u118 Z2769 118) 126)⟩⟩,⟨⟨(R (R (R u78 Z720 78) u94 94) u110 110),(R Z4329 u96 96),(R (R (R u78 Z720 78) u94 94) u110 110),(R (R (R u78 Z720 78) u94 94) u110 110)⟩,⟨Z1317,(R Z5326 u127 127),Z1317,Z1317⟩,⟨Z2086,(R Z6134 u94 94),Z2086,Z2086⟩,⟨Z2966,(R Z7307 u16 16),Z2966,Z2966⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u107 Z3041 107),(R (R Z7354 u16 16) u92 92),(R u65 Z32 65)⟩,⟨Z776,(R (R Z4468 u90 90) u127 127),Z776,Z776⟩,⟨Z1383,(R Z5376 u96 96),Z1383,Z1383⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6300,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩⟩,⟨⟨Z193,Z3488,Z7506,Z193⟩,⟨Z1002,Z4791,Z1002,Z1002⟩,⟨Z1580,(R Z5498 u127 127),Z1580,Z1580⟩,⟨(R u109 Z2325 109),(R Z6722 u94 94),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z359,Z3682,(R (R Z7735 u92 92) u94 94),Z359⟩,⟨Z1149,Z4948,Z1149,Z1149⟩,⟨(R u107 Z1827 107),(R Z5664 u96 96),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2605 113),Z6905,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u107 Z554 107),Z3996,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1220,Z5216,Z1220,Z1220⟩,⟨Z2022,Z5798,Z2022,Z2022⟩,⟨Z2807,Z7149,Z2807,Z2807⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u109 Z3151 109),Z7403,(R u65 Z66 65)⟩,⟨Z898,(R Z4552 u127 127),Z898,Z898⟩,⟨Z1419,(R Z5407 u127 127),Z1419,Z1419⟩,⟨(R u43 Z2223 43),(R Z6364 u92 92),(R u43 Z2223 43),(R u43 Z2223 43)⟩⟩,⟨⟨Z263,Z3522,Z7570,Z263⟩,⟨Z1028,Z4822,Z1028,Z1028⟩,⟨Z1612,(R Z5542 u96 96),Z1612,Z1612⟩,⟨Z2479,(R Z6783 u92 92),Z2479,Z2479⟩⟩,⟨⟨Z385,Z3756,(R Z7782 u94 94),Z385⟩,⟨Z1166,(R Z4978 u127 127),Z1166,Z1166⟩,⟨Z1866,(R Z5704 u127 127),Z1866,Z1866⟩,⟨Z2660,Z6944,Z2660,Z2660⟩⟩,⟨⟨Z602,(R Z4048 u127 127),Z602,Z602⟩,⟨Z1246,Z5254,Z1246,Z1246⟩,⟨Z2052,(R Z5842 u127 127),Z2052,Z2052⟩,⟨Z2840,Z7219,Z2840,Z2840⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3322,Z7427,(R u65 Z127 65)⟩,⟨Z958,Z4624,Z958,Z958⟩,⟨Z1489,(R Z5436 u90 90),Z1489,Z1489⟩,⟨(R u107 Z2240 107),(R Z6456 u92 92),(R u107 Z2240 107),(R u107 Z2240 107)⟩⟩,⟨⟨Z305,Z3578,(R Z7633 u92 92),Z305⟩,⟨Z1070,(R Z4862 u96 96),Z1070,Z1070⟩,⟨(R u64 Z1643 64),(R Z5594 u90 90),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨(R u113 Z2508 113),Z6815,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z401,Z3799,Z401,Z401⟩,⟨Z1186,(R Z5013 u96 96),Z1186,Z1186⟩,⟨(R u45 Z1892 45),Z5739,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u118 (R u113 Z2712 113) 118),Z6980,(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4224,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R (R Z1304 u81 81) u90 90),(R Z5291 u127 127),(R (R Z1304 u81 81) u90 90),(R (R Z1304 u81 81) u90 90)⟩,⟨Z2068,Z6042,Z2068,Z2068⟩,⟨(R u118 Z2879 118),(R Z7259 u94 94),(R u118 Z2879 118),(R u118 Z2879 118)⟩⟩⟩,⟨⟨⟨Z173,Z3399,(R Z7453 u94 94),Z173⟩,⟨(R Z985 u81 81),Z4736,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1524,(R Z5469 u96 96),Z1524,Z1524⟩,⟨(R u107 Z2277 107),(R (R Z6534 u92 92) u94 94),(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨Z336,Z3616,Z7661,Z336⟩,⟨Z1103,Z4884,Z1103,Z1103⟩,⟨Z1768,(R Z5627 u90 90),Z1768,Z1768⟩,⟨(R u118 (R u113 Z2549 113) 118),(R Z6851 u94 94),(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩⟩,⟨⟨(R Z484 u14 14),Z3868,(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1204,Z5043,Z1204,Z1204⟩,⟨(R u118 Z1972 118),(R Z5768 u96 96),(R u118 Z1972 118),(R u118 Z1972 118)⟩,⟨(R u118 Z2773 118),(R Z7065 u16 16),(R u118 Z2773 118),(R u118 Z2773 118)⟩⟩,⟨⟨Z724,Z4340,Z724,Z724⟩,⟨Z1321,Z5335,Z1321,Z1321⟩,⟨Z2090,Z6158,Z2090,Z2090⟩,⟨(R (R Z2972 u60 60) u62 62),(R Z7320 u16 16),(R (R Z2972 u60 60) u62 62),(R (R Z2972 u60 60) u62 62)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33455 ok33455)
