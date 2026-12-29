import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s30476 : Store4 := (node (node (node (node (node (node (lf 5637) (lf 212309) (lf 5637) (lf 5637)) (node (lf 22051) (lf 7261744967225368) (lf 22051) (lf 22051)) (node (lf 11427678725) (lf 15349719267364) (lf 11427678725) (lf 11427678725)) (node (lf 62245573) (lf 8386821859342372) (lf 62245573) (lf 62245573))) (node (node (lf 27015844485) (lf 17480957361168) (lf 27015844485) (lf 27015844485)) (node (lf 31590274699) (lf 7260371382986782) (lf 31590274699) (lf 31590274699)) (node (lf 14918915655) (lf 11014210853896) (lf 14918915655) (lf 14918915655)) (node (lf 122603) (lf 8389848737566780) (lf 122603) (lf 122603))) (node (node (lf 10876100109) (lf 14594748753972) (lf 10876100109) (lf 10876100109)) (node (lf 5516420680164066322) (lf 27693980716) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 36375) (lf 6696731814679564) (lf 36375) (lf 36375)) (lf 33484826840)) (node (node (lf 48049811) (lf 15412515321872) (lf 48049811) (lf 48049811)) (node (lf 5660817893911712794) (lf 65073228) (lf 5660817893911712794) (lf 5660817893911712794)) (node (lf 25475669) (lf 12939141603348) (lf 25475669) (lf 25475669)) (lf 213279))) (node (node (node (lf 99987) (lf 207763) (lf 99987) (lf 99987)) (node (lf 30783396517) (lf 12528165338140) (lf 30783396517) (lf 30783396517)) (node (lf 8106588688450694) (lf 29980392496) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 60657319) (lf 13079533871146) (lf 60657319) (lf 60657319))) (node (node (lf 19682827) (lf 51195928) (lf 19682827) (lf 19682827)) (node (lf 8200149517) (lf 27690310686) (lf 8200149517) (lf 8200149517)) (node (lf 10892384841) (lf 6626362533106696) (lf 10892384841) (lf 10892384841)) (lf 32005804240)) (node (node (lf 21647137417) (lf 51211318) (lf 21647137417) (lf 21647137417)) (node (lf 7126927893) (lf 7895479744502836) (lf 7126927893) (lf 7126927893)) (node (lf 126615) (lf 31712139276) (lf 126615) (lf 126615)) (lf 6885977045520137278)) (node (node (lf 7610840062175368) (lf 22586347536) (lf 7610840062175368) (lf 7610840062175368)) (node (lf 8202775069) (lf 58527752) (lf 8202775069) (lf 8202775069)) (node (lf 115297) (lf 12254120535076) (lf 115297) (lf 115297)) (lf 203051))) (node (node (node (lf 39131781) (lf 200045) (lf 39131781) (lf 39131781)) (node (lf 60640903) (lf 24447577116) (lf 60640903) (lf 60640903)) (node (lf 31327621769) (lf 58558532) (lf 31327621769) (lf 31327621769)) (node (lf 65393353) (lf 61921328) (lf 65393353) (lf 65393353))) (node (node (lf 10346576397) (lf 83484) (lf 10346576397) (lf 10346576397)) (node (lf 31859235469) (lf 25008567336) (lf 31859235469) (lf 31859235469)) (node (lf 59089609) (lf 9776968768524) (lf 59089609) (lf 59089609)) (lf 32947153589)) (node (node (lf 3898878483) (lf 27700010060) (lf 3898878483) (lf 3898878483)) (node (lf 32932981413) (lf 27696602166) (lf 32932981413) (lf 32932981413)) (node (lf 56994457) (lf 6625951021549582) (lf 56994457) (lf 56994457)) (lf 208131)) (node (node (lf 8194894349) (lf 17061789079568) (lf 8194894349) (lf 8194894349)) (node (lf 97979) (lf 14519711049742) (lf 97979) (lf 97979)) (node (lf 118501) (lf 49365052) (lf 118501) (lf 118501)) (lf 210231))) (node (node (node (lf 43851399) (lf 213375) (lf 43851399) (lf 43851399)) (node (lf 31317117577) (lf 34124371996) (lf 31317117577) (lf 31317117577)) (node (lf 10891859525) (lf 16247776401468) (lf 10891859525) (lf 10891859525)) (node (lf 62772907) (lf 26355992636) (lf 62772907) (lf 62772907))) (node (node (lf 10611335695) (lf 51199006) (lf 10611335695) (lf 10611335695)) (node (lf 25546017934) (lf 8952246255009832) (lf 25546017934) (lf 25546017934)) (node (lf 32940337861) (lf 12940773193740) (lf 32940337861) (lf 32940337861)) (lf 65400563)) (node (node (lf 12389946041476) (lf 65073219) (lf 12389946041476) (lf 12389946041476)) (node (lf 5588619561848556566) (lf 8741142436823098) (lf 5588619561848556566) (lf 5588619561848556566)) (node (lf 114397) (lf 12940775290900) (lf 114397) (lf 114397)) (lf 220433)) (node (node (lf 7824008820896910) (lf 21246262296) (lf 7824008820896910) (lf 7824008820896910)) (node (lf 66944671) (lf 14527765717012) (lf 66944671) (lf 66944671)) (node (lf 117349) (lf 12941289087012) (lf 117349) (lf 117349)) (lf 209221)))) (node (node (node (node (lf 71301) (lf 221525) (lf 71301) (lf 71301)) (node (lf 87715) (lf 39884824) (lf 87715) (lf 87715)) (node (lf 30791799493) (lf 29974093862) (lf 30791799493) (lf 30791799493)) (node (lf 60132005) (lf 23934297126) (lf 60132005) (lf 60132005))) (node (node (lf 27022144137) (lf 13423423281176) (lf 27022144137) (lf 27022144137)) (node (lf 8200149547) (lf 7049402587835422) (lf 8200149547) (lf 8200149547)) (node (lf 6020685853485732878) (lf 6624850704607240) (lf 6020685853485732878) (lf 6020685853485732878)) (lf 66969295)) (node (node (lf 6581131785) (lf 47212579) (lf 6581131785) (lf 6581131785)) (node (lf 32662973107) (lf 33331146796) (lf 32662973107) (lf 32662973107)) (node (lf 114393) (lf 13075507339276) (lf 114393) (lf 114393)) (lf 128635)) (node (node (lf 6414433838244998) (lf 5921851526102032) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 25416259227) (lf 33340059726) (lf 25416259227) (lf 25416259227)) (node (lf 24422941) (lf 16787446980628) (lf 24422941) (lf 24422941)) (lf 220447))) (node (node (node (lf 9703941) (lf 217441) (lf 9703941) (lf 9703941)) (node (lf 8034428933981316) (lf 41434140) (lf 8034428933981316) (lf 8034428933981316)) (node (lf 10890808841) (lf 55403570) (lf 10890808841) (lf 10890808841)) (node (lf 12673603213496360) (lf 31720003626) (lf 12673603213496360) (lf 12673603213496360))) (node (node (lf 53287563) (lf 26217568284) (lf 53287563) (lf 53287563)) (node (lf 14645746213) (lf 34132786206) (lf 14645746213) (lf 14645746213)) (node (lf 10892382737) (lf 25537051656) (lf 10892382737) (lf 10892382737)) (lf 30729779)) (node (node (lf 11014615144584) (lf 15418170064954) (lf 11014615144584) (lf 11014615144584)) (node (lf 15719492133) (lf 30112006196) (lf 15719492133) (lf 15719492133)) (node (lf 23374409) (lf 7331287467587596) (lf 23374409) (lf 23374409)) (lf 17557085600958)) (node (node (lf 14864921995400) (lf 7893688206256144) (lf 14864921995400) (lf 14864921995400)) (node (lf 49641141) (lf 16247762769928) (lf 49641141) (lf 49641141)) (node (lf 30255981217) (lf 16789606033444) (lf 30255981217) (lf 30255981217)) (lf 198961))) (node (node (node (lf 51718789) (lf 197999) (lf 51718789) (lf 51718789)) (node (lf 5513169417) (lf 17479207775260) (lf 5513169417) (lf 5513169417)) (node (lf 8177095005538440) (lf 60931688) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 8741766846058664) (lf 14318905096240) (lf 8741766846058664) (lf 8741766846058664))) (node (node (lf 4830535840239196676) (lf 13424498599966) (lf 4830535840239196676) (lf 4830535840239196676)) (node (lf 16243074880652) (lf 26887622696) (lf 16243074880652) (lf 16243074880652)) (node (lf 15421268398224) (lf 8313288797461516) (lf 15421268398224) (lf 15421268398224)) (lf 32943483573)) (node (node (lf 11416121877) (lf 34142485580) (lf 11416121877) (lf 11416121877)) (node (lf 16792832795812) (lf 33333768246) (lf 16792832795812) (lf 16792832795812)) (node (lf 65385161) (lf 14312731074574) (lf 65385161) (lf 65385161)) (lf 201993)) (node (node (lf 9998691925767180) (lf 28491950096) (lf 9998691925767180) (lf 9998691925767180)) (node (lf 50163359) (lf 55385102) (lf 50163359) (lf 50163359)) (node (lf 117411) (lf 15968193531964) (lf 117411) (lf 117411)) (lf 210235))) (node (node (node (lf 70153) (lf 199041) (lf 70153) (lf 70153)) (node (lf 31182900360) (lf 17484844941340) (lf 31182900360) (lf 31182900360)) (node (lf 14651005453) (lf 16383606840388) (lf 14651005453) (lf 14651005453)) (node (lf 121453) (lf 31993158716) (lf 121453) (lf 121453))) (node (node (lf 27821153931) (lf 13770111881256) (lf 27821153931) (lf 27821153931)) (node (lf 31993711758) (lf 7471479496140844) (lf 31993711758) (lf 31993711758)) (node (lf 8600134121530564) (lf 5992632050796556) (lf 8600134121530564) (lf 8600134121530564)) (lf 66973427)) (node (node (lf 14592728181380) (lf 10464695169040) (lf 14592728181380) (lf 14592728181380)) (node (lf 13081309170838) (lf 34140126266) (lf 13081309170838) (lf 13081309170838)) (node (lf 113307) (lf 11289871009812) (lf 113307) (lf 113307)) (lf 211225)) (node (node (lf 42286745) (lf 22588444696) (lf 42286745) (lf 42286745)) (node (lf 49903776) (lf 41985584) (lf 49903776) (lf 49903776)) (node (lf 27576869) (lf 16377276031012) (lf 27576869) (lf 27576869)) (lf 216393)))) (node (node (node (node (lf 71303) (lf 217431) (lf 71303) (lf 71303)) (node (lf 5263726381306497570) (lf 7895888303269912) (lf 5263726381306497570) (lf 5263726381306497570)) (node (lf 15694935983236) (lf 16247770634278) (lf 15694935983236) (lf 15694935983236)) (node (lf 29150791) (lf 31182082086) (lf 29150791) (lf 29150791))) (node (node (lf 7048439726935172) (lf 13765812719640) (lf 7048439726935172) (lf 7048439726935172)) (node (lf 6051088909) (lf 7894102402167838) (lf 6051088909) (lf 6051088909)) (node (lf 28105873039) (lf 13490527963144) (lf 28105873039) (lf 28105873039)) (lf 66969323)) (node (node (lf 9575649051678728) (lf 13425310200886) (lf 9575649051678728) (lf 9575649051678728)) (node (lf 8527424343074466) (lf 24474840116) (lf 8527424343074466) (lf 8527424343074466)) (node (lf 108231) (lf 16236615327756) (lf 108231) (lf 108231)) (lf 66975419)) (node (node (lf 19253271211028) (lf 7892176377756688) (lf 19253271211028) (lf 19253271211028)) (node (lf 6697975103968410) (lf 33341632596) (lf 6697975103968410) (lf 6697975103968410)) (node (lf 49759) (lf 31714236436) (lf 49759) (lf 49759)) (lf 207141))) (node (node (node (lf 18094597) (lf 202083) (lf 18094597) (lf 18094597)) (node (lf 10351220159693830) (lf 12804923349020) (lf 10351220159693830) (lf 10351220159693830)) (node (lf 5912387943877872708) (lf 14525357653042) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 61198025) (lf 8175716430542890) (lf 61198025) (lf 61198025))) (node (node (lf 44906123) (lf 26220194844) (lf 44906123) (lf 44906123)) (node (lf 23264578189) (lf 24203257896) (lf 23264578189) (lf 23264578189)) (node (lf 13040392721) (lf 32784836616) (lf 13040392721) (lf 13040392721)) (lf 64874163)) (node (node (lf 14315164080264) (lf 14183098522696) (lf 14315164080264) (lf 14315164080264)) (node (lf 10844766129637396) (lf 7049680686969910) (lf 10844766129637396) (lf 10844766129637396)) (node (lf 31769177) (lf 8597924872222732) (lf 31769177) (lf 31769177)) (lf 100727928)) (node (node (lf 15482395) (lf 7893825645210640) (lf 15482395) (lf 15482395)) (node (lf 25416001708) (lf 28356665356) (lf 25416001708) (lf 25416001708)) (node (lf 15491736379552) (lf 16240655521834) (lf 15491736379552) (lf 15491736379552)) (lf 207153))) (node (node (node (lf 3936775) (lf 203659) (lf 3936775) (lf 3936775)) (node (lf 14103629321) (lf 17479744648220) (lf 14103629321) (lf 14103629321)) (node (lf 104011) (lf 62504558) (lf 104011) (lf 104011)) (node (lf 29152811) (lf 16792815695920) (lf 29152811) (lf 29152811))) (node (node (lf 19364385924) (lf 13770109259806) (lf 19364385924) (lf 19364385924)) (node (lf 62740135) (lf 44079144) (lf 62740135) (lf 62740135)) (node (lf 108227) (lf 6624851241478156) (lf 108227) (lf 108227)) (lf 16868812368052)) (node (node (lf 4974933053049678340) (lf 55617603) (lf 4974933053049678340) (lf 4974933053049678340)) (node (lf 93751) (lf 26892341306) (lf 93751) (lf 93751)) (node (lf 47691) (lf 7331287736023054) (lf 47691) (lf 47691)) (lf 203021)) (node (node (lf 10069194215795726) (lf 34129116176) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 66944671) (lf 16383592684558) (lf 66944671) (lf 66944671)) (node (lf 118435) (lf 22323153956) (lf 118435) (lf 118435)) (lf 198973))) (node (node (node (lf 9808650761) (lf 26210220048) (lf 9808650761) (lf 9808650761)) (node (lf 10492233063875594) (lf 7048440515153950) (lf 10492233063875594) (lf 10492233063875594)) (node (lf 5984586550283113484) (lf 16799286225004) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 62248621) (lf 32798992446) (lf 62248621) (lf 62248621))) (node (node (lf 54338191) (lf 14591657289772) (lf 54338191) (lf 54338191)) (node (lf 20897309151248) (lf 24472742956) (lf 20897309151248) (lf 20897309151248)) (node (lf 8600133718083732) (lf 6696319497816076) (lf 8600133718083732) (lf 8600133718083732)) (lf 64868023)) (node (node (lf 14429715) (lf 7047339124469776) (lf 14429715) (lf 14429715)) (node (lf 16930540702870) (lf 28506630216) (lf 16930540702870) (lf 16930540702870)) (node (lf 108235) (lf 8385170444404756) (lf 108235) (lf 108235)) (lf 220441)) (node (node (lf 59064991) (lf 7049264343574552) (lf 59064991) (lf 59064991)) (node (lf 99907) (lf 25543353918) (lf 99907) (lf 99907)) (node (lf 30722629) (lf 27960320036) (lf 30722629) (lf 30722629)) (lf 212301)))) (node (node (node (node (lf 75403) (lf 212315) (lf 75403) (lf 75403)) (node (lf 30781297317) (lf 30104666136) (lf 30781297317) (lf 30781297317)) (node (lf 20746823) (lf 16797527500842) (lf 20746823) (lf 20746823)) (node (lf 61198023) (lf 8316453383075878) (lf 61198023) (lf 61198023))) (node (node (lf 3938827) (lf 14594741413912) (lf 3938827) (lf 3938827)) (node (lf 14641550861) (lf 26885001246) (lf 14641550861) (lf 14641550861)) (node (lf 8389164252632206) (lf 6625950216243208) (lf 8389164252632206) (lf 8389164252632206)) (lf 62771921)) (node (node (lf 28089589389) (lf 15417633194038) (lf 28089589389) (lf 28089589389)) (node (lf 92725) (lf 26890768436) (lf 92725) (lf 92725)) (node (lf 126687) (lf 25538100236) (lf 126687) (lf 126687)) (lf 130687)) (node (node (lf 21649239689) (lf 6555857423192080) (lf 21649239689) (lf 21649239689)) (node (lf 8809037429298330) (lf 34156379256) (lf 8809037429298330) (lf 8809037429298330)) (node (lf 115423) (lf 7331838297147412) (lf 115423) (lf 115423)) (lf 202023))) (node (node (node (lf 37032581) (lf 202089) (lf 37032581) (lf 37032581)) (node (lf 24606232199) (lf 14591636559900) (lf 24606232199) (lf 24606232199)) (node (lf 31325523593) (lf 49849918) (lf 31325523593) (lf 31325523593)) (node (lf 61197001) (lf 49313840) (lf 61197001) (lf 61197001))) (node (node (lf 3896777221) (lf 51157020) (lf 3896777221) (lf 3896777221)) (node (lf 31855040141) (lf 7260510164118568) (lf 31855040141) (lf 31855040141)) (node (lf 28105872017) (lf 8316449356544008) (lf 28105872017) (lf 28105872017)) (lf 16271067733)) (node (node (lf 40708755) (lf 52512328) (lf 40708755) (lf 40708755)) (node (lf 24340417173) (lf 26891292726) (lf 24340417173) (lf 24340417173)) (node (lf 31765017) (lf 8316999649232908) (lf 31765017) (lf 31765017)) (lf 201987)) (node (node (lf 49102491) (lf 25002275856) (lf 49102491) (lf 49102491)) (node (lf 17062196767) (lf 15350786721804) (lf 17062196767) (lf 17062196767)) (node (lf 58981) (lf 31717382192) (lf 58981) (lf 58981)) (lf 202035))) (node (node (node (lf 37556871) (lf 201607) (lf 37556871) (lf 37556871)) (node (lf 14105727497) (lf 27669338140) (lf 14105727497) (lf 14105727497)) (node (lf 5948486421909898250) (lf 14527776202812) (lf 5948486421909898250) (lf 5948486421909898250)) (node (lf 62248651) (lf 25548061746) (lf 62248651) (lf 62248651))) (node (node (lf 23123270276) (lf 15415081746462) (lf 23123270276) (lf 23123270276)) (node (lf 50155151) (lf 8951009304419368) (lf 50155151) (lf 50155151)) (node (lf 15725791765) (lf 11291505739788) (lf 15725791765) (lf 15725791765)) (lf 31780407)) (node (node (lf 24333593221) (lf 58803808) (lf 24333593221) (lf 24333593221)) (node (lf 10915272581735462) (lf 17479744657466) (lf 10915272581735462) (lf 10915272581735462)) (node (lf 42523) (lf 11291507836948) (lf 42523) (lf 42523)) (lf 206095)) (node (node (lf 5155429569463331854) (lf 17475181230104) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 50165407) (lf 28358762516) (lf 50165407) (lf 50165407)) (node (lf 124611) (lf 6626366291203108) (lf 124611) (lf 124611)) (lf 198981))) (node (node (node (lf 22720877191) (lf 26210244624) (lf 22720877191) (lf 22720877191)) (node (lf 61692587) (lf 22590017566) (lf 61692587) (lf 61692587)) (node (lf 10892383759) (lf 9638992943112) (lf 10892383759) (lf 10892383759)) (node (lf 25168269071462) (lf 8317006091683900) (lf 25168269071462) (lf 25168269071462))) (node (node (lf 7258857692533894) (lf 13424772803636) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 91699) (lf 26888671276) (lf 91699) (lf 91699)) (node (lf 45591) (lf 6626088192068620) (lf 45591) (lf 45591)) (lf 33485089513)) (node (node (lf 41759383) (lf 11839088900112) (lf 41759383) (lf 41759383)) (node (lf 8471209515) (lf 34143796296) (lf 8471209515) (lf 8471209515)) (node (lf 104091) (lf 22855832596) (lf 104091) (lf 104091)) (lf 217373)) (node (node (lf 59064977) (lf 7260508016634904) (lf 59064977) (lf 59064977)) (node (lf 104131) (lf 29973569572) (lf 104131) (lf 104131)) (node (lf 64344805) (lf 6909078220601380) (lf 64344805) (lf 64344805)) (lf 215375))))) (node (node (node (node (node (lf 5639) (lf 214357) (lf 5639) (lf 5639)) (node (lf 26147) (lf 7472851201331224) (lf 26147) (lf 26147)) (node (lf 5840188786643076100) (lf 15349987703844) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 62245541) (lf 6626366559638566) (lf 62245541) (lf 62245541))) (node (node (lf 22722978441) (lf 26212317208) (lf 22722978441) (lf 22722978441)) (node (lf 8245948021818506) (lf 7893690085304350) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 14918915599) (lf 9776431897608) (lf 14918915599) (lf 14918915599)) (node (lf 66969319) (lf 8390123615475772) (lf 66969319) (lf 66969319))) (node (node (lf 6581132809) (lf 15417364758580) (lf 6581132809) (lf 6581132809)) (node (lf 5516420955041973266) (lf 7895890987624492) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 60951) (lf 8315212942824460) (lf 60951) (lf 60951)) (lf 17144231350488)) (node (node (lf 41758343) (lf 17061789054992) (lf 41758343) (lf 41758343)) (node (lf 25685227187) (lf 66649164) (lf 25685227187) (lf 25685227187)) (node (lf 25475661) (lf 13076581081108) (lf 25475661) (lf 25475661)) (lf 215327))) (node (node (node (lf 6836920372497540) (lf 211297) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 6345029317903492) (lf 21226339356) (lf 6345029317903492) (lf 6345029317903492)) (node (lf 102985) (lf 28374507568) (lf 102985) (lf 102985)) (node (lf 119401) (lf 16240641859626) (lf 119401) (lf 119401))) (node (node (lf 37558923) (lf 17480959458328) (lf 37558923) (lf 37558923)) (node (lf 14645748269) (lf 28495620126) (lf 14645748269) (lf 14645748269)) (node (lf 13040393805) (lf 35676168) (lf 13040393805) (lf 13040393805)) (lf 62511312)) (node (node (lf 28089588361) (lf 17480967322678) (lf 28089588361) (lf 28089588361)) (node (lf 15717393957) (lf 27696077876) (lf 15717393957) (lf 15717393957)) (node (lf 8670640303869078) (lf 31980575756) (lf 8670640303869078) (lf 8670640303869078)) (lf 34291445487)) (node (node (lf 14864921996436) (lf 8948394743058448) (lf 14864921996436) (lf 14864921996436)) (node (lf 8202770973) (lf 15349980363784) (lf 8202770973) (lf 8202770973)) (node (lf 12391577405141072) (lf 43073572) (lf 12391577405141072) (lf 12391577405141072)) (lf 204075))) (node (node (node (lf 43326085) (lf 203117) (lf 43326085) (lf 43326085)) (node (lf 8104935117636742) (lf 15417615608860) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 31329718921) (lf 55418960) (lf 31329718921) (lf 31329718921)) (node (lf 65393321) (lf 64022576) (lf 65393321) (lf 65393321))) (node (node (lf 4829408839209325572) (lf 99868) (lf 4829408839209325572) (lf 4829408839209325572)) (node (lf 12942525941900) (lf 8949634914874408) (lf 12942525941900) (lf 12942525941900)) (node (lf 30253879953) (lf 19095624716) (lf 30253879953) (lf 30253879953)) (lf 33484557013)) (node (node (lf 11416119827) (lf 28505319500) (lf 11416119827) (lf 11416119827)) (node (lf 32932981397) (lf 28501911606) (lf 32932981397) (lf 32932981397)) (node (lf 59093705) (lf 6626088460504078) (lf 59093705) (lf 59093705)) (lf 209815)) (node (node (lf 9996488740972556) (lf 37787664) (lf 9996488740972556) (lf 9996488740972556)) (node (lf 50165407) (lf 15346492262414) (lf 50165407) (lf 50165407)) (node (lf 120549) (lf 49889342) (lf 120549) (lf 120549)) (lf 213303))) (node (node (node (lf 43855495) (lf 215423) (lf 43855495) (lf 43855495)) (node (lf 22726396040) (lf 54041628) (lf 22726396040) (lf 22726396040)) (node (lf 10354461197) (lf 16383604743228) (lf 10354461197) (lf 10354461197)) (node (lf 65918635) (lf 27966611516) (lf 65918635) (lf 65918635))) (node (node (lf 9505142734590982) (lf 17480961031198) (lf 9505142734590982) (lf 9505142734590982)) (node (lf 31993713830) (lf 33330098216) (lf 31993713830) (lf 31993713830)) (node (lf 32940337813) (lf 13490529011724) (lf 32940337813) (lf 32940337813)) (lf 66974455)) (node (node (lf 14588969297028) (lf 65111672) (lf 14588969297028) (lf 14588969297028)) (node (lf 25683650215) (lf 30113579066) (lf 25683650215) (lf 25683650215)) (node (lf 113363) (lf 13490531108884) (lf 113363) (lf 113363)) (lf 214291)) (node (node (lf 7824008820894862) (lf 8947708622027800) (lf 7824008820894862) (lf 7824008820894862)) (node (lf 50166433) (lf 16246155302932) (lf 50166433) (lf 50166433)) (node (lf 28627557) (lf 13078728564772) (lf 28627557) (lf 28627557)) (lf 211273)))) (node (node (node (node (lf 75397) (lf 210263) (lf 75397) (lf 75397)) (node (lf 91811) (lf 17475181254680) (lf 91811) (lf 91811)) (node (lf 28641168005) (lf 55397414) (lf 28641168005) (lf 28641168005)) (node (lf 118375) (lf 25276479526) (lf 118375) (lf 118375))) (node (node (lf 5921439234722948) (lf 13424497027096) (lf 5921439234722948) (lf 5921439234722948)) (node (lf 6588487181) (lf 7893827524258846) (lf 6588487181) (lf 6588487181)) (node (lf 6020685853485730830) (lf 21510512648) (lf 6020685853485730830) (lf 6020685853485730830)) (lf 130799)) (node (node (lf 10876099081) (lf 47269428) (lf 10876099081) (lf 10876099081)) (node (lf 32662447763) (lf 34136456236) (lf 32662447763) (lf 32662447763)) (node (lf 111303) (lf 13487825772556) (lf 111303) (lf 111303)) (lf 33355323)) (node (node (lf 78361) (lf 6062589015505936) (lf 78361) (lf 78361)) (node (lf 33738290859) (lf 34145369166) (lf 33738290859) (lf 33738290859)) (node (lf 24418845) (lf 23929578516) (lf 24418845) (lf 24418845)) (lf 198949))) (node (node (node (lf 18092549) (lf 220075) (lf 18092549) (lf 18092549)) (node (lf 8034429470852228) (lf 12392068042780) (lf 8034429470852228) (lf 8034429470852228)) (node (lf 14114132549) (lf 58549298) (lf 14114132549) (lf 14114132549)) (node (lf 12674634408824872) (lf 32793749546) (lf 12674634408824872) (lf 12674634408824872))) (node (node (lf 40705675) (lf 24201947164) (lf 40705675) (lf 40705675)) (node (lf 14641547789) (lf 23129511976) (lf 14641547789) (lf 14641547789)) (node (lf 13040393745) (lf 27952979976) (lf 13040393745) (lf 13040393745)) (lf 64875251)) (node (node (lf 14313150027912) (lf 48842298) (lf 14313150027912) (lf 14313150027912)) (node (lf 15719492117) (lf 8952247865622580) (lf 15719492117) (lf 15719492117)) (node (lf 31765077) (lf 8175712404011020) (lf 31765077) (lf 31765077)) (lf 17557083503806)) (node (node (lf 79387) (lf 24196966416) (lf 79387) (lf 79387)) (node (lf 49641133) (lf 16795907975176) (lf 49641133) (lf 49641133)) (node (lf 15491736383696) (lf 12941583743014) (lf 15491736383696) (lf 15491736383696)) (lf 201009))) (node (node (node (lf 51726981) (lf 205711) (lf 51726981) (lf 51726981)) (node (lf 14103629349) (lf 15418152481820) (lf 14103629349) (lf 14103629349)) (node (lf 8177644761352328) (lf 61974124) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 120427) (lf 15968178829360) (lf 120427) (lf 120427))) (node (node (lf 23257750155) (lf 12528863702046) (lf 23257750155) (lf 23257750155)) (node (lf 16243074877580) (lf 8950596987555880) (lf 16243074877580) (lf 16243074877580)) (node (lf 43603) (lf 11015017211916) (lf 43603) (lf 43603)) (lf 17075377129684)) (node (node (lf 11422413333) (lf 54101582) (lf 11422413333) (lf 11422413333)) (node (lf 16792832795796) (lf 34139077686) (lf 16792832795796) (lf 16792832795796)) (node (lf 56988313) (lf 25270188046) (lf 56988313) (lf 56988313)) (lf 206089)) (node (node (lf 5119330265992800268) (lf 30102568976) (lf 5119330265992800268) (lf 5119330265992800268)) (node (lf 66944695) (lf 58530830) (lf 66944695) (lf 66944695)) (node (lf 120551) (lf 16243071440956) (lf 120551) (lf 120551)) (lf 212283))) (node (node (node (lf 5509485063) (lf 203137) (lf 5509485063) (lf 5509485063)) (node (lf 31182899336) (lf 65073180) (lf 31182899336) (lf 31182899336)) (node (lf 14649952781) (lf 16383609986128) (lf 14649952781) (lf 14649952781)) (node (lf 25028547102796) (lf 32798468156) (lf 25028547102796) (lf 25028547102796))) (node (node (lf 38084231) (lf 44123688) (lf 38084231) (lf 38084231)) (node (lf 6588486161) (lf 24204306476) (lf 6588486161) (lf 6588486161)) (node (lf 7755433910044820) (lf 11288797267980) (lf 7755433910044820) (lf 7755433910044820)) (lf 64874167)) (node (node (lf 77335) (lf 5569595485728784) (lf 77335) (lf 77335)) (node (lf 16930540709030) (lf 52467784) (lf 16930540709030) (lf 16930540709030)) (node (lf 114379) (lf 22050523156) (lf 114379) (lf 114379)) (lf 213273)) (node (node (lf 30241275545) (lf 7470927055968280) (lf 30241275545) (lf 30241275545)) (node (lf 49903776) (lf 28366684210) (lf 49903776) (lf 49903776)) (node (lf 30726757) (lf 23933772836) (lf 30726757) (lf 30726757)) (lf 221513)))) (node (node (node (node (lf 75399) (lf 218455) (lf 75399) (lf 75399)) (node (lf 5263725831013024772) (lf 8740313239693336) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 8036632260609156) (lf 55399466) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 29150759) (lf 6909078489036838) (lf 29150759) (lf 29150759))) (node (node (lf 7048439728771718) (lf 13770107686936) (lf 7048439728771718) (lf 7048439728771718)) (node (lf 14641550885) (lf 8738527338591262) (lf 14641550885) (lf 14641550885)) (node (lf 32132404879) (lf 14315161690120) (lf 32132404879) (lf 32132404879)) (lf 66969295)) (node (node (lf 9575653213214728) (lf 13770115551286) (lf 9575653213214728) (lf 9575653213214728)) (node (lf 8527149196461202) (lf 8949361647578164) (lf 8527149196461202) (lf 8527149196461202)) (node (lf 126675) (lf 16786373238796) (lf 126675) (lf 126675)) (lf 65922747)) (node (node (lf 19253271211016) (lf 21244165136) (lf 19253271211016) (lf 19253271211016)) (node (lf 8809175004832938) (lf 34146942036) (lf 8809175004832938) (lf 8809175004832938)) (node (lf 48719) (lf 32787982356) (lf 48719) (lf 48719)) (lf 208165))) (node (node (node (lf 9710085) (lf 207203) (lf 9710085) (lf 9710085)) (node (lf 48059047) (lf 13766999693340) (lf 48059047) (lf 48059047)) (node (lf 5911824443228325896) (lf 16383602121778) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 33481412297) (lf 8316453919946794) (lf 33481412297) (lf 33481412297))) (node (node (lf 53302923) (lf 25007256604) (lf 53302923) (lf 53302923)) (node (lf 31855040165) (lf 6556822717099048) (lf 31855040165) (lf 31855040165)) (node (lf 13040390673) (lf 6909074462504968) (lf 13040390673) (lf 13040390673)) (lf 8813030826419378)) (node (node (lf 13380115) (lf 14183106911304) (lf 13380115) (lf 13380115)) (node (lf 25414690469) (lf 7894105623393334) (lf 25414690469) (lf 25414690469)) (node (lf 25473561) (lf 6909212438330380) (lf 25473561) (lf 25473561)) (lf 100724832)) (node (node (lf 15480339) (lf 24465402896) (lf 15480339) (lf 15480339)) (node (lf 97855) (lf 58529804) (lf 97855) (lf 97855)) (node (lf 15491735330976) (lf 81968) (lf 15491735330976) (lf 15491735330976)) (lf 208177))) (node (node (node (lf 10228231) (lf 214393) (lf 10228231) (lf 10228231)) (node (lf 6587435529) (lf 26863505436) (lf 6587435529) (lf 6587435529)) (node (lf 20748875) (lf 64071284) (lf 20748875) (lf 20748875)) (node (lf 28087851) (lf 16244131530800) (lf 28087851) (lf 28087851))) (node (node (lf 11839114384516) (lf 26213914654) (lf 11839114384516) (lf 11839114384516)) (node (lf 50157199) (lf 17477328738344) (lf 50157199) (lf 50157199)) (node (lf 124627) (lf 6906326220285964) (lf 124627) (lf 124627)) (lf 17075373451444)) (node (node (lf 24333593235) (lf 55674452) (lf 24333593235) (lf 24333593235)) (node (lf 8470160935) (lf 8950599403475002) (lf 8470160935) (lf 8470160935)) (node (lf 63069) (lf 8175712672446478) (lf 63069) (lf 63069)) (lf 206093)) (node (node (lf 10069198377858070) (lf 11840162641944) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 50165431) (lf 16385203297294) (lf 50165431) (lf 50165431)) (node (lf 124651) (lf 6626091413294116) (lf 124651) (lf 124651)) (lf 197951))) (node (node (node (lf 9808654857) (lf 13421542128656) (lf 9808654857) (lf 9808654857)) (node (lf 5372024290913567754) (lf 11566098436126) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 106063) (lf 5005819820644360) (lf 106063) (lf 106063)) (node (lf 62245549) (lf 32800565316) (lf 62245549) (lf 62245549))) (node (node (lf 41754251) (lf 14594746656812) (lf 41754251) (lf 41754251)) (node (lf 40815056912) (lf 7471891813004332) (lf 40815056912) (lf 40815056912)) (node (lf 45651) (lf 8174063136557068) (lf 45651) (lf 45651)) (lf 127609)) (node (node (lf 8138247) (lf 20438855696) (lf 8138247) (lf 8138247)) (node (lf 95803) (lf 8741144315871304) (lf 95803) (lf 95803)) (node (lf 128723) (lf 22318959636) (lf 128723) (lf 128723)) (lf 211229)) (node (node (lf 42283665) (lf 7260370577680408) (lf 42283665) (lf 42283665)) (node (lf 35395) (lf 27959273040) (lf 35395) (lf 35395)) (node (lf 30722597) (lf 31181557796) (lf 30722597) (lf 30722597)) (lf 216397)))) (node (node (node (node (lf 83595) (lf 215387) (lf 83595) (lf 83595)) (node (lf 24337795717) (lf 33325903896) (lf 24337795717) (lf 24337795717)) (node (lf 27041351) (lf 114224) (lf 27041351) (lf 27041351)) (node (lf 61197991) (lf 8386822127777830) (lf 61197991) (lf 61197991))) (node (node (lf 11278859) (lf 39863832) (lf 11278859) (lf 11278859)) (node (lf 8200149541) (lf 8950595645378590) (lf 8200149541) (lf 8200149541)) (node (lf 8389164252630158) (lf 22315813896) (lf 8389164252630158) (lf 8389164252630158)) (lf 62247633)) (node (node (lf 21647138441) (lf 15419383005238) (lf 21647138441) (lf 21647138441)) (node (lf 8201201189) (lf 8950598598168628) (lf 8201201189) (lf 8201201189)) (node (lf 114327) (lf 26343409676) (lf 114327) (lf 114327)) (lf 33355375)) (node (node (lf 21649238665) (lf 11564219387920) (lf 21649238665) (lf 21649238665)) (node (lf 8809174868251802) (lf 9639002118152) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 114383) (lf 8598475701782548) (lf 114383) (lf 114383)) (lf 208167))) (node (node (node (lf 39129733) (lf 207209) (lf 39129733) (lf 39129733)) (node (lf 31052354215) (lf 45111324) (lf 31052354215) (lf 31052354215)) (node (lf 31327621829) (lf 55409726) (lf 31327621829) (lf 31327621829)) (node (lf 61196969) (lf 49839152) (lf 61196969) (lf 61196969))) (node (node (lf 6047408653) (lf 28496930844) (lf 6047408653) (lf 6047408653)) (node (lf 25412586125) (lf 7893828866436136) (lf 25412586125) (lf 25412586125)) (node (lf 59089615) (lf 8386818101245960) (lf 59089615) (lf 59089615)) (lf 16271059509)) (node (node (lf 47000211) (lf 52528712) (lf 47000211) (lf 47000211)) (node (lf 32930883237) (lf 8950598866604086) (lf 32930883237) (lf 32930883237)) (node (lf 59093717) (lf 8601223407130636) (lf 59093717) (lf 59093717)) (lf 203659)) (node (node (lf 49100435) (lf 8949631693648912) (lf 49100435) (lf 49100435)) (node (lf 17062194719) (lf 15972885909516) (lf 17062194719) (lf 17062194719)) (node (lf 54887) (lf 46743602) (lf 54887) (lf 54887)) (lf 205107))) (node (node (node (lf 39654023) (lf 213919) (lf 39654023) (lf 39654023)) (node (lf 22726658697) (lf 30089975836) (lf 22726658697) (lf 22726658697)) (node (lf 61710027) (lf 15971287879740) (lf 61710027) (lf 61710027)) (node (lf 62248619) (lf 27963990066) (lf 62248619) (lf 62248619))) (node (node (lf 73231) (lf 15419376713758) (lf 73231) (lf 73231)) (node (lf 62750375) (lf 28498241576) (lf 62750375) (lf 62750375)) (node (lf 6128983214411523140) (lf 11703822603276) (lf 6128983214411523140) (lf 6128983214411523140)) (lf 31254071)) (node (node (lf 28628560517) (lf 58820192) (lf 28628560517) (lf 28628560517)) (node (lf 10915272581735446) (lf 7895480549809210) (lf 10915272581735446) (lf 10915272581735446)) (node (lf 63051) (lf 21513658388) (lf 63051) (lf 63051)) (lf 211217)) (node (node (lf 25677872791) (lf 6062590089247768) (lf 25677872791) (lf 25677872791)) (node (lf 34275686047) (lf 55388180) (lf 34275686047) (lf 34275686047)) (node (lf 124579) (lf 6696735035905060) (lf 124579) (lf 124579)) (lf 200005))) (node (node (node (lf 27015844487) (lf 15419373043728) (lf 27015844487) (lf 27015844487)) (node (lf 49108619) (lf 7048715393062942) (lf 49108619) (lf 49108619)) (node (lf 14919441991) (lf 18826139656) (lf 14919441991) (lf 14919441991)) (node (lf 25166254492750) (lf 8387374836385852) (lf 25166254492750) (lf 25166254492750))) (node (node (lf 74257) (lf 13425309676596) (lf 74257) (lf 74257)) (node (lf 7933291059) (lf 14591636576300) (lf 7933291059) (lf 7933291059)) (node (lf 42567) (lf 11701114131468) (lf 42567) (lf 42567)) (lf 33484559065)) (node (node (lf 40185479) (lf 12801165244432) (lf 40185479) (lf 40185479)) (node (lf 5660817894048293914) (lf 54041676) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 128667) (lf 8315214016566292) (lf 128667) (lf 128667)) (lf 218397)) (node (node (lf 15414813339792) (lf 24467500056) (lf 15414813339792) (lf 15414813339792)) (node (lf 100933) (lf 55396388) (lf 100933) (lf 100933)) (node (lf 61196997) (lf 7331290688813092) (lf 61196997) (lf 61196997)) (lf 216399))))) (node (node (node (node (node (lf 4650039322884967428) (lf 217429) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 84643) (lf 26883428376) (lf 84643) (lf 84643)) (node (lf 5840189336398889988) (lf 16246159497252) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 64342725) (lf 43540518) (lf 64342725) (lf 64342725))) (node (node (lf 27017945737) (lf 11222520970264) (lf 27017945737) (lf 27017945737)) (node (lf 88621) (lf 24200636446) (lf 88621) (lf 88621)) (node (lf 6020685853485732934) (lf 6624438387743752) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 62770895) (lf 8601229849581628) (lf 62770895) (lf 62770895))) (node (node (lf 10876100105) (lf 17066632212532) (lf 10876100105) (lf 10876100105)) (node (lf 25146780339) (lf 28499290156) (lf 25146780339) (lf 25146780339)) (node (lf 6165082517612825622) (lf 36724748) (lf 6165082517612825622) (lf 6165082517612825622)) (lf 33484820696)) (node (node (lf 48053911) (lf 37763088) (lf 48053911) (lf 48053911)) (node (lf 25685227179) (lf 28508203086) (lf 25685227179) (lf 25685227179)) (node (lf 25475613) (lf 16237689069588) (lf 25475613) (lf 25475613)) (lf 217375))) (node (node (node (lf 68101) (lf 213345) (lf 68101) (lf 68101)) (node (lf 8034429471640226) (lf 15414394371100) (lf 8034429471640226) (lf 8034429471640226)) (node (lf 10890808901) (lf 31730751536) (lf 10890808901) (lf 10890808901)) (node (lf 16267907625) (lf 23935345706) (lf 16267907625) (lf 16267907625))) (node (node (lf 40704651) (lf 26213891100) (lf 40704651) (lf 40704651)) (node (lf 14642600461) (lf 30106239006) (lf 14642600461) (lf 14642600461)) (node (lf 10892384785) (lf 12937530990600) (lf 10892384785) (lf 10892384785)) (lf 62509264)) (node (node (lf 28093784717) (lf 13770116599866) (lf 28093784717) (lf 28093784717)) (node (lf 15717393941) (lf 8951010915032116) (lf 15717393941) (lf 15717393941)) (node (lf 111193) (lf 32785885196) (lf 111193) (lf 111193)) (lf 34291445439)) (node (node (lf 14863981684872) (lf 7048713514014736) (lf 14863981684872) (lf 14863981684872)) (node (lf 8201198109) (lf 14526151952392) (lf 8201198109) (lf 8201198109)) (node (lf 30257033889) (lf 12941315307556) (lf 30257033889) (lf 30257033889)) (lf 207147))) (node (node (node (lf 51714693) (lf 207213) (lf 51714693) (lf 51714693)) (node (lf 86569) (lf 17066889341980) (lf 86569) (lf 86569)) (node (lf 8177645701663940) (lf 58564688) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 61182633) (lf 13081949796400) (lf 61182633) (lf 61182633))) (node (node (lf 4830535838627795972) (lf 34142485532) (lf 4830535838627795972) (lf 4830535838627795972)) (node (lf 16243074880676) (lf 13766463885352) (lf 16243074880676) (lf 16243074880676)) (node (lf 54891153) (lf 6624438924614668) (lf 54891153) (lf 54891153)) (lf 33484556981)) (node (node (lf 3898878469) (lf 83532) (lf 3898878469) (lf 3898878469)) (node (lf 32930876053) (lf 30112530486) (lf 32930876053) (lf 32930876053)) (node (lf 65389273) (lf 6626363338413070) (lf 65389273) (lf 65389273)) (lf 222127)) (node (node (lf 9998687764228108) (lf 17474107512848) (lf 9998687764228108) (lf 9998687764228108)) (node (lf 66944699) (lf 29967802382) (lf 66944699) (lf 66944699)) (node (lf 124645) (lf 60899432) (lf 124645) (lf 124645)) (lf 214327))) (node (node (node (lf 52252295) (lf 219519) (lf 52252295) (lf 52252295)) (node (lf 31182900388) (lf 55617564) (lf 31182900388) (lf 31182900388)) (node (lf 14651005509) (lf 16247776925758) (lf 14651005509) (lf 14651005509)) (node (lf 61707947) (lf 31187849276) (lf 61707947) (lf 61707947))) (node (node (lf 21378702987) (lf 13424501221416) (lf 21378702987) (lf 21378702987)) (node (lf 31988468878) (lf 34135407656) (lf 31988468878) (lf 31988468878)) (node (lf 32941386389) (lf 14315162738700) (lf 32941386389) (lf 32941386389)) (lf 65400551)) (node (node (lf 14592728181394) (lf 66668158) (lf 14592728181394) (lf 14592728181394)) (node (lf 25683650199) (lf 8952248670928954) (lf 25683650199) (lf 25683650199)) (node (lf 113355) (lf 14315164835860) (lf 113355) (lf 113355)) (lf 202005)) (node (node (lf 7824008685366414) (lf 6415121007530008) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 49903776) (lf 16247765915668) (lf 49903776) (lf 49903776)) (node (lf 30724709) (lf 15964957597732) (lf 30724709) (lf 30724709)) (lf 213321)))) (node (node (node (node (lf 83589) (lf 213335) (lf 83589) (lf 83589)) (node (lf 7125357093) (lf 27688737816) (lf 7125357093) (lf 7125357093)) (node (lf 15696547384002) (lf 58543142) (lf 15696547384002) (lf 15696547384002)) (node (lf 29151847) (lf 25544916006) (lf 29151847) (lf 29151847))) (node (node (lf 7047339141565572) (lf 13424765463576) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 14642600491) (lf 24469072926) (lf 14642600491) (lf 14642600491)) (node (lf 28105873095) (lf 42012680) (lf 28105873095) (lf 28105873095)) (lf 122575)) (node (node (lf 10884489741) (lf 51210292) (lf 10884489741) (lf 10884489741)) (node (lf 32664022707) (lf 7260511774731316) (lf 32664022707) (lf 32664022707)) (node (lf 126681) (lf 14312462639116) (lf 126681) (lf 126681)) (lf 66975475)) (node (node (lf 19244814706696) (lf 6344063994313744) (lf 19244814706696) (lf 19244814706696)) (node (lf 25684694683) (lf 8741145926484052) (lf 25684694683) (lf 25684694683)) (node (lf 59095765) (lf 25271760916) (lf 59095765) (lf 59095765)) (lf 199973))) (node (node (node (lf 5511685) (lf 221537) (lf 5511685) (lf 5511685)) (node (lf 85543) (lf 44060700) (lf 85543) (lf 85543)) (node (lf 10890807817) (lf 14525089216562) (lf 10890807817) (lf 10890807817)) (node (lf 12674634408300584) (lf 6909079025907754) (lf 12674634408300584) (lf 12674634408300584))) (node (node (lf 44899979) (lf 26219669532) (lf 44899979) (lf 44899979)) (node (lf 14645746189) (lf 12392074340392) (lf 14645746189) (lf 14645746189)) (node (lf 13040392777) (lf 31174217736) (lf 13040392777) (lf 13040392777)) (lf 65923827)) (node (node (lf 14315164081292) (lf 51213370) (lf 14315164081292) (lf 14315164081292)) (node (lf 15717386773) (lf 33333243956) (lf 15717386773) (lf 15717386773)) (node (lf 23374361) (lf 8316449893414924) (lf 23374361) (lf 23374361)) (lf 17556546632894)) (node (node (lf 8141339) (lf 6556819495873552) (lf 8141339) (lf 8141339)) (node (lf 25416264365) (lf 15344344246284) (lf 25416264365) (lf 25416264365)) (node (lf 7931769028452512) (lf 22858981418) (lf 7931769028452512) (lf 7931769028452512)) (lf 203057))) (node (node (node (lf 6907426824589445) (lf 209263) (lf 6907426824589445) (lf 6907426824589445)) (node (lf 6587436553) (lf 17067426214940) (lf 6587436553) (lf 6587436553)) (node (lf 8177645701663880) (lf 61980268) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 29153899) (lf 16243057784880) (lf 29153899) (lf 29153899))) (node (node (lf 23257750149) (lf 13424767036446) (lf 23257750149) (lf 23257750149)) (node (lf 50157223) (lf 14178781272104) (lf 50157223) (lf 50157223)) (node (lf 42515) (lf 10189285632012) (lf 42515) (lf 42515)) (lf 17075377129652)) (node (node (lf 11416119813) (lf 55617571) (lf 11416119813) (lf 11416119813)) (node (lf 16791892478100) (lf 7261749530628154) (lf 16791892478100) (lf 16791892478100)) (node (lf 65385113) (lf 25538624526) (lf 65385113) (lf 65385113)) (lf 198925)) (node (node (lf 9998691925764108) (lf 8952243033784336) (lf 9998691925764108) (lf 9998691925764108)) (node (lf 97951) (lf 15349981936654) (lf 97951) (lf 97951)) (node (lf 124647) (lf 16792827258940) (lf 124647) (lf 124647)) (lf 215355))) (node (node (node (lf 5509489161) (lf 205185) (lf 5509489161) (lf 5509489161)) (node (lf 87595) (lf 66649116) (lf 87595) (lf 87595)) (node (lf 5984586550283113540) (lf 16248993536104) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 25028547102764) (lf 31188373566) (lf 25028547102764) (lf 25028547102764))) (node (node (lf 41755279) (lf 51204136) (lf 41755279) (lf 41755279)) (node (lf 20897309151248) (lf 6556823253969964) (lf 20897309151248) (lf 20897309151248)) (node (lf 8600134121530516) (lf 22048425996) (lf 8600134121530516) (lf 8600134121530516)) (lf 66973415)) (node (node (lf 8139287) (lf 6062176698642448) (lf 8139287) (lf 8139287)) (node (lf 16930540709014) (lf 27701320776) (lf 16930540709014) (lf 16930540709014)) (node (lf 128735) (lf 6696320571557908) (lf 128735) (lf 128735)) (lf 214297)) (node (node (lf 42286737) (lf 7893139524179992) (lf 42286737) (lf 42286737)) (node (lf 97440) (lf 108192) (lf 97440) (lf 97440)) (node (lf 28625477) (lf 25275955236) (lf 28625477) (lf 28625477)) (lf 209227)))) (node (node (node (node (lf 83591) (lf 221527) (lf 83591) (lf 83591)) (node (lf 5263726381305709572) (lf 28494047256) (lf 5263726381305709572) (lf 5263726381305709572)) (node (lf 15696546595972) (lf 58545194) (lf 15696546595972) (lf 15696546595972)) (node (lf 62771943) (lf 7331290957248550) (lf 62771943) (lf 62771943))) (node (node (lf 7048439728771716) (lf 26212341784) (lf 7048439728771716) (lf 7048439728771716)) (node (lf 8199099917) (lf 25005945886) (lf 8199099917) (lf 8199099917)) (node (lf 8389164252632262) (lf 11288260397064) (lf 8389164252632262) (lf 8389164252632262)) (lf 62773993)) (node (node (lf 19499129481) (lf 26220206134) (lf 19499129481) (lf 19499129481)) (node (lf 8527424074368146) (lf 25011713076) (lf 8527424074368146) (lf 8527424074368146)) (node (lf 108183) (lf 23927481356) (lf 108183) (lf 108183)) (lf 65918651)) (node (node (lf 19253271209992) (lf 6344751189086224) (lf 19253271209992) (lf 19253271209992)) (node (lf 8809175004832922) (lf 33344778336) (lf 8809175004832922) (lf 8809175004832922)) (node (lf 65119) (lf 8316450967156756) (lf 65119) (lf 65119)) (lf 197927))) (node (node (node (lf 18098693) (lf 209251) (lf 18098693) (lf 18098693)) (node (lf 44387975) (lf 23105394716) (lf 44387975) (lf 44387975)) (node (lf 5912387943877872648) (lf 55408700) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 33481412265) (lf 8386822664648746) (lf 33481412265) (lf 33481412265))) (node (node (lf 7118946179815563) (lf 26221245468) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 25412589197) (lf 7049403930012712) (lf 25412589197) (lf 25412589197)) (node (lf 30253883081) (lf 7331286930716680) (lf 30253883081) (lf 30253883081)) (lf 125557)) (node (node (lf 4938833749578622995) (lf 14595415386184) (lf 4938833749578622995) (lf 4938833749578622995)) (node (lf 25414690453) (lf 25012237366) (lf 25414690453) (lf 25414690453)) (node (lf 31765065) (lf 8316587332369420) (lf 31765065) (lf 31765065)) (lf 199555)) (node (node (lf 41760403) (lf 8949356815739920) (lf 41760403) (lf 41760403)) (node (lf 8471211551) (lf 14525079255052) (lf 8471211551) (lf 8471211551)) (node (lf 52837) (lf 25274906672) (lf 52837) (lf 52837)) (lf 197939))) (node (node (node (lf 10231303) (lf 215971) (lf 10231303) (lf 10231303)) (node (lf 14105727525) (lf 17069305270300) (lf 14105727525) (lf 14105727525)) (node (lf 20223499) (lf 64077428) (lf 20223499) (lf 20223499)) (node (lf 62773995) (lf 16799258171440) (lf 62773995) (lf 62773995))) (node (node (lf 23123270282) (lf 14178131155998) (lf 23123270282) (lf 23123270282)) (node (lf 62750379) (lf 8739903070313512) (lf 62750379) (lf 62750379)) (node (lf 108179) (lf 7328538688497676) (lf 108179) (lf 108179)) (lf 126583)) (node (node (lf 28628560531) (lf 17483252431956) (lf 28628560531) (lf 28628560531)) (node (lf 15986353703) (lf 15418152491066) (lf 15986353703) (lf 15986353703)) (node (lf 47643) (lf 8316450161850382) (lf 47643) (lf 47643)) (lf 208141)) (node (node (lf 10069198377858062) (lf 20421031960) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 25684700831) (lf 14521860114452) (lf 25684700831) (lf 25684700831)) (node (lf 120515) (lf 11704335356964) (lf 120515) (lf 120515)) (lf 209815))) (node (node (node (lf 4758337232222555140) (lf 13424763366416) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 49109675) (lf 7259546749259806) (lf 49109675) (lf 49109675)) (node (lf 10892383815) (lf 5216926054750216) (lf 10892383815) (lf 10892383815)) (node (lf 31871060140) (lf 32811051116) (lf 31871060140) (lf 31871060140))) (node (node (lf 41754247) (lf 45172268) (lf 41754247) (lf 41754247)) (node (lf 40815054864) (lf 25009615916) (lf 40815054864) (lf 40815054864)) (node (lf 45639) (lf 8314800625960972) (lf 45639) (lf 45639)) (lf 31779433)) (node (node (lf 14433815) (lf 8947295231422480) (lf 14433815) (lf 14433815)) (node (lf 8471737899) (lf 30117249096) (lf 8471737899) (lf 8471737899)) (node (lf 108187) (lf 6626089265810452) (lf 108187) (lf 108187)) (lf 212253)) (node (node (lf 30241272465) (lf 24199063576) (lf 30241272465) (lf 30241272465)) (node (lf 101059) (lf 31999213678) (lf 101059) (lf 101059)) (node (lf 26511909) (lf 31718430756) (lf 26511909) (lf 26511909)) (lf 210255)))) (node (node (node (node (lf 99979) (lf 218459) (lf 99979) (lf 99979)) (node (lf 30783394469) (lf 34131213336) (lf 30783394469) (lf 30783394469)) (node (lf 54366919) (lf 28369254448) (lf 54366919) (lf 54366919)) (node (lf 62770855) (lf 44589098) (lf 62770855) (lf 62770855))) (node (node (lf 19667467) (lf 42807320) (lf 19667467) (lf 19667467)) (node (lf 6588484109) (lf 41457694) (lf 6588484109) (lf 6588484109)) (node (lf 8389164117101710) (lf 6626087655197704) (lf 8389164117101710) (lf 8389164117101710)) (lf 32005804240)) (node (node (lf 28089589385) (lf 17066900647990) (lf 28089589385) (lf 28089589385)) (node (lf 8201201173) (lf 15417347184692) (lf 8201201173) (lf 8201201173)) (node (lf 126663) (lf 27954028556) (lf 126663) (lf 126663)) (lf 33353279)) (node (node (lf 29167530633) (lf 7259544870211600) (lf 29167530633) (lf 29167530633)) (node (lf 96829) (lf 15343269451784) (lf 96829) (lf 96829)) (node (lf 130783) (lf 11704364717092) (lf 130783) (lf 130783)) (lf 197931))) (node (node (node (lf 43324037) (lf 209257) (lf 43324037) (lf 43324037)) (node (lf 48057991) (lf 17477865592860) (lf 48057991) (lf 48057991)) (node (lf 28104297097) (lf 58555454) (lf 28104297097) (lf 28104297097)) (node (lf 33481411273) (lf 54566960) (lf 33481411273) (lf 33481411273))) (node (node (lf 10342375949) (lf 28505319452) (lf 10342375949) (lf 10342375949)) (node (lf 31859235493) (lf 24471694376) (lf 31859235493) (lf 31859235493)) (node (lf 30253883025) (lf 6909211901459464) (lf 30253883025) (lf 30253883025)) (lf 33484564181)) (node (node (lf 47003283) (lf 17481633430600) (lf 47003283) (lf 47003283)) (node (lf 32930883221) (lf 47749174) (lf 32930883221) (lf 32930883221)) (node (lf 56994505) (lf 21512085518) (lf 56994505) (lf 56994505)) (lf 205711)) (node (node (lf 49100427) (lf 26881331216) (lf 49100427) (lf 49100427)) (node (lf 21869721580598) (lf 16246153205772) (lf 21869721580598) (lf 21869721580598)) (node (lf 58987) (lf 12943194355762) (lf 58987) (lf 58987)) (lf 212277))) (node (node (node (lf 43848327) (lf 210303) (lf 43848327) (lf 43848327)) (node (lf 31317118629) (lf 33317492764) (lf 31317118629) (lf 31317118629)) (node (lf 54367883) (lf 15972898492476) (lf 54367883) (lf 54367883)) (node (lf 65920747) (lf 31722100786) (lf 65920747) (lf 65920747))) (node (node (lf 4165213707) (lf 17064349200414) (lf 4165213707) (lf 4165213707)) (node (lf 62738063) (lf 8951421621282856) (lf 62738063) (lf 62738063)) (node (lf 6128138514200037396) (lf 21511561228) (lf 6128138514200037396) (lf 6128138514200037396)) (lf 33353271)) (node (node (lf 28635902613) (lf 65073187) (lf 28635902613) (lf 28635902613)) (node (lf 10915271640894486) (lf 27697650746) (lf 10915271640894486) (lf 10915271640894486)) (node (lf 38427) (lf 12253580518420) (lf 38427) (lf 38427)) (lf 213265)) (node (node (lf 7821947101064334) (lf 6344065068055576) (lf 7821947101064334) (lf 7821947101064334)) (node (lf 50163359) (lf 58533908) (lf 50163359) (lf 50163359)) (node (lf 100003) (lf 8315216164049956) (lf 100003) (lf 100003)) (lf 202053))) (node (node (node (lf 20573393541) (lf 42803216) (lf 20573393541) (lf 20573393541)) (node (lf 61699755) (lf 11840976345118) (lf 61699755) (lf 61699755)) (node (lf 10892381711) (lf 6624300948789256) (lf 10892381711) (lf 10892381711)) (node (lf 66969323) (lf 8388199470112828) (lf 66969323) (lf 66969323))) (node (node (lf 2285640201) (lf 13770115026996) (lf 2285640201) (lf 2285640201)) (node (lf 7932765715) (lf 45127724) (lf 7932765715) (lf 7932765715)) (node (lf 42519) (lf 22853735436) (lf 42519) (lf 42519)) (lf 17144231350488)) (node (node (lf 48050839) (lf 13763241588752) (lf 48050839) (lf 48050839)) (node (lf 5660817894048289818) (lf 55617612) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 8811378329097370) (lf 8596688995374100) (lf 8811378329097370) (lf 8811378329097370)) (lf 220445)) (node (node (lf 18979) (lf 25004373016) (lf 18979) (lf 18979)) (node (lf 11428729413) (lf 58542116) (lf 11428729413) (lf 11428729413)) (node (lf 61196965) (lf 8175715625236516) (lf 61196965) (lf 61196965)) (lf 221519))))) (node (node (node (node (node (lf 69253) (lf 218453) (lf 69253) (lf 69253)) (node (lf 85667) (lf 8950594840072216) (lf 85667) (lf 85667)) (node (lf 5840189336935760900) (lf 16385209064484) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 64342693) (lf 12941557522470) (lf 64342693) (lf 64342693))) (node (node (lf 27022140041) (lf 13421544225816) (lf 27022140041) (lf 27022140041)) (node (lf 6588487205) (lf 8949221255833630) (lf 6588487205) (lf 6588487205)) (node (lf 6020121941324106766) (lf 19899885576) (lf 6020121941324106766) (lf 6020121941324106766)) (lf 122599)) (node (node (lf 10884489743) (lf 17068649934900) (lf 10884489743) (lf 10884489743)) (node (lf 24609384083) (lf 30109909036) (lf 24609384083) (lf 24609384083)) (node (lf 111315) (lf 12938067861516) (lf 111315) (lf 111315)) (lf 33484296408)) (node (node (lf 48049799) (lf 17474107488272) (lf 48049799) (lf 48049799)) (node (lf 25416263339) (lf 30118821966) (lf 25416263339) (lf 25416263339)) (node (lf 24422989) (lf 16375128547348) (lf 24422989) (lf 24422989)) (lf 218399))) (node (node (node (lf 3412485) (lf 215393) (lf 3412485) (lf 3412485)) (node (lf 8033879178167428) (lf 17063668104220) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 9816541705) (lf 32002333744) (lf 9816541705) (lf 9816541705)) (node (lf 12674634408839208) (lf 25277528106) (lf 12674634408839208) (lf 12674634408839208))) (node (node (lf 44898955) (lf 23128201244) (lf 44898955) (lf 44898955)) (node (lf 8199096845) (lf 33327476766) (lf 8199096845) (lf 8199096845)) (node (lf 13040393801) (lf 25268615176) (lf 13040393801) (lf 13040393801)) (lf 61984976)) (node (node (lf 28093784713) (lf 26221254714) (lf 28093784713) (lf 28093784713)) (node (lf 8201194005) (lf 28501387316) (lf 8201194005) (lf 8201194005)) (node (lf 25473621) (lf 6909074999375884) (lf 25473621) (lf 25473621)) (lf 17557085609182)) (node (node (lf 14864921996424) (lf 23123220496) (lf 14864921996424) (lf 14864921996424)) (node (lf 11122461266434076) (lf 15972884860936) (lf 11122461266434076) (lf 11122461266434076)) (node (lf 30257029793) (lf 16239850215460) (lf 30257029793) (lf 30257029793)) (lf 208171))) (node (node (node (lf 43330181) (lf 209261) (lf 43330181) (lf 43330181)) (node (lf 6587436581) (lf 47737884) (lf 6587436581) (lf 6587436581)) (node (lf 7614145052117128) (lf 60925544) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 33481396905) (lf 13494268229680) (lf 33481396905) (lf 33481396905))) (node (node (lf 4830535840238408708) (lf 12391424747550) (lf 4830535840238408708) (lf 4830535840238408708)) (node (lf 16241060825228) (lf 7261747114709032) (lf 16241060825228) (lf 16241060825228)) (node (lf 59089553) (lf 7328126371634188) (lf 59089553) (lf 59089553)) (lf 33484548789)) (node (node (lf 7121154581) (lf 99916) (lf 7121154581) (lf 7121154581)) (node (lf 12943601780884) (lf 8952248134058038) (lf 12943601780884) (lf 12943601780884)) (node (lf 59093657) (lf 12938336296974) (lf 59093657) (lf 59093657)) (lf 198921)) (node (node (lf 9998691925767188) (lf 27686640656) (lf 9998691925767188) (lf 9998691925767188)) (node (lf 97975) (lf 14523737596942) (lf 97975) (lf 97975)) (node (lf 117443) (lf 64045172) (lf 117443) (lf 117443)) (lf 219447))) (node (node (node (lf 6977933276680327) (lf 221567) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 15965644998792) (lf 58769436) (lf 15965644998792) (lf 15965644998792)) (node (lf 10891856397) (lf 16247778498628) (lf 10891856397) (lf 10891856397)) (node (lf 8812479994762410) (lf 31724722236) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 38084235) (lf 13425306530856) (lf 38084235) (lf 38084235)) (node (lf 31993713806) (lf 7260373262034988) (lf 31993713806) (lf 31993713806)) (node (lf 32939281045) (lf 16239308101644) (lf 32939281045) (lf 32939281045)) (lf 65400503)) (node (node (lf 14592727393412) (lf 66684542) (lf 14592727393412) (lf 14592727393412)) (node (lf 33201942195) (lf 33334816826) (lf 33201942195) (lf 33201942195)) (node (lf 128733) (lf 5992633124538388) (lf 128733) (lf 128733)) (lf 208149)) (node (node (lf 21650813585) (lf 7259545943953432) (lf 21650813585) (lf 21650813585)) (node (lf 97468) (lf 16383594257428) (lf 97468) (lf 97468)) (node (lf 27576901) (lf 16239836553252) (lf 27576901) (lf 27576901)) (lf 214345)))) (node (node (node (node (lf 99973) (lf 214359) (lf 99973) (lf 99973)) (node (lf 5262036981152760836) (lf 8951007156935704) (lf 5262036981152760836) (lf 5262036981152760836)) (node (lf 14595424355460) (lf 14527770435622) (lf 14595424355460) (lf 14595424355460)) (node (lf 27577895) (lf 27960844326) (lf 27577895) (lf 27577895))) (node (node (lf 7048438653193348) (lf 13425302336536) (lf 7048438653193348) (lf 7048438653193348)) (node (lf 8199099941) (lf 7471889933956126) (lf 8199099941) (lf 8199099941)) (node (lf 32132931275) (lf 12940772145160) (lf 32132931275) (lf 32132931275)) (lf 34288293583)) (node (node (lf 10884489737) (lf 17480966798388) (lf 10884489737) (lf 10884489737)) (node (lf 32662972051) (lf 7893830477048884) (lf 32662972051) (lf 32662972051)) (node (lf 111255) (lf 15961736372236) (lf 111255) (lf 111255)) (lf 66975467)) (node (node (lf 9857674860046344) (lf 7047751441333264) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 33738815147) (lf 30120394836) (lf 33738815147) (lf 33738815147)) (node (lf 58833620) (lf 31177363476) (lf 58833620) (lf 58833620)) (lf 202021))) (node (node (node (lf 9705989) (lf 197987) (lf 9705989) (lf 9705989)) (node (lf 10351222039006754) (lf 12530044393500) (lf 10351222039006754) (lf 10351222039006754)) (node (lf 14112033289) (lf 13080613125170) (lf 14112033289) (lf 14112033289)) (node (lf 65393383) (lf 7331291494119466) (lf 65393383) (lf 65393383))) (node (node (lf 53288587) (lf 24470383644) (lf 53288587) (lf 53288587)) (node (lf 25412589221) (lf 7260372725164072) (lf 25412589221) (lf 25412589221)) (node (lf 10891858449) (lf 31711090696) (lf 10891858449) (lf 10891858449)) (lf 64349875)) (node (node (lf 14315164081288) (lf 26894702664) (lf 14315164081288) (lf 14315164081288)) (node (lf 10844766129644564) (lf 34138553396) (lf 10844766129644564) (lf 10844766129644564)) (node (lf 25473609) (lf 8386818638116876) (lf 25473609) (lf 25473609)) (lf 33354337)) (node (node (lf 15481371) (lf 7049400708787216) (lf 15481371) (lf 15481371)) (node (lf 49638061) (lf 15346491738124) (lf 49638061) (lf 49638061)) (node (lf 15491736383648) (lf 44646442) (lf 15491736383648) (lf 15491736383648)) (lf 204081))) (node (node (node (lf 69127) (lf 218023) (lf 69127) (lf 69127)) (node (lf 14105727527) (lf 48788508) (lf 14105727527) (lf 14105727527)) (node (lf 8177645701662856) (lf 62498414) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 28628523) (lf 16380497262640) (lf 28628523) (lf 28628523))) (node (node (lf 11839114384516) (lf 13765814292510) (lf 11839114384516) (lf 11839114384516)) (node (lf 44912271) (lf 17065010305064) (lf 44912271) (lf 44912271)) (node (lf 109267) (lf 19900934156) (lf 109267) (lf 109267)) (lf 17075377121460)) (node (node (lf 11422415381) (lf 55658068) (lf 11422415381) (lf 11422415381)) (node (lf 16792832788628) (lf 7895068232945722) (lf 16792832788628) (lf 16792832788628)) (node (lf 47699) (lf 6909075267811342) (lf 47699) (lf 47699)) (lf 199949)) (node (node (lf 81439) (lf 33323806736) (lf 81439) (lf 81439)) (node (lf 130751) (lf 15352397864974) (lf 130751) (lf 130751)) (node (lf 118467) (lf 14319999819844) (lf 118467) (lf 118467)) (lf 219451))) (node (node (node (lf 9804456457) (lf 13420736819216) (lf 9804456457) (lf 9804456457)) (node (lf 10488934528992266) (lf 6344753068134430) (lf 10488934528992266) (lf 10488934528992266)) (node (lf 5984022775292528652) (lf 16386969361516) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 12814616116631596) (lf 31725246526) (lf 12814616116631596) (lf 12814616116631596))) (node (node (lf 27824824975) (lf 17480963652648) (lf 27824824975) (lf 27824824975)) (node (lf 40815056936) (lf 7471616935095340) (lf 40815056936) (lf 40815056936)) (node (lf 8599858840176788) (lf 6625950753114124) (lf 8599858840176788) (lf 8599858840176788)) (lf 66973367)) (node (node (lf 14430743) (lf 6554757911556112) (lf 14430743) (lf 14430743)) (node (lf 16929599868054) (lf 8951013599386696) (lf 16929599868054) (lf 16929599868054)) (node (lf 114331) (lf 8314801699702804) (lf 114331) (lf 114331)) (lf 217369)) (node (node (lf 30241275537) (lf 23125317656) (lf 30241275537) (lf 30241275537)) (node (lf 96416) (lf 114336) (lf 96416) (lf 96416)) (node (lf 28625445) (lf 25544391716) (lf 28625445) (lf 28625445)) (lf 211277)))) (node (node (node (node (lf 99975) (lf 210267) (lf 99975) (lf 99975)) (node (lf 24338846373) (lf 8741137873420312) (lf 24338846373) (lf 24338846373)) (node (lf 101959) (lf 15350794586154) (lf 101959) (lf 101959)) (node (lf 64869095) (lf 8175715893671974) (lf 64869095) (lf 64869095))) (node (node (lf 71179) (lf 14178129583128) (lf 71179) (lf 71179)) (node (lf 14645746219) (lf 8739489411272734) (lf 14645746219) (lf 14645746219)) (node (lf 7825252091006094) (lf 22047377416) (lf 7825252091006094) (lf 7825252091006094)) (lf 62773969)) (node (node (lf 21647138445) (lf 14594749278262) (lf 21647138445) (lf 21647138445)) (node (lf 8527424342803602) (lf 7895067427639348) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 114375) (lf 25269663756) (lf 114375) (lf 114375)) (lf 17488499299514)) (node (node (lf 21649239701) (lf 6415119933788176) (lf 21649239701) (lf 21649239701)) (node (lf 8809175004828826) (lf 34150087776) (lf 8809175004828826) (lf 8809175004828826)) (node (lf 48671) (lf 8386819711858708) (lf 48671) (lf 48671)) (lf 200999))) (node (node (node (lf 18106885) (lf 199017) (lf 18106885) (lf 18106885)) (node (lf 60641959) (lf 14179318126620) (lf 60641959) (lf 60641959)) (node (lf 5912387943877871624) (lf 58554428) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 65393381) (lf 46687280) (lf 65393381) (lf 65393381))) (node (node (lf 72205) (lf 26894700572) (lf 72205) (lf 72205)) (node (lf 31859235499) (lf 12529513294888) (lf 31859235499) (lf 31859235499)) (node (lf 54894281) (lf 8175711867140104) (lf 54894281) (lf 54894281)) (lf 16271074901)) (node (node (lf 39660179) (lf 14595423774792) (lf 39660179) (lf 39660179)) (node (lf 32932981427) (lf 7261748993757238) (lf 32932981427) (lf 32932981427)) (node (lf 23368217) (lf 7331837223405580) (lf 23368217) (lf 23368217)) (lf 201607)) (node (node (lf 41760395) (lf 7894100523119632) (lf 41760395) (lf 41760395)) (node (lf 17062196791) (lf 13075512851468) (lf 17062196791) (lf 17062196791)) (node (lf 54885) (lf 25543343152) (lf 54885) (lf 54885)) (lf 199987))) (node (node (node (lf 18619911) (lf 199555) (lf 18619911) (lf 18619911)) (node (lf 14103628297) (lf 52465692) (lf 14103628297) (lf 14103628297)) (node (lf 28089931) (lf 14526165583932) (lf 28089931) (lf 28089931)) (node (lf 65919723) (lf 25279625266) (lf 65919723) (lf 65919723))) (node (node (lf 23122482308) (lf 14594742986782) (lf 23122482308) (lf 23122482308)) (node (lf 62740111) (lf 27692932136) (lf 62740111) (lf 62740111)) (node (lf 109141) (lf 8313701114325004) (lf 109141) (lf 109141)) (lf 33354359)) (node (node (lf 28635900563) (lf 17072537792608) (lf 28635900563) (lf 28635900563)) (node (lf 10911423350197270) (lf 48797754) (lf 10911423350197270) (lf 10911423350197270)) (node (lf 42571) (lf 8386818906552334) (lf 42571) (lf 42571)) (lf 200975)) (node (node (lf 10069198377856014) (lf 39860248) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 34275686071) (lf 15347299144724) (lf 34275686071) (lf 34275686071)) (node (lf 120483) (lf 22860026916) (lf 120483) (lf 120483)) (lf 222127))) (node (node (node (lf 20573393543) (lf 13770105589776) (lf 20573393543) (lf 20573393543)) (node (lf 45438603) (lf 7892865451577374) (lf 45438603) (lf 45438603)) (node (lf 14919441995) (lf 11013942417416) (lf 14919441995) (lf 14919441995)) (node (lf 122479) (lf 8176268602279996) (lf 122479) (lf 122479))) (node (node (lf 54345359) (lf 51206188) (lf 54345359) (lf 54345359)) (node (lf 20897309151248) (lf 7261747651579948) (lf 20897309151248) (lf 20897309151248)) (node (lf 61017) (lf 22316862476) (lf 61017) (lf 61017)) (lf 13237654830239832)) (node (node (lf 40185491) (lf 10877012555792) (lf 40185491) (lf 40185491)) (node (lf 8202774059) (lf 33338486856) (lf 8202774059) (lf 8202774059)) (node (lf 128715) (lf 11702187873300) (lf 128715) (lf 128715)) (lf 215325)) (node (node (lf 59064985) (lf 7049401782529048) (lf 59064985) (lf 59064985)) (node (lf 102083) (lf 15346766466084) (lf 102083) (lf 102083)) (node (lf 62247653) (lf 32792176676) (lf 62247653) (lf 62247653)) (lf 213327)))) (node (node (node (node (lf 83603) (lf 221531) (lf 83603) (lf 83603)) (node (lf 24338844293) (lf 11840967949340) (lf 24338844293) (lf 24338844293)) (node (lf 54365831) (lf 29979867184) (lf 54365831) (lf 54365831)) (node (lf 64868007) (lf 12942094393386) (lf 64868007) (lf 64868007))) (node (node (lf 11279883) (lf 39880216) (lf 11279883) (lf 11279883)) (node (lf 14642600485) (lf 17475986561054) (lf 14642600485) (lf 14642600485)) (node (lf 107089) (lf 22852686856) (lf 107089) (lf 107089)) (lf 62511336)) (node (node (lf 28093784719) (lf 47793718) (lf 28093784719) (lf 28093784719)) (node (lf 15719492147) (lf 47224884) (lf 15719492147) (lf 15719492147)) (node (lf 102039) (lf 31175266316) (lf 102039) (lf 102039)) (lf 33349183)) (node (node (lf 11015690987656) (lf 7892863572529168) (lf 11015690987656) (lf 11015690987656)) (node (lf 8202775085) (lf 55382024) (lf 8202775085) (lf 8202775085)) (node (lf 114335) (lf 22053675044) (lf 114335) (lf 114335)) (lf 199979))) (node (node (node (lf 51712645) (lf 199021) (lf 51712645) (lf 51712645)) (node (lf 60649127) (lf 47212572) (lf 60649127) (lf 60649127)) (node (lf 31325522569) (lf 55412804) (lf 31325522569) (lf 31325522569)) (node (lf 33481411241) (lf 60870704) (lf 33481411241) (lf 33481411241))) (node (node (lf 10346570253) (lf 33328787484) (lf 10346570253) (lf 10346570253)) (node (lf 31855037069) (lf 8949360036965416) (lf 31855037069) (lf 31855037069)) (node (lf 54894225) (lf 11014211902476) (lf 54894225) (lf 54894225)) (lf 33484564149)) (node (node (lf 76309) (lf 17481641819208) (lf 76309) (lf 76309)) (node (lf 25414683285) (lf 17479207786550) (lf 25414683285) (lf 25414683285)) (node (lf 65385173) (lf 11289065703438) (lf 65385173) (lf 65385173)) (lf 206083)) (node (node (lf 12803069781130) (lf 8950593766330384) (lf 12803069781130) (lf 12803069781130)) (node (lf 50165431) (lf 16797519636492) (lf 50165431) (lf 50165431)) (node (lf 6381115388755739682) (lf 16791485081650) (lf 6381115388755739682) (lf 6381115388755739682)) (lf 219445))) (node (node (node (lf 52236935) (lf 211867) (lf 52236935) (lf 52236935)) (node (lf 31317118601) (lf 38940) (lf 31317118601) (lf 31317118601)) (node (lf 16108059722890) (lf 16246165788732) (lf 16108059722890) (lf 16108059722890)) (node (lf 62772939) (lf 32795846706) (lf 62772939) (lf 62772939))) (node (node (lf 4165213703) (lf 42810398) (lf 4165213703) (lf 4165213703)) (node (lf 62750351) (lf 30108860456) (lf 62750351) (lf 62750351)) (node (lf 6128983214411523092) (lf 42014732) (lf 6128983214411523092) (lf 6128983214411523092)) (lf 31247927)) (node (node (lf 28635900549) (lf 65095288) (lf 28635900549) (lf 28635900549)) (node (lf 10915272581729302) (lf 28502960186) (lf 10915272581729302) (lf 10915272581729302)) (node (lf 6237280849675981850) (lf 42018836) (lf 6237280849675981850) (lf 6237280849675981850)) (lf 216337)) (node (node (lf 7824008820896918) (lf 7047752515075096) (lf 7824008820896918) (lf 7824008820896918)) (node (lf 34275683999) (lf 14525081352212) (lf 34275683999) (lf 34275683999)) (node (lf 8530729332999330) (lf 43016228) (lf 8530729332999330) (lf 8530729332999330)) (lf 206149))) (node (node (node (lf 22720877189) (lf 51191824) (lf 22720877189) (lf 22720877189)) (node (lf 61691531) (lf 23126890526) (lf 61691531) (lf 61691531)) (node (lf 14919441935) (lf 7327988395808776) (lf 14919441935) (lf 14919441935)) (node (lf 62772943) (lf 8319479992864828) (lf 62772943) (lf 62772943))) (node (node (lf 6581132813) (lf 26219681844) (lf 6581132813) (lf 6581132813)) (node (lf 7933290003) (lf 17477865609260) (lf 7933290003) (lf 7933290003)) (node (lf 48711) (lf 6626363069977612) (lf 48711) (lf 48711)) (lf 33484826856)) (node (node (lf 41758355) (lf 19347290128) (lf 41758355) (lf 41758355)) (node (lf 5660817756472759322) (lf 58769484) (lf 5660817756472759322) (lf 5660817756472759322)) (node (lf 113245) (lf 38821908) (lf 113245) (lf 113245)) (lf 210207)) (node (node (lf 20003) (lf 8949632767390744) (lf 20003) (lf 20003)) (node (lf 13578310213) (lf 14525085546532) (lf 13578310213) (lf 13578310213)) (node (lf 64346853) (lf 8316453114640420) (lf 64346853) (lf 64346853)) (lf 211285))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x23844d7edc10a0cf5ef720e9ef57ecca960428262097814606b808a020888e28f83413aeceea3ae500f415900d3b0cfae3b04feb42f8fe90cac0e6654431b0ca89f20c65f532cc83d67d45fab2ce9fa97ebc996295829e35d8b1226f5fab3458e557e9ca1e2908e017e8cdca3178df97e7cb9e0115f3f2969f3d072c2f22cf83ce0ee834e0d181ca0a99f6d7e6c2920e35d537b683213b6cb1605e8eda75483897e5c2be0ab80457e4cb3e0c283720f25f8f0d787420a3838d7e2c17a0e25f873b983911b5c29e2c48d7679a46d31b48a421b55f830be8a820d15f7f2b38ad21ca5f7b2cc9f517accad22b09eb17ddc10a7585f732cc9f357dbc0fa03b80457dac3627d9c6b67d8c6f63e1cf867d7d0b63e55f5b26587fa26d5f5701c81a53e0d0be3e05f532a38b5d348cd227d3501742f90162825f4f3748dda2ef5f4b17c86b57d1cb322608a862d54ff74278ff57d0c0de0c95f3f0a483217cecdb27475f372638b617ccc5f61c95f2b3899f297cbc9a62be5f2b1e9872a1cb861a7a45f2725f89357c8cdce3805f1f280831d7c6c0de0c75f172fe8449748cb3e7485f1329789662d15f0f28c8a42748c7867485f0b33b85cd780c99e7804f133eb8f117c1cf061ad8f8b42a8f897c0d04e7bfd0aa3b65efb3728dc22ef573705e8a6e03788325cd83262828ed242f90157bdcd1224a5ef32ce87a20ef8af63945eb70b7876a7bb4eff7ad8efd7bbca662c883627b483a57bace1e3868bbd7b9c0820b0803206b5ee32c8895a2d149db26789d9274c99e2745edf0e39edb3ba8ed57b5c35a0b69e4e0e95ed374d832104acb3a1f08d163964127049800e04a5e5f31b9e5d7b3cc463825ecb35f8d8a2ef5ec70a49e6b2659e697b0c7a21f44cfb33e9ebf3418bbd7aeca9a0d15eb742f90457acc30a0ef5eaf2a69e590dbc36e07283b979eca5a2659e797aacdce7a9ca927a8cc8238250bb42f90b97a7c1fa0e25e9b373830a7a5c60a1b65e9313e8bbd78fcc8235247af1eb9e3d7a3c17a03798ed7a2c9822d95e8721b90034009e8342d8fc9798ca9a798500742a900579fc66e1b650c342d90c179ec9be0c89e7740090b63b55e733888dc62ce878a3945e6f40090b63c05e6b26f9e6740190aa3bb838d798c3d20bc8345797cdc62ce8c5e2ef8e1e33e8e4d796c2fa0d15e572678d8632f8bbd3c3d0563c35e53752838d3bad0b63ba5e4f0e39e4b3bf90be3b95d872cc9d85791cdc6790cd8e3caca7e3804e8f2998b45109c36e0ef406f01b8425310c0ea3ca90ae3a34c3f3108c3e2915e3f3889e3b3778e51032c40e31080c978dcbee33a5e3302081ad78bc14e0674ee33b88f153cfcf3e42c8f561795e2b3c690b23d585e1789ccb60538572141508f4238f19788cbfe33a41b30588af906ac1aa00481b1787ca9a0d25e1b3588e01785c8d63375e0b1059e09784cc0a3665e0f3289e052d4ca162868b51782c27619e9d95781c13e1385e032c689d977fca923238e053efd0423ef5dfb3cc8f15202c7e626c880977dcf1a42385dd77ccc9a3365def04c81fe0615d6b29e8a4541ccce22ef40cb0328485383c09275a4dff37f8a1a383437b42890710ddc37a0dd804577ac4021ba874d3a7d0b23a75de73d08e767605de307f85d939bc08606b4cd739b908233550874289085777ddb217a480f1f98be226c880d776c40a023867e1155dd71428ce93dac14e06b4ee342b8f693a2ce8a3b85dd30328a4520ac7ea20a5dcf33685de4239081772cc06771ccb633a5dc3102808615d84453cecc9e1008f3976fce9e423d0b23d54f3b04d88d63378e6b41f8e6a3ce84e13a1ce864234f3342b8f2939dce763cc506b2df8e8641a5dbb3ce8e6a3d485dd76dc5de76ccf2a42b8f5176bc40a3038d5e11580161894fa33cb8f7742c8f3d39ece7a3dd474f0e0813614a874e1379da23e85dab7688e99769c7ea0258c122085da342b8f393dbcf2e42c8f6d41bcf2a39a906e3134ea74108ea5767cea2766d0a23ee5d973578629764c40a0258c121134f1f4288f1d763cbde0198429762ccca0598505418ce764188b7d761cb1a29d8b59760c40202a846175fd0be3bf5ce72828f0642a901d658d9622179ce575ec0a6307846175dcd5e2fc8d95658cdea6584b532cc8b523938aee24a4fd34278fd175ccb322a28b5d38acb367504e2738a8e262ef5d6f74983ca227c36e01148932278a162245d6b1fa89ce302882932fccbe32e8af9759ca960d25d632a5834d757d04a316d0b64004c573168b6a3155d5b2c489ba0e29d574019d5342a8eed753cb0a0e28b46752ceea42d9049751c8a62374e4b2ce8a463928af9750c83a24d5d3f3888e5574ec32674dcefe42f8ed174cca9a0d35d2f3c3905643247270d787421bd43533328af90cfc352287833d1c8c7262bd872174acc9e3365d270bf836a0f25d230dc83bd747c5f61ad5d1b28e8a1a483c112225520b483920a2ef5d170ba83a5054c14a0548af9744c2761895d0f0fe8425) (ReplayFast.packedGroup 6 0x75d869d859ca420d361633fd9051857c2f20d3615785589bd856c9ba855cc5a854d04a2d1614f280890d852c76a0d8a06d851caba0e85d6f29d9d6d850c0ba132613f2a189822d9613b3ba83897c0df02815613728e893983ec17a83e61330b79f3d7a1c7fa2c39e8626e612f1dca00984ac08a20861270b681c20c7a1237bfa0d5847c146069611b29083bd845cc8637f5f1f20c81c27c7a0d581fe07e26f5f1f3eb886921bc86e21a89b27c761132a18b5d843c8663eba0d542bc2da07090ad842c7b6840610704680260b061033888e5183fcff63c25fbf35a9fbd83ecb163ba8fe20e28aba23760f7020819d83cde760c6607b1eea07983bca0a3f4886983acbbe839c8b633f8929838c0320b060df21b900340089b5836cfda835cf063fc90ad834df4e393492732f892622f60cf0b78325832c83224360c701f881d830c14606b50b70c390b582fc2da0d683a182ed04675f83a182dde4a0e860b31a084d582bc7fa26e88da82acfe640260172c387fa80589b9829cfda4318e41828cf2640e8c4d79acc0a2084da73168fae7bf89be0c78d6a2809e69367cda62e28d9d827ca8a2d9609b2ae890d825d00221960933c79d0d823c9e2769869d7b5cb160a49f3e1fe9ed5822cdde39460872a18b55820cbf6208607f79d831d81ec4661b860772c68a762d560730258c12115605f2298909815cb0a81a603b18286d17c9ca3a3825f1302488217bdcd8e37f5ed779d89b97b1c4661b45e6b8178869795ccd234f5e072fd8819763ce723a85d7b20e888975bcb1a2d75d5b01d807e2755d4f0c390db02f8a4542fc08e27750b70c0804542ccd7a79550af2c9a05542acb1279a50a72cb9ed5428cb127b1474f100874d427cb3e75b509b2659d59425cb227534f3b14c8f39195c65680e509325b9ef5420cb367c9507b2c89f1101bcbea01b50670ff9e05417c4a275e50570fe9d8d0eacb2e0ea46031018601181c40618144630ff8461117c3fe11744e310084e1137c40213744e710084e5201c7e620144230fe842110ac3fa10a490f2c9890d26fc99626f49b726589b50eccb2e0ec43a32cb83a10ebcb2e0eb4e432ca8e41245cb26245490b2c98909244cb26244441f0fe841d409d0564094ec74158ec53bdd0563bd4e734288e713b2d0a23b24e934288e913edd0b23ed4f1b42c8f19410d0b24204fe74278fe53afd09e3af4fdb42a8fd909ad0aa09a502342a90a5407d0b64074fe342d8fe13ded0b63de4fab42f90213e4d0be3e448b33ea88b140fcfaa426503b3ea90793f0cfaa3f04eb34108eb13a5d0423a5503742590d92dfd0ae2df503342b90913e9d0ae3e94b7f4178b7d40bd0662df4abf40f8abd40ad0362af502740e8abd408d02e2af501f40c8abd282d022282501b40a8a093f6d01e2824ec74098a093a0d01a28248b33f688b109acec609a400b3a0800939cce720024e6b14b8c9e1008e6a74a606f0ba83a72cb83a581aca662d1cb222d1606700c8629818c2f20ef60032a6a001750c96e75044272cf84257dcc3f27dc480f01a880d783c4027835d971059d9576bc67676b5d3f2ce9d3d115c40a11544531028451206c7ea20648271fa8825359c9a6359444b1028449113c40a11344471028445121c40e1214b632cc8b612d7cb322d74b5b2cc8b592d5cb322d549e326789e1275c99e27549df26789dd22fc7f222f481f1fa881d208c7ea208492f2cd892d2d9cb322d948431fb8841141c41214149332cd893124acb3624a49372cd893524ecb3624e4e4f2ce8e4d395cb3a395462b105862918bc41618b46271058625188c4161885d131059d1174cc2fa74c43c72cf83c50eecb3e0ee43bf2cf83bd0f0cb3e0f04e532ce8e51396cb3a3965f931ea9f91789c4127895d8b1049d89749cb3e74943430bb8341817cc4637f4d073878e1a3419e5e7b28dfd0f2cb3e0f2605b1d9a009815c3a22ae890d814c2de3a3ca662c883267c08e8d7bbc2da7bb604f01c8115812c24e04960470b786bd810cb1a7d1603f2cd883a291603b1969bd980dcdc63808e0a80ccd7a797602f7d78f0180acdc604a436f2cf836d809c7aa0c286d979ec2de79e5e8b2cc8a927a250873718e093eed0863ee602335a8dfd7a0c83275188667a08fe1807c2fa0d2601b3718e023828d7e79760174008861804dede0c6600f0f58345802cb2e0b683a57c5c94e7f84fcf1029f153ebd0aa3f34efb3eb8ef94d2c0e64d25d433469d41801cc463524f734288f71430ceee7bf83193e5d0c23e560033738e097ffce161db9f317fec17a6725f372cc83de7cd5e3b2cf87be78e5ff73fa8fc5750cb3e07b9d4126ec99626e5ff305e83917fbc28e2c48d7679e5feb2c4829279e5fe703882257f8c83221a5f8b2c59f897f7ca9a3805e6b0a79e697f6cdc63805fd71fe88617f4c29e0e35fbb1a49fba1a54e7f002904239f5fcf2fb8bbd7f2c2da0c85fc7042898a0975fc30368325745cb2e1dd9d151ebcb3a1eb5fbf265827e26f5fbb)) (q (ReplayFast.packedGroup 6 0x3f80f20115b430219b996aedf027cf4d233948d223954fb7259a1253abc96e3448d4923ed03a3c940af0b78db22c089962998b220a4a1320d68ed23b59efe75f90163ba8c5a41383a20e289ba88888fa02b8132018820221288ce07188063ed8ead6acdaba6ac864218e9b496aedaba6de864e6d0632f80b86f50bfc36a0bf83bd8cac7661f5632718f86b58bbc98a0984f8f1da82ea8bb83623e38f0e0ec6323060909541dca4e2c28f0275f8eea31690460e289ba2338b453dfdfae0a7874217d8f7d3a5cc5203a8e9641d609317b8bde8248f59754c28e2c29d527e3631f01c81a18c6c17a1fe99a56b0e2ee6b0a1498c5c4ea1c861a72a1a1a58c4caee39541db07683c18c3c292296835a7b45f6317d876a7d8a2ed501ca5629a9405510c2de0b694418c2c79a07683c58c1e3022d78a1a2879ef18c0cad22b387a284687a239462ff3458d3d8beca862618b6583bcb2620ca0ed8bdc35a80262f329c80de83362ef0baa2ed6b0cf0e3e35ab36b086366ac62ef1da9f397b4c2ea7b4a06d508c8325084f7f3df865d8bacf1e3a862e75b48e5e5b162db8b6a2ea8b99c3e15399f58bac50e14e853667f62e7147852268362db8b69bc2675852a6ea62db8b699d21509bb18b8c50e14f853671962df147852672662db145851267762d709b83118b4c08e8b3cc0e1154c332988c318b2c2da7b4a0098acc09220a62af078825d849c0de3a360a720ca0a5508c0de8494c332958a725084c2f30c8c2e291571b8ab892d509d42629997198abc5be24a5b536d4a2ae18fa2b16e6cc0615f84556dfc2de0c85b536e69b526df62c75cc877655362c31fe89b98afcd764d562bb07099018add3a239793956d4c6366d462b31949b418abe2ae6de4b6325d8b618abc6466d2500f1e084ea1cb4f7f4038f7d8aacd7650a5a7b0b78f8717d876e36e9ffe3e186b53ddcf763d5590365f99020849a798a9c83a25b8899369cda6582629b3209ea637f8a3a362889a89388898a3c28e0c84da736993dd7dfc77e1d4860a7df53173ba8391369cda60f883f24c5947589ece4233b8d3d53dc2da5818f067bf9f3d4d2dede0c753178a6a27a4c594fe296a28e0d682922c4934e5848d76575934a8028f023baa2a60e2534b1dca25e57a531729682922a2a27e3738d6a7a98e0a3118c86555934a4c594fa53d80da2579e854d2ca5a0a48b120b69e9e4d2a07d89ee27a53f62a705e95f98a6e29a585a2a337787968a7cd16396629b53fa29a578a1323b49d7e85295e98a6e23a585623f3bfa2210b4c0da0c642cb0b480160b25eb7258817a42553db75fa1cd369d4767ad93de4f6960e8a695e288f960e0a48b123739ea657c8da64d383da53fa2a20d682da8a3876635a83a637f8f06321a29d369c0de41e896636962a30a48b1253f835a0b6a28e1f38d6a1ce8dfe0e38c863bba29f5559efe039831d8a6d60e2ca8dba88f82de0a48b127cf89963b48ed67bf9016316904e20b89ba2d187f624f884a57ca2972a48c8222262371e187cd7addeb64f74d073718e523418e597add3da51d8b127ad960e5858b2237787ae1e58e5239695ea3848d120d7960288d8b4625195f988dcb1226590463ea88a657e5eb751d82924f68b125839616578a1323b49efe75f904e2d19eb653f83da88c934d7adc35a7ada00a57a876688d62931d487cd8a3c35a0a48b1226f90a23ff873a75fa05b81687cd8a2dd368526287186860a3686283004811989fca8a7c85e9f0b6835a29682922c4a07e26f8ffe4049d7e3be9e9e0e860af294a0ad79bc3a679b89bd89ed5e289de13274da1cd89cc15a011626f1df87cd89ac1ee24e62671ce87cd898c9763468d49897c752889625b2b28b55895c78e1f34da74128da641362533e08ed1893c07e20a624b1fc8af9890e24258362473038d95890d61688fce5e584623b1e2a2373459d3d88cc96257e622f1d987cd88ac2d61b662271e087cd888cb022d1621f344892931fcc7e37f621b1e78d26396621775fa149884cc2a7ba620f29083c9882c47a01162073948e5a7f68e0a3878e1a880cc2a2fc8bbd7a5ca1e286877e7a561ff021845587ec43a13261f711a84c587ccbfe87bccaa2ef61eb11984d140bc0da3a34fbf40b8fbe2016147070a14624461e73238e09878c1c2088612f07083a1581c36284b53db4f693d629996054f6ca5a29393d9877c0da81461db3008821875cdb237b61d31fe829e42661b73938e5233b876686d8915873c35a74561cb0d683a5871c84229161c3070a0c986fcb0e751a0aa26d61bb3ea8fdd86dcffa3c483a986ccee675f8fea853e14e0e861af2e68d9986acc0a20661a7322898222661a30be834d867c83a24a619b0d6838d865c8a63ea6193022881d863ca420d1618b07083a9861c83281761832a6a17f3218e09079c1e607a804585ecefe2d16177041833d85ccdc639348b3041834d002c8b20024893322898a22484d60248c13304882985bc112759616b2588b4575dc68e) (ReplayFast.packedGroup 6 0x5e5982a04f8e695d4c48a5f798065eb8c9203dd7ae606849a5d080b203d88825e597520839889601c02216685b61648d4609281a15fcc75e89557ef4b38e5e4ad57cb2b68ad663057af606849e62444832e7848201157a701c80ba04584860659f9d5e7cd2a5e285ca5e6cc36121578b02e80b2172578713ba2095dfd836606848e5fe4f3b2f68f395ddcc3602e84855dccc9e138575b53594da39794cd5d4cb3a2cc974f8ad939d5d1cb3a2cc973b5a4968a397969556cc2361f755ab56c95aa5d355b312c989156ac4b25d055a701d811d566c6ee1d3532f5718e5e56f508f74b8e41000c75e000816e423858610b840a1648ce24cb556f0e09459423c002142863213b959a569842e56a85a616685aa42397f25e2981255b984d56ad8422cd8b3e601a3d63c68f5677885da5e681f608481f202c9745423c5a616685aa42395aa17797ee3d68f1e8f5508f60397a68f5908e77855ab1778f5a3c78e768f5957e5e155a713c95a5473c0aa47355a7104932f2ce8b3256f932e572559f2b08a1219c8676276559b1d9958f1d787cd561c1f60fd556f8f59dfa55f54eb16685851bac0a653944232cd8b3e0518421000c50a1ba983653a863200085dd306cf263a18cd9273cca2138442308aa3dd019cc1a31440030fe850a3d68f523c79da201b841e108800201480662f08b6e2f48be62f7956e15c84e260b97ae60c89ce8ac556f55b98d953ad8361ba850a18c958653a958b77d841d53acbe65df8bd25dd8bea5dc8052019973a53a9759561c63277d842155fc0aa539557302e804555bd7525f298e263394eb2738825117ddb611754e730984614cfc242135533b2da8b7677346eb1ba97f94ccc24213146eb1ba85625d9532f39791da56e95c5473cc2676c4a2f0d68b0a0e246eb5d986ea60d472f4118efd1bac5765f7842e1ba872e4738a2e895932d4c4c78e1b84a2f4cc93122cd8a2e28482ea1dd8e5e0eb8f0a75f8ff6411933e4ce95aa5668242092822e5e7895a539958d4cfd4ea4cd933e2c188a62d189ea24354eb28b8a12090824a08b979e2538946562959e539cc8222653332cd8b3a56c9346092822e4cc95a54c4cb362cf94ea4c4824a08b9332539532f2cd932e55c824a08b956e4ccc9465e751cf10b95851cbc6ea15d857e10b840a4cc872e473957e56155bb28c8a12559d56638255872cc95bd55fc3621dc83aa3c490ce3858ada2b58a32284a25655e8dba3978e4233b8cce47695c634f95673808c5e7b251cf2ce95c93bfca4e888472f15d842e2cd8ade2b68b3a2cc8ac228491ce57095b256189561cc872e182867219d876655f89da0ba8efe56e51cf10b8b3256f857615f842e110840a2b78ada2b58a3228d98221d987761cb91ce55986da1b8861211f8bbe630cd0233358235608b362b78ada2b08a121cc860a19c867627695ae55e95b625582ea3bfca4e8888efe0eb533310b98c11bad82a5f7842e1ba82424cc9822630cb3e53c58232cd81c256b533315d857e4cc46eb60a813e15d857e1429dba07da3ba1768b763278ca23d68f5263098de39d9da276084de60886ea16d98c976ed82a04f857615f842e142933208197523279dba138533304f850a2b78ada8ee85da4038b763278ca23d693326308e761ba9d828f698c98f8c2064d063df02c81f14cfcb362cc933e4ce89464cd63db63785b660863d7017841d8f4d89260d84aa5fe46b32a68e091abc6b228186ad8f3ca922a681218f2c05274363bf04da3bd8f1c05e74363c3769882201f84d58efcca28eec5e23dd84e18edc0aa8ed5dbf1789dbe06263b73079db31789db2118463718d9b161939bd518dc63a18d9ad5076c79a07663b320c894e24363af2a383ee0d141db0f681d98eac1ee7e463a72908e4e16d8e518e8cd5e189639f01c822a8ce639b6fa864272e482721f8bf601f8825878c94a878415709c8156011639727a8a022d18efe0e94c4b36c8c4a37b5bcb6839bc21559c99687c07e2fd887e2084e6f1588e6d679d9e66fe9a5614e9c95679dbca68785366795bcb15385426f263931a7827618b638f00480320b1638b00380260b16387125849e6f0638300e801e06b637f0cd81158dec07a8ddcc061136157293a1558dcc3d20ef623f293a23d8dbc74242a422705e8225112cc0e11253174c58f018dac1fe086a36785e83a18d8c50e14685166f59cba6d09a298d7dd4a0e461533baa1518d6c2de754ca66754635700c82cd8d4cb0a0a3a01172fdcbe6c5865a6f5634f29586d58d2cc06112439b2c581820e543870e18aaa0e663472448aa32a88b458d0cdda7ba62a7322a2a58cfc08a8cec146068633705381a18ccc08e02589d584ec3fe10186b9849c1520684aaf3c28ff63c18b2e07088323f68aae2435f033c0817a2c5a1396e6ca720c85b7b3458e5a3958a1a3768ace27589da3029ee9227c17a25782210f0c93624c8a3e2bc83c90c1c08202289d5075c2fe0f183c20c1889d073df4e39640ff07381d601140f3))) (q (q (ReplayFast.packedGroup 6 0x2bb88b631ca0d1905c78a74f614385084d5904d6f258196a1903e2aa4fa4b5b25b8b59902cc8a87a64071e587cd900cf921be63ff5fc842e850e14204663fb1e287d18fdc7961f45787174978617363f31e287cd074c83a07463ef02e811d823c9da29ea08d8fac40a1a357972868a1e5e563e722981c20e8a0fe243603b1e9a0398f7dbce8b79c458f6c42e13163d71418b8611563d31fb89a22914197065819a01143432a082aa0d05a2768989b2666618f286a18d8abc97e8ab63bf105840e1b7618b0bea18a0d35ca37239ca226c9b0184edc8e72488ca72658e3042a13a63863bb02c807204763b72658b0e407517745d917a0115003458915e01148634008861466c69e1a38d5e18b5197465919a0114e2b46f91c20114b5b3468e292bcc97a2d68a16287892e2bc83b98b0cb0e8b063b3127a3b57d8c3627d85ff32c59ff18a3c2de8a363af29c9fc17a1ca527a16017294a0158dfca72875448310384818ddc0768df61572c0a1558b7c50e8b7542730c9425866ca72833499b2c2a19909ac99a09a62232cea2218dcc2f28dc540729c94058c2c3da8c250932a29fd90fecb3a424406f0fe806d8c1c2962998b0226f8ffe75fa009856ca4e2c0a15975ac2f275a579f29d979d8b5c3e28c162d31a2a2d18adc2fa8eb472b182843a10d87298acc3ee75b5d6b0f49d21376cdda3749eea33e8e55249c99e75a490b2538832242415f2be815e24962971a7868e3578d950f3c3ce0bc834e0db9f6d88fc8a68ec622326887ee2a68dc6291620b7339a2e2359cc1862ca1a1b75f9f7e7921984ecb9e2e398c23245f9f35d92a579bc79e1f55de329d8b1a2745dbb1d787dd76cc18243c5d7b37186b16c5c7ea2ec8b8e2a089d627482ba36659a738b8af9630c98a63058e31fa87ee2a58895637cc86134471b1c68af9636d8ce714853e70e58cf1438526720520f2a587ea1fb8c8a483581b2c49819632c17a66952831dca189499d282251895a49952834a0894e49758c31fa87ee0428a9622358ab25f9891628da0a690851a67e58931fc87ee887588b1fa87ee8a558832c0a35e3bf587b0d89821615c35e428584f29f89d5610ca9a26887ee37382fa29158330bc9eb960bc7420d7838d60ae0567529f8d608e23e0e9581b0a7835a79b58130a59b15601c30a1b857f310b84d55f7ca9287957bb2a69fd95ebc7821f548bb4a4927e1fe92a91cac6d211c84760dd8e261ca41d307488ba24b57a725b9d795e7cb1a275579711987a61b8577f8b5826e00382c1428ca5a428577730a8cba2ef5767371a205576c7761dc95d95d4c78278957470228c0220a53773438d022ef4e6f0538e6d4dad3761da93694cbd32e572574316d84d1417c3fe4174ee33b8860556ec0ba04555ab10485062ea8045567c01a06b559b021a375530cbfa021844d52dd8361529899403cd521814e6b1a18e012f5c3628024adf2fe84c22b6c07a1134a3312f9775284c5168ef40f730e8485000ca3228480f63828ade1028a3228480f6000848a2b68ad6563878e2f58c3616685b6121802e39a857e3339eca3804e6b2f5958e166875e61b8ade03d863228c8a125d98e0219d868a615982a56697b92f5c0022f5875e563878e2b7843e03d848a28c8e6a1598d2a5e7978a1f782367a9811d39ac0026268bd61d78ade10f840a28c8a1203d848a1f78e0236388266209ea639a988a34c824e047802e5e284f256e4e6b2cd8b3223296f65bf894e5b54bd72f598352b7c75e000848a2b740f71d7800212280f62b7e3d25df8c362b78d6702ea2561214adf60d97fa129974103dc75e000848a142863210f97f261b80f6159857e60d982a5d981362b797ae56a80ba1218c3a6288ca21389da23d485e607d81fe04597965f7833616c97ba77a98792b7d82a04d8d2a6288ca21389da23d485e607d81fe084821a5e5974262280b2108c88204740f760d80f61d784221648ac316687cd108c5621d78ac219d8ade61b8ada403985660a86ee60440f72b0868a000875e61b844210f97ba5d18e6a3598bd65eb848a15884221728c2a32487de09080f60454e6b000875e10f8ac21a28a365d197ba61b8a120d183e6359856262698822f681a204b8e6a60a4d67620989a2ce8b325d988d60e094b652e8e5e5304bd7606849a5d04ac3000875e5fc84421028ada28c8ac22848bd656789d22768d661fa82ba0ab98361f397461228ada2b5859a16d859233397a62ef8c3656a57475eb981a1269a1e5d04bd7000875e10f84425fc87ce1d998365d497462b68ade1d7900e6268c162ce87de6048bd66019725604cb3a2cc980f8b996cd601d89a1d787de3058b3a2cc8b3e2f595525cba14a3438d4675f893e1cb4bd72cc8b3e2f5954a41fce5e5534bd736e8e1662a8bd61d7800214282ea8528f063c49efe3e290ce1ad86be84e8e4217c8d521268c9a1a59742336827e0cd907e0c6913e2df575361b848a5d484865eb98aa324981a626849a2f597422208d4616f85aa) (ReplayFast.packedGroup 6 0x28804e07e80e9280dfae0a790123be83851cadbca9674723057a20d140c9f2280886911cc77e1ca860a1c886d21a3869211d84727e58d9236085022ef472b1df8729987ccc6141587b0ba9879986c93e608661717d9c11984c7921f457a72868a3a3708dca57c8c825e9896e37f87ea8398c0a47a8bbd983ce5e594660b368984e3666607199855e1c3a5ca18a80328f56603016838206165ff04c818997ec0aa11865f76ef9be61279ba197cdad61929bed6f2e5f26f2853614e9a596f2e5f2688854e6f265f3154855614f9a0d967e5f296799d61569bc9967c54696765f36f399ea1509bfd76fc13215288d676f65ef6d984aa6e24c3f30fa1c597acdba1af65e74dd8d3d978c28e42965df0bc83d275865db2c98b0686565d726789a636865d327d89024074af30778af20f78aca2b4892e28f83b9973cab20ec43af41183ad972c016004870e15785062e98629194db1a6c986526b565c70a7874a668636f0d7a36d970c98e82741cb072836a0f365bf371a1818efc2928b26247891869531ec2924294c670be8dce8ef4aab31e8c667ba43af0eb83aa27c8aa995dcfea75fa5758d1c66e36849eb3c2a3463fd89ea24561470709d7e3fa9f2a1d98e5a33ba1452bcc3de2bc4c4b29a8c497eac79e7ea62c3294a2c18eec22a8ee486f29b886d1cac40a1ca629b2a4a2992abc9522ab60df294a0dd7b5ca5a7b561d3294a1d181fca5a81f5e832509e8184dcdc691d528384d8e592a8c7720d881c225592828e58aa196bca5e25981c296b65bb3409ec996dc67696ccd5e3685f272859f251cbc95696a872d945c1c2945891196bc8322a84e0731b8e0596ac9567ca65a70a5a155968cd1685c659f15299dd966cdca38265972fe808e1155a932ff8da1663d98e0849a915e5cdce32197963816053039a051826cc6e37f5f2b3fa9d7e07089730eb83aa280a09911fc7a611f9f29074c972074658b31ca589964c086932658f2989fc9962cc622ef624b268a249961c94e58065830cd84d1891e2461a35d4f753811d8fac4168fa657f322888995ece5e50e447f11f85d195dc1c2851e14628089152a8cf0a75f8ff64118aa224365732558b062d1904675f8fea853616b2c1a1692aacaaa2d1656f59aa56b3778796396614f22981c2853656703782218d1cf0a75f8ff6411a345958c8ea407655f4dc89565ae621f25fa21d956c24a353655720e9081954c74a0e6654f0d6a06d74bdd2e0ec654b1ce8999951c5f21b06167286a16526fc29226f5fef0b69fed094c16e0946543006803e0b0653f1d1a4ed278c9da2788a7a769653b2e2862994dc0d221a503f1559b713cdd03e3cd653326a8af994bc08e1115f0717c9f05094c25209881b624f890d1d6c60a1d6652b0d6828e8b2652712686e9420c1e23469081414cfd2414652320c894221940c30308485947cc022ff89d1946c0820b165173fe8f120e865137b69fc9943c16e0348261942c7961f6484b2129015941ccd262885321529c39940c2da74e83a180be02e1be64ff262888d93ec2da0ba93f593dd4ca52b87fa52f64975a8a4965ab64f34e4937a1fe938593bcb16060839193ac0ee0658259939c5f21a64b732f48429181c6062dc8429938c3624a064df3baa31705d83911d6c7a61d6a31526dc7fa26da185936c30606864d72d48d1225d8aca2b3892a28e8e4d861c9428615d872619d85784c9d678489d9928c7f6928648f2628d4d86cc1c2229a1b20e449b792389b5934c7fa26dca562c389b5933c87613464bb07088a692e64cb1589e2d931cc0220664c3346897624c64bf25da075929cd1a24c4823769a4a620864bb0eba0fe92b64b733288bd92cc94a75164ab034a4a992bc94a24361c325788a68705e0329d9e0192aca8620e896a22364a7300858980ec46680e64a309f979d927ca760c19e69926cc022fb8889925c7fa5af4b6311984c52d4cd1225d8b622d48b55924cb2e22981c2252a3e60e889f64078f01310d05e0298c417b4c2da7b4a06e18e9f05923cff6402605f2298fea3ea89f6817648b2e48bb636664870398325920c08690a61af2e0a1ad193dcd61939bed18dc6366f69cae1909b1991fcc3e12159a72ec8baa1fc99a591ec59a13264771e7a29d8bbc6e21b48dd618a4c13042a2ed025c09630464733f6902991bc08e114646b04384d11c0c4021018701919c42e1a763938e48691918c27618a5e6b29d9e0279a979d917c87a7568821916ccb614164571028412161645310b8585913c42e165608321da081912cc0611464472868a1e1b64d5b3568e2d4dacb862e98d994d6d36a1dc87764d6644302c8115822c796822643f2e18ba636543031b486e20c086298e6c2da84b46cf8e69b211b2c6ce1b28a4590ecdde396643711985c190ccbfe30089e18a9ca7a8a94893043889190bcc06115642b30384513abcd123ab64273c19efe8eb628b8a2a3ad908cd1a0788931907cb3620e8925906c95e20ca3e5834cc467954eaf0fe8eae)) (q (ReplayFast.packedGroup 6 0x37a88525559cda32295f137bcd6a3648d8237b8cfa801671b7b69f3d22cc3e622c671736382c19c4c02e01083128f4670f29f8e099c2cdc62a48aaa382670770884aa70267030e8904627c8b45942c3e69425cb717d9cb5884cdc62dea2123945d5b3719d5a1ac6207371a2059bfc7fa7a0481f024881d0fac3ea97066fb4f7947657a95e269e95d59bde13e7d18b1a36963bf0d68a5a8ef66b31dd8dba0b78e1617da6b19bcca668a366ef2999fc30b79fc1846c7a27ea812a2bda1199bacf0e85266e700e80420dfa249867c96e8675e8703982927a166e3258a1dd9b7c2de2999fc27bf904e0db95f99b6c0da80455d30a395d19b5cb0a0a3835e1d0a0119b4c0da940c36294066cf2c48c799b2cb1686c55d30a495d19b1c9765805f6b17d9f699b0c93e35266b30d8a6b1926e49a35366bf0d6a2c99aec9ee7d94b532d48d122b3a1719adcb062d166b37b49f659abe0569aac93e35166a72fda1299a8c01618a669f1a187619a6c24606a5b5f6d7851a6d9480b01a8809876c022067500f099900d41bcc1e41b407f01fa1d96e3cba636854bb4da8ce94e0d38205d817e52e5b8b6e38dea6e25b3b06093854e0d382060930566ddb3a66d850e66c5b3b14e85166ce668f9a1a68e66f6697142a6933018ce99a3db661459b5d9a2cba633a49c377686829a08da298289c28cc668714281a99a0c6828b3509f079909d99fdd9227763fb0fba3f999ec3ee1f649733fb8f0225c61e72a48dce879666f99ba2c1094c832229825275166771e787d90ecc2ea36e87760ec6023320a02199cc29226e666f3ff8fea861666b0fc9d718c4cb1226f50c30a390c20e161e334992838c492813adc17a2bc8eb687866671d787c9998c072046a65f00881a1996cb120a4838992ccb1605ea4b1864cdc684241cb2a681c96e7c3ea3dc59cb21187fa25799ca8649b9d977cdfe7f78c469775fe71759fe586cc35a05e894a86c66572bc8ee58fec7528fe62071e78a9a881620f1529971816c35a816489b2a48899706dbde706848e71d5d83303a20d45fc41610386d1419cc26328917d2ddcf327689d822dd906541bd06e118664f2568efd991cdce2a6a0023808bf296c42a70bb82a67ae65df863a16609f80d27a165cf1df87c995ec1fa0c764ff8b795092abcdb20ba876a29a81c20d883b32ab83b18cbc5f68cb5f9f7e792c58b7d54e35d9545645d9ba07e9915767dd9e06350db0bd90d96d6db5a6cf62bf14c9ba96d6db5a14899b97a6d39e8af9391247c40e10485c922fccbe24788bd7a2cdce86047ab1ea9e99753cdce7905d3305e9e812b1dd320be9eba01d8dce2a38b329709d728609e8a2b19d4d779e1862978b067795d3b74ea2e28b79c3d74edbc26ff851a6ec5317296835a0a7a2c9195e1ce05d9315194c0da2969d3a2f5464f1948656193633f33fa19d862c6b22fc97b97f4cb127f4616334c9d59853c70e18a501b20c8a724068e8a3e360f337386d9821deae74c80760b35fc7373877e0be86da2a69f228008bf28a143c71e787cd055c7a20f482f28dc81560f15f4399183c5779e1622d15d872cb8ff23fe8fda3c4a5cd758c59219f858d421ca8a4215d5b7978e1a85c5b5316f8d4939fce7e3d25ab32c69d5a79a58e32fb8dfd3efc7e63ef52af1778f5a39d957d48ec7821414ee377990652decdc63964b6f2db8b7a3b884293dcca8e2d946073d08f1e3dc8605455c87e455414b067814a0ee52330088012047520b6da848e6d551bb95e943546cc02200481153acdc8e6fc848e70946033548601071c13e78381c63ac8f49463c01213b844d45fc46200184e1459e33e8e7888d457caf60f251572fd8c91261c9868214f8f29b9f410dbcb06258a069077c1de25f836d0f3cd1a351436b0bc834e0f3823a0da83b9304c3ee7de4ba383ca2c12bccfea75f835a853497b25e8af128fcbf237c8d99224c8b624e482b09c837d0d0c3e61f6419706583e60428342224833d065c82a0f998e228f82ee0bd81963044a3f0f99f7520ac3420f98b92006882a0428a967588a3e93f43430f9810a0d084161038c127f1816e06d91b2758833e977a18a0b5827e0ae8ba2455917e1d591be82d915e3e39165455d18e82d915545fcbb61028b921058d9a6d44ba32ed8bae1028ba22e4841648e920a46e917e0d682ea2c283a282d8f0209f8eea6ac873a0e451b30f99fc606d810a0d09d864ab840e105833e977a18a0ae91b248c92063e3a64a49443436308341458d16a458876a45243430f9810a0d0a64e06582f67dd66532c596fd82dc35a82d8a2d8d9c35a2988b0a8d9664f0f98c11992c7561f75fb70f99fb597be5ee6d15ef3912859211141577bc8a1a05566472a681570d3834602c8076055664301ea63f2fe845198ec3d21f6663785d810677684c598ce60e595662f26a899e0b3662b397965d989c3d27db662335786217dbc7921f6436f0bc836e0ee825e0da9f6d967c3620ba876a0ec646f34685cd883c68a91b5bcb) (ReplayFast.packedGroup 6 0x478d5fa4789615226c88a2268c0a89351e31978b521978a8a3718e0a424960258397a657c894247a9e4635f91e64789e5d47ac65e2a28dc63828c8655590922fc8b32975844a47b91ea5f2df0e3718e0a7baa162707a3a630fddd230f57a71978a8a3719ea1583d60219790922a28dc63828c4635a8b162188c8257c486329487fa250883221850a30d690a157ac04200782c279a409381d9e02778809282055e317d95a79859bd61239c6d4f6c35a2669e4a0e94a2f7529ff118ec35a05e8dba87382ea1dd8f023c18eea3e28a2e7fc863a1ad4f9736e8e167ff8f9639043530d487354c4de0a1b7465f197960d383c4fe1724ccf1e087d931edba21909c111afc78e1f6465f1af865e8908a9a5858c7a5e995f27c3931233386b28008a42578848602e8e0d333dc7a4c48a9a7c395f247a91ee33395e21218a320bd8e0f0d383e651d934e2c28e0d333cd3234d8c6e2a69f0e0be8dce7c8878e11e86da1f38d5e19b8bbe9758762389870e17397ca333892230f531371e95f24f6934e56994762c28e0e57882fa3739311569d5f271e93da4d3893e2a69f0e47a91ee1f6876657a9fde37f8a3a370a18e8598c6e34c8bbe56980b222496020eba03653f55eb1f687661f7955657c80e224f9f0680d94fe97b8c4657e8b0641e90464139d7e3eb9476140a1c90ebc1c296ba5aa0eb53db24f95560f987de1f695fa4f69f0657a53db7f7a5de863960a0ae93d957ac97e58083e61f691ee47a8a9a0da94fe1f78a5e97b8c4634c87661ce83e624f878257a8e160d8a69e0cf80d208e9fe21728fc6136a40171eca9a7c395f25559c7a4d383e679f87de1f69d1a7a59f067075f0f3728c5e3825e970f9878e7a55f071a084497a5c48616c80ee0975e7f57c895a57e5d1b1f791ea47b8a9a7f78dfe7c89fa228e8dc2863a16631b8bbe7768a32839a5867075c7b57c95562a689660389c7a37f9f2274695567078a326555c7b47a91ee71e86b2759cdca370881171ed55657c80e225981f647a91ee31b8df274699567078a3211e82fa1e3811e1b687ce0058d5e19ba14e51d93762c285ce41e81b657e905a3b0889d707dc7a707848e6f85d1b2b799555e9d1ea47b86be8909ea63208dca3708dfe20486be8908c8237f865e7a98a425859eaa57888465e9960224f898a4d395fa7469eba8b48c7a97b9555746cb060f4947653f835a0ba87768e5a3e531ec6be890865e860a1163218c7a57c865e1afa2422a6a18229088b24d3a11637395e258595fa2c18e0e7ae87de1f686864f6c7821d84e0f0f4907a51d94fe4f6904531eca4274681123839d65204cd4e87c8d49197c6be58393de890865e58595d620495e231e94fe80d82de36983da36394764d38dfe2c28c823ed95f131ec8125788dba0b791ea1dd8c7a1f78da63638dfe845947631ba1ce7c19fb931ec7761ce875251d95ea2c2835a873a6ce4298e163c0960a09f9f5e29f8d8e27786f68459d9293948132998dce7aa9e4257c960a3698b022049e7e53f8c7a7a55e7f03480e6555a116321a0b21f748133739e4236987920c2a61279f88117a5c2da81f831e35a8ed27c89d7e7a5960657a4f7b7b6831d197c6be58586be58393de890a30255586322999f0e3178c6e32095f2039865e57882de51da6fa8338b0a1e08ed23ed9d7e4d3a1ce73894fd197d55657c80e647a91ee373878e1f687ce3698f2a35a8d7a2ef873a47a91ee18c94761d8828e8d48e2613e831a0d587363b585f23de865d7c3d3de37f863251d828e7c38a7e3828dce7fa95e17c3cda67c363034f78a668458c8635a94767fa95e23738e0a29f960a369a36e1f6877e57a5feb47a91ee35a82de9bc9fea7bf960a4138a7e35e8d868158e0a24f8dca353a1ee35262333de8ed5841d94664d848e64b60371e687d9204cdce1e48f2a2045e937a485cd801c7921f35f0f0b29abd738c3da1f65b8b01da1054bcc7729784f7f0f987dd37bc3e64bc485335d8f7d1afd60e21486bd31ec29251d485326b9b8a369885284694fd214cc7a4d3a2a221495e131ec9ae6e28da64f78b0237b87de1d987a21ce94fe31e94756e2e2a257891ea47b815653f88524d398730f9a675214c8520ba876a0d8a2326084def1f68342369481336987d91afe2a258394762c2960a47a91ee57886be53f87a20558dee4f79e460b7961204a8a1a3768d9261c9b8a0f6934e3ed95f220489d2736cace7ea58732fd8c7627495568c0a6de0f6934d37bd5d657894762c291ea47b81564f78a669bc9efe8d6904e57aa10a7c383da61c934d1afe67651d960e57882ea2c2960a47a91ee1af8dee79182ba5848a620f9934e61c904675fa1ca1d99b7961ce2322d14def58295e21af8a8247a91ee575a0365849ac221446bf1af885388e95e91afd60e4f78a6651d82ea2c2960a47a91ee2c8876a8528f023c19d7e3ba90227bf8f8a4119f8e81595d624f9e465848db26e6a19a1ad86be09f8dee21485f21f18695214d87271d9ce23f6849a)))) (q (q (q (ReplayFast.packedGroup 6 0x774d296774928d79fc8a60d88b262c3a3b674c8f02581910179ac8a60d88b2644c90de451a3b63c0a4e1774d142797804200e839e1b9837e22983622cc89a27749d1a6698afe74c90fd774c2da0d8839e2a28b323719dd29c48ace95a8b5633b893e94590fd797c3f29705dd32a28b32371a08a9c45d330b6a491748dd720fc90fd747c3f243c5d1b38592cd622d296253893e62292753f4d22e43a906a48a4edf007804200e802e4009176438917245b82de2968f8e03787fa3b78fd29485c7b2609889710d28e704c9469ad5bef2629889243c0de2435b9f1fa801e010979e9c59de169bc35a7b79fc965fcdce65f5a3b29f8dce8f45a0329f8d8e27752db36392d93f5c3ee00780428ad8fd60b359ab1d7a44d4b6ca824b6599b72f9b261909bed65fcb322a2a3d163fc4c299058ef0f69f6d63ac3ee1f756133738b3e0c2a3d1583c35a7c0a1c9582ca5e7c55603580853a1489c41580da121439a0157ec7468c555f31d7865d57bcb0a60a55e79448385478c2da47855df06081764e255db09281a9575d5d637a9c7e6f9853a68f55d77219bee14e9a4941ccce641c4ebb3ae8225574c08e19f8445573cc0e96d54ff15786661c3a3d553ec5a61f3547707f98ed51bda0a676850e67e490f20c87fa229a5227fd890d41ac35e29b87fa05e82924264ff71a0a4293a0c41a1759bbd282cb26094c94220c89962c387fa3a090162828fe23f18ff609443ff0ff8c2641a546764c849a6e954633218d4d50fc5f21c953df37390ad4edc796377a70a394534f0b79d1d186cdd618686d94b6c2ba27750af2a2a17d3adc94a3ad4ffb3f788e13fbc2f27484fd71d4a5cd219c9762d9465f219865e57ca6f62acc3ee84f486719788662ac8fd60c5960292f8da53f5cab219783ee4f74ab351d8ab257e865e75b88464f78fd64ed881e07d817a3f2c1aa6714ab357e865e51d88665809d6e25d8ab24d3897a1f687de1d9873a53fa6ce5824ab307d81aa2579ff9219c8322ac8a6a4b68fee518895203788663f18fca75f8fea3f890ae3fea03650fa4b253e4ffb3fe865d094e5220348251518cfee19794764d383f275b95fa58289422c588a620c829299ba01682b8cee8344fef3fb93de4edc65e0fb8f72263934d4e9c98e6e74fef57e8fee09f93a64b68ab229a865e30483ee2bf833e51d80d274c53a707d95fa06a88a64b688322ac8a6a19793a62c5817a92c9e823f780d23faa1c292b8ffa08199153fbc65e3fb946275b94660f893b5519e2b2197546357e92da2ac8a6a518865e3048afe51d960a26ea0aa92c546325495fa4b688322ac8a6a4f593a6805817a37aa1bd3fbd2da51895fa8708fee3f88c5a92ca2c251c54631978b1a25492da57ea1c23048fee83e93a54b6c65e1fd8fd675b8b1a81d979e24f827e57e83f23048ffa51893a668e92d9518c65e3f59d6e2ac8ffa0fc87f65e7827e81d893e29a94224d34ffb0f894fd3f5d60a1fe95f926fc2922c48a6a3f59fe237a831a79d89bd3f5cfd63a28319302cb1229ba09699c4ba363fa0c669b4ab32ac961219783de2e88ffa197a09e24f9d6e22695fa51d95f24d3960a65f93de977817a3024ffb19783de2e883d64f743df0f7a5c12e8cffa197889a57e947657c934e58280de0a48ba13fec65e0f89d6d302cd6a1fe8a5286f4b530c28dce81e4ab358494fe2ac95f90ecc1c20ec4ab32ac865e2d48c0a3fe83ea4d34ffb369a5c24b64c0b2d4865e0c58da6970934d2d4c65e5839d6d024cd8e0248dfd2accb522ca865e3fe82da30294622c6a07624f946e0709f465198a6e20ca4ba8f9a0d638e8ab23f6546f197a07625d946d518cc0a3fe82da0c5865e36994728279462296893e51b81c2260946603788321fea10d302cffa0c5865e302893e81d8da68274c0b2d48ffa0b689f605e835a5758f023b5960687383a28728b521d982da0c5865e302827e58595ce36982ca1f487521a1a27e57655cf197a0762c69f4625d95ed302c1f606a83161978a8a573999666a8b4e369979e7808c0a91798ea0819999573c65e2a2828e574a0767808d8e25d95cd574c2920c5865e36995d257995de7df8b5d575c17a3ba9ff27e2a65a1ce827e0a3865e58295d62c68d8e82349f72c5835a2ca88a6252a3e684ba51627d8f0238d901d3fec65e2268ff968ec35a9959f89226ca8a7d189823209ea62c68dfe28e88993fed5f207d865e2578ffa06a947605e960225d9a3965fc65e9b1a09d518c65e517c9768274ffb8708ffa3c48fee3ba8ff207088322d4a4e2517835a7fc83aa1cea22d517c65e2d48b2a4e994628ac9fc651c945e2658a525f2cdba0ba8fd95e9cdce85f561729b9f19583c3f24d3547b070895220c82da51ae1223e351eb0fba675207c81e831833d479c17a65f51e329b80de7c75153103840a132514f2c49f992d4d1e2479865e4248a8a3718e0a2fc8b32454914e3208b523219e5e806946a519946e555844a26989425f2402b00a803607c891d479d47a) (ReplayFast.packedGroup 6 0x39286ca2d2a6e62bf91424a382da0d88fd218a916d3f4e26686c90fd2d2d1423848b4a4a383622c988a63f4a3b63c0a2a24464b4b4778b4a79f8fd345e939249b80de3ad4b4b45c929253d92851b2c7c61d983f247486e60e78e4a501801e01082c600e837e0d88b322ec89a21fb802e3f4a4066698afe2d286ca8919f9e400a00a3c08eea316920e45b91729349175483e3127e392013f4cbb22e38d96501801e01082c600b811a1b987ea18b911a8918f067e790224008fd265890ee49b9e9e45b500344191328db91153f4c01e010803a00ba37e4008fd24894e4b00e80420df8b321fa87f226887ee00b8a765e79de22c695ea1a199a61f387960c48e4918ae41a438425318a801e0109d6e0b1a13e0e792961fa803a00b825207c811a8ae90e243790f243b93921fe91f30a49ac5094c62a84f9d6e501801e01082c60eb86e64a58bb22e3802e263825a0988d9604887da1e39b5218b84c21a68a3609491f118ac01e0109d6e0b183ae1b98bb22e3a38236587de1ce85761d7862a1f68a361d9915a445a6ce48046530b68651477de6a44a511b852911a38b90e9094cb2636c82ea4a392a60949275474c7ea00787ee00b8a863b18982045888d46dca729b451975e7a2d27784ff786ea4b13b1c7ea1fb8a86260a57d1aac7be78e830a45743eb03780da47443af1aa83ae0fa92963fd8ec6465865e1d787de1f3879a5615197255914246191930d78b0a81581761d1a35d43dd14203792753fdc3ea4ad92960fa83ae1aa895648691427a8982a4614e2f0d8a3991aac6aa84d92cd36fc7ea09f829268092a936dc7a27384a376669cbe191a5f123bd04670446ab36d8a3623b86aa0fa92967a8801e010803a00b8dbe38b879a1e3919538bc01e010803a00b9ce265e914a4658dce7aa87ce468873a253a05660a904a4648eea790838e0a491ad36fd0ea43990e21e3830a7aa8b3e0d787ce68e90ee1ce939225382927948efd36dc6aa28d88ee43f8db6242914936dc3ea4a58e162998dba1db9ea20b78b260d7988a81a904641290ba390a5d240587e20f68b7f1e697e128dc8ee0fa90f646d890b0f6a03523bc6aa0fa9ea25819d7e41192b6622a0691aad1420ebc9720eb88ee0fa86aa4a590fe7a8890a1f882ea65e92b6255a3968f9928d23bc3c684d88ee1ce86e665e83ea7a883ae1aa92962429d1a2df8a3676e87e2852a32e4864a372ec8baa38b803a010837e1fa87624b686867ae8a362c7a2492e7cc820474b7f2ec86e6746890a1ce804265e86a218b8b261f18b7e1d7921a17d86f66178f9e4098f0e229a14a4694b7f1b9801e2ea803a141819e9a0865e2add6026f19bb614599e123bdfa637f86aa2ad87c623b4ab75ee83ae24286e60108bb21a8862e2ad875e48685f672c4ab71b9803a37f83ae00b86aa07c86a22ea8b9e1418c8612185c1242c76a1db91c523bca9a007802e3218c82047834d0ebc8ee1aa83ea4a5801e010803a00b9e8a48d90ea255a5be4838972491922646587720eb48ef1aa8a9a1b9801e2ec804200b88ee25c890a0be8dce7aa9f221b6811e18a867a0d249730f4a035242d0ea4a5801e010803a00b81f2465890a1dca136491490b0709a9923bc6aa0fa9296007804200e802e1d9878e48d90ea25588ee29082f27a991960eb922523bc6aa1e390ea0fa92361d99296007804200e802e8889246385922a1ff879a46547ff2c188a62558b260d881c225ca572279901d1aac6aa0f986be490470385ea1c91aac3e61f687ea1aa870222c87fe4b692a51ffc01e2e384521ff879e48747ff1a88b9e00b84861b980422ec862e17d879e56991dd1c0c70263092751c0c3ea7a88ec64619296297894e1e687e285ea1cd1aac6aa0d791851aacec61d983ea7a886aa38587fe04280d226b83e6007804262287020b392761f78686977928d1c0ca4e26583e64a59eba86382d61ac870231188ee60c47ff0f98a9a857834e0b587021f8c01e010803a00b8e291c0d88a60846ab1aa92ce26b801e01083e60cf82ce5ee86861f746ab4a583ea3b19ea204286aa84d927d1aac9ae1c08c461d986aa0b582ea888879a47147030f9801e01086b237f87de86386860b346ab25386a22e7802e04184860348a4e26583e607d87e2007960a83b8fc636a8fea7f78d6a1f7a0de1ce8ff61ff86aa2ad8e122428cee85c9d191aacf9236f8db62c98faa1c086fa1bd88ae2df86aa3d49c0a6e8850e1794ec70fa92b523bcdba20c8b2683b8ec63f690ca40a88ee39048b32a6a18229088b17a8dea24ad58330f9833e60c810a4685ea32c2918565ec3620d791490fad28e65e83ea4a5997a0fb8c122b49dd2007804200e802e06881f238a91e746190fe07091e5774c79a8dc597b6e792a6774801e010803a00b8e2a4a59dd22a2928e7a8801e01087ea00e802e8b596127c09002462876e0f79c7a438811a45b87fa037879a65e5f038b59d1a2c389962298b260d7829240a90068b09c7a49d5ea34439e970f8a035)) (q (ReplayFast.packedGroup 6 0x275c6426dd490f0c2a2ed225c73a1f7475b1f08d2607b92810e2ca9a0f4a15d0a6c74217d876a0d882ea978a6be2a9a6b905ccb1205c829a0e243df1d4801e2ec8b8e7df860a6c58d961a4a03a1d6844d094c3de09497ee88e900102bcd7202b47e310b9d750a0c28239c42532ec8b8e0f78de60948d9a8979001094c7e21fa9de24a987ea778918640092960f782522258fd62c98996295927620c924236c82ea4058fda3ff8f067eba1ce486a3fa4b3489749d928e1fa9de200780420b187ea4a987fa22591420fc91f123bc95250848bb05d9db1223c516713425322382524ad489745090fe46192a64a3927643d894a20c87fa302488f7a591c11a2c9d21a289d5094c25249683de397a23a4b347e32a187ea00787ee00ba13e3b1898222383f20fb81150f7c3de1f888ba40088ee4b1929679c918a0d6890e71e9292225927e20ca3e67979101243c2d60ba997e49148bb40088ee4b188ba2438b1a2ec8b8e89f9f7e368490f4b1900222e8ede24388ee0fb8b1a2d39296225a22600780420b18baa2ec8b8e1d5875233a845636886263538a368458c46445915a47f91fa4809e864724edf333900136fc3f28be490f23b9c7a4b148972a287ea00787ee00b893e82783f20fb890e2228896223490f2439d1e254925d243c94a25090ed22ed2c623b929699a8c126e788ba4e491320b6917a27d928522ed2c623b8a8a2d5893e304a66a4a588ba44190e229681c245c9c7a243916d22ec8ee4b19d220d688ee4b18c122a28b5624f92964a38af205e8ee6996914118ac35a0ea43eb1dd8dba423a1cd0f7c3ea4ad83de4b182524a5801e0108a8a5848fee0f59b9e0b190de18a90ea2a296124a5801e00e9c7a0688ede80a87ea4a488ba36f98c943ad146864911d18aca8a58483d64379b9e18a910644c9c7a2c4912a449817a1fe8a5243d9e8118adb9e2a2961245a8a8a58490de00780426e782c61fa803a18a922e71e8292068922a8c6922518aca8a58490de0b78dba6e78b26007803a00b9c7a068811a18a92865cd926d18ac2de36e8b262658a5a7cf8ed218a9015437db9e43a939243790e243c82de71e9ed643b4fef0f792c6094925a2a296124a58fee490914271e9d720b79d6e4a3927645d9ed64a951772c6910645adc7a3b751130f88ccd0f7d2c60f788ef4ad83eb094925a0fa88ee439c37207648ef1f8929609492c60fa9bee49988ee6fb911249790e6492511329791124939c12411904a75f8fea3baa23e06d9176447916a0b68baa00e916287291f61d987ce173875e14151770d0878e1d992229539169444ca5e45d9c12411904a4138fea3ba8fae88f81b646887820d085ce441a22613a835a1cea4ee44451a32ea8b8e1e085ce13a8cea34f8c46321960a03991d945dca5e46b50e72c1917523bdbee49982524a58cee23b90e64699de646850e76fb90e64978a5e49991af2d087820d0a2927a8917244a91fe2d190464129d7e3ba9161439dbee49990e64a551771e083428a4912647ea06a411904a75f8eea45b91630a3a54a81650e733b9de66fb927523bd24e4928a5e8618fea23b43eb094929600e802e43f83ea07c916233b929643987e1458d1c2496928e2c18782173a29213a921a47b91861d2a1b1446d05a3b082210fad2c64a3900275a91421e1929643f89562c1a06a411904e3fa9efe0fa92428a4921a9bc9185225cc8e04547ab2a488950facb3e4a590fe2558b420078bb22e3802e58487aa7e4984229f8a9236881b6264811a5e599560fa912a88f9125443c7561f350e70eb9185400c2524964fd31d9a1c936fc28e36f921d27ac77e1f643af2c2835a25581c227aa5769c042530eb82524b14e2f0fc9d6d26fcb0a7e6425309492b626f92964618e2e4508a627108b0a0d790464129d7e3ba9f8e397921a4b38fd21ce875e197a4ee4a34fd3901924285291c20f69ec138bd0fe46189be4a58e5e2c28a622558b464119d7e450919260a8e2e4b391c2486865e2d2c7a256349bf4618b4a26f929661c8fd22c28a626308ff639791c649f9246852894e85e4ff70f986bd3f4c9be392c2f28c24b4b09492b526fc2524ad86e64a590fe25c8b4a39289be8a89161392cb4a2558a622c28b464118e4a470876a8518dde4904e4b39792cd2d2c95629891862c28b464119f2a47049bf39791891b2c7a28dc462b20c9275094c01e00e82520fb8f7226381a24a38c122b483ee4a5803a00b9dd207c91e647042534a5801e01082520fca2fa2639d6e0b191424a392a649d87ea25087fa6cc8292461425309492962c991d218a9106443912a44990de0d78b168b583e2229914675b8e1644c89961fe8ff518ad1d2007803a06882521b9929618a86ca0f8914a43991a241a8e4a46b46cb007802e04687ea010803a75b82c61b2916e45d90e21fe80de64846cb1b293927a3926d1b2c7ea0a49ac666587fa05e90ed18ad172469925e43c83e2037895275b89be4a142532cc83ae1b992960e782520fc91d2) (ReplayFast.packedGroup 6 0x10ac3fe5ed80d6609899e1ce85420e0842a16b97921f281fe37b8da510ac41226989a211093750ffc0d616a98250a8c9a62688c2a2fe8bbd061c55e197416b035982633084120a8816a1a685a206184e60ff91fd05ac70e05a43ff26989a22ff93750a8c0d66098cc2104869e1688186139853a15097fd061c9a6268a20105ac9a626a8a2628a862e16885aa1b840d705b82a206180d6136842a05a42a306183fe0a880d5139c4ca12595550a8c66614584da0a8442b34b8591061c3fe14584da05b8186199842a48b44df017805a5ea442b0ff818619980d618c97b601698861059246623842a12a97f510ac21a14597f678a8b71061d7b614584da05b860662183fe03581860e09869061c136016821a14581863a98f6205b865e105924632a84da26989a216184422ef8c3a62385ee12798150ffc3fe61442a305b8d2e48b40d70ff842a035866661440d70ff985210a80d614581361368632267867605a842e10f986a5ed989e60598a62738f423d28e763a9a526980973e08682a213744e362989b261f442b03586325fd8516017842a3c584e2107442b145813676889ce62740d75ed83fe1399852035986a19b98a5035c3fe1399852136899e10a86c619998b6035809662b46c7016851604d863262789ce3d08f1e1b197f510ac05a614851604d863261a86666278bca2738f423c7842a5fd46c72f98429139c3fe18c97b613986e61d344e70e0863277a805a1458136139986661889ce3d28ea677b85b25e344e718c9dea26989aa18b86c661d43ff0ff86ee13997b5181c59219744e718c874d138c48e60544df025987d0ffc3fe1bc987661a87c65f64403110865d0ffc51604d84025fd97b661a86820ff98a5100c51604d8632017840209997b5100cb6e18184e50ffd00e39e8f46137418f26783fd035cbfa035818e05b982614584027588f39100c99e113808e5ed83ff4929895063d82610b816b145865d035d826145816a04d840a49180d612284ba5cf989e1c79815035c40a4919826145816a2f887e604d8bfa10089a626880d65ed989e023867232889ce1138c1661440d714580621f981362678a2a283827e26c834a063866615e93d655584025cf985262780d60998e7e273418f145813661a973e62782122739daa980416b609813618c840a01e8ade130850a4a19292491816a138818e23383fe0a8c9b2018982604d83821cc8fc22028846203a6023a88e9a3b29da20a889ce0c598d681297e9203c1f65e2811d1ccc1363aa8ece3d39dee0a889ce5fa97a20c5925d063c06204d880e3ec8fc27688eaa273818e0e098c5138c06260e83821389d9e20344e3233873105ad2922f887e613888ce05a473334d984505ac16a1cc43ff34d98b105acade142807a102816a19c8d365f0416b609813605b8aea2b889a226a8a2628a83fe02e8a3201186da16c81690ffc9ce3d38ca20ff8d5261443ff0ff8d366074733102924634d98d5138c40a4a492462b7928614284c201e8be26098136418873201881365f397b232884e23d08f4a7668ea6201818a21181f607f811e02c97811ccc40a4a492462b7928614284c22f8806260981362ba8ae619c87325ab86ee6198ca21388f423d29d9a3a98806062884607d81260cd97d5418c40a491850a2f887e610089a626897be6318672328985a1388c173548f424188c1641c52934a18ade05b85914a1cade19f857a2b7850a6098f3b04d92924a18f3a5f1529323598954a1c80e3ec9da25dc989549bc99e02552670a493f9497c236910524f307a5f9491cc2a491524b26c88d657d524726989a22fba1ed48dc582576522f163865d48acf3633d52271449a5914cd22614c99f614b9a0d14cc55a14c9c3d489da22711852a726522394198a21459c51483e5067205203480853a15285166ee520348099ea1439a05480c51a14f99d147fc53a152980947edda676089d147dcd8638951f3193870628d51ef2949f59423c06e4239cf11c7cca21c74fa332881361c7c6ea3e884e11c6c71e1c651e709d82c5477da2668551d351b91d26ef85166eb51d314e852270e51cb66d9b5927fc9fe97451c729c9fc946bca726df48632c3886123bca6e23b4f971db8f95469cb069b851a3296a671462ca766ac517b371a18904fc51a04f517745a94fd403c64a4035173296a31145bc8b68cf480b2f8880945ac6669724a3f3558a3d456cb0a994514715f9599059c16692d51336248251247d8aa094447f247847d44ac91e5e151272c9a05d447c94a8f951172c6a49d441c67e02382c1440de4a7fc50f71e38a312e6cb822e68dca31aa70e36847032c2870143cc2ea4f650ef01ca11d43ac1b61369f09438c72a165865d437df0699f508f2f79d0d04fc13e5dc500314f854a66c4fef126a1053f5dbea15299d93b7cede64d9c0a12c9c213b7cede126849e6564edf65184a271f44973b7849697d4edf9c19ba1125c48e1259c7d3b1c6a66f54d9b32d9e21302cb866e34aa72f7a3c9))) (q (q (ReplayFast.packedGroup 6 0x4138a1a947a6ad244ca660a38e221d987969af867754a84df8d695190edc3be04a838e0a38d1638883b65b1954a0a6a56a5a243b70ef812a0e3828e3458e22384a56a24483f20ed874254a93720d682da13787662de89264718ed275f83a284b81b64a087e5137c2da19d43b72448d1695a83be04a838e0a384de2de87c60ed9b19137c3f295a828e3888e122498a721e789860d682da7f28ed275f83a206d92821f9a12e1379371261ca72388952a54693260d7a28e3b58eea7fc9539249c28e5b3954e0a69691244cd160ef838e04a8ace75c9d6e2d782ca3678a1a2928e5a1d9828e9afa2de6c943bf0e3a2d604a8d160ef87a224449177fc96fd244ce225b18b7a5ca828e95a968a46b8ed63ba915a7e343bf3888b0a2448eea7e383be4139efe9bca56d0efc7a23888af62bba05624f8e5a2908a3a0ef892a0f6a55d244ced6412a6f2815893e2bd8aee1e8a56a3968a4228e83be24a83da5a089564d9438f345812a24493c28b594322c2a2a24fd838e412a2d650c87a22de94362988af62bb8b4624f8e5a2908a3a0ef892a0f6941a25592e50e3ce224fe89124f087a22de9436214942a8b594322c2835e1d08e1a2b38eea0e3827e7848a1a396491338893fa384a56a4fd842b1da842a7cc48af2bd8ace29f8f2a3828c2a42c47335b1954a5ca87325a248372988a4e5c847e75ae97125a095421ccc7427d8467758396ad137c29a4d943fb34997090f2d17e48f412b3888af63848b3a58a921251f921a485835e1e784de542a3728b593ea5948b0a19d935604a8dde0c283ca06d873233b87e658c93b659683fa591895681590464128fea4498eea3168916244882e20d88ae249964e05c91724688d6e35c8fbd0fed47e1e784de542867604a8af68dc93ea8b596524d5830a0f287e658c8aee0fe47e706d80de1d3905a3b0889e58f473395a812b4d58af68dc93ea8b596523868ace588812a2de87327bf904e0db963d1ccd65a8bc91ae84c873258c412b391812919dcaf613781da54244df1e7947e388962a2bb867658c87e626193ea0b68a6e13796221da89a2594870225396468878d1228e8e59268c3f21f6498761c87e719d963251f8e2258a8ace4d587e630496521d389664119d7e8529622377a21a8519645203c01604747e70e7879e1f9880b0fd87d91f9c67658c93ea4d582da93596462548832070946919dce2258a947e0d78e122b386762a18986304963e2d593564fa8b1674c896a59147cb0f982fa7dd473309f964e29e9e1119dce2258a86761daa2a2588467759483c651f8b0a1e792164868e1a2b3873a1cc93560d093ea0b68a669b390a61c0964e09f893e29e9e122de8aaa19d4733388962a0d78ae61cc8bd6852862a0e993ea58881c20b58a96377a03e591474f2c290791cccf023ba86f37fc963d02ac0aa41b46072fc8e090edcdc63868e1e2b98ace2ce82ca9508a7e1818f2a3618bbe3828c2e88483b65df46c77af81cd19dce1a2b38cfa90c8d4d18bca827844607010801e1fa82c261346030bc83d60ef45bb161855f8b6865d139c58a74e865d138c4320688585137cdde8a7444316ea43910ae6ea3e7441f65284a272543ff2a69f2104ccc3e1b840d717d9cad016c632016813203584de56283fd101c87a83143ff03597f504cc0d614e97f5035c05a04c80d65ed956e61a416b15298bd04cc42e03583fe61a40d7035982604c98961579dc904cc99e025854a1a080d6609855e5ed987e26788d613895f5016c0d66098406016826604c848e5fd405b04c848e5fd840604c849e126816a035982610489a226a841e5ed989e625973e623805a0e0807a2b7926e61f8bda063908a13b8ea60119dee02c9791107c132127849a03598265cf986a1578ade623440715298961428132126848e12297f68de973d099c566197413304c9815063cc9a785413305a80d6609863226797b6016818e099859e30d840647f97f6129973e2099896415841e3c897a26348ea604c81fe2358189107c99e20986322f790563268f263a18cde235987d101c41226989a210742670638265100d7fe12a98b5099d7f612a988d063c26610080d6609842a13997b6122986a1579d92629989661f854a06344031a09869099c0d6609842a5ed848a10482661008c0e46384065cf44030e0854210489a626884022ef918e101975613c8441101c9a226a807a55c426713986020e0854201686766148406099859e49b979261f81320289dee1f99d8d180c99e49b987e62584e223596f9139c41226989a232d8c062ef442b30d842a12c988d10ac42a5cf44432679d9251c89b25d2442b12280d66098b8201e844e26889aa10480ba13b8045107ccb67f3416b05a80d616b98250ffc54219742a3127924d05ac2a2137863205a83fe14297f65e4848e07f9e2a10743ff0359826168981505ac16a0a8c0d6609841233082a218c89a65ed988e0ff987610a986a981868216b85a261498a65e4981609986a6127924e3db8601) (ReplayFast.packedGroup 6 0x7b4a5e1567c9664644e2305d874a0e44a7b4168ec229e47233888721566c78e99e48ef32188ad1edc28e23b47230dc8b3e1eda10a1c89d3d562df3a8949b9947eca8a806468b47e9da61a255870598af947ee33247ea42a27840f36d080f2095807a7bc40f31029b4203c825555cc48e705556f021a63d555c0e69b547b3097807209643c31ec8d1a0f04c7b31e9ae553fc95a57b54b76bf9c861929c6d51cca5e1c0546f0f9a17551ac24a6d2524f777924d50bc00e00881ad3a5c0a63078e95509c2421f7524b1fc9249508d94271a94079499c054f5d8fa697a52667c53b749185c54ddc7ee1fc892a094455309287dd14bdd3a154852e14485466ee452f6f3852e6ea455374ea2e2154a3dd14cc53219752ab4aa937668285466905377156854272052ab71c9a2e1529ccd318cd0e3188d49471c14e471529748e87cd4a4cd3e16884c94a1c5aa1f35283400865d3f4c2da45c8ffe1f39d7e3f451ef2c391ed49bca7294a451f1479bda713850e71c451f1479c3a14d9bad147c51e1449bbd497cd4630a8d4d492c7ee47f8251491cd1a094937548bc35a0b6a71a996522700d959d488cf023baa659484c95a1c0520f09585ae351453314c920e484851648952134839c661509a05483c546152851a67f520300c801606b50574159ad147fc97e24b429b0a38299418c98a7ec4e1b4188e191b7d0f61b751e7009800e0b3518f71b9bd614f9cb9075c1e60754e1b3869bbd243c466243503f6d7918e40f9b71471c07206b518f6d79b6140fc50e6d3500340f90026d3853a673503f6cf903e66e414b01c90ee0524527480852545ec5166bf516b6bc9c561929c49446e1fe3eca539440e42e42c4f233c8916a11550b3488920d429c44a3f38dfd422c7729b3427b09e837d274c07278b45272748526155a2bd149d9d614999f5418d8da6eb851a6fa505737b851a6b7500f52d900e5d746cf14f86cd406c53e690500f60d853e6264c8f0448c8e1354fd730b8c913f0c28e6b54fbf67684a663d46436ef9afe1909c6d3ecc032005819d3dde4ee7529c113dbdea60494d6f35b9a113d8c0128d54f4f0539e313d2c2fa83c4f473f59bbd3d0c54a6fa465b1969afe3cec50e6bc4f232e18b8a81985053b6c36280ba1493b3cbfa7764ecb303a1fd3a9dc76737853e6f74e9b12e8fcd39fdfa683c4e7b01e8445391c7fa256a159387c5266c24e1b6339c3937bdaf66bb853e6b34ddb0a38a725794d7308782066634d6f69a853e6784d531d5865d32fc4ea1974c439998c1530cc2da29987012cecb3a5584c17371812a39440fb0f980fa0cf4be771f84a66f94bcb440a1cd2dec3d20bc9f428184b5f2a08b5d2dcc75e0f14b6f37f9fa61a5869a31b9e1e1d78ad92d7c6961a6875e4374b3b516958253c95be55e87428d682ea10a876a4f48e164f695ca0a795b647691d675ea0325ee4aef0f9810698d84c62fe84d12bac92a24b8cee06d9d2e3904ae7188a6223589fdd2aac2923b69f3d29ec1767f94a4b0ba8701283d11a3bf49db0db82da82e49d34809bce711852268849870b291e61a447232898721249dc866ef864671b49132898cbe7be48af8459d6638247e77789f127804733755a2c11b5cbda01888051b1cbd212b9d0d1aec4a20138c4115ecc0615e9dd919dc51a081813e3dd85e118fcd92276462f5098c322938a5a50b4607103841217144ef3868e1e1b144770a3a6d90efc4761b843b7004a0e104ae2a204a438f0a58d766c941cf1819f2104ac79e073838e4eb8e22527812a386862252385f60ed83be2de8dc646091862ce88ad0edc12a073838e3888e1a188949e52385f613b93ae53583b65339ac25148b2236c82de1e78af6076930a18b8a1a29e8e5a52b8fb62a7901a34494c518bc1ce388949e1e78e1a188948e04a85f60e384ee46091862b38d168a7848237644ef4eb83bf0b2981253243b7073948e388949e04aa2d66b094510e3c79e0739186460838e2bd86ca514812a388a2a2535949e6b0948d0e3ce1a2de9d7a45e9775073caf60e386ca0e38d1604a81ce3888e122b3a56a30487324ad92b288141cf1e7812a38883b654a91c246f838e3458e1e2b38b7a55383be54688525518a8207384839478d3e2fd8bf227443bf2de954e2988e2254a835e1d08e1a2b38dde0be86da918862e1b595450edc38e345812a95a879e2de8b0a3888aee38483b63b98eea75f904a0ef8b4624f8e5a28e892a1f99c123888e1259e842a5ab43bf27c8a6287296ce1da96910edcb7a2c28e1a3888e122b383b61ce87421d2925a49596ce59a865e29882ea36c83be2d1a366411904a41381b63e08c5a40885d21739fae11684ee5af86ba18b863e0ad82aa87584823119eea3398d3d0efc93e2de8e222bb8e1239687d628e83e624a937225587e50edc35a2669fd209f862e5c896be7d896850e3c3b60ef838e345812a388891295a8675244c9120b69d522de828e3878e222b3925a49596ce9639fee7bf96be39681ce)) (q (ReplayFast.packedGroup 5 0x29c91324e48eb65c2a4d625d97265e596061dc8dae3c08f063c4960e3ba9efe433827e0a39ff257ea3ae390964e1ce865e56d8cee1f88d493add7220b688e60708eb644797c646d80d220ba1a656d51330fc9f72263a2fa2b28ace2d996e228591325c2a4d65c98dae5f051332cb88a620c89425f99faa5c9979636ba471439cdc68864d0725291252d2c35a0d7951d1c8c1e276285cd18bd4ca50a862e5be8b1e5c78b4a1e18722439939205e89620db904e4169efe3b08d065a1a6f28a4964d341d7367e49eaa06da5665b84b4b5c78a665be8b1618b8b4a5d295465a1835a3419612569964d341cd068a4876630c4b4b5c78a6618b96fa1df975e7aaa29255187ce5b8964e0d68756256828e8c8865d18bd4ca5af942a5c7862e4a98b4a5fa97912d2ca660d796fa5e38b4a5a182de341a056411904a3e08eea5f5865e1d79dba56383da1d993927ad91a65c9827e56d8dba321842e132868e116a545341d7da5be4b4b5be8b4a19797d63ba904a815893e25691328a6926a341578f1e49eaa5639ce25b8865e4e4895a46452a75c7862e4a9978e5fad6fa5939eaa57b895a5b852a75be92a65a195461da8c325f6c93e256a29a5b852a75be95467aa96e2256a05630c904a1d98eea56397d6197462f53296be18b971e4a9978d5e4d7925a152a75c7862e5be8b1650a96860b792a64e489628778fb64648e8e56d96e219780d232297f14a9d7364a9a056411904a75f8eea5ea97d61e883da999865d4a9d29e4a9895a25196e23ab970918bc62e5be971e5f697365f8c12a82257db5cd835e1e5a56a56383fa19787463dd57d70d7a53d10ec43a135428b0a286b15f3c79a2de57c75b8947a5c257c30d88e161dc8ae95efc1c220c895286d57b70a39615348c1b682f44ef13b8d2151bc78e83c41cb4a792a60724b6f0f987621f746f704a9fa9148e14a3c09f5e3ba876a0d78b0a1f79dba1ce865e3b6899a0e486f657e8522145827e17c93926cf946e1a08b6d5ecd79609f8b0a59382ce60b82fe3b987663e49f315ead686852954557ec35e57e57a30fd87dd5e5ce165c948af3218a9222b57938d6964d5e3d64e5a1a35a50a57871e382fa2a68dce83c9f221f381ce357a3455e0c12a85c577f99186d95ddc93a094575f1eb97355d5c78a0d0574b88e97355cfcc827a9828b7598dfd0a0c28a0a057375c98e5e5c84d071e88d05584e23a5c956037be8a4557ddefe9bc55eb7be9ea5579c1760e155a736e8776) (ReplayFast.packedGroup 4 0x55197265b8970a870a0fe938452347a81b90fecb4a5be8b1606e85224e483fa5e595465c9971e2cb877225887fe5c288365a197aa0ba83ea3c4870233b89e62978abe5b888a286748375e197350fec5224e48b4a5be8b165c7a136258954620da5722d183fa411a56a75f97a9148c1ba0f989a25e595465c797361af85225a1513325fa421148c42a148964d268d87206e462f0f99db906ed4ca50a862e06e91122684ffb3398c7235349a33fe81ba1e087ce18b89763468d468988bee26893925be817a06e87822c5873a1d5954633a835a13e83921738ee606d9d7e82f4ffb268939206e87825c287ce5be873a9b295453adc7568894b7f003a65d268c1ba1e089a218b4af305e8b162298af23fe489725a8b650a0c7424bc41bb5be862e06e83e250a96be84f96e2341939225780de0a089765c2a2d65e5835e5c983e22c58b7e3b988967fc4d077cd8ad20764b7f2ca83e22298d063ea8e3e2df42837fea66264941bb5be8b1618b8b422d2929a4a8942a5af95460b68eb63799e5e3999392435817a44c970a93589765c996061dc8f0a5838ebe0a3964e8a696e225780de08881be06e828144cc2da2299d32252a516384979633ba1713adc2da2c59722))))) (q (q (ReplayFast.packedGroup 3 0xa2c1ba072971e0fb8ccd09cc7820d041df10b99aa8cd8589072d6be0d781ba0fe83d25be85221ff86ca2689e620e2827e01d81ca4e4817a258909629796865b887de5ec8c821a18dfd072c1ba798838a01d8a9a7c38b422c783d20bc8b3e7dd80ee07282ce2dba62e00f804209c81de0da88420a28a4631b8dc2244907235149a31b281ba0fe85225cd48370ac80f91b2c1ba0fe83d27748ad21b247ff06e83fa1488b3e1e4917e1ff97366108b791ffc3d21e49eb21b2df7a5c745231b287a22bd8e5634482524a781550fed6be06e96fa0fe83ee84f8f7226389764e48522) (ReplayFast.packedGroup 1 0x5be82ce0da9e725a183fa4e4a25e593863a5c943fb0b396860d683e61f787da1ce87561d9865e81b9e4a93b436b072974a0a242cf7f1975d)) (ReplayFast.packedGroup 0 0xa2c28a06e81ca)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,58550957),(2,256661320673644413977103364),(10,16382927125648),(22,14524141822477),(25,12674015933009960),(27,20075359784997),(31,31862131337),(36,33479305909),(37,55675557),(42,4229353627995663),(43,1118139119817675520537),(48,15829951401615),(50,26757124263),(53,6626902088117813),(60,293895620327935014960948911242),(61,16448426692230),(62,20574184069),(63,6836920374337156),(73,13766483845257),(74,66975412),(76,1163753641891093775216278),(79,20493046666767),(82,3104116989732395657),(84,8811378329066123),(85,17549547355801),(87,4512023977606591631),(89,54105771),(90,4258834878076049933),(92,9998206727889413),(97,25412061740),(99,6561154026616150029),(101,17069453423249),(106,45162637),(108,4511425704497862283),(110,55652436),(113,2002345645007969798),(114,28502960157),(115,17144227410103),(116,27835835019),(117,3501489495608206468),(118,41759889),(119,4258025171679780996),(121,6836922119429764),(137,4902736442195976712),(148,105667),(153,31854512684),(154,14816060118673427),(156,49099409),(158,12805889144458),(160,2291069634507192857),(162,28476194333),(166,2079664646142489),(168,20217631886863),(169,17135485137555),(178,28501422229),(180,19246962976785),(191,25543392915),(192,4440069733091207334),(193,15147331820165),(198,37587527688),(202,6694386359882265),(207,21515020424),(208,49885841),(212,1182763120097559780877466),(219,24202295128593),(221,6838640511356036),(222,203625),(225,19524392069132),(226,33461973640),(227,8595173534886425),(230,5118802502559740948),(232,19657937923086),(233,19662099985430),(234,19662099985422),(235,3876957330356753),(236,1172956300338697876497),(237,24199113355),(238,11016497343630),(239,8671255282406038),(240,14321483333262),(241,130748),(242,49890870),(243,61972687),(247,8739149722774169),(250,4476813809827357),(255,33484271257),(256,4186777297999651369),(257,28509047433),(263,4185964470067024423),(264,4204719950711295108),(265,13078217174155),(266,4296555239849501),(270,15973701997192),(272,17549015993999),(273,12392635386500),(274,16860476166309),(275,15691170269828),(276,15692244011652),(277,15692245060228),(279,3592523393028135),(280,20217226874374),(284,1968079664698010981026),(285,849632958894326690321),(287,2199276666344192160910),(288,16386029105365),(289,15829951401606),(293,31182112809),(311,1681503402617730513433),(312,2115545001960929301636),(313,16243074091068),(315,17554119163042),(320,11547631627283976),(321,16105367230090),(327,25277581357),(329,16240656586797),(331,16243074091053),(332,16243074618508),(340,28100862605),(343,12942391724172),(350,31859231381),(366,25277581452),(384,15487425393817),(385,62487715),(390,16724383329942),(392,16655125670067),(393,16654588274322),(394,19662099986958),(395,24338838161),(397,12943195449397),(398,1173118358319320021521),(399,8072368540183188),(400,12254117390896),(403,16792828323893),(404,1533409364335669777),(405,600590176353983160136721),(406,5991529455049253),(407,88108),(413,3838469593898505),(418,7755433907409061),(426,34273574542),(427,21311373730854),(428,33484820633),(430,3699312110344713),(431,93856),(433,10281058110280196),(435,2179928144047046416933),(436,25549431974),(437,11407237199202829),(439,4439753142057905289),(442,20218434833929),(444,5122426493824414737),(445,130740),(448,1750498386051349014),(454,4006951489216804523),(455,2001149307240846345),(456,4294723985883093137),(457,5660817893912503325),(458,16243072505901),(459,3418735867608593),(460,19596479599124),(467,24202294082065),(470,66952863),(490,8776878598490248),(491,66942647),(492,14315164081285),(493,1425709587712193041),(498,27025814161),(504,2291601092023177007764),(505,16798213057224),(513,11406618723912196),(514,15418705653904),(515,7048439057683078),(516,4422058226711889058),(518,30657319109),(519,14595424338073),(520,7050437433054340),(521,31328406153),(522,12803069782666),(525,24333591173),(530,1951427411780842859825686),(532,4263158111562269),(536,4088545417140809),(537,30255718048),(539,1551520861901215186039304),(547,6626352329677325),(548,16386830994574),(549,15490927661728),(550,65389257),(551,4902630611648519176),(555,8775229329986210),(556,33464595089),(558,13419637127693),(559,2208392868298450875530),(571,8775780025324194),(574,185125),(578,81553),(579,3429292609877917330),(581,5123977081171227665),(583,66946705),(585,16791486097968),(586,16383207118022),(587,14321487285390),(588,16383207117966),(589,16383207115918),(590,16383071587470),(604,81561),(606,30253334161),(609,4402985264509692548),(614,9999035523676692),(621,2183831177381321289),(622,11969020535539732),(623,5119507910001701913),(624,4422057950486812837),(627,20493313791498),(628,11842739051145),(629,12253555608085),(630,1750107985870594574),(631,16796599290004),(632,16797136145044),(634,49114784),(637,2290613471667301393),(639,7516304312079519258),(640,4263158245243404),(642,756918155005587818320406),(643,1750392826890819592),(644,3908838338076685),(651,12425382807745553),(652,31320526473),(653,16791486146613),(655,33216123572),(658,1750498386057641501),(670,6361902446186609169),(680,1173118888356141088273),(681,10281332988987913),(682,1533935066317859857),(683,2182526809497419281),(684,59085465),(685,6696735056362541),(687,7786519121491432474),(688,49370791),(689,17141396750489),(694,15691170269833),(695,31317904009),(697,8773714947696281),(698,257992979207228885844251915286),(699,6661688801178257),(700,1948375227972729361),(718,2300661419267319741480),(721,24202299093072),(724,33468273311),(725,30256771280),(726,54366862),(727,4403019969728688788),(728,24606230664),(729,30255718560),(732,66939565),(733,13689750181400079),(735,37821063),(742,17144093698217),(743,4493794751793138820),(744,1959108913209084483592),(754,1172757472211851555857),(757,19662107328025),(761,15964957594121),(770,32945055924),(772,59095193),(773,34290891956),(774,20149464254508),(779,8213862748890262),(780,3418389980396057),(783,2272956331818542517910),(784,17556936678048),(786,13237654550507049),(789,24755145314344),(790,213845),(792,60661961),(793,33468270233),(798,6274247715482150),(799,33484294825),(803,17138171857049),(815,49108524),(819,95904),(821,27021411928140),(830,8988677133927586),(833,59063953),(840,19672971622937),(852,49641004),(854,17488500085946),(857,15830756707977),(859,4258094367735568908),(860,7328126363509257),(870,32945559723),(871,33350330548),(873,14591656800300),(877,66928273),(879,59085457),(886,2181856928273281548),(891,4257390681363076116),(895,65399016),(897,17144231348952),(899,16386820217995),(902,31720032301),(903,4256608639892867604),(904,5119329787104736273),(905,8847113526539938),(906,5569182390880286),(907,59091601),(912,13449173917031486),(913,6677217972756),(914,41759377),(915,34291182830),(916,34291182782),(917,34291178686),(918,34290130110),(922,8777842682063509),(923,44911245),(924,7154040715702963204),(925,203559),(926,12392635386505),(927,17143948734130),(928,11277119541777),(929,208749),(930,221977),(931,3419217028459528),(932,203529),(933,970258039749507813892),(934,16035842444965),(935,201485),(937,16243340901421),(939,17551302427810),(940,3537448199273871401),(941,95917),(942,5136923622819242504),(943,217873),(944,221969),(945,6274096696151588),(946,16860476164749),(947,16037050403477),(950,2199942180328199199),(951,31182098473),(952,1913118077396995599),(954,213789),(957,219933),(958,221981),(959,47270111824),(963,219935),(964,221983),(966,201509),(967,203557),(968,3411278005076580005),(970,33484826837),(972,199463),(973,188199),(974,5991520326142484),(975,40143968272),(976,8314788395632653),(977,16239844940324),(978,17136699139225),(979,23130352269),(984,28501420683),(986,23130348164),(987,8777836229894281),(989,896255139508607269402),(990,10033596720490504),(991,49361553),(992,211767),(993,4472477100292630),(994,215863),(995,19251257945105),(996,211771),(997,4475982331013661),(1000,2001149307240847881),(1001,199487),(1002,7444245549811274778),(1003,215881),(1004,23124058253),(1005,3419216088935441),(1006,187205),(1007,5779876015788556),(1008,5780414628117017),(1010,6907978192029708),(1011,16035842445477),(1012,6622644828650009),(1013,1173300048544921586585750),(1014,7588219999861902358),(1016,213837),(1017,217933),(1018,211791),(1019,5851894027407911),(1021,48050833),(1022,30790488749),(1024,16239850231853),(1025,215893),(1027,16247770126381),(1029,7444104811786046486),(1030,8313139128191500),(1031,7516303143849202714),(1032,215929),(1033,7732475925962986522),(1034,7570346339377648666),(1035,1750639120719555601),(1036,199535),(1037,204673),(1038,208745),(1039,16240656597037),(1040,201581),(1044,181065),(1045,4257390681363073044),(1047,39487557129),(1048,13835742294673),(1049,5378642594998538279),(1050,1533938094405071377),(1051,4229353627995654),(1052,8530935482505890),(1053,5173551107811849236),(1054,24202299085329),(1055,17063669973534),(1056,54365329),(1057,34290913505),(1058,2290823413427354137),(1059,1381111266239533025348100),(1060,34290919649),(1061,1750498381620848652),(1062,1588262417285523468),(1063,1792762621681474276484),(1064,4087236379032089),(1065,17135354073253),(1066,2092772301066222106),(1067,33484817065),(1068,31720020013),(1069,6838365632402564),(1070,211839),(1071,8599858836490885),(1072,2114708356470792),(1078,4439367835569164935),(1079,3898617360413706900),(1080,31724750988),(1081,66974415),(1082,25530488335),(1083,11839114910345),(1084,1749582217047980564),(1085,31322885769),(1088,3248655148199774253),(1089,13010166950546),(1091,49903277),(1092,59078303),(1093,15490523146381),(1094,3357023633654751373),(1095,1425851493430864913),(1097,3811454284453059009050),(1098,2198664035711895280772),(1100,54367377),(1105,31853726349),(1107,9998210889430041),(1108,60904099),(1109,8741766837915785),(1110,58767901),(1111,17274131786894),(1112,5162117008296000025),(1113,3898442266670341773),(1114,8597241712372266),(1115,31595798217),(1116,23380213643801),(1117,13012050987658),(1118,10176533637133),(1119,49901219),(1122,15490523146377),(1123,16241730282541),(1124,1750215465683399185),(1125,15490522110117),(1126,3393263744272378002),(1128,11969020128410137),(1129,3418182885061137),(1131,19257708261908),(1132,11565311006345),(1134,17488072983064),(1137,23130348169),(1138,11704364767277),(1139,2001325297820770319),(1140,22860077101),(1143,4402419562538360844),(1144,1876317633397928465),(1145,28501420679),(1146,66962073),(1147,23380213668425),(1148,8598137351514165),(1149,2319560602484690482850),(1150,8989156282296994),(1151,14252095644302),(1152,45164173),(1154,6626090876424741),(1155,8317828453439624),(1156,896255068865249950230),(1160,10103759844160012),(1161,45172365),(1162,20287171644494),(1163,5845323887116),(1164,13766481745545),(1165,16314617119373),(1166,16106038318730),(1169,32543459490),(1170,51192462),(1171,3697731702628367),(1175,61984464),(1177,6554749992712725),(1179,4261576751987225),(1184,16240925032588),(1185,62748843),(1188,16248979935908),(1189,16105635665546),(1194,31724738605),(1195,3908838472306191),(1206,17139789556377),(1212,1173027688467325008409),(1220,4440175010922441877),(1221,2994939356789273),(1227,17488091893800),(1228,5957588370137741),(1230,7504260257832),(1231,8174409970164365),(1234,435270455049298007042056),(1235,5588619562386745881),(1238,4582214040905596432),(1242,33350342324),(1245,62496963),(1248,17061789063693),(1257,59060881),(1261,8530311632211106),(1269,1390574301065611674935820),(1270,1749582213826227220),(1271,33479290537),(1281,1390112808202592697209865),(1288,1390574301208135869686314),(1289,25271016073),(1291,45161095),(1295,5662827526694398493),(1296,12528158519831),(1303,33479302816),(1304,33482186921),(1305,1736990112672209195556),(1306,3771635239927183396),(1307,33468277910),(1308,1750216430038301206),(1309,2887238926039522824),(1310,5438644695569),(1325,16791481903664),(1326,8742592419293356),(1328,16034767653517),(1337,20218434833926),(1338,6733157594122380),(1341,4474264337791513),(1342,49370767),(1343,1750110876525148697),(1365,1749969176155666969),(1369,4494256693794400930),(1371,16035841395341),(1372,6626077451768357),(1375,20218434833935),(1377,4511425704498910874),(1378,1117146988831660321812),(1379,49900205),(1382,59076249),(1383,1749969175078777361),(1386,3356741605425482884),(1388,25271017097),(1390,5922471102452356),(1395,32939009701),(1396,13011110677141),(1397,8600951756747309),(1398,28096676493),(1399,8946743038458381),(1400,3212414818382015017),(1401,9996490889242641),(1402,8777019662107810),(1403,3418389583510041),(1404,49637932),(1405,14819293834525209),(1406,9998691795745297),(1408,603152198860711980064916630),(1409,19670831480345),(1410,11547633910583816),(1411,1389292250501490705),(1413,9856644067895313),(1478,14321487285439),(1486,17488091900982),(1487,17139119785122),(1488,16455143608968),(1489,31865277069),(1491,17488091881488),(1492,31859758733),(1493,34274620049),(1494,34156429340),(1497,8989155074342050),(1500,20493045356042),(1501,16382399448718),(1503,2301058651378364265110),(1504,34290916532),(1506,31988454023),(1510,16036109831814),(1511,30254925972),(1512,15418437218448),(1513,33476931241),(1515,49378976),(1517,5046603687848586257),(1518,34290919577),(1519,2356472129819516875793),(1520,984165112332262958710294),(1522,3885330769515879362079),(1523,17137230495385),(1525,19526681647645),(1527,33484804777),(1528,66940596),(1531,34150123129),(1532,15967257449096),(1537,16930540702879),(1539,17488091903034),(1542,1071499418283345197590),(1544,1750392832935080982),(1547,9998691797842452),(1552,17140997254809),(1557,4087236386372121),(1564,66925201),(1566,1750392832942435871),(1568,1750392832666121228),(1591,33464601736),(1592,33484298981),(1594,59078809),(1595,48053905),(1599,31320001161),(1600,5639276526051854),(1605,5639138527158799),(1635,3752000702277491721),(1650,1959107502054228369932),(1657,8175715634696237),(1671,61180553),(1691,1660425014953128468),(1694,4472477100292633),(1700,16868814727348),(1710,3418735993172502),(1712,8322989976095),(1733,17072014067353),(1742,9901652058125),(1744,31856872077),(1758,8986678219326612),(1762,7049264363806857),(1766,19257700396052),(1767,17141404632728),(1778,9293627406424585),(1798,13079023746089),(1799,14315974336553),(1832,4402422312391178288),(1837,7330592214249013),(1846,130781),(1848,49888913),(1849,5174290599591316502),(1859,10280714513697284),(1860,16654588274325),(1861,19670830431770),(1865,25543124622),(1866,25028545501227),(1869,147225),(1872,54366879),(1873,5984022775561750540),(1875,33476144821),(1876,3416945662898710),(1877,174877),(1878,8989158027117721),(1879,181077),(1881,4494292636231894178),(1882,49102489),(1883,59091616),(1884,33479309472),(1887,211743),(1888,32927468181),(1889,3091958432413905595406),(1890,27295045803),(1892,26486067365),(1893,16861283575442),(1894,203589),(1896,199467),(1897,52529829),(1899,16860746438821),(1901,39607097384),(1902,47536800),(1903,1006592272299487664644),(1904,13012184418957),(1905,31869458603),(1906,31854778021),(1907,3842394256857128),(1908,41759897),(1909,31871060013),(1911,39607095312),(1912,32808217284),(1916,25028816324652),(1917,39338661928),(1918,151333),(1919,17144231334569),(1921,31328407749),(1922,32932193941),(1923,20493313791503),(1926,17143962644659),(1927,17131724417160),(1928,32945591468),(1929,31858448013),(1931,11842739051140),(1933,31871062700),(1935,33482711241),(1936,33484810933),(1937,34290903733),(1938,147229),(1939,10104245042033684),(1941,62509165),(1942,14868010840724),(1943,65389201),(1945,12004201134830612),(1947,66943136),(1948,66974395),(1949,174873),(1950,4087720777101844),(1954,33468273305),(1956,1145012002746276724425870),(1957,115359),(1958,8740317004098064),(1959,4087232486191633),(1961,65400009),(1962,65376951),(1963,17135753573012),(1964,15212553781407),(1965,1750498175462418449),(1966,17132664728724),(1969,25549431977),(1970,4494221511301360290),(1971,33484812393),(1974,146201),(1975,9893138809500692),(1976,12391577135651401),(1977,12392631184013),(1978,8989294401258658),(1979,3417152627159572),(1981,33481140917),(1982,8777913827689634),(1983,215833),(1985,16861684125861),(1987,65392344),(1992,33484288183),(1993,65392839),(1994,14536653850295825),(1995,8812821709165722),(1999,19252869607958),(2001,59095241),(2002,10919471987846678),(2003,8989020060222626),(2004,30256742041),(2005,11839114384521),(2007,213819),(2009,577218187818277337052182),(2010,577218187818277337841174),(2011,48054431),(2012,59095185),(2015,29711232693),(2016,14661852410516),(2017,14502291553137676),(2019,9998691797842457),(2020,25146769038),(2021,3843905110712587398),(2025,65398935),(2026,130810),(2027,23380884744733),(2029,27017947281),(2031,11979542804607061),(2032,9857678891561489),(2033,17139652980377),(2036,9998210895723034),(2037,3027142627610009571910),(2038,34290919640),(2039,33484826777),(2043,4263157299952153),(2044,9997661133616145),(2047,11056628142729757),(2048,33481125529),(2049,49376927),(2051,7931348507765908),(2052,1659437721558722568),(2055,14868009003144),(2056,65376885),(2057,16930138055839),(2061,82079),(2064,59091657),(2065,10915272581729305),(2067,5921439235773062),(2068,1750639125022396953),(2069,24202295917081),(2074,24202299088921),(2075,19662106279450),(2076,26488166565),(2077,59091664),(2078,16929597505174),(2080,31327619716),(2081,4493056915609301650),(2082,66974903),(2084,1965296500801282052),(2086,65399013),(2087,33479303328),(2088,10317281478887464),(2089,157513921144741622433232223254),(2093,1748489366777371660),(2095,19657938711054),(2096,23123008132),(2097,28506688137),(2098,11757088458445326),(2102,285751209015182340887686158),(2105,31595798214),(2106,2236207380934359090338),(2108,17136699139222),(2109,11839786261130),(2112,34290105531),(2116,30256763552),(2117,65398953),(2118,66928799),(2119,11839114910340),(2121,4511425704482642564),(2122,30654171789),(2123,10068163423644689),(2124,19252876425753),(2125,130809),(2126,4258729891902814256),(2127,59085472),(2128,4186388964260782212),(2129,7448935515048132113),(2130,38401764895),(2132,19598094151760),(2133,7984500744212),(2137,33193800328),(2138,24202298038801),(2139,13835337804948),(2140,34291184366),(2144,33484788377),(2147,33193800340),(2149,3811453721503374023194),(2150,19257708261896),(2151,31998186697),(2152,14868010840712),(2154,32939020485),(2155,33350340276),(2159,1071499419523797518348),(2160,11757019470249489),(2161,1163827537165161588665478),(2162,19662099986966),(2163,19670830431773),(2164,1533938093599765516),(2166,11839114382980),(2167,1750639122602799633),(2168,34279881870),(2169,33472999081),(2170,31186571912),(2173,22725857415),(2174,15973701997222),(2175,15692245060237),(2178,8317006100077116),(2179,2180107296821870860808),(2181,55447416351),(2183,17551302691985),(2185,96443),(2186,16930540708887),(2187,96319),(2188,158489),(2189,49378975),(2190,130747),(2193,4476100042206569620),(2197,96439),(2198,30255718603),(2199,95925),(2200,60932815),(2201,97341),(2202,16383071587487),(2203,49378999),(2204,3500820990655270020),(2205,4474263800920601),(2206,6889819702431378494),(2208,7047339142091398),(2209,8635867705732787),(2210,1117092803933618056209),(2211,9857678894709273),(2213,4475607460997318804),(2214,17139658494645),(2215,66972862),(2216,130743),(2217,14665084392072),(2218,7469548514339352),(2219,27825087112),(2220,59091609),(2224,23376050819604),(2225,8953894178684471),(2226,3100489518952980),(2227,16860476164740),(2228,32928516757),(2229,66962079),(2231,8740314044197406),(2233,17484860682810),(2234,150285),(2236,9859949053882897),(2237,19662099986969),(2239,66967784),(2241,1071661547869930533913),(2243,2994939625224729),(2247,19364385929),(2249,2861375151289443052054),(2250,49365055),(2253,22989052548),(2254,19364911748),(2256,8989296682960034),(2258,16310720352421),(2259,4263158245243418),(2262,3416945937627673),(2264,6345425766603307),(2266,458919686058983091085837),(2267,4087445900257821),(2269,5922058382938758),(2273,6625946055496231),(2274,28494080647),(2275,28494080651),(2276,4404040798633028260),(2277,1750639124755791386),(2279,37558921),(2280,16860746704530),(2282,27832184479),(2284,3697732239499279),(2286,13766481484425),(2287,5849485163033),(2288,15973572774569),(2289,10280714513697293),(2290,10280714513697289),(2291,8775843361131652),(2294,12461489343624),(2296,5920876702735881),(2298,25280464532),(2299,7048441742037636),(2300,66943163),(2301,34274897568),(2303,2143431572534744653956),(2305,66943159),(2306,27025822344),(2307,7471476821518872),(2308,5161068573101145625),(2309,66968763),(2311,16933634019990),(2313,10106235355671569),(2314,16860475116164),(2315,16310720350852),(2317,13081307075214),(2319,33350342356),(2320,5921439236297348),(2321,29175148210),(2322,16310719302276),(2324,6627123442307724),(2325,25278367372),(2326,16311525660298),(2327,4115038294071675529),(2329,8597930390147732),(2330,15969940753553),(2331,27832964238),(2332,295536007888346133676176406),(2333,130806),(2334,15968599102116),(2335,2051487103507484191878),(2336,16860475116173),(2337,9857681307480598),(2338,33350314147),(2339,31736304273),(2341,14595421407802),(2342,8178540130439878),(2344,30254860821),(2345,27971654798),(2346,15489718126601),(2348,11686650724760081),(2351,59091663),(2352,30253356174),(2353,31865278661),(2354,11773214268036),(2355,7367372866669704),(2356,11971017158466121),(2357,66962127),(2358,7755433892715146),(2359,7515245269902177297),(2362,503830878624697415509548169),(2363,9997661137811994),(2364,14595410397712),(2365,28506622492),(2366,24467488279),(2367,8740317007768094),(2368,3100283360254984),(2370,34273571473),(2371,14315164015113),(2372,19596870169108),(2374,14588969297037),(2375,16317309628629),(2376,5911824375046506504),(2377,20218437193225),(2379,12392635386517),(2380,8811378326975635),(2381,5913550128744010310),(2388,5118802021523403796),(2389,54366865),(2390,16248977302157),(2392,1970353771341206349712922),(2397,14538715573272081),(2398,2584130318511991168525),(2400,8174410238603925),(2402,8530729728574626),(2404,22994559117),(2405,16035842443925),(2406,33481150168),(2407,19661703626254),(2408,66974969),(2409,4088064381053465),(2410,14537822081400337),(2412,16866929109171),(2414,4494221854898743970),(2415,34290881177),(2416,33479278737),(2417,1736665005568474495500),(2421,32943220404),(2422,7444245754626742810),(2424,1659510224232135193),(2425,8530867040388258),(2426,10915891057019926),(2427,31181586473),(2431,4830535838628321796),(2434,4422057950488651924),(2435,15417355334196),(2438,3768428022059512854),(2439,17273598334602),(2440,16861284100275),(2441,48053913),(2442,17478938051124),(2444,8952247864311860),(2446,49888921),(2449,8775501788309145),(2450,49109664),(2451,24202297252425),(2454,9998206727893516),(2456,13764334262921),(2459,3876132708717076),(2461,130720),(2463,4403127721062910612),(2464,16861684124292),(2465,37820973),(2466,32677152940),(2467,22859030573),(2468,31871031461),(2469,31871027757),(2470,28096666249),(2472,16655125145221),(2473,31325260429),(2474,62511185),(2476,2290928897293041177),(2479,3100489519739412),(2480,62509137),(2482,2784864855931409),(2483,2994940296313369),(2491,9858297366852113),(2492,9858297369999897),(2495,850138490570293909512)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s30476,get4 s30476 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s30476 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2629da607d818d016c05a5da41936939cf66599cf26a7854a12691cd063da2e4aa994e7349cce8829cc201381922f68eaa3a1818d4bfc79e5d648774cd92fe21d8d454cdc08a76992ff10885324bf87ce613859a4cd994d613c5a660a4097025887681d5337705a20a1269335611d8fa086995560ad82a63e81fe64252ff108808a3229da668b994e88282124bf4533164853160de20e63e582b0818212662508f0849975108cd3e4238422423808a13089122208d45609c11e0498a9a436508f4238d46601c24a6e0557312e85c9423c08a021a4ca42394e70688146172546b12c849a70b5467653849a7054d633588695419d94265d993a1778f5a3d48e76768906544addb6949508f022808642381aa068802200c803a051922a122979a1e3912948adcca12c994d423c08a021a4ca068814619d4fbb650997204f990919dd94e6a59cce19d9c4d3ccdc6265b9cfe19d9aa5022c08a71c4c1b14f9cfd108c246351408b02290e2306842255c9bd9108cd3e1088d45306dbda02284a66534beb51984a61239939022cd464388bea022994a01c84e60538c19022c08a3514f2f01c98293c6d57e6a7408b2fa84e6438814e022997601c8c1b09181a1022cbea438808a0928246647408b2fa84e6438814e3c6850a068804a01c808a64c99724238c9a2f78c193c6c65e78b80723c5d93214f9971335ccd63cb4beb34f90e22fa8d45336c21e0819aa1309c22e1f74beb2fa8cda3c58fb91bacc2648a86e93c5d826197853e51a4cdb02997861428cda6f09c9e014908e3c58f325394cdb1428cda60c4aa79498f2e3cc8f1a3d48aa66019a8160cdd066ffa5260149dfa4234cdb14298326fc9c022f68c9a9498f2e4108cd960cc50a0149df64234f273c99ba52facbea60c946b51a81a960ccbea3ee865e14f982706a824a6e54fbb5769b693c9dc0e14f9c312fad82614297866f698367308bea01b8f263a18fba60c58376a79a8e77d806d60cdc9a77c9c9d60ae336139582714284e6167981f7039ba670c9df62a94fbb01b8f1a3d5980511fcfba20143772fb841202e8a321678072789837611f58173039245273c0b2273442302e84be108581315fa699602c876769442301c8246108580708185e1273c23a047413704d89cd5ffcc0284a4a0b2948a09225ca86225436b0bc83695fdd5321fe9545415d0565c157eb2f1906d415d6ae1dc9539387c1766ce49e31a0867e2784def4158dee1438e1d5f9cfb294657db2a382f28034f4314e8f415f1c50a1d850bf11290be11157b32e2a6895eae2aa50d5797793a0bd054c99e05446df0be8dce8688cfa99186de800458f08c858d5e4c292427578f1d5a26d243c79a243574b35d9731378dc7214e9bd90efcde20ef50b742da41d574d94a724885a723518b10f80993cdd94a07e9a8d33ccc261188f3633c511f34c8e4d445c42e13250ef2c49749395c29239550df22881b6930425f93a825d0dac36a7d443b76e291890c1ca762c6830606883b644548bf0d6911d0f0cae222f41ef07b83c1073cdce0734f7357490dd3d3c7ee3dc456b15a8f4d1b1c0521b146d723586d5366c22a43b456f15b8d99468cb124685787022a08145bc96e45b577f1da9f6952ec9ae67248bf2b288bd270cc0e270457715d81a951dcbfe52e51e325491e1165d902645820651d458b2c68a76165858a053a4d9375cde23754153054a4d9375ca3a375a0e92bcc27e60b47c381c9195079c7c23459b7a0798af15ddca6e9af575f2288abd5b8c8a65b856e73e396e53dccb8e2ec8f710abc96246441e70af82ae0794e271fb87f25dd48db33488d90d4ce260d48bbd5d2cb165be57370938d4d5c9c25225f9375381ca7e3618e055c8d2467a4570b94489995b8c94283256bf29f97a5557cd8e5575687454924616da1f9557dfa6557564f7b2a115584c0da03795964f7967530fcc3e76555b710699d5557cd8e55755a70d78475557c2ba4b69e1e6878dfd556da7a5945527256a05124bc92e09450bf81c90bd547c40e10485c1395cb1239554df2c98ee550ac17a8744b272c9a195396ce5a1a4532b0d6835e5494aeb25d8ae94a9c2fa37387a61b652a30ac843e1a3529f1c2870e1b6529b34d90e149ac9760f351b77be9565372cdca3709071206e1aa8268819457c2921cc509f05e873130fcc3e07b9d253dcd2461fca26a094422725780e208947331cc83851eec8ce5c1447b16684c50d3c7ba1b686e2183847a42740ef0bd80ee0d34ebb3eb850121bcc4621b4e5b7ef868d395de668b04d2736e8b2a87382ea7394cfb37382fa5df4b7b322a48d2dbc96205e98812d2c5160e44af72c49f3e79d91a11efcdde1ef98052bcce5a3958a4245749a3537932a556955e2528af1244c07248c81a1210c58a92085911ffd04a3ba982d1b2c12a9684603105801a00f840a0b18699148cd260948cf90fedeea85c436b2b483b90b3df522b486010a2d7d62578eb9072c48e6fd41bb532828a06e81ca75a9545) (ReplayFast.packedGroup 6 0x148c56769885e709405717a8f5a39d8f1e37980aa41780a673f84622da8bc67698bc273b85ae39b80566a99dbe6954bc76fe8c1a8f24aa701a804a1b588ca4d08de63408d0e2a98bde3139c3264e9c2e08482062f199f26a1808616ba11e701850a30a4c4f37980aa02982062f085ae6a997ea6aa4bc3379853202184463aa850a2f085de41b8f5673f9c624109d2902ad97265b8c1e2f18c4e02a903a6428f6616b85de14699412f7dc9a703994a72580a65fa4aa713985ae2a98bde64e82066a14bdf2f782066a09aa66aa853e6194bdf65c993265b8e866424aa77269c0e6529c960298bc65d048cb012806a8bf932d21fdc9a6529c967238bc621780563a5484376d905d1b5cd3e012c06a1b5804a34c9c2a64e9c0e08780524d087ce1f7884216a8531014dc0e70c8f260149ba51b5c04a703806a0228d461278de61b58f7e04b93d11b5c06a0129c0e64e86d63c9981d209d5ae2538c31012c06a127804a20987de6189c7234c920e210d4c208b856219d48272098d3223290da6188842530482765293421f38d32724820a16f9a8d012c49e379806a0228d460128f7e4f49c7204bc1f624f87de1f383da1d985ea3d7903653c8c32399404b012806a04b86d701a87ce4d086d661385311b5c0865308562539412f6529c9e72680a61b59c8a04b8532683887e4d0404b35190e2154806a71c90e21f3804a2098bde8f88aa52f7c5a61394aa76a09aae14f8aa5012d0e2139814e65c804a06848cb234934121fc1fa1699a8d209cd465e1a68660c46d73268e3e33c449f01a849d014c052824404b01299323c58bde77d9d0d127c7ce57195be397879e572447f1279cc9107d88a6f0422b107849e126996d01ac06a705413f58f828e504406b624806a6229c721279cca6f69cce2b7813e14c87ce1f7824e11f413f14281f6158822a7139a963cf813d11fc5aa351433b397970501adc16623806a6249c72127807a1f7986a61b9cca63f8c820499826557833637c81ba2099b1a73589b2730406b623989201a9c721279cca14c807a02d8bfa2b798fe14280021f387de68b9cce61a94fa6a581fe1e685e60fd8f5a0ce9d9a3f5884621f86d6730406b624988e71c849e732807a02d94c22fe956e142856200087ce1f79cce61a9c4e327879a0fd833a0cd8c2e3f59b1a45588462209cc27318bda232806a11f8cdd624dc72126994d623dc166f6988b1239c71124cbea1249bc1013c0a601344a31289b55621cc0e37f44a36e484a26474f6f1ac8f6d580cc6e2a69601620de0e6a0587f7409e0e6a94993264997561dd98a6a19aa623e9a811b1c8fa30786c663e4bd32f49b55619cc1e1b1585f6f69cca12b994d2f4d9c26d288fb3078bd231388fa8f146c72f484ae82886c5264d94278399091eac93a1ea8991616d74e5b589665bf4ee30218e6e06a81a270f850a0518c9e3b89a8d611ca761a2408b0229c715d0e38641b449312499493cdcf3668354670829a8d0ccc33a0cc8a45436c40a10484e5244c24a76e489361781a1022c892022891207d90da51697424a18532021844614285e63d49da25198d4e956824608c87d63ee85b651a546702297424a18532021844655b9dba1f3824216d94655d0c4e65d095b9483d20e14c574313990e21689859473cd7a3ca50db24488920228c8651887de0938ae1244c89202289124738a8a6198cbb1028d1a0948d0234387ce16a85324368dfe32e8e01473c08a24488924c2945a175865e618840a210cd1a0948d0234387ce1f785aa1e688420fd8dfe7f78cbb31b9ef9244c89202287ce289891202288921f38a2684587de605879a370a1820fd4a2716a84e5244cc86353897609490ae84591ce2898dc23038cc232e853202181aa61d842e75b8da1224d8660229742244984626383f2353a13e22458476118089244d742619808a611945a4c287ce1f785aa16d85be0fb853261f8d4e3b78982244587f0218d3221d91b2068584734597595d0d8660228d165d687de0fc930a1f387de16a85be14c974235384c221d48d323498455d0c3ee34c8982998974161dcb322d3a125619c4e64a18089618d286139585f01c84c5616c2422fa5853614848e1279bf9614dba612a9c2d605c40a605444753084461138d8a37f577f6a1848e6a055bb16a87d52e6cb9a37f53372a49f0d4bfdcee6a7a3b270951cf1028dfe42b8c0e7be50db1029eca9204eab102844e37f922a47688437b288413a1cbde02a4c1b3069bf930acc9e7734ae35d087cd234c21e0849a51224cc2a2fe8c9121dccda65a820e642471f01e95b9108c8d62349c8e6029c91022c08a71c412f0218e6e06a81a270f850a04b871d063d2fe1f340eb5538e5e554408b0228d3d02fc2ea5df404f01380e902dc0b604583321f7408b022818e2b798fe00084c201e8bfa1028d4602f824e76e40bf22089ce389811e04987de02f80b60ce83ee264889224e8ae24369efa3f543d70939b810dac3d60da418f35188760228422)) (q (ReplayFast.packedGroup 6 0x10785e63d58e9e97f977d0ccc11a0018146687804e15c850a34d94fa0a883324d0945a05e95a10ccc1ca3ac88ce107821a4e142a36839a5e67c811e4ab9989051c0062fb9dc6013413732d9e35047da0e67c848e677411b124811e001804e3218d360468572234934209594fa013411b013811e124800634d8cb60468136095815a4a5411b0138006321934204687cd047c4c6047413778997525eb822e174411f124932d046ccb65d4923a05680a502cc6b25f78119013c33205180060a8804e352811e12280b2142857e68b813671c45171e683f502cc2a205180060cc865e02c84c31ba9c71047c07a301840a11387de0938f6e372802e094896e047433305180060a8804e63f8ade130807a301840a34d8ce24dd91b65e2a3cd0a8c006051804e63791460cc81f6145850a21c82a208a9c0e70f9c9e6528fa26834873051804e63780060cc8f7e451972610281f61458dca34d82620f6888e912808e3179072142887247393d251681ba0a49aea6cb991244a9b01223d8de1f3876621c86bb79093d251681ba17ae6ce53c4517637914619788721459c710ccc006051804e63785ea08a934223598de45180a608a8c06197844e00380121f3879a07c88e61ba833117ac006051804e637914634d88d221c9341128c07a301840a113a3ce3728e0908ccc862e7422b08a8232703442372388ce724405b01698390a8c23217a82a108cc22a08c423f4239a5d08eda5e67f9e0e662423351a9939013c89201340b36048d49013c14602c81f6172804e352823208e823e2629da6128848a0a8842214585eb17b90663d68e7617a9c364179d01108dc0e6529c9610886b9128c4a24cb404f02c85ca001814630995b201348776689a4e26c9a61013cd3607d88724cb8c8a71c851641985ee3d69da639d8e924f585ea70d9cf6013885a73e45eb2849405145c5ea3d68e764f5851650848736249c1502cc91202c848a71c88721429a2e04dc5de3d49da2734813671348732449c7219786eb2239a2d02cc0b211fd32e71c847e70543337039c3e727994a32886e902cc00605185ca244840a34d93764cb974e21d8ce2234807a63fa44202c800204787de21ca58a8dd89a60cc8d5635848d3234994a68382167244913001814615f808684785c921dd146301865e11385d601e9c0e6529a0e08a821634d9c910a8da0e0a899f1051c87616e81464cc87dd224c79e171414721d85ba1728146224487721d85ba30985c923fc87e33a487716e887617285c6051879e4cb88ca8c788d717193421e0879a17281b656f800614288d634d91da47594f256095a237283621ac89da4f448d73528c822219c926559c2a44a9cf9232c1aa16e4887259959121fcbfe638487716e849221d82424829b4921dc5ba12488420018d36172a3ba2218872459441f1079c0d072dc920729c29210d852703a38672544931248bea70346777279c3e6a39c9223f81c5139d33e1f744cf1ac83f501ad22a71c4007001806a118c5b61f3406b0018d3e351846212e806a13385322b08005133d4c2244956d127c5b21f3406b0018ac21188d3e00184ba14ca25601a44630018ac21394423723885e725408b21d808a65241931678e26103859a13b406b2df9799012c00e8764007705806a00190e2012819213097361f7419301284d200190e201287ce01a853212285a607d825634c980a10882a2064846217a8f563a7849e642912a6ab449f01892ae97f88d674144237269a0e6a39c8e72784222f6957e3268cd501ac04a00190e214c806a13087ce02ac5aa34f406b01298de01a8d3e001928614c40a760a8f3501ac00614c94fa012800643887ce13080a660a8069029d0e21f384c26529a0e6a381fa01ac79e5d34007012848a029806a13087de090800501ac04a01a8c8613240a701298de01ac06a509804a01a80a6132848a00140a701284c23cb406b012848a01a8d4e1338e6e02981f62de8232769887e17a8f323d68f5239d9da24178fb9029ce6e02181aa068850a05180a901ac04a1228c8a9a9806a39b87de029824a08b867612746d72979211029c04a01a8e6e0218c8a9a9848a06a81a2142814602986d634c85c91b5c49e33683c65d3449f84e95d25b5400706a8e6e8e7850a001446377784610a8ddde0a844630a89836152a52674142a363ea526697400771c85de3d68f5239d9da20a88b766aa9aa65dc8c1e00184610a8dc620a89a8902ac08602980aa2108f3102adc9a3b88c1e72540a765285de3d49da28ce8fb9022d466724406b131804b012806a35380aa01a8d3e127804a022812646c8a928c78cba438406b012806a02986d62b798fe1f39dba16a824214c46d743884e609095b9029c04a127806a3208126022c7ce2a68cba289406b127804a01a808a35180a602ac24e1f740a724f8c8204987de1f383d2015c7661e394f256f957a56482ea51c405301ea429012c04a2a9a48e07d806a1b588ca3798d023438bde17a8f5a0de805664e9c2e) (ReplayFast.packedGroup 6 0x1806a451985e4cb8d1688e879e78985cd01ac06e01a409f1009839022cc0615f8ce901bc04e0198056001808a12d87ce16d859a16e8d4a06a848a1428ce601b887a8f0408b017806601580060f1974e13580a615f81a901fca1a120406f01b85de71c405f0198056013808a01780ba027a04e01f409f02ea0022a69f0e121407f001804e01780ba0228056019807e38984a216e8cb6103809e04940a362e983e12a9801027c87e57a407f02e85a203da002813871e16e405f0158006027805e15c81a9017c08a0158066001809e451985e017a256389804e10385ce1e688ca37286b201f409f022806b0198056029806a4d0408b001804e015806602284b611a840e1f787ce16d859a3898d4a16e807202c8dca576408b013806601580062b8887e37f9f261f384d61668d4a022857e6d08cea3638cb25d187a9022c48a02980a1019c00634a8e2634d80662fb804e30d80560278c92031974e043808a0dd90f617340c7064879e173409f0018d2a34d80660138056895979a28c809e022934203191460468049031c0660138006895979a0038bee031844e06b40c7019804e103800634a8e26015a2565e680c600380ca30d9072269813606bcac216e41370018ce234a8e26159a44a17380021e696025e8406701384be01580061f3879e34d8c86022974d015c05e0018066015914604d81ae3528246092985e79b932d06bc05e4928056019804e103800630d8bee072a2a27ba979a393800e0088dd241c81ad072c0062fb805e01581ca1e385ce32d857233a41cb01981364cb80060138d36017805645181f65e68a3202781c904dc136015805e1548d4904dc04e8958a320138c36019a256121809e0018d36017805645181f604d81cb50b811b142857219d85e63d49da226484a60464137895804e019805601781f60018c8234d8c36451848604d942d01fc7661e0807d04dc09e003850a15c882219d806e176412f2e58ce9015c12e019804e00187ce1f7879a04d8d4a24f898a093806a015945904dcd3643d825504bc066013800630e8d2e3598255019c05e04b80666018d49019c12e019804e12e800619787ce5d4851d04bc05e013812e001805e019848a07d825634d84d63019dc60284067017804e019812f12f83d63524067001805e019804d028dc727349a2e2849c4d019c50a12281f61f387de166806615f84e60928c8a9a9806e1789a9619d80a2652406f3d68f523c79da2046806e73d9a9e7839c59046dc026209bb1019c48a07d85ba09584ba2629da671c85ee3d68f520de8e92768823a264811a04b8bce21780666f29aad04bdcf62849c59046d87e718405f118804f0138d16017410f046888202940f315c89d101fc6ba2ce405f013800634a8d2e108850a03c848a0178de663784ca15f856604b81f6043a46a04d807e71c85ee4bf8f5a3d48f560de8e9e0729aa66a88856315412f0018d2a1f38d2e16f80061f391521f782a2372879a133410f1f78236134405f013812e03c848a0018422142804e34b8d2a08a811a5d38136095810e01f805e1599c7217b92fe3d68f523d5837a3a781ca6a99a866a88c1e2f3885631441cb018a5fe2339c5e2dd9c29017c05e17b92fe3d68f1e01b9ba66fe924e6a0411b0468332072422b03c8006108804e34a857e13240f301380f204bc5be1f340f30018422339804e34b8d2a0a8812e15f856611f8452004801601e80f208a823d11fc00604b804e11f8d2a37f8d7e605447f001804e34a847d04bc006108850a0138d2e34a88424cb8de612485c2161812e4d0a25616a84ea1f583da2ce412f210987604b8119170c04e0018d2a2108422124932e15ca256170879a1e08b39124c006108804e34a8842475932e3398dfe35f924504dda0e67c81366954423001804e10880060138caa34a884233a84ca2ff8dfe4cb442332aa691107ca7e35e8df90a8c7ee1fc892d046c11a662404f0f1804d08fc0a64d041cb6a38202724412f07f812d046da0e0839a51013c04e001811a1599dc9051c0228a0412f2109c0e6f088fa725411b04684ca0468842352804e001932e3798146142857208f8f7e04b824e2f49b9104bc11a21093d2001804e15c850a4cb8de6072932e379812e516423f00181460138572142811a210932e379934208f841253e8f6e3898dc908fc842072823e0a8821244a99f10a8d93264e86c665b41cb2109c0e6f086c6725414704688424cb80060138cb623f41374939989047c922059411b0138006046856604d411b046804e0018d36051850a15c9a1e047848a3218c8a53e82a207281f601785e63d68f1e39d841e01b9ba6700957e6a0441f7098f1a73d405f6f084226a39c8e017806e8baa5fd072d74e072833308681fe6a841cb108985a724411f0cc8f7e01384120018cb634d93762fb811a051850a15c9a1e0cc811e3178bbe7be81f601394fa1f787ce47382a20f6876606e81ca4f485ea516411f07d804e4cb811e072c1ca3ac88ce01894fa))) (q (q (ReplayFast.packedGroup 6 0x4e18b162ca899626b815e84f937a03d8d9e7a6a4d240182562a388660b3938e4c988a626d835a38d9029095d35626b81364b940f726ba13e93c937a4e1873a1d4875e4dc865e06a835e06080f203d92e5057c0ba01b83ee09592e503cc7fa0a491a2755839902ed4d601b930a38b81ba01b930a02e93a603c40bb535806e02e87524c2945253694be527815e4e993ad057ce2e5328dbe52b8dae0fc82da2639f722d98aca2828a165f094c502ec06e341930901bc73a02ea2b275b83e21f1806e05782a2108875650d954e5cc970259696ce2c592f1108e0762c68a7607d81aa1f0865e4e0846207d94365539702596a2c69b2835a2c584765a49712571896a0ed8b61057c06e02e9d6e0f8a0768ac873a0a8815e108446b25d9649108c42205e846a54293c243080de2609531108d41258f953a415926d057c06e0a880ba75b87c60f8a0762c68a768ac899e07d875606a87c21978176118873a1978176108815e11ae6ca25d96463769419057c1761ce8b3254293c25548e3e43091d26769a0a69182061c5871214f815e34b9991108d41258f8dda54e42a307d80ba75b875e06a8b1a278875201b87c60f88a7681da2b21ce865e05d84624158b1624f898225d82a211aa6ca10887725c5446b2c5954254a955211f835e3858e3e44944632ad8d6e9479dc501bc0ba1189d6e0f8a0768ac93ae51494da0b6806e52796063c19efe2608f8e52b406f2c6a07626781f62cc875606a87c219791d21c4897601b446302e9d6e1f183e21d4875e52f81f606a9452536949e197877205f9a3102ec0ba53584625c083ee2a3873a0b3954e9b288665c4446302e94d606e90ee1ce846206e90ee50d97025968292296817a0e1909e3bb96ee7bf90068a3917226e96921fd846a93f83e21e49eb2844446b0a4909e5bba6ca097a4aa5c44463265873a1d4875e50d97325c0812e5b3865e5f583e2385835e41a8ee65bb8b2622597110dae13e25d95369b296dd02ec4621ce836a02e81ba11a83ee2a38b6612882cf1e682cd128c17a24f8a5684f8976128a6ca2809645128e4fe5fda1be550436b02e81ba118846a128875e19781f606a83ee2a38b661ce89760da97169b29551128c0ba11881ba11a8ab20fb881e1d7865e07d81aa1d4817a06e8a8e2d98c122bf8976128436b0fb8a8e2d982ce0da97da169868619f852634d95d5128c99667187fa92596da385835e53797d511ac3ee2a38b6624f8a563048ad25c1846a58f9fae25d8ffe5bd9dd20f5953911ac3ee2a38b663048ad21d496ae0d7a13e25d96d65bd9dd254e959a0ec9679118c0ba0fb8a8e2d9893e06e8c122bf94be118947e35da13e25d94ae93d94c693488a621889b64028c4633b8fe62368d3d118d4be0fb81f61d781aa197817e84fa4f603dc81e68d40bb11884a205e81ba1ce80ba0b280f608fc1ba28093e903dc17a1ce82920e18a024278eee58c9efe40182d245c956237a8c8a6c740bb03d80ba50e40f71d7865e128875206e8996118817a43b873a02e93fa385835e03da13e50287fa11a941a25d94b903dd3fa0d78e162ca83e293b93c203d8ee69b29d7e3ea941a437862902ec75e19781f612881aa06e829202e873a12881ba118817a0a483863bb900645c80b237a9efe0b4909e0f8823e53c8c8a68f44a353681ba11880f229581f61d4875e4eb949e06a865e05f849e84f83e21f194521dc9a31127d4ae93d80de257806a2e8849325d94c5118d70652f96fa1ce84620d6a34e504963e42287525ab446352f96fa07d873a504953a0a483e284f96d603784620d796ae1d580ba197447f05e8ee63f78386928a4b111acb263f7a4b1118c1ba43b829280444532cb82ea36c9ce685244235a8947a5ae44037b391e10f5e57638f9f290dedf227538d6a0ddd0a206e433305d8d510bfd40a50693c24fe865e2548aae57e93f63b98dde85142a350e93fa502941a19793c203d835e25481767ca9f85097c35a0b681ad095c1ba1ce83e24e882561d48d9e0b29e9a0e390a254242574c9908a4dc423f0f881ba08f8d9e0b282470e3963108fc2921ce87521d78da605d83863b99d7e904953103ccd9e0b280f108ec666132422b38586f9086d326551953254e9542295817e01a421744091d1075ca5a0a48f7a0e141cb29682920c741af296914e0a48f79064c0fe09741370b2838d04bd6ce50d908a553411b06d835a18a83a21d9a229043cb922ed8d9618040f74fe87724f040f351f838e4eb40c707490b502ec31605d99be5f99abd02dc2fe07540b30b6835a2c482927b79f3d028cdb2811409f19a86d901cc66a7b1406f1c5958501acb0e9bf406703794ad017c20e08698e5016c216660404f2c19525001c04e1278005015cb8204b400701b805e0198056013800601a80ba016914601ca04e8fb80b61188a9603c85ce1e7878e4cb80a2027a47d016c04e01a806e015800606b80ba301871e01e8ada8fb80b69128a9676e8002895a376016a47d01ac06e0178066) (ReplayFast.packedGroup 6 0xe48eee7bfa6ca0b6979258581ba0a3846a81d42cf05e83ee4f1950e03790c1089c13621187c60fc83ee03d806a7a5806e1ce87521d7809206a8da606e881a57782261fe873269982924ba93c64ffa6ca0d6876a100422704d83f20fb80f601a9416098938904dc3f20fb80f601a9e9601b873a07081362c58a8a226927e54d940e49e937e58d835a9b284765b7959625d88ed04dc3f20fb80f601a9e9601b873a1d4809206e889a54d940e4df96a69b3825e1da961103dd4da01ac73a04d822601b830675b81ba0de80f6108835a0b3806a2a2a5c24b993561b7829e4d9a2c23ff90123e48efa7ffa552354937103dc06e0c1806a03da5c24de437b01b83b20c1c1360de83060fc83ee0b382262c5806a1ce92e64d58a6e095437b0fc83790c1c3f201a80f64de42cf04d806a08987521d7806e02481ba26583b60d680f60c183d61fe9e5e51782cd108c35a39542cf2c5938e4dc865e3878e160b343d779793790edc06e0c183b3970837b7a5806a4c9430701b809206e80f6206875e1d4822601a81367a58a8a1ce83ee0fc87c606a8da606083060d6a4ee3b99d7e873837a1fe80f269987724b7437b4b8837a4d743074c7915e4b5422701a806e7979385046e1d24fa406b07d813603d806e1ce83b205e811a0899d6e51781ba1fe979201a835a9b28bca87482465868ac64f9406b1ce81360ec811a01b822675b81ba5e487fa294945e05e81f603d9e96427827e0a782464ee95020cf80d201a424775b806e1d7881a3f2422704681360ec817a07d80f601b8a8a1ce83ee0f5835a9b28bca7fc8ef23af824610081ba81d8b1a02483b60c189764fc97a661193ce3ef8225100dff23bb900625781f62a291ee35a9f2284593f204993ca25d80e265543d70fb9e964f082470fb811a04d83b205e81f603d806e1ce80de5e481ba02483b60c198f5046c3b204d80f67a5806e1ce811a75b945e09184220d6a6ca2f294022b1966d091c1ba05e8a8a29682920e18eee7bf900645c8d6a7c8a1160f5a6ca091966d046c3b204d80f67a5806e2a2873a0fb840211893be0d6a6ca2f29ff250093ee3b989767c88dce0739d7e81d8b563688aca357811a929446301b8a8a7c387c60fb83b204d80f61ce84220d6a6ca2f29ff23b98eee75f900682f960606d846206ea0766e789765a6966e4989f220738d7a5c8446345c825e35a80da7c8a11655a442303d9e9654c44030fb81360ec817a03d9e9601b8a8a1ce875202481ba5028a5a0a483863bb9efe401917235a9f2284583d6091908a59843d75449fc253843b304d81c201b83d675b81ba0988a52100835a51796f650483b22b19679100de9654e43d70fb941201b81c20f581ba81d897602481367a596f654e87b658f43d70fb813650482637a5873a037825e54e41c303d96d504dc06e04d9e5e4c2413704d806e0989d6e06ea09e24f80f67a581c251789962ca94ae4eb94525318a522b18832870948e5f28ff1070d45e4ea94a651194b22b18a5207088325208dba0ba87760ec9d862aea0c904dc40201b8a8a7a58b2a03d8262827893e75b81ba2658a5a51783d652ba4f653180de04d44037a594510f5d4a651194b20b681c2100883236aa0d9098c0f652f94ae2579e9651483d60fb842251f947a531897681d826206ea4f60b282966cc442301b94ae29b94be07d875e02481aa19781ba05f849d0f5c3ee4eb43bb38f976d0e6c35a5e5438f52f967a58f9a7a5ab42a357e9e4a8734263781a4c635342471dda6cd08fcf824d3415f35a886104dc3d63f1a52103dc89a01b40bb385949d01bc06e03d93a650d80ba01b93a638b823e0b283f22638b662859f722b2815e06e8dbe03d82925bb81368b08ffe75f971225e91fe348954d08fc06e4e9815e02e8e2e06e8dbe03d873a1d4875e19794365bb80f20d796cd057c0f65c0406f03d806e4e7413725087fa26ba66e6cc8cee781a4c634e40f703d93a605780ba03d8e2e06e8dbe5c196f250e823e3678136597423f1ce87521d796d2197835e03c415f03d93a602e80f638b81ba0fc8dbe1ce815e0a88d9e0b282464faa40e08f940a0a7816e26387fa098a0c66cd424702e80f60578e2e06e829236f82a2091a2c23ff8fea0b283f22639f722d98aca2b48a1e0e3839a44c96467fb95410e6c9426b2438f38b8d9e0fc897a0ee81b60e396e2591424738b82ca367824606e42a338b81ba26590ee36f873a1d4875e19781820a893fa502835e3859f721fe8aca0b3913250642cf2508b263f79d450a8c1820a482a21fe80f28b08aba0d6835e402952a3f9897a23789425ae42a30a489965a8835e38594f60e695323b9897a2c996d9057ce2e06e941205796ae1d4911258f9fee54e415f38b81ba53d8d0654e40f701b93a201b80ba1ce8dae4e18b1603d939281d9d6e8ac898225d83e21f192e64de938e4c98a7222988320b6815e4d582570a39a6d057c35a4e18b162ca87521d7937219781aa3858772060976e91c40f702e806e)) (q (ReplayFast.packedGroup 6 0x199881a06a8099120d4520a493c111fd26652740cb8ab913242081e2346810676280ca17242af29482ad11ac76e68c43b71db877254542a71ac8dca0ed40ff2a688360f983420a980ee0de836a43d8c6e03f446306d84da91b40ff01180fe46d8d02383443b1759c75048c97e42081e28ab87b220f8121100d95271d84a66f743d7845979a37f42af0ba8dba2658b2a0aba0a5089c2261af43b72a69f0e37fa5ba34f43b3142836a0de8c863208ade48c9f560ebc50a472a45a40043871428ade472903e3668d2a172437b1ac8dfe1a1a18d0daca9a8598e6a0cf414b0bc814a83d833d0d5c6d21b8866a8634307253960a414a06908ddd4e06e8dce1e387da1ce835e08689be7e98dfe39f8ee63bb809e31b85f218386661848f9240186fe49191a213685ce1fd822e03f823602642ff57e91920868eee259a11637f9efe32096769bb95950b3cd1a1c8913109ac5fe09a42af0ba89960d88a5220c8fda91c8f06241a59d098dfb65bc42475f59705089c7c60ff866e3d2421b35a8d8e61581b9079cd8a31f41db03996a1070c95a52f406b84d806905fdb0a72989b272a417b33b83ad055df3e7b689bd043c392943a19901ac75e197806a04392be4b1817a055954d05ec10e8a8969253587525b3835e1cea14a3c08eea93b9701043c06a1d4810e527817a61c930905ed1824618156514a2a2523876a00a94ce8529d7e411918646080b206e8b021cb907a5318eae52b410f01a8752043a2a261c8b0a1ce80f205e9372496925659a952a05d82ea0d683923b98eea75f904a84b907a5ae8eae5a8417b03c8a622c2817a4c995fa3ba904a2d1896254e417b1ce835e2c280b206e815e8528f023baa4ee57e9385057d3662db9679043c06a1d4802a4ac92b6055954a04398724e5410f00a92b64ac96c68a8968a8528f023ba95fa2c4807e06e40f31e8a63902cdfaa03d8ace6c5406b01a80b251493ae36d930a00a94ce46194521e8918213ba2a203c875a52381ba53182de2c0895640b8e8e51680d231d843903ccd161e780f61818f4e45240b301a93ae01a875200a82da02c94ce535949e29983624618b2e8a89faa1e780f603c948e38481ba531876a85289962c0810e608413713184ca68789dd02cc39e00a83f699d406b01a875202c943604d8db64f041374fe802a50c879e0d78a622c28b22450a2a27ea80f603c93f693e8e1206e941a1daa14a2658702043cf02958845102cc06a1d4873a2478db68a880f606e80b2043951a4539eda84c410f0d5835e076952903dcd161e7860601f40f3078a1e101fcd167ea879e8a784ee2b3807d01ac75e197806a50d806a03c8b161d4802a50c92e64fe8a62258a1525f5406b03c875200a806a4e7972a0ab96cd01ac0f22c5875200a873a29c806a4e590fe4dc90fa0d797d63dd8eea4e3904a81a895a3ab937901ac1821d4873a01a89620db9192412925a4958eea7fc83860d6829203d952901ac1821d781aa1d4802a5b197d63bb9efe66f802a4ad92b20fda2a2079806a5a240f31d7865e504938603c87525ab928a4a3919225596f62598eae5b540f707981b903cc02a5bf406b84c81b900ac06a00a86f501bc35a7f49e4a18a402b57c806a1bd806a935817a00a81ba03c806e2a2908603d81c27f68c4632083ee448815e44b406f01b810e03c813605e806a935873a50d93a65c4a6ca4e7410f03c806a8b5810e03d81c20fb9109043c13601aa2d655340f304d806e00a81ba05e806a1ce80f2428842235a909204396ed03cc02a06e806a8b5817a93580f22a290860709fda3118c82467815e46a40f304d806e00a81ba1d4806a8b5817a1ce932a04380f254b413701b802a06e875205e806a1ce8de6043813647aa2d6935817e7369f7105fcb1614282fe4b9413702ca2d6935829204d9f7226383f22b38b662868e4e33b954299b953104dc9ae0c58de604d410f043a13d00ac06a8b5a4d60948a762c68e2e3459faa91d848200aa34105ec06a935825201b873a8b5953a4a281c25c091ea05f941205e9d6e36487c613b41c301aa4d609491f905fc06a8b5953a142806e1ce91ea504817a81d9d6e2c689e28109de257687e62fd95d505ec0b206e41374f0932654c954e037821901bc06e99d8069046c17e4c240f703d806901bc3f201a811a935806e0fb94c64c294ae51e93ad043df462b3806a81089822a1a4d609483ee1f1810e39484ee28e8c72926411b7d18ace7ea806903dcdc675c90868278ace447406f514a2d601ac06e046a5c203d806a046813605e970675b81ba070835a4e8942a59741c37a5806a554417b01b811a970806a4e880f60469d6e06e813607087fa211817a09141c31d7875204d80f60469d6e43b81ba01a9e9654f938a09896b257f941657e959a3b9a21659f413701a813636f96f104dc06a4e8811a07080f601a806e8279e961ce8369046c0f601a9e961ce83f204d82264e883ee5c182ce05e835a9b28306046941e92f81b90c1c17a2c5835a) (ReplayFast.packedGroup 6 0x26875e03294ce197939605d87525b1806a5cb80725a281aa11a4073032802a02783f61f1809a1d794ce197939605d87525b1835e01a972e3858072750970e5bf81aa45697d62528ee62c983ba449407302d81ba032802a02783f60c2809a50c87c61d79396533865e1d496c65ba80de5bf828a17595be81e9ec61198072286866e199813502dc0ca00a809e02694321f1939653387525b1835e1ce914e0a48eee7bf80b65ba82d256f9ec61198c8a08e40b71ce802a5e496fd027c02a026875e032939601a972e1d496c6533865e4ad92b203f9432027954a02d810f5a2915a0a840b7026802a1d496c601a972e4ac92b61d7865e03280fe50c809e55287724e5878e0be83566db846617595bd027c79a0bc80b610982b2052809d03fc02a026875e533865e1d496c601a972e80d815655240cb00a809a53387525b1875e197806a5cb890a55280ca0f9815650c40cb026802a1d496c601a972e1d7890a5528772533835e385865e2ca92b64ac873a07a943203f90625ca96ea36b8a6a086968a03282ea8738eda5c38f023c188323ba810e3f6421b00a809a1d496c601a972e242954a1dc878e6e141eb026802a1d496c601a972e1d7890a55294ce19781575818f023ba81235f596fd043ca9e2d297d1026c06a026812255487521d796d219794da2c2810e4e895fa3b98eea75f904a852907a5a596f27aa8155043c06a026812255494da1d496d21d7873a07a9732298810e50e83e63fd969603282ea1da97164f6870209f894e098410f01a809a07a9732298812255494da1d496d20d7875e197873a0868b0a5b4835e1af9696852876a3c08f0630c8eea7bf893e043421b1f182ce5c58f765c141eb01a809a04895525368b0a1d7865e1d496d21ce81ea50e821a8458dfe09195ca3118c823b996f275f80e60c18bd65c587660b3415f7509715048c09a01a87521d796d219794da2c2890a4e895fa3ba904a04881575cc8a6285a9705048c06a02694da24293a22c287525b4875e19795fa3ba904a41e96f21ce9eaa3208a927a982fe37f8a4250e86860f48345026c12201a802a1d4875e197834e026975a41f81560d68b0a00a873a1dc8e5e5d382a257e96923b9878e75f8f9296a862a08a84625c4409b048834e1d7865e02687521ce8a9a089955e0ec81ba1f1815e527930a514948e1dc83620ba982225894bd057cb020da835a05793721959669057cb022939f0e385877205782ea0a883ea3b6870243f90fa33b84da24f85c617388ee030415f0d6815d0dad52a4c9835e2db95390d3c09a01a802a07a975a026812207a83e61d7865e1d4907e0d68e5e1f696ce1e3834e5a441eb0f9875e19787522a682260da9f0e03b80ca0de8106121825203f84120e1412325c8099027c33e01e83ad026c06a00a809e5d6809e1d48156026875e07a809e048865e0d781d6397954e0d3dd163c08eea5f59701075ce5e5a441231d7865e1d4806a00a890a048815739796cd048ce5e5d3919225989565bb9d425c4409f07a8a661d4809a027948e02e949e36e82de1db812251483627458f063c49efe3e290ce3908cee055945a8458c863638d4a98681b9055c2de0c9a5ea03480e611694ae3208edd048d186460875e197890a1e6a0364c2843a516a11632181e635f8682132924611b8d4a34f9eca48d8cb62ad409f1d7865e1d4809a1ce81d6048952a59a835a745809e3c041230758b0a07a802a1d7865e026873a385821a8458dfe320834e36e876e04883f605594f20a89341048c73a1d7821a37f8c82845835e1d483d61f1812210081570b7835e1ce821a2c28a661d79b660559f6606e85f229f8f721a69b4609f84a64d243d732082ce0f5840353c882656443d70b7873a05581ba29f8f727068a32100434f546967293e877208dc6d659e41d707a875e1978752026873a242879a08d966a4dc82de05d832a560a1163218d8e1a081ba13580d2075432b46996ad08dc75e197873a086a11637f8c8204982361db832a464843a221432b4de832a4d042374d9959e59c41eb1d7865e1d4809a4fe93f64eb835e07a93c27458f023ba97d650441eb1d493fa02693f61db875e4eb8b0a39794360d78dba385914244e865e1ce890a1e6a0364b995fa3b98eea3e490ba412822a390907a1368cee50285ce1719ea632081ea0f59d661a095da2ad409f3baa4ee5ab409b026806a00a8752603806a00a975a1d482360278a661d7865e1e3802a1ce835e20282ce39797023dd971108dc75201a802a603806a00a809e5d6802a1d7890a197806a1ce8b0a0d78e1e0e48eea4128e5e5d3836e5c0409f3979435026c73a1d49eaa75381ba026809e527952a4fe96a210896ad027c7521e3875e00a86be02683f60b3825275381ba45f9eaa385809e08d94ae531945225383621dc82da608409f1d4878e1d7802a1af809a0fd82ce75381ba293865e1ce93c24eb941a0d88f76504409b753878e45f875e7aa8dce242830a2d48f4e51b809e049834e)))) (q (q (q (ReplayFast.packedGroup 6 0x187421d193ea018965d173c35e2938b0a1ce82b214285ce0a79fd23b98eee3ba9efe401904a26e8efe176943a0b69f3d176c35e2658b0a2c88e160188faa2309411173d3ea422965d0cac32206e832a84d806a3df835e29389962c28b422c885ce4d6809a4d9865e85282ea56393a23c087023858d26407893e20b88ea228971a4e345cf2a69f0e01a8f7e0d78a4e2c28b427aa8dce0be8c660ffa00235a8d7e311809a43f865e5599072563937a1d985ce3bfa396855904e09f8fae94d9e1d173c93e2538d4633f938d0cae1360ca439750286d6504423708d96710cacb4204c832206e85860ca8b42293836a1d9809a93ea1ca1c08f020e585ce50e82927bb45cf0d78a4e2658b0a2c88e160188d26407882e23a908250643974fd80625a5432b0fd83290c8c1ba0c8a136173813229385da0d789962c28b22554950a5468e160a787427ff8f9a3e790063bd902626e83962319539176c6be0ff83e635aa36e4c645cf04e9eaa04c950a170d53212a9539120dd82014833d0c8c1ba84d806a04c8b0a55493263df84824f085865468dba0c88d6a79e432304c951a0b78a4e2658b2237f8c8254c832216fdaba2bd884a3b4458701aa255137c74a197418b4fd9f8e588413b04c950a13793c1018c772385835e29389962c28b220a496060b68c323c08f0641d8eea316901e7bfa65a468813a0c78062216818a3a89d9a45c8be2201457f0f982fa8219eae09d946d13ac29e15444ab0a78e45118ca2e85a43730ae82890dbc2ba36392da76982fd0bcc41610282f10cccb0a2598a7a41e413325c813107bddba07b432b01a9dba001865e1d19371088cb42603413311886f604c41ef026865d075c93e204409b1008099057c1d65a5413304c8372088828e0ca8786299815e07ba28e443865e1548eea412836e59e41ef2c29efe413a06a0db893e25581ee5bd415f04c8372088832a299890a2c293668a39efe413a06a24f81ee4e389464e141330dc82220a3832a24281320cca3aa057904a3ba85521978756801415f2c2a06a1d38956057835739797110ccc3720a387867aa8b52443865e1548eee3ba9efe41282d21d3959104ccb425d381322d0974e7aa937a06e8e464e142230ca87860dc890a1188b0a4d584724858222588857e815a1de41295623ba8fe23168c86845910e8898d6a197873a45c817606e83920d38d862ae963e4919e5623842232c29f927aa81b658c80de259907a4168ec2801833208841332678a7e04c432b0dc8a6624284622c285860a885be13a8356159925659a82de8a3832a7bf8fb6560904e5a8a06a2a484a916fcb425d393728d693662d49eaa4d095564de45871e6837224284624d5962a0d7857e815904a3ba87ce1ce86f115fc96625596327509645159cb0a0d795ee8d6874224f8966490923e11d967222b957913ac28e2c28b4213a8e5e8b9835e57b8742804a34e259895611d80d206e96f25c5a2a64cb44eb0a38a665b3835e7ad97010d5c28e2c284ce7aa81ba13a83565a844eb2998b0a0d795ee1d0a36e259847635aa11656444e77a9963112ac93e23b437311886f612a878624284622d091ba139913a443899e29f81320a892e64fa87860dc865e1d2800606a8a7e7c3856684591f613a456719793d23dc8e8113ac65e29f8c868458e0a3619efa13e873676b91d104cc7862cf830a3739eaa8ea8131139c90a4b984624fa84aa1e181ba0a784e613a85531d295e5139ceea41284e63bf44eb443865d139c93e25581ee50644b7320a6c112ac4aa11886f512ad3fa12a84b650e890a136c7420d792e64fd9ffe3e78ef67fc941112dc4b611891ba133c30a1e4899e2cf8a7e373a0f27aa86e230f8f2912dd3fa12a81ba242835e0a78a4e4b99eb650444ab11893e9128c74a001449f320a48d11ce62a596435725980de41ea1564138d6a3eb9efe21b8dfd0a1c98a320835641c8d4d09ac28609a415f05796f111acc827bd44631e68369110c7a21ef84421aa4447126912910fc086111443b31a8b99109c9ae5ea442301aa391101c06a4664367917840509ac36609a441f2c69845100c06a5f140970259da50f5c06a4a843c301aa4650eec06a91443b301aa4050ebc06a51d43872b583c10dec02a1f7436b01a87cd0d5cdc2107434f37091cd0d1c06a1a542ff01a869d0bcc06a1a442cf01a868d0acc06a1d842a32ee8f4d0a2c06a8fa426301a9dc1091d51e5c841df01a81dd08ec06a1f8422737c9d65086c06a39641eb01aa245055c79e5d9414b01a847104dc06a8a541230ae8b5d043c45a3fb40ff01a843e1a78082161409f1e683da02740cb01aa005027c06a1f5409b1d1800501cca6e4538ee63bb9efe40189960a491a2405884e0c7406b00a806a026972e1d4875e5b1865e53380ca4e5809e01c83d2552810e00a809a02780720f4954a1f1875e533865e1d496c60d7806a5cb873a089972a36b80b63b9812102dc7723859d7e3e490ba0ea822a43a8e4101cc09e1f1802a) (ReplayFast.packedGroup 6 0x8db9eb635d9701076c1ba29380620a7800a076835a7ad86320b5831e5ab829e2938b0a8db982e35a8ee63ba8dfe75f904a320a14a41e96710b5c1da0d681ba018829e18c800a07d8a4e04c8b0a2d083f60b286be6ada4fa8daa0b60839095076c1ba018829e0028a4e04c952a0d79eb654e406f1df8cf9018c00a04c8b0a076806201b950a0d682d6588a23a1e0965e873a2264438f021cea4de19742d71eb9fc611c406f8978063076800a06e81322c2806258a950a0d786f64869216293847259787722a896460c8963225998220b582ea01b96210c8c96e5cf431f0be806f991946d018c00a06e8a4e2658b0a01a806e0d685861f387661e780625b4966a349a39625896ad018c1ba002806e076806a1f387661e785862938b42026865e018815e0ba8702258833a5c0425f0d59715018c1ba002806a1f387661cb879e0d68a4e2658b0a018825e8a6893e25b98220ba9681018ca4e41e8966412904e608a3963168fae0ba806249082a63119fd659e425f2a6835a2c296f259c927649c96da34982a620ba39631b893e83991b507bc9661c0416f5bb8e5e5bc406f076800a06e81322c2806e54a835e2dc91be470952a01a8a4e2658b2203a95522a68e160a98c4631b8c8232191b654c94f23388d0213c907a25980e214c9046413816e3ea8fae28388a221a960a06d882e24e9541076c00a07d81ba29381322c28b420fd81ee0c881da4fa831e815825e1ce97ad0c8c1ee0d6800a06e8a4e0c884260a49eb658f425f0a4825e0828399109c3224fa432b197809a58a432301a81ee2d0813200281f60fd81ba1f4876676e835a197817602693fa488a2f50c7d04e7bf904a3ba904675f835a0a482da82fa57a99641ef04c950a076c00a01cc06a2d0813207d97a101bc1322d0865e0269529002c07201b800a2d080af88e974d01cc0720029e7201b80ae06e8a4e4d5829e4e881ee7f181da4d941ef4e88b4204c83f64b99316064c7761af936504bdfc604ac3f61af407301b81324c9406f00281ba01c806e04b819204a83e627aa23a0d68a4e5d2815e42a82ea1cea32a606412b06e800a01c806e04b81920d681ee1eb878a04a96927fb93f507bd7327fb91b9064c29e2938e3206491ba0f989ea05781db873877636e82ea3c1981a07693d9064d3161d9a2660a78a4e5c2412f01b800a04c80ea5d581ba01c829e04c806e8b780ae36782ca6c9406f06e80720a7800a79c812e01b81925a582ea07b943a3df83421ce87664f641ef0ba922e6ae87ba2bd419304b81ba01c8de601b8e624348fa60029e7202b86e61a8857e50e877a4c5406f04b835a06e807200280ae293819209c829e293a4fa01b84e6873877636e8f0660681db3e2a32501be4fa26693da3bb8eea1dd9efe401904a48f806e3bf419306e829e1df857e37382ca1f3873a1d590aa1978d6a8459fa637f929e3f3865a37b9ada34a8e3e6b8412f0029e7204c955201c800a06e8132064951a36e8272293899604c8b224f082de9bc9aba2bd812e3b4893e1fd95324058c822a4882e222419306e807204c9eaa17041431df97a684594629118bfe8a1412f29389962c885be7cf412b06ea2662939fd242a8eee57d842501cc00a88e807202b965d01cc00a02b81ba01c82724fa407338c847204c950a2c8807289d962101cc2da0d6877e7aa96321f3873a9b38e3a01c40af897800901bc93e29392424fd973e0a491a259c885a0c74063105840a086400b04a86f604a81ba002806201b937201a83b23df96ce4fe966a02b8fd104ac00a088812a00280624dc81ba2c8962a0a796d204b93fa3df857e0d0873a59a876643c412f0d682da4c5877638e966a8959eaa1ce80725a8412b002822201bc1ba00280624dc806a2938f7e0da87664fe847e0b68fd28bd8d6a3c1a11637f9efe5608c82076831d018c13254a400b04a81ee01881ba1bd835e293899604c8b0a2d08b2211c974e0a787428db9fd28d380065d28ee63bb8eea3be92c24ae82b2385877204b8f92401904a2af81961c986fa4f6806e26e8efe23096ee17e8ca605082e623c8802002412b07b806206e8132064812a82283225428852546432304c954d07bc06a0f183220188b425d38b420f981ed0c8c32201881ba12a8329173c3f607b44e793e93f66ae922e2bd88ce59e44ab01a83c50cad1ba0a4806a88b9eed0c8c06a06e81320c8832a3df93250cac35e04c83b24f0951a84c82de2bd8ed66ae8eea99688ce54e4323018819304c80e9018e13601840fb9939d5e47b4063018832a0c8835e06e8a4e13980fa1d0a36e7f48d6a3b98dfe75f8c82852967212a967903eca4e2658b420269356485865e3df83421ce876603e8e1658882ea0fa8d261c0882e23d908259140fb0f9921e58982ea4f6870209f893e03e9eba0bb8191139c1ba29383fe15f8d6a8db9355018c32a0c881ba0188c161d9812a82297823448dc6139829e1d0a4fa4f644e71d993ea5918c3225384e5018c1ba0c8832a2d085ce)) (q (ReplayFast.packedGroup 6 0x9ad5be01c9459097c37a992825e53580725ca425f992825e01ca6768b9968a76e9ac298c425f99d975908fd54a018945108dd72a08d96c5052c14a9bb42376b0968908ac07204240bf3858dba02f41db299948e536a6b251441d31078589071e1ce3c48f020fa8b2a2658b122958d262af882e27f88a22ba9419066c03600681a291540b306e8f062c680b1065d6060b6a425062d30e52493b20baa28905ed6c65cb968a5949a7a50c415f4b9939a4d49a7a4d8414b3b4876e36e823d04bc0725d6412b8b996c1042c006040d6c61d09651031df4e84040b37d19efe3e394a9026c07e0ae828a2a0860a7df83de80782ce18f814a2b6407f0ae8a82363836e01fa16e2909dfd01fc2fe0d1867299f407304c8072042954e47091be0188e5e01f955101cc102042806201c809a031812a39780b25a59ac259740c702681020d797e20318a62397965e5c1874204b84624e8412f02697e20408b0a0318e5e5c18a6201c810a01882d61f28eea05b904a7b840c702697e2040835e0428b425c0965a5cc87421dc80c65d39ff23b98eea75f904a87289f285a40c7042809a596970201c81020188b0a1f283e65bb9f82297895a09f87fe2d1409b01c810204280622d0806a161809a3df865e56387660318a6239780b2057970609a93a1031c0722d08102026865e563876601a8f7e16180620ae828a0d7810a2c28b224b197025a4939e85282ea2588f121b587028e596ee27989ee22f97123ab896e20e97325f08e165d74073040810a01c86f611c91ba0b69d5101cc10204c8b4217380c6161a4fa01c8a6201a810a01887ce1d986d61c0894604b891e03d412f05ba55609740c701c8e5e018928a4a3807e5c14073040810a5c0943629982da03196921da86d61c080725bb89464e7a5565c440c704294365c0806a04081322d080c60fd939e8fd89625cc877230c40c704294360b68a665c092be4b181020188b420ec97321dc809a1b58702197816e24f89463fe971237580c504ac1020d7810a5c09692596876a85282ea1d086d63c096ee3ba97d67fc865e065939d040c10a5b392564968062397807e5b440c790781d2031830e7e58102205819a462410b018810a79186c9042c06204c812a54a96d25ab812e59a82ea87387763c186d67bf96a211a962a18ea6f24dc93fa0f9810a8599ea504bc13204a952a5ab806229f8b0a373812e58a9f223828c8232196a2297895a2d190464129d7e3ba91624fe82fa1af83e60a7813b7829d96076834904bdd4e018412b0188a7e2d0835e04a813a062955e04b9f0e05e97064b292ce59796961d0876a85282ea3c086d63ba96f27fc82864e8417b0188a7e7c3850a0d3877238582821d0842a490923e41c81c632083220a18d3e5a0817a4d941c759e8e161dc835e2c2823659c89f227e8a060b9895a2d190464129d7e3e490ba9768eea0ea822a3909ff20714283485921a58f962241c82ea0fa86d633b96323208d3d062c13a04a8282062965e50e829a5a5418b93e8b0a1dc8e160cea1ca1b58f023ba9f5e0629ffe0fa93ea58c8cee12d8c310a0c13a04aa4fa01881322d08d8e790809a0bc8dfe0d38a3a19784222fe8c8276e958e0fd87664208396491825230c8dca9aa413b04a835e0188a7e04c8b4254e955246f91c25468e161db8dba04e955e2b9834e7c3812e54290721d09ffe17d8f963e68cee3eb8f8a3518d3e24f8c463208c8654c94f27d986ae71b849a140413b04c951a01893c204e8d8e8458dfe53c8c82013953104ac06229f8b42753834e04b832a04a828259787420019eaa0c742832d08062753812e0ca812a29f8dce3828c460d387723859eaa5e986be0f983560e682821d082e200142832588b0a58c95621b5907a03882810e6c3e60189d4e2c28b424de9356297895a1d08b4600190461f18f9250f8f490d5cb0a4e195a25b58a5e259907a03887020a0ceba413412b14280627539eaa04a82825c1965e50e94fe5bc42832c287720ce83560b682821b596310d5cb0a0ce8e161dc835e4fa8396502874227c89fa28182e62568b464119d7e3e490ba97683aa08a81c6390433b58f8282504432b018834e7538a7e04c8b4254e950a7aa874254c800625695ee4f0831f1af83e60b8c7c60b8a6a23d2430316385c907bc2da5ed412b07d81ee04a8566136943904acb4204c81f604a41ef4fa965e58c8a660b6877207b42e30be8dce7c897a61af87c63d28302782a3ee0d2412f0ac812e0ca42d70f9a50a7e08af2597429f0be946d09ac96229242230b88269076c026203412f1378005018c1da1e081ba29380620a7800a04c863204b82220d69eb6899a34e5c0422393fa15603a89569058d12550412f076806200281f606e8a4e04c8b4279c82220d6878204ba226443873a19790aa808835a0a78a4e05d84ea4258ee62599d7e59ca1ce5bc422307681ba018800a29381321e0910e19784ea3ba904a85a9539076c06218c86f606e800a01881da0a78a4e088835e) (ReplayFast.packedGroup 6 0x2e80b201c930a536949e4eb8172373806603d9451019ca6658182da3c19efe7aa80660c9417304b807204e9759042d43229c94ce4e583f65529b66376821207fa50102dc12e02e80b20be813a05e94ce4e5810a02d8dce0ff8a9a05c40b75338102989954a5b1835e5cb972a36b878e02d417b01c9e8a5d6413b5f880b904bd78e02ec0b202e814a04e815201c812e52394da51f949e4eb85f61db81da845a6221e69cb1054c17a533413b1d5813a5e840bb0548eb602e8072594968a5b1972e7ff8f9e3c3a1ce25c954902ec2363ad815202c948e536949e02e89721db8dba4619182514a14a3c4a18232190ce372a27908dceb6054975a01c965225c8235054c0b296f815e05482ae84682370af823655242bf01c82a5054d47e05496510abc3d20a98152552823659442a752394d651f94526b0949d088d4ce4c59431074d47e0189651072e07607282be81d8b1a10b802a7d1858a34da3fd072cb1a29d842e101979e18f801682083665fc40ff2a2819a079842e0b38406185803200580422ef84f206883b901dc42e26180fe01d847904dc42e101813608e8032005a47a13841c705590ad06bc1ae02c41bf188a62278641af37190ad066cc6a966419700a98e903dc30a1e486da8798c8613380f6845417380081721f18f4a1b89e0a12fa01d05cc2fa8689e5a12f9311055cdc23219152372a5e634f843216d84c9054c15e01c40f776595ce005a14102cc0b205480f300aa25502cc0b203c945a4d0957a054802a0fb83e21f393d253c87660b7a1ca3c19efe05595c603d95a206e82925834157516a2f284c8156564415302c945a56f81233ad807103dc89a00a819a0b581d102cc0f600aa25603c80f60f8802a02c8eb61f38766048815206e8172546932654a82de0d78aaa54e41730b6a2f68c38f064d99efe03681c9054c0f600a87ce3ad80f205283ee2cc8a762c6a0767d1868a049858a3398ce234d87e63568ede05494e9048c0f600a87ce3ad80f20f8814a1d983ee2d080b24fe93f64f092e644f913650e835e85282ea2cb8e1636e8f023c18f0a3c48eea3af812206e89962c481c608881722af9436399889a435941250288aa038889e06f8e71048e07625d941227d941903dc0b203c81220fd813206b80f61e481961f3958e1ce84ce06e8b1250c93965b195a659441af02c80f204883f604c80f61e494324e5972a5e396c60d784425cb958e9838102456847503dc0b203c81220fd813250c9396036813a03d879a56340f75b1835e5a282de4ad810259481ae69e81ba03d972d065c0f204883f604ec75688d412302c80f2048978e065858601c810a1f18139065c0b2048978e05280f216180725cb972a36b83d2552812a0d7974e040810a1f180b702d8ee6245412305280f20f480b23ad80725b192b25a292b65cb954a385a14a2ca83b636e83ea0ba8f023c19f5e7ff96520488de62a6955e0a98e6606e8c6e32090d22658b1246d96ea40c8c960ab8a5233d8c223f641230528eb603c83d202c80725b1968a5cb954a8528f027d79ffe594958e01a80063c18f8a40882ea38583ea36e83b62ca92b64e592b25ca86b617c86ee0f5819606e812235a8d823648c4a5ba96fe27d970e25b916e3188bbd065ccee8528f020d789962c48a564078452228882e240970e867893a24a96ea16989ce038993d062cdfe3b78052125414b2dc86f502cc14a00aa25603c814a0f883ee00a818a02c889a1f3812606593ae51494be52b80da257947a12499550b5ca8a7c39b9e0a5c34e41c41974b492ee4c392fa51080e629b83263b4878275f96064bd414b06280b203c930a065873a01a87561f1947e052813a7aa83f64eb812613380da06e82ca0a5990d052d47e4c282d60f493ae52794da533814a52342d751f94da02fd45252780be523419789587ce03c851602c818a1f3876606691864c280f20f48a9a7c387825369452533949e52380ba36ea14a75f8f1241190ce3908cee065887e3388dca41c94be46d9fde1ac8d5e258947e34d9cb5065cd3e32094ae297a16a52f418b03c80b20f1806a1f18c1502cc0f20a2975a00a83ee0f887ce1d982d689593ae5d694420629306526948a513a14a19480b1062d49e4c2945206581890b5d75a00aa2250a7c02a0f1428b0f1806a1bd415f1d5a3f104eca9a0be8f4a0ff9eaa04e415781081b903cc6be0de81560a7828a03c82d699282e276e943205780da6468126320a5ee0148dfd057c15e4db42e353382d70a780f299280725279dba1f693ae51f879a076429f0a2879e310428b992828a5a28072523428b03ca64a99d812e5d6943204a9dba556972d055c7de1d5826903cc37a1af80f205587de1ce806a1d580725a292b24ad96525b186ca5f382875cb80be552415703c8a9a4609186523a64a05597ce52794da51487de76e873a02f947d0a0d486534949602f9449097ca9a1208dfe38098fe85940f31af837a99280f201c825e1f6879a55240f3097975a03c9451))) (q (q (ReplayFast.packedGroup 6 0x1e08071032c0ba00080f60da876601a8f7e4eb94523ad949e2f58f067bf918646080be52b8a660b68066921945902fc002262973d02ec0be035965202f80d602e810a55240bb02f80d653380ba03880ca84580f25e9978e35a943229f81020dd40cb03880be0358002032972e533972a5e396c61dc926e3fd9431038c0be03580ca5cb92b64ac94ce02e968a1dd80e210e80f2054822203b82965c740f322c8001038c2ea02f80d6000972e1dd972a49b94323e183e699296c5032c0be03594ce057a2a203896c65a2829a50c40bf02f80ba03580ca51f81d24fa80721d5a3f259780f25e3962103cc13254292164868e5e1dd965a30c8c86845843a0d381d5032c0be02e8eb601c949e05294da03c80ca4eb94520d8877239794d684597a635a8a7e8c181b903cceb6000807205280be4eb949e24281d903bc75600087de32194629568d3e093859216898dd02fc00202f807202e83e6041a16686080d65d680e361c800102fc0f200040bb03580be59480ba038810a3ad86ca02f80d603b9eaa53394325cb96ea5b1954a0a387725dd40ef02e80e23ad86ca02f80d605440bb038810a00086ca02f80d63df83e62a6825e1af9f0e03b95be121818a320812a09480ba5909206587965658b9506048963902ec0020f980d602f86be5a280e202f80020f9825e3ad8a9a7c380ee1af848604280d656f818a3df812a1b281be03f812e1ce82820d087667ff85f63e68f8a02e412f0948c820428eb603586be56f966649495225a796aa5ad81230ba8dba048412b25f8d1a0788d461608259048cc6e00089422829c1e06e8d3234d834e2ef84f20c040ff5b295e25a340bf03886ca3ad807202f810a516947e53694524eb949e0b68a669ac96065238f067aa9efe92194ad02fc0020388eb601c86ca3df83e62a6825e392873a1af9f0e03b81be516848651f80be52895e252440e303580e205280f603f810a5ca96525cb9432552926e1dc87765b1978e5a2410b242800103fc0f6038814a03580020f98e4a1f6a64a1e38102594968a0a1812903dc12203840f31d58f7d038c0d60529759035c002034c3f20de40cb63b800102ecae609a825e6f59c6e12386ad02dc40a9228a3502cc0e24f840774c380624e640678458c8610b8d7e5a191521328d3e16c846e3388e26593400302c800201d93de01d800202c80ca0194077000806602c807656390ae3218156898825101dc07603c806501dc00202d80b2019842e3238a9a0db81ba0188b12065968a5ba93963ad8a525b1835e76e958e079819a0f4876608f82ea81b8f023c18c5a3e2821a17c80765cb8dba1ad40774ad92b237197ba7ba97be0fe9eca347970d000c06601aa256000806601d83e276e40773ad80ba00080b602c806610b806a56381ca06e813601d867a35a80d24e7954e7a79435034cb1201a8a560868ffe4049d7e3a280d23f4a13254640d34fe93c285293f502ec06603480030008586019400301980f202d80b2019842e0009dba56383d21d98eb601c96c64ac92b65ca968a5528db20baa14a3c08f063168f8a02e899e2a082ba0f082ce1018d8217c80160bb86c2116911630b907207740bb36c842e06e8b12295821a17c86c211691168f6833608e40b701980b24608eb602d80d602e827e4f780fd02ec0b6035837a0fb93ae0f894523ad949e019958e1d98bd63c19efe0b6930a58580b9035c0b601980b203580cb7a280c9035d4ce02d8eb64c2806602c948e03580f376e851656340d7527842e323836e52b81ba2599dba56383d21d9987a51440b7019806a89580b65358eb652780b2019842e5238db203593ae29c82de76e958e0f8876651483622f5a2ca3c1827e3e29f4a0b340d706580b5034c3ee76e40cb76e80ca0fd40b7019806a063406702c806600a80b61f380d248681c5034c06602c80b64f7806602d837a0f88a8a0428eb600a81be034951a54a874203540d3019802a02d87ce1d9837a0fb810a3ad835a93e812e0e98f02034828e58381ae0e380f5034df5e01980b60de83ee0428eb64fd93fa7ff81ae50e40b701980f202d810a3ad806602c813a4fa9622596935658a80d27a59509034c35e29ca14a1daa3be3c1a2ca06e9efe3e2827e8bca19a028979e58c80d2116a4ce81d413b04e802a1f387de1d983e24f0951a553952a0a382de562413b00aa4fa04b87ce1d9a1ca3c19efe04e828e5839b9a5c0413b4fd94366b093f904bd2e64d9829a4dc410b3ad806600a80b24c2947e52781964eb810a0de83e21f394521d982da2f58f067bf8f8a04b93de523412f4d38f8e36a97de52b410b0198eb600aa2560de83e20a940f74e8943a0a3960e5c140bb22694ad02dc196019c0b202e812e02d813a01994ce59493965b1972e50c80f687996ea0428b52552410b5819d3607b40f704b8066533810259480b650c828e5b192b64ac80ba1a880b2122850a5ca810a0c287920ef84667b1890e09d861e6bf9ae641c845e4ce9b21019c13a02d812e) (ReplayFast.packedGroup 6 0x38680be09f806a006802a1ce8122000870a1c3818a067920250ba23a03c8156037800a28d97fa1f69ce2092a55a0c480ba4978d4604f8c6e1278df6346a5d6871400b1c2819e88e80f2055806a00681f651f84721f6800a29f834e7c3818d037c70a04880be062819e88e80f200091c650b870e01a865e0378106720995e1298179041c06a000865e14f962246380021978ea61a99c0a6d9816e041419f000865e3d1819e155853e682419f000865e3d19a4214e9c81066c06a588418b01a80665f880f2055417b55893d20a3945905ccd7a3618151057d75a0a3810b46e943102fc002197812201a815e1c3810a51f80be3d19ee66b5410b1ce802a01a80021978122057a23a03c815604283da05c849e006915a0188a7e0d39f0e063817a542899a3ba904a066893e351818a353419b8158b4629793e105ec70e000817a197418f092a55a351818b31b8cc204a417304880bb02e9759042c122000865e01a810a05740f305c870e1c2806a00a800219787da05b80f205ec0be3d14173321929105bc24209284c61688d45057c5267b98ded055c15603495bd055c06a034812250c8002197812203494ce594841a3f09ee63d1401f007973d054c01e091414b0078351050c01e13b413f007822504ec01e20441370079d5904bc01e7b2412b0078bbd011c01e01141275c180d239796fd048c3e6000865e09c84021f741131c28e19042c70a1f64107168979a34f41030008ce903edabe2759b45010d16a01080f903fda4a1919a29010c64a01040fb45e999d03dce9a17140f311c965103adafe152999d031c01e006878a305936a03140e76c89cba1929ce9038c06a3c840df1c380bf02f856a0329c821559a09032c53a40640bf1b3864102dc0020ac409b249918e3d09a4a19199d9010e36271b403f000865e28d9ee64744037104840a915855d006d2160268042000840a00f801a00d840e10584ca02f819e2bb82c232180b502fc00219784120068215026c042000809a1e082b1026c0be4758002026865d02fc0420f2800248f877e0ac409b102840e105841a6f78ec66e84043000865e2eb84121028b9233a852d00ec01e104a27100bc4d296584c5007c09a0008bb202f8b8e094801e1fc8baa0108bba1fb803a00b92c65fba21e14881a633aa41656a80c902fc7ee0949082000801e00e819e19780be0948baa2e38d1a0a8937625d83f69a3923a0da8cea1159281032c002197801e2e38532149806a11540bf000865e03280be46190fe05d99bd035c5225e040cb0f4825243983ee02f82522cd984203287ea4b692b60189185032cb8e0008baa33a865e007845603287c646188ba35b92424b3801e010803a00b877638a40cb1ca865d026c25225d809a09440bf007803a068409b346937501bc5723da406701b80721eb8b4202f80ca02680665d3409b01b8072018800202f809a1eb80ca11c813203a835a2c2865e05d8e223ba904a41e80d605b811290240d707d84722a080021978b4242f80d64cb40cb01b80721df80be01880020268a823739eaa86086be0f9a266000806242f8b0a04c865e032904a3ba80de4c9835a3878391037cb0a04c81760e4835a54c833253c40cb2c2865e032817641e959258c80d710685d606a99d5032d37a2978b46256938502fc06e01c877e45f87ae2c28132018800219787ce1ce806a02f80ba3739eaa29f8e060d38f2a3829f0e35a8c4603293c25028a5e0358eea4128b462569411035c35a2c2809f0278391032deaa2c28132000865e29980ca0a3825654c94f2039841a0c6a23219840cb7aa8b0a000865e558921a58c8bbe0cc80e64d5830659188b644c40bb2c2813202e40bf01b813201c877e1f3806a1ce87ae2c280625af80bb03a847246e8a66095406f0008b4202f806e03287ce1f6806a0ac97e25d68dce86080ba02883f5032c06e2d087965d69eaa5e9a11652b8a7e35a81ba03e94bd01bc78e2d080ca4eb87ce0be945a4608002197806a0ac97e251f861a536975a1068a9a01b81ce42f86be0f9930a17592466f48e3e6f140cb5168b42000865e1f3806a5f8947e5d6841a7aa94ae03980ca429992d032c0be0c58b421f3945a01a947e5f8975a7aa94ae1f683f6000865e106824e39e81c26f840bf2d09f6e0f683d24c293ae0389eaa52b80de032945a04980be65140cb2d09f6e0f6930a0389eaa52b89660f493ae1e487ce5e9a11601a8a7e35a947e96981b902fc00219785d663b930902ed7a68458a7e573a445028c77e1f697a63218a7e135824e050409f060813e26640670f989e9000c0ca00080d653380ba028836a1d9809e552806a3df94328bd8f067bf82da4ad92b202f96ea03b806656f40ef29ba485028c0ba01aa25603280d6000814a5cb8eb65b18e1602e809e55287725ca8dae533835a01a850a5a282ea001862e50ca1ce0fa8a723c1a2ca7bf8f8a09f838286680a21ad844617c86ee68282ce1589c39038e2a25d640cb02e800202780ba0da80ca)) (q (ReplayFast.packedGroup 6 0x28d1d2000408b03f99d900dc03638794bd020c08200080560fb8cb67758bfe3009de2301802a1f380aa8e381f9020ccb600f8002020808a027856e100870e7758c062fb887e24995d60879382676408b32d80029a5800200f80a1020ccb6040808a02040a30288de215385426ef40a36829a2e14d99d9022ccb621f8101020c05600f8bfe2fb8c06000808a10087ce1e7859a020408b8898002027870e249821e88e80821688d4a09384d606d932d020c4ca125932d015c7de0a5800100fc00200f805639b8086451824a0228caa1f7821255c8d4901bc1265c04057000824200f805609d851e32d806e04a80822ff80a900fc06a6d0800202784029a18122062803e1c3856e28d403f000a68609d8402027806a048818a6d080b247c87da08b805600f887e054403f000840209d824601aa686048809e6d080b200f86261eb818a00a975a057810a0288fc102cc00209d84029a1806a048818a6d0809e072936a2ff8cae32a81e65ffa60a2b480b21cd87c603e40b300082769a18bfe10080561c187da08b8151028c002027841a09d84029a1824601a81220629b4219680b2072936a6a480d632a8f3a027806a00a9b0e19087061899b06028806638f95c102cdb121439af902ac2fe193800d029c1c62be405f28a8a2226a805d00dce1e04640230de83f2000a68600a802200d404767e9a0a1449a2d008c02a1f38de600883f2000a68616a816e34d80463018bfe57540473798022066800100dc0de130402300a87ce0fc80029a1853202a83e20fc80029a1802a14c80ea05990e21f383ee2cc80962fe823e06e85aa889879e3518b4e008815a058a38e02e8d963569f2d008c02a438823e14c80362cc84fe331a43e02ea38a023882a94c8045003c1fe0618202000820607d809e0fb83e29a1800e43885ba33480ea169802202981be260929a13580da02c9455008c1fa004802232d814604541bf061809e08181f6000a68600385ba1698059003c20607d8202000a68606183e202781c206f800e004807a07e820a07c897603788d1082c186027820608081c200081be00481fa01e81f69a180de02941fb32d8159070c3ee00082520b281ba07581f69a1853202e8c0e07085a6004807a016815a2d38ba698240b3000820607d817602c89a1036c0da6794147166815a13184ca3228145036c5d603699d612b98f1036c54e69f81fa64a40b3000820617598f203680b1081d3560348203027947e889822907fc09e1f741e72629e3d078c7a690d41b706d992d03bc2de03b41db0968001061c09e1f340e30388185072c1da000415b0728001033c372006405f0338045016c05a6558202017990503ac976346815a03a405b0828059056c1e2056800207b8cb634681e62fba26107bc02a9a18729079c9767758d45063cd4605bcd4a32d8bee775415b0568d1a25d816e351821a099416f25d8d1a05b8cbe13e9dd649a416f301828503ac93624c8a1689640c701a8c0e10080c601a823605b818e03a81fe42c81ee079820612e85a234f4207057807a637415f027802a05741ef01a81ee2a68a8236740eb03a9b2107bc06a08d816e07f801242c917601e818e0cf81e600a8c0e807834a29087c60488402031a1825d6973a5d3817668298f668a9a3208186a6661859e67b41df353838634f416f0a3829605b81ed017cd72017416f079802a2b384021f181de15b8b1e1cd96be05b429733384010a3cad20a381ef09d81ed0a3c28e1c484010a3c06a08d90b1087c53a03f420f76080520d24203083820263c420b082828d016d98e0878059043c10e31e41b712c8be5066ccb6775409f00a809e01a9651027c0b688e806601a962201a965e0a882960a6835a2c2800201a819a048873a8738f023ba809d066c06a51f819a01a93560a882960d68b0a0ba800201a873a05d83923b98eea75f904a87383a284b874e06d964a2d69635066c06606642a301a813251f413734581350a6c06a51f40d7371806a0068e0635e80d50a5c06a542428f35c998e07e9a190a1cbfa35042831d196c5038c50a038427714297b103dc50a03d402f142802d09cc50a42f407f142807d000c0021974057142805509ac50a7d5404b1428049097c50a94b425b142843d095c50a83d425314287c1092c50a83042471429201090c50a489423f142919508ec50a3b342371428ec9089c50a44642231428fb1086c50a91642171428fcd084c50a57641ff142a68107bc50a27041e71429f05077c50a0eb41db1429e21075c50a81c41d31428449073c50a87f41cb1429239071c50a98741c3142a2cd06fc50a90b41af1428add06ac50a53041a7142a11d068c50a8d2418f142a2d1062c50a7b9417f1429d9105ec50a762416f1429dad055c50a115413f142844d041c50a14140bf000865e27780bd037c0de03cc54214a9c39037da0a14499f902fc1ba02ec0ba02f85421519a7269d89b266b40bf05f855a47740bb72888761529b2a73c89b2742400b000865e) (ReplayFast.packedGroup 6 0x8746533806652390c64329efe3c380ee85293ae0f49451014c00a00180021d1873e51f94ce4608066523802a0a2975a8458c863638d7e53280524118efe24f801e352813a52b8d0a25394c5014d4da36e8e161d990ba3908cee020404b10480a6169805d00ee686067402f002807d00ac00a1f3402700080720a0401b14c800b00f800200280c6006809e00980e2039806a00281ce2e28086098801a00a82260698222078862500ac00a00e80b61c187d9009c06a002802615d8122062402700690b1002c00202d800a0068051002c03e04487da009802a00283da9a14027028801b01d803e01e80c6012802e009806a006809e02d870e1c2871240380ca0b2899e0d389ca29f8d867c3814901ec02e02280b5012c04a1c280b5012c02e02d804a022400b00283f5012c0b6031800a01a802e02d80261f6807a3218a3e031870e053809e00a8256012826a0fd8642809979a04380f501ee55a9a1402f02d809e01a802a1c3870a1c4871600b8d9e86b80c6267807a1f680ca403827e27189ca2be84f61bd975a059800a07783ce346896e0268bf228f891a04785d21548c9229184be1198eee87d826e0cb83127bf802a0f4813204282d24cb9ec65ce82de46b96e501ec02e031800a9a1402f00b8079026c02a02b402f01a80021c3870a02787da02680ea08e825e34f8d4e16b802e02a85a296040ab00a910674983f500bc00209385a200b409b00ea591022c08a02680021c3809e37f823a03a409b000806a03c8dfd022c00201ec70e0278a3615a809901dccbe02d406f0418d5a05e81b100dc0364e8404701b8531003c37a000800e0948045008e686000400f0fb82ca00880760038002055801207381d606e802a01e800e0008156004802a302807f05687cd01ec0021f381fa02e4077003800200881ce018c02a00f8531008c3ee0b2802a02a83ee0b2800e00aa5b2037400f018802a011800209480d200380221f783ee06ea6864e082ca97194d5018c0d6011c03e00080d207b403b01a9b4203ca559009c03a01a80462a680b200982fa08380b6000870e014c1220334047048802602c806a00ea3a2005a42a988870e0008222028403b04880b60148a9a7c3802602c806a4a9878200e848603082f60d28172479403b02d87824a9806a00980b200081d2014838a01f8a9a7c3801a00e82f60d2804635e8d864ed84fa04a403b02d92a6014807e00e806a00980b200081d201d809d00ec78201a802602c8002074838a2a69f0e006804635e8d860aa82b6054803a4ed4047000809e01a8f62095804601e8e82516404706e8002027802a018804613a81763b980da75f94ee570a1ce55d405302d806a00980b2014809e022800201de68600f80c9011c04601d408b0cd8ccd01fc06a0068135009c09e01a800202c8dfe085802601f97ba0488926175a686011807a5778089009dfde3709fa637f81220ff8a9a01a802501fc06a02c8dfe7f78dc27e997ba04883fe2a6807e009c626744802600582320d2407f01a800237f8216027807e000945a05da68602240b3845806a8608c86370800203180b26a4929238640a71c680a503dd45a04c95bd039c0f603940e3031809e03a80e242c40f752d851a45a40e31c380e103cc0862fe815503ac0e603a854a52d40cb032864103ac0ea66740cb0328f4503ada4a1929a29037c6360b3800d035cbfa6214093004813d01fc0364d1405b0168b4e165407b4c3803738c807e00d807a5d3407f01192e500dc07e03580360f881fd00dc0d601f93564c980924c293920a48a5a0d6800200d909a226a4f1035c07e02780464c2939604c97a101fc07e035807e00a93260f887dd035d30a4c981324e5407f01f804600080d64c2915a1d2819297840d718c802a75b93920b2a6864c28036971407f011839e0fd800200fa68600a92aa000406f3308d3d011c002011a2b22a0806e01f80d6019800e4c2936604c84a202c93264d082721dd841a6f787c66d140d701b8046000807e2a0a2b24c09352128840203582fa373a0025e9929e08580cd035c0468ac800201b807e4d49302128840275a93222a093621dd80b24d082721069bde1c280cf9a191d102cc34e033a1163218d86491808300f8d3d01bc0468ac806d01ec0224e7406f38c974d011c0460659395011c0624c24043010976a5de85465d84043010816a60e4043150855a612403f010800200d8082015803e0fc80d6010800201e8182015804600687c602c8c0603a814201b407b020803e00091d2015807a1f1804603783f20068c06050975901ec056020807a01040df0158046020803e00080de47480eb06880c684540df0fc80d700080de00140470158082010806a011807b0fc800203c8005011c036000404300080d60108caa775404302c80d6020805600f800203a804601a809e1f1857a031815609d801601e9a4a010862603da1e9011c04600040eb00080b2068806a011c08200f8045036cfbe56d40d730180b3020803e))))) (q (ReplayFast.packedGroup 4 0x28bfa04f8012008802a07e81aa023802605f8a8a01080560f88b32056801e3328cc200180160638b4e1c68045002c00e008803200f80020028dfe0068c0e024403300381da008402f0038022076806200940230098002003a686008803e000817e08f8c0e90f813e004801b00b8019008c002015a68600f800e05f823e06e83ee013801a023a38e04f802a2e18159001c29e1e28005003c02a008803e00685aa34f802a008803e006859a1698782000817a001800e10d80562cc879e1e6809606b823e01480320418ba600d805a012827a20a98de07a40531e0879e001803e000809608f81ba0fb879a0b1804e011c1ae00685a60078b3201184fe014806d011c01a05e8b320df8046014c05a00d4047086801e02940270098005002c00a011404f00280b9010c00a02f4027002a225007c00a010400700280060078026527401f0a2800a00180021cf874651f975a536805251691821f7801e0138c824cd898a37f803e9a1804604b404f24f80021d194ce019948e1db873e51f94ae01383d20db945261e94c9013d4ce019948e4eb804e52f401f002800600087465d687de533806652394da36e8e161db918200794ae0178e4233b803e351405f0028006) (ReplayFast.packedGroup 0 0x980d200f800600e8001001c02e0038002)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z149:=zu 3 0 [2,11,19] (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z180:=zu 3 1 [1,7,35] (by decide)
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
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z258:=zu 5 0 [7,1,13] (by decide)
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z276:=zu 5 1 [4,7,21] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z302:=zu 6 0 [7,4,14] (by decide)
  have Z305:=zu 6 0 [7,2,14] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z369:=zu 7 0 [5,23,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z375:=zl 7 0 [6,5,3,15,39] (by decide)
  have Z379:=zl 7 0 [5,3,15,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z381:=zu 7 1 [6,5,15] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z384:=zu 7 1 [6,3,15] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z388:=zu 7 1 [6,15,39] (by decide)
  have Z390:=zu 7 1 [5,3,15] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z394:=zu 7 1 [5,15,39] (by decide)
  have Z397:=zu 7 1 [3,15,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z429:=zl 8 0 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z460:=zu 9 0 [8,11,13] (by decide)
  have Z466:=zu 9 0 [8,13,41] (by decide)
  have Z470:=zu 9 0 [11,13,1] (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z477:=zu 9 0 [13,1,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z495:=zu 9 1 [8,25,41] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z592:=zu 11 1 [10,9,15] (by decide)
  have Z596:=zu 11 1 [10,15,3] (by decide)
  have Z602:=zu 11 1 [9,15,3] (by decide)
  have Z609:=zu 11 1 [15,3,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z688:=zu 13 0 [9,5,29] (by decide)
  have Z692:=zl 13 0 [12,15,9,5,29] (by decide)
  have Z693:=zl 13 0 [12,15,9,5,45] (by decide)
  have Z694:=zl 13 0 [12,15,9,29,45] (by decide)
  have Z695:=zl 13 0 [12,15,5,29,45] (by decide)
  have Z696:=zl 13 0 [12,9,5,29,45] (by decide)
  have Z697:=zl 13 0 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z756:=zu 14 1 [15,10,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z808:=zu 15 1 [14,11,7] (by decide)
  have Z809:=zu 15 1 [14,11,31] (by decide)
  have Z810:=zu 15 1 [14,11,47] (by decide)
  have Z811:=zu 15 1 [14,7,31] (by decide)
  have Z812:=zu 15 1 [14,7,47] (by decide)
  have Z813:=zu 15 1 [14,31,47] (by decide)
  have Z820:=zu 15 1 [11,7,31] (by decide)
  have Z821:=zu 15 1 [11,7,47] (by decide)
  have Z822:=zu 15 1 [11,31,47] (by decide)
  have Z823:=zu 15 1 [7,31,47] (by decide)
  have Z825:=zl 15 1 [14,13,11,7,47] (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z920:=zu 17 1 [19,21,25] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z981:=zu 18 1 [22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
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
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1071:=zu 20 1 [21,22,4] (by decide)
  have Z1072:=zu 20 1 [21,22,52] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1084:=zu 20 1 [22,4,52] (by decide)
  have Z1088:=zu 20 1 [28,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1109:=zu 21 0 [23,29,5] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1111:=zu 21 0 [23,5,53] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1115:=zu 21 0 [29,5,53] (by decide)
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1129:=zu 21 1 [20,29,5] (by decide)
  have Z1130:=zu 21 1 [20,29,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1138:=zu 21 1 [17,29,5] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1141:=zu 21 1 [29,5,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1185:=zu 22 1 [20,18,30] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1189:=zu 22 1 [20,30,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1191:=zu 22 1 [18,30,6] (by decide)
  have Z1192:=zu 22 1 [18,30,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1194:=zu 22 1 [30,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1225:=zl 23 0 [22,21,31,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1260:=zu 24 0 [25,28,8] (by decide)
  have Z1266:=zu 24 0 [26,28,8] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1290:=zu 24 1 [25,8,56] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1296:=zu 24 1 [26,8,56] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1307:=m.sepC 25 (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1338:=zu 25 1 [24,29,17] (by decide)
  have Z1339:=zu 25 1 [24,29,9] (by decide)
  have Z1340:=zu 25 1 [24,29,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1350:=zu 25 1 [29,17,9] (by decide)
  have Z1351:=zu 25 1 [29,17,57] (by decide)
  have Z1352:=zu 25 1 [29,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1354:=zl 25 1 [24,27,29,17,9] (by decide)
  have Z1355:=zl 25 1 [24,27,29,17,57] (by decide)
  have Z1356:=zl 25 1 [24,27,29,9,57] (by decide)
  have Z1357:=zl 25 1 [24,27,17,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1375:=zu 26 0 [24,18,58] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1384:=zl 26 0 [27,24,18,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1386:=zl 26 0 [24,30,18,10,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1398:=zu 26 1 [24,30,10] (by decide)
  have Z1399:=zu 26 1 [24,30,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1491:=zl 28 0 [29,24,20,12,60] (by decide)
  have Z1492:=zl 28 0 [30,24,20,12,60] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1500:=zu 28 1 [29,20,12] (by decide)
  have Z1501:=zu 28 1 [29,20,60] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1524:=zu 29 0 [28,25,21] (by decide)
  have Z1525:=zu 29 0 [28,25,13] (by decide)
  have Z1527:=zu 29 0 [28,21,13] (by decide)
  have Z1536:=zu 29 0 [25,21,13] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1546:=zu 29 1 [28,31,25] (by decide)
  have Z1547:=zu 29 1 [28,31,21] (by decide)
  have Z1550:=zu 29 1 [28,25,21] (by decide)
  have Z1556:=zu 29 1 [31,25,21] (by decide)
  have Z1570:=zl 29 1 [28,25,21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1594:=zl 30 0 [31,28,26,22,62] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1600:=zu 30 1 [31,28,22] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1602:=zu 30 1 [31,28,62] (by decide)
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1607:=zu 30 1 [31,22,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1609:=zu 30 1 [28,26,22] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1612:=zu 30 1 [28,22,14] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1654:=zu 31 1 [30,29,15] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1678:=m.sepC 32 (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1745:=zu 33 0 [35,41,49] (by decide)
  have Z1746:=zu 33 0 [35,41,1] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1838:=zu 35 0 [34,33,39] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1844:=zu 35 0 [34,39,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1883:=zu 35 1 [43,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1913:=zl 36 0 [37,38,32,52,4] (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1944:=zu 37 0 [36,39,33] (by decide)
  have Z1950:=zu 37 0 [36,33,5] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z1997:=zu 38 0 [39,36,34] (by decide)
  have Z1999:=zu 38 0 [39,36,54] (by decide)
  have Z2000:=zu 38 0 [39,36,6] (by decide)
  have Z2002:=zu 38 0 [39,34,54] (by decide)
  have Z2003:=zu 38 0 [39,34,6] (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2008:=zu 38 0 [36,34,54] (by decide)
  have Z2012:=zu 38 0 [36,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2023:=zu 38 1 [39,36,34] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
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
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2083:=zu 39 1 [38,47,55] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2085:=zu 39 1 [38,55,7] (by decide)
  have Z2092:=zu 39 1 [35,47,55] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2094:=zu 39 1 [35,55,7] (by decide)
  have Z2095:=zu 39 1 [47,55,7] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2195:=zu 41 1 [43,33,57] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
  have Z2200:=zu 41 1 [45,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2381:=zl 45 1 [47,41,37,61,13] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2457:=zl 47 0 [46,45,43,39,15] (by decide)
  have Z2474:=zu 47 1 [45,43,15] (by decide)
  have Z2476:=zu 47 1 [45,39,15] (by decide)
  have Z2479:=zu 47 1 [43,39,15] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2667:=zu 51 1 [49,55,19] (by decide)
  have Z2668:=zu 51 1 [49,59,35] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2672:=zu 51 1 [55,59,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2755:=zl 53 0 [52,55,49,61,37] (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2764:=zu 53 1 [52,55,21] (by decide)
  have Z2773:=zu 53 1 [55,49,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2817:=zu 54 1 [55,52,22] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  intro h16 h28 h62 h64 h78 h87 h88 h92 h96 h102 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u23 := (R u87 (m.sepC 22 (by decide)) 87)
  have u32 := (R u96 (m.sepC 31 (by decide)) 96)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u56 := (R u120 (m.sepC 55 (by decide)) 120)
  have u128 := (R u64 (m.sepC 63 (by decide)) 64)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s30476 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 41 1 (by decide)),bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [11,35,38] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1746,(zp false [17,29] [46] 0 1 (by decide)),Z1746,Z1746⟩,⟨bk113.1.2.2.2.1,(zp false [17,29,54] [] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩⟩,⟨⟨Z180,(zp true [7,62] [32] 0 1 (by decide)),Z180,Z180⟩,⟨Z1088,(zp true [14,25,38] [] 0 0 (by decide)),Z1088,Z1088⟩,⟨Z2008,(R (zp false [3,6,15] [] 0 0 (by decide)) u16 16),Z2008,Z2008⟩,⟨(R u120 (R u87 Z2817 87) 120),(zp false [29,51,54] [] 0 0 (by decide)),(R u120 (R u87 Z2817 87) 120),(R u120 (R u87 Z2817 87) 120)⟩⟩,⟨⟨Z357,(zp true [25,41] [32] 0 1 (by decide)),Z357,Z357⟩,⟨Z1278,(R (R (zp true [21,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1278,Z1278⟩,⟨bk43.1.2.1.2.2.1,(zp false [5,20,30] [] 0 0 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,(R (R (zl 59 1 [58,57,63,43,27] (by decide)) u92 92) u128 128)⟩,⟨⟨bk107.1.1.2.1.2.1,(R (zp true [7,13,47] [] 0 0 (by decide)) u78 78),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1492,(R (R (R (zp true [37,59,61] [] 0 0 (by decide)) u62 62) u102 102) u126 126),Z1492,Z1492⟩,⟨bk45.2.2.1.1.2.1,(R (zp false [9,23,29] [] 0 0 (by decide)) u88 88),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,(zb 14 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(m.conC 4 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨Z927,(R (zp true [13,14,26] [] 0 0 (by decide)) u78 78),Z927,Z927⟩,⟨Z1833,(R (zp false [23,30] [46] 0 1 (by decide)) u88 88),Z1833,Z1833⟩,⟨bk113.2.1.1.1.2.1,(R (zp false [20,23,30] [] 0 0 (by decide)) u88 88),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨bk1.2.2.1.1.1,(R (R (zp true [11,61] [32] 0 1 (by decide)) u62 62) u126 126),bk1.2.2.1.1.1,bk1.2.2.1.1.1⟩,⟨Z1109,(R (R (zp true [14,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1109,Z1109⟩,⟨Z2050,(zp false [3,20,29] [] 0 0 (by decide)),Z2050,Z2050⟩,(R u120 (R (zl 55 1 [54,53,51,39,23] (by decide)) u88 88) 120)⟩,⟨⟨Z390,(R (R (zp true [26,61] [32] 0 1 (by decide)) u62 62) u126 126),Z390,Z390⟩,⟨Z1315,(zp true [25,38,47] [] 0 0 (by decide)),Z1315,Z1315⟩,⟨bk107.2.1.1.2.1.2,(R (R (zp false [5,27,53] [] 0 0 (by decide)) u28 28) u92 92),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,(zl 62 0 [60,58,54,46,30] (by decide))⟩,⟨⟨Z613,(R (R (zp true [7,19,61] [] 0 0 (by decide)) u62 62) u126 126),Z613,Z613⟩,⟨Z1525,(R (R (zp false [3,27] [46] 0 1 (by decide)) u28 28) u92 92),Z1525,Z1525⟩,⟨Z2435,(R (zp false [15,17,24] [] 0 0 (by decide)) u16 16),Z2435,Z2435⟩,(zb 20 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zb 53 1 (by decide)),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨(R u87 Z981 87),(R (R (zp true [13,26,37] [] 0 0 (by decide)) u78 78) u102 102),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1882,(R (R (zp false [27,33] [46] 0 1 (by decide)) u28 28) u92 92),Z1882,Z1882⟩,⟨(R u120 Z2671 120),(R (R (R (zp false [23,27,53] [] 0 0 (by decide)) u28 28) u88 88) u92 92),(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨Z267,(R (R (R (zp true [13,61] [16] 1 0 (by decide)) u62 62) u78 78) u126 126),Z267,Z267⟩,⟨Z1141,(R (R (zp true [19,28,61] [] 0 0 (by decide)) u62 62) u126 126),Z1141,Z1141⟩,⟨(R u120 Z2092 120),(R (zp false [5,6,23] [] 0 0 (by decide)) u88 88),(R u120 Z2092 120),(R u120 Z2092 120)⟩,(zu 57 1 [56,41,25] (by decide))⟩,⟨⟨Z460,(R (zp true [37,38] [32] 0 1 (by decide)) u102 102),Z460,Z460⟩,⟨Z1351,(R (R (zp true [26,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1351,Z1351⟩,⟨bk107.2.1.2.1.1,(zp false [6,17,29] [] 0 0 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,(zb 0 5 (by decide))⟩,⟨⟨Z688,(R (zp true [7,37,59] [] 0 0 (by decide)) u102 102),Z688,Z688⟩,⟨(R u96 (R u87 Z1600 87) 96),(zp false [6,9] [40] 1 0 (by decide)),(R u96 (R u87 Z1600 87) 96),(R u96 (R u87 Z1600 87) 96)⟩,⟨bk113.1.1.1.2.1,(R (R (R (zp false [15,27,29] [] 0 0 (by decide)) u16 16) u28 28) u92 92),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,(zb 26 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 62 1 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z1031,(R (R (zp true [13,37,62] [] 0 0 (by decide)) u78 78) u102 102),Z1031,Z1031⟩,⟨Z1944,(zp false [29,53] [46] 0 1 (by decide)),Z1944,Z1944⟩,⟨bk113.2.2.1.2.2.1,(R (R (zp false [27,29,33] [] 0 0 (by decide)) u28 28) u92 92),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨Z309,(R (R (zp true [14,61] [32] 0 1 (by decide)) u62 62) u126 126),Z309,Z309⟩,⟨(R (R u87 Z1195 87) u88 88),(zp true [19,47,62] [] 0 0 (by decide)),(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z2195,(R (zp false [5,15,29] [] 0 0 (by decide)) u16 16),Z2195,Z2195⟩,bk107.2.2.2.2.1.1⟩,⟨⟨(R Z506 u78 78),(R (R (zp true [59,61] [32] 0 0 (by decide)) u62 62) u126 126),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1386,(zp true [28,47,59] [] 0 0 (by decide)),Z1386,Z1386⟩,⟨bk109.1.2.2.2.2.2,(R (zp false [9,15,29] [] 0 0 (by decide)) u16 16),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,(zb 7 5 (by decide))⟩,⟨⟨Z774,(R (R (zp true [11,14,61] [] 0 0 (by decide)) u62 62) u126 126),Z774,Z774⟩,⟨(R u87 Z1618 87),(zp false [9,39] [40] 1 0 (by decide)),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨Z2522,(R (zp false [17,23,29] [] 0 0 (by decide)) u88 88),Z2522,Z2522⟩,(zb 33 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 41 5 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨(R u113 bk65.1.2.2.2.2.2 113),(R (R (R (zp true [11,37,61] [] 0 0 (by decide)) u62 62) u102 102) u126 126),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1771,(R (zp false [18,23] [46] 0 1 (by decide)) u88 88),Z1771,Z1771⟩,⟨bk113.1.2.1.2.1,(R (R (zp false [18,24,27] [] 0 0 (by decide)) u28 28) u92 92),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨Z187,(zp true [11,21] [32] 0 1 (by decide)),Z187,Z187⟩,⟨Z1097,(zp true [14,26,35] [] 0 0 (by decide)),Z1097,Z1097⟩,⟨Z2020,(zp false [3,9,29] [] 0 0 (by decide)),Z2020,Z2020⟩,(R u120 (zu 54 1 [55,62,38] (by decide)) 120)⟩,⟨⟨Z365,(R (R (zp true [25,61] [16] 0 0 (by decide)) u62 62) u126 126),Z365,Z365⟩,⟨Z1284,(R (R (zp true [21,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1284,Z1284⟩,⟨bk107.1.2.2.2.2.2,(R (zp false [5,23,30] [] 0 0 (by decide)) u88 88),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,(m.sepC 60 (by decide))⟩,⟨⟨Z559,(zp true [7,14,19] [] 0 0 (by decide)),Z559,Z559⟩,⟨Z1500,(R (R (zp true [38,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1500,Z1500⟩,⟨bk45.2.1.2.1.2.2,(R (zp false [9,23,57] [] 0 0 (by decide)) u88 88),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩,(zb 14 5 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 47 3 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z933,(R (R (R (zp true [13,14,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z933,Z933⟩,⟨Z1844,(R (R (zp false [24,27] [40] 1 0 (by decide)) u28 28) u92 92),Z1844,Z1844⟩,⟨(R Z2651 u56 56),(R (R (zp false [20,27,53] [] 0 0 (by decide)) u28 28) u92 92),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(R (zp true [13,21] [32] 0 1 (by decide)) u78 78),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨Z1113,(R (R (zp true [14,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1113,Z1113⟩,⟨Z2056,(R (R (zp false [3,27,30] [] 0 0 (by decide)) u28 28) u92 92),Z2056,Z2056⟩,bk49.2.2.2.1.1⟩,⟨⟨(R Z400 u88 88),(zp true [28,47] [16] 1 0 (by decide)),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1325,(R (R (zp true [25,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1325,Z1325⟩,⟨bk43.2.1.2.1.2.1,(zp false [5,29,39] [] 0 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,(R (zl 62 1 [63,60,58,46,30] (by decide)) u128 128)⟩,⟨⟨(R Z617 u92 92),(zp true [7,25,47] [] 0 0 (by decide)),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R u96 Z1546 96),(zp false [3,53] [46] 0 1 (by decide)),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2479,(R (zp false [15,17,57] [] 0 0 (by decide)) u16 16),Z2479,Z2479⟩,(zb 23 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 54 0 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z992,(R (zp true [13,26,62] [] 0 0 (by decide)) u78 78),Z992,Z992⟩,⟨Z1886,(R (R (zp false [27,51] [46] 0 1 (by decide)) u28 28) u92 92),Z1886,Z1886⟩,⟨Z2678,(R (zp false [23,29,39] [] 0 0 (by decide)) u88 88),Z2678,Z2678⟩⟩,⟨⟨Z273,(zp true [14,25] [32] 0 1 (by decide)),Z273,Z273⟩,⟨(R Z1145 u88 88),(R (R (zp true [19,35,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z2097 u102 102),(zp false [5,6,53] [] 0 0 (by decide)),(R Z2097 u102 102),(R Z2097 u102 102)⟩,(zu 57 1 [49,41,25] (by decide))⟩,⟨⟨Z472,(R (zp true [37,62] [32] 0 1 (by decide)) u102 102),Z472,Z472⟩,⟨(R Z1355 u92 92),(R (R (zp true [26,59,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨bk107.2.1.1.2.2.2,(R (zp false [6,23,39] [] 0 0 (by decide)) u88 88),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,(zb 3 2 (by decide))⟩,⟨⟨(R Z695 u16 16),(R (R (zp true [7,41,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u96 Z1604 96),(R (R (zp false [6,27] [40] 1 0 (by decide)) u28 28) u92 92),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨bk113.1.1.1.1.2.1,(R (zp false [15,29,51] [] 0 0 (by decide)) u16 16),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,(zb 28 0 (by decide))⟩⟩,⟨⟨⟨Z141,(zb 63 0 (by decide)),Z141,Z141⟩,⟨(R (R Z1040 u88 88) u92 92),(R (zp true [13,47,62] [] 0 0 (by decide)) u78 78),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1959,(zp false [33,54] [40] 1 0 (by decide)),Z1959,Z1959⟩,⟨Z2734,(R (R (zp false [27,29,54] [] 0 0 (by decide)) u28 28) u92 92),Z2734,Z2734⟩⟩,⟨⟨Z330,(zp true [19,35] [32] 0 1 (by decide)),Z330,Z330⟩,⟨(R (R u87 Z1199 87) u88 88),(zp true [21,25,41] [] 0 0 (by decide)),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨Z2202,(zp false [5,17,20] [] 0 0 (by decide)),Z2202,Z2202⟩,bk107.2.2.2.1.1⟩,⟨⟨(R Z511 u78 78),(R (zp true [7,11,13] [] 0 0 (by decide)) u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R Z1407 u92 92),(R (R (zp true [28,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨bk109.1.2.2.1.2,(R (zp false [9,17,23] [] 0 0 (by decide)) u88 88),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,(zb 11 0 (by decide))⟩,⟨⟨(R u96 Z809 96),(R (R (zp true [11,19,61] [] 0 0 (by decide)) u62 62) u126 126),(R u96 Z809 96),(R u96 Z809 96)⟩,⟨(R (R u96 (R Z1674 u92 92) 96) u128 128),(R (R (zp false [15,23] [40] 0 0 (by decide)) u16 16) u88 88),(R (R u96 (R Z1674 u92 92) 96) u128 128),(R (R u96 (R Z1674 u92 92) 96) u128 128)⟩,⟨bk49.1.2.1.2.1,(R (zp false [17,23,54] [] 0 0 (by decide)) u88 88),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,(zb 35 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 42 3 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨Z905,(zp true [11,41,47] [] 0 0 (by decide)),Z905,Z905⟩,⟨(R Z1780 u102 102),(zp false [18,53] [46] 0 1 (by decide)),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨bk49.2.1.1.1.2.2,(R (R (zp false [18,27,51] [] 0 0 (by decide)) u28 28) u92 92),bk49.2.1.1.1.2.2,bk49.2.1.1.1.2.2⟩⟩,⟨⟨Z191,(zp true [11,35] [16] 1 0 (by decide)),Z191,Z191⟩,⟨Z1101,(zp true [14,28,47] [] 0 0 (by decide)),Z1101,Z1101⟩,⟨Z2026,(R (zp false [3,15,33] [] 0 0 (by decide)) u16 16),Z2026,Z2026⟩,(R u87 (zu 54 1 [52,62,22] (by decide)) 87)⟩,⟨⟨(R Z375 u16 16),(zp true [26,28] [32] 0 1 (by decide)),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1302,(R (R (zp true [25,26,61] [] 0 0 (by decide)) u62 62) u126 126),Z1302,Z1302⟩,⟨bk107.1.2.2.1.2.1,(R (zp false [5,23,53] [] 0 0 (by decide)) u88 88),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,bk109.2.2.2.2.1⟩,⟨⟨(R (R Z588 u16 16) u28 28),(zp true [7,14,47] [] 0 0 (by decide)),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1513,(R (R (zp true [41,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1513,Z1513⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(R (R (zp false [9,27,53] [] 0 0 (by decide)) u28 28) u92 92),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,(zb 17 4 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 48 2 (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨(R Z959 u23 23),(R (zp true [13,21,28] [] 0 0 (by decide)) u78 78),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1858,(zp false [24,30] [40] 1 0 (by decide)),Z1858,Z1858⟩,⟨(R u120 Z2660 120),(zp false [20,29,51] [] 0 0 (by decide)),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(R (zp true [13,26] [32] 0 1 (by decide)) u78 78),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1127,(R (R (zp true [19,25,61] [] 0 0 (by decide)) u62 62) u126 126),Z1127,Z1127⟩,⟨Z2064,(R (R (zp false [3,27,57] [] 0 0 (by decide)) u28 28) u92 92),Z2064,Z2064⟩,bk113.2.2.2.2.1.2⟩,⟨⟨(R Z405 u88 88),(zp true [35,38] [16] 1 0 (by decide)),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R Z1333 u28 28),(zp true [26,28,35] [] 0 0 (by decide)),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨bk43.2.1.2.2.2.2,(zp false [5,29,57] [] 0 0 (by decide)),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,(R u64 (R (R (R (zl 63 0 [62,61,59,55,31] (by decide)) u32 32) u56 56) u62 62) 64)⟩,⟨⟨bk45.1.1.1.2.2.1,(zp true [7,26,47] [] 0 0 (by decide)),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨(R (R Z1570 u78 78) u126 126),(R (zp false [5,23] [40] 1 0 (by decide)) u88 88),(R (R Z1570 u78 78) u126 126),(R (R Z1570 u78 78) u126 126)⟩,⟨(R Z2485 u128 128),(R (zp false [15,20,53] [] 0 0 (by decide)) u16 16),(R Z2485 u128 128),(R Z2485 u128 128)⟩,(zb 23 4 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(m.conC 2 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z999,(R (zp true [13,28,62] [] 0 0 (by decide)) u78 78),Z999,Z999⟩,⟨Z1890,(R (R (zp false [27,54] [46] 0 1 (by decide)) u28 28) u92 92),Z1890,Z1890⟩,⟨bk49.2.2.1.2.1,(R (zp false [23,29,57] [] 0 0 (by decide)) u88 88),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),(zp true [14,35] [32] 0 1 (by decide)),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨(R u87 Z1187 87),(R (R (R (zp true [19,37,61] [] 0 0 (by decide)) u62 62) u102 102) u126 126),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [5,9,29] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,(R (zl 57 1 [56,61,49,41,25] (by decide)) u126 126)⟩,⟨⟨Z485,(R (R (zp true [41,61] [32] 0 0 (by decide)) u62 62) u126 126),Z485,Z485⟩,⟨Z1360,(R (R (zp true [28,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z1360,Z1360⟩,⟨bk45.1.2.2.2.1,(zp false [6,29,39] [] 0 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,(zb 5 2 (by decide))⟩,⟨⟨(R Z746 u16 16),(R (R (zp true [7,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u96 Z1608 96),(zp false [6,54] [40] 1 0 (by decide)),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨bk113.1.1.2.1.1,(R (R (zp false [17,18,27] [] 0 0 (by decide)) u28 28) u92 92),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,(zb 29 0 (by decide))⟩⟩,⟨⟨⟨Z160,(R (zp true [7,13] [32] 0 1 (by decide)) u78 78),Z160,Z160⟩,⟨(R Z1065 u23 23),(zp true [14,19,35] [] 0 0 (by decide)),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1967,(zp false [53,57] [46] 0 1 (by decide)),Z1967,Z1967⟩,⟨(R u120 Z2764 120),(R (R (zp false [27,30,57] [] 0 0 (by decide)) u28 28) u92 92),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u87 Z336 87),(zp true [21,41] [16] 1 0 (by decide)),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R (R Z1224 u23 23) u56 56),(R (R (zp true [21,26,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R Z1224 u23 23) u56 56),(R (R Z1224 u23 23) u56 56)⟩,⟨Z2206,(zp false [5,17,30] [] 0 0 (by decide)),Z2206,Z2206⟩,bk107.2.2.1.2.2.1⟩,⟨⟨bk43.1.1.2.1.2.1,(zp true [7,11,35] [] 0 0 (by decide)),bk43.1.1.2.1.2.1,bk43.1.1.2.1.2.1⟩,⟨(R Z1411 u92 92),(R (R (zp true [35,41,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨bk109.1.2.1.2.2.2,(zp false [9,17,54] [] 0 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,(zb 11 5 (by decide))⟩,⟨⟨(R u96 Z813 96),(zp true [11,25,35] [] 0 0 (by decide)),(R u96 Z813 96),(R u96 Z813 96)⟩,⟨Z1678,(R (zp false [15,30] [40] 0 0 (by decide)) u16 16),Z1678,Z1678⟩,⟨bk49.1.2.2.2.2.2,(R (R (zp false [17,27,39] [] 0 0 (by decide)) u28 28) u92 92),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,(zb 37 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 44 1 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨Z922,(R (R (zp true [11,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z922,Z922⟩,⟨bk43.1.1.2.1.2.2,(zp false [20,57] [46] 0 1 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk113.2.1.2.1.2.1,(zp false [18,29,53] [] 0 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zp true [11,41] [32] 0 1 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨Z1105,(R (R (zp true [14,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z1105,Z1105⟩,⟨Z2046,(zp false [3,17,29] [] 0 0 (by decide)),Z2046,Z2046⟩,(R u120 (zu 55 1 [54,51,39] (by decide)) 120)⟩,⟨⟨Z383,(zp true [26,47] [16] 1 0 (by decide)),Z383,Z383⟩,⟨Z1307,(R (R (zp true [25,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z1307,Z1307⟩,⟨bk107.2.1.1.2.1.1,(R (R (zp false [5,27,30] [] 0 0 (by decide)) u28 28) u92 92),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,(m.sepC 62 (by decide))⟩,⟨⟨Z596,(zp true [7,19,28] [] 0 0 (by decide)),Z596,Z596⟩,⟨Z1517,(R (R (zp true [59,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1517,Z1517⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(zp false [9,33,39] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,(zb 18 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zb 51 2 (by decide)),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨Z970,(R (zp true [13,21,41] [] 0 0 (by decide)) u78 78),Z970,Z970⟩,⟨Z1873,(R (R (zp false [27,30] [40] 0 0 (by decide)) u28 28) u92 92),Z1873,Z1873⟩,⟨(R u120 Z2666 120),(R (R (R (zp false [23,27,29] [] 0 0 (by decide)) u28 28) u88 88) u92 92),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z258,(R (R (zp true [13,37] [32] 0 1 (by decide)) u78 78) u102 102),Z258,Z258⟩,⟨Z1131,(zp true [19,26,38] [] 0 0 (by decide)),Z1131,Z1131⟩,⟨Z2082,(zp false [3,29,53] [] 0 0 (by decide)),Z2082,Z2082⟩,(zu 57 0 [59,49,41] (by decide))⟩,⟨⟨bk65.2.2.2.2.2.2,(R (R (zp true [35,61] [16] 1 0 (by decide)) u62 62) u126 126),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1341,(R (R (zp true [26,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z1341,Z1341⟩,⟨bk43.2.2.1.1.1,(zp false [5,33,53] [] 0 0 (by decide)),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,(zb 0 2 (by decide))⟩,⟨⟨bk109.1.1.1.1.1,(R (R (zp true [7,28,61] [] 0 0 (by decide)) u62 62) u126 126),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1588,(zp false [5,33] [46] 0 1 (by decide)),Z1588,Z1588⟩,⟨bk49.1.1.1.2.2.1,(R (R (zp false [15,23,53] [] 0 0 (by decide)) u16 16) u88 88),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩,(zb 24 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(m.conC 1 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z1008,(R (R (zp true [13,37,38] [] 0 0 (by decide)) u78 78) u102 102),Z1008,Z1008⟩,⟨Z1913,(zp false [29,39] [40] 1 0 (by decide)),Z1913,Z1913⟩,⟨bk113.2.2.1.1.2.1,(R (R (zp false [24,27,30] [] 0 0 (by decide)) u28 28) u92 92),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨(R (R Z299 u78 78) u102 102),(zp true [14,47] [16] 1 0 (by decide)),(R (R Z299 u78 78) u102 102),(R (R Z299 u78 78) u102 102)⟩,⟨(R u87 Z1191 87),(zp true [19,38,62] [] 0 0 (by decide)),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2175,(R (zp false [5,15,17] [] 0 0 (by decide)) u16 16),Z2175,Z2175⟩,bk43.2.2.2.1.2.1⟩,⟨⟨Z499,(R (R (zp true [47,61] [16] 1 0 (by decide)) u62 62) u126 126),Z499,Z499⟩,⟨(R Z1382 u28 28),(R (zp true [28,37,62] [] 0 0 (by decide)) u102 102),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨bk45.1.2.1.2.2.2,(R (zp false [9,15,17] [] 0 0 (by decide)) u16 16),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,(zb 6 4 (by decide))⟩,⟨⟨Z750,(R (zp true [11,13,62] [] 0 0 (by decide)) u78 78),Z750,Z750⟩,⟨(R u87 Z1612 87),(R (zp false [9,23] [40] 1 0 (by decide)) u88 88),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨bk113.1.2.1.1.2.2,(zp false [17,20,29] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,(zb 33 0 (by decide))⟩⟩,⟨⟨⟨Z173,(R (zp true [7,37] [32] 0 1 (by decide)) u102 102),Z173,Z173⟩,⟨(R u87 Z1072 87),(R (R (zp true [14,19,61] [] 0 0 (by decide)) u62 62) u126 126),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z2000,(R (zp false [3,5,23] [] 0 0 (by decide)) u88 88),Z2000,Z2000⟩,⟨(R (R Z2809 u23 23) u56 56),(zp false [29,33,53] [] 0 0 (by decide)),(R (R Z2809 u23 23) u56 56),(R (R Z2809 u23 23) u56 56)⟩⟩,⟨⟨Z348,(zp true [25,26] [32] 0 1 (by decide)),Z348,Z348⟩,⟨Z1254,(R (R (zp true [21,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z1254,Z1254⟩,⟨bk43.1.2.2.2.1.1,(zp false [5,18,29] [] 0 0 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,(zu 59 1 [58,57,51] (by decide))⟩,⟨⟨bk107.1.1.1.1.1,(R (zp true [7,13,21] [] 0 0 (by decide)) u78 78),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1477,(R (R (zp true [35,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1477,Z1477⟩,⟨bk109.1.2.1.1.2,(R (R (zp false [9,20,27] [] 0 0 (by decide)) u28 28) u92 92),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,(zb 13 3 (by decide))⟩,⟨⟨(R u96 Z823 96),(zp true [11,26,38] [] 0 0 (by decide)),(R u96 Z823 96),(R u96 Z823 96)⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (zp false [17,23] [46] 0 1 (by decide)) u88 88),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.1.2.2.1.2.1,(zp false [17,29,33] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,(zb 38 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 41 2 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨(R u49 bk1.2.1.1.1.1 49),(zp true [11,35,41] [] 0 0 (by decide)),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1754,(zp false [17,30] [46] 0 1 (by decide)),Z1754,Z1754⟩,⟨bk113.1.2.2.1.2.2,(zp false [18,20,29] [] 0 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩⟩,⟨⟨Z184,(R (zp true [11,13] [32] 0 1 (by decide)) u78 78),Z184,Z184⟩,⟨Z1093,(zp true [14,25,47] [] 0 0 (by decide)),Z1093,Z1093⟩,⟨Z2012,(R (zp false [3,6,23] [] 0 0 (by decide)) u88 88),Z2012,Z2012⟩,⟨(R u120 Z2818 120),(zp false [29,53,54] [] 0 0 (by decide)),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z359,(zp true [25,47] [16] 1 0 (by decide)),Z359,Z359⟩,⟨Z1279,(zp true [21,41,47] [] 0 0 (by decide)),Z1279,Z1279⟩,⟨bk43.2.1.1.2.1.2,(zp false [5,20,53] [] 0 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,(R (zl 59 1 [58,57,51,43,27] (by decide)) u92 92)⟩,⟨⟨bk107.1.1.1.2.1.2,(R (zp true [7,13,59] [] 0 0 (by decide)) u78 78),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1493,(R (R (R (zp true [37,61,62] [] 0 0 (by decide)) u62 62) u102 102) u126 126),Z1493,Z1493⟩,⟨bk45.2.2.1.1.1,(R (zp false [9,23,30] [] 0 0 (by decide)) u88 88),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,(zb 14 2 (by decide))⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 47 0 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z930,(R (R (zp true [13,14,37] [] 0 0 (by decide)) u78 78) u102 102),Z930,Z930⟩,⟨Z1837,(R (zp false [23,39] [40] 1 0 (by decide)) u88 88),Z1837,Z1837⟩,⟨Z2628,(R (zp false [20,23,53] [] 0 0 (by decide)) u88 88),Z2628,Z2628⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(zp true [11,62] [32] 0 1 (by decide)),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨Z1110,(R (R (zp true [14,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1110,Z1110⟩,⟨Z2051,(R (R (R (zp false [3,23,27] [] 0 0 (by decide)) u28 28) u88 88) u92 92),Z2051,Z2051⟩,(R (R u120 (R (zl 55 1 [54,53,63,39,23] (by decide)) u88 88) 120) u128 128)⟩,⟨⟨Z392,(zp true [26,62] [32] 0 1 (by decide)),Z392,Z392⟩,⟨Z1316,(R (R (zp true [25,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1316,Z1316⟩,⟨(R u107 Z2241 107),(R (R (zp false [5,27,54] [] 0 0 (by decide)) u28 28) u92 92),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(zu 62 1 [60,58,54] (by decide))⟩,⟨⟨(R Z614 u92 92),(zp true [7,19,62] [] 0 0 (by decide)),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1527,(zp false [3,30] [46] 0 1 (by decide)),Z1527,Z1527⟩,⟨(R Z2457 u16 16),(R (R (R (zp false [15,17,27] [] 0 0 (by decide)) u16 16) u28 28) u92 92),(R Z2457 u16 16),(R Z2457 u16 16)⟩,(zb 20 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zb 53 2 (by decide)),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨Z986,(R (zp true [13,26,47] [] 0 0 (by decide)) u78 78),Z986,Z986⟩,⟨Z1883,(R (R (zp false [27,39] [40] 1 0 (by decide)) u28 28) u92 92),Z1883,Z1883⟩,⟨(R u120 Z2672 120),(R (R (R (zp false [23,27,57] [] 0 0 (by decide)) u28 28) u88 88) u92 92),(R u120 Z2672 120),(R u120 Z2672 120)⟩⟩,⟨⟨Z268,(R (R (R (zp true [13,61] [32] 0 1 (by decide)) u62 62) u78 78) u126 126),Z268,Z268⟩,⟨(R Z1142 u88 88),(zp true [19,28,62] [] 0 0 (by decide)),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2093,(R (R (zp false [5,6,27] [] 0 0 (by decide)) u28 28) u92 92),Z2093,Z2093⟩,(zu 57 1 [59,49,41] (by decide))⟩,⟨⟨Z466,(R (zp true [37,41] [32] 0 1 (by decide)) u102 102),Z466,Z466⟩,⟨Z1352,(R (R (zp true [26,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1352,Z1352⟩,⟨bk107.2.1.2.2.2.1,(zp false [6,18,29] [] 0 0 (by decide)),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,(m.conC 5 (by decide))⟩,⟨⟨(R Z692 u16 16),(R (R (R (zp true [7,37,61] [] 0 0 (by decide)) u62 62) u102 102) u126 126),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u96 Z1601 96),(zp false [6,17] [46] 0 1 (by decide)),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨bk113.1.1.1.2.2.1,(R (R (R (zp false [15,27,30] [] 0 0 (by decide)) u16 16) u28 28) u92 92),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,(zb 26 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 62 2 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨(R (R Z1036 u88 88) u92 92),(R (R (R (zp true [13,38,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1950,(zp false [29,54] [40] 1 0 (by decide)),Z1950,Z1950⟩,⟨bk113.2.1.2.2.2.2,(R (R (zp false [27,29,39] [] 0 0 (by decide)) u28 28) u92 92),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨(R Z323 u23 23),(zp true [14,62] [32] 0 1 (by decide)),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R (R u87 Z1196 87) u88 88),(R (R (zp true [19,59,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z2197,(R (zp false [5,15,33] [] 0 0 (by decide)) u16 16),Z2197,Z2197⟩,bk107.2.2.2.2.1.2⟩,⟨⟨(R Z507 u78 78),(R (R (zp true [59,61] [32] 0 1 (by decide)) u62 62) u126 126),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1397,(R (R (zp true [28,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1397,Z1397⟩,⟨bk109.1.2.2.2.2.1,(R (zp false [9,15,33] [] 0 0 (by decide)) u16 16),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,(zb 8 2 (by decide))⟩,⟨⟨Z775,(zp true [11,14,62] [] 0 0 (by decide)),Z775,Z775⟩,⟨(R u96 Z1654 96),(zp false [9,53] [40] 1 0 (by decide)),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨bk49.1.2.1.2.2.2,(R (zp false [17,23,30] [] 0 0 (by decide)) u88 88),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,(zb 35 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 42 0 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨(R u113 bk65.2.1.1.1.1 113),(R (zp true [11,37,62] [] 0 0 (by decide)) u102 102),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1772,(R (R (zp false [18,27] [40] 1 0 (by decide)) u28 28) u92 92),Z1772,Z1772⟩,⟨Z2575,(R (R (zp false [18,27,29] [] 0 0 (by decide)) u28 28) u92 92),Z2575,Z2575⟩⟩,⟨⟨Z188,(zp true [11,25] [32] 0 1 (by decide)),Z188,Z188⟩,⟨Z1098,(zp true [14,26,47] [] 0 0 (by decide)),Z1098,Z1098⟩,⟨Z2021,(R (R (zp false [3,15,23] [] 0 0 (by decide)) u16 16) u88 88),Z2021,Z2021⟩,(R u120 (R u87 (zu 54 1 [55,62,22] (by decide)) 87) 120)⟩,⟨⟨Z366,(R (R (zp true [25,61] [16] 1 0 (by decide)) u62 62) u126 126),Z366,Z366⟩,⟨Z1290,(R (R (zp true [21,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1290,Z1290⟩,⟨bk107.1.2.2.2.1.2,(R (zp false [5,23,33] [] 0 0 (by decide)) u88 88),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,bk45.2.2.2.2.1.2⟩,⟨⟨Z565,(zp true [7,14,21] [] 0 0 (by decide)),Z565,Z565⟩,⟨Z1501,(R (R (zp true [38,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1501,Z1501⟩,⟨bk45.2.1.2.1.1,(R (R (zp false [9,24,27] [] 0 0 (by decide)) u28 28) u92 92),bk45.2.1.2.1.1,bk45.2.1.2.1.1⟩,(zb 17 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(m.conC 10 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z934,(R (zp true [13,19,25] [] 0 0 (by decide)) u78 78),Z934,Z934⟩,⟨Z1849,(R (R (zp false [24,27] [46] 0 1 (by decide)) u28 28) u92 92),Z1849,Z1849⟩,⟨(R Z2653 u56 56),(R (R (zp false [20,27,57] [] 0 0 (by decide)) u28 28) u92 92),(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(R (zp true [13,25] [16] 1 0 (by decide)) u78 78),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨Z1114,(R (R (zp true [19,21,61] [] 0 0 (by decide)) u62 62) u126 126),Z1114,Z1114⟩,⟨Z2058,(R (R (zp false [3,27,39] [] 0 0 (by decide)) u28 28) u92 92),Z2058,Z2058⟩,bk113.2.2.2.1.2.2⟩,⟨⟨(R Z402 u88 88),(R (R (zp true [28,61] [16] 1 0 (by decide)) u62 62) u126 126),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1326,(zp true [25,47,62] [] 0 0 (by decide)),Z1326,Z1326⟩,⟨bk43.2.1.2.2.1.1,(zp false [5,29,51] [] 0 0 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,(R (zl 62 1 [63,60,54,46,30] (by decide)) u128 128)⟩,⟨⟨Z618,(R (R (zp true [7,25,61] [] 0 0 (by decide)) u62 62) u126 126),Z618,Z618⟩,⟨(R u96 Z1547 96),(zp false [3,57] [40] 1 0 (by decide)),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R Z2482 u128 128),(R (zp false [15,18,29] [] 0 0 (by decide)) u16 16),(R Z2482 u128 128),(R Z2482 u128 128)⟩,(zb 23 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(m.conC 3 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z993,(R (zp true [13,28,47] [] 0 0 (by decide)) u78 78),Z993,Z993⟩,⟨Z1887,(R (R (zp false [27,53] [40] 1 0 (by decide)) u28 28) u92 92),Z1887,Z1887⟩,⟨Z2681,(R (zp false [23,29,51] [] 0 0 (by decide)) u88 88),Z2681,Z2681⟩⟩,⟨⟨Z276,(zp true [14,26] [16] 1 0 (by decide)),Z276,Z276⟩,⟨(R Z1147 u88 88),(zp true [19,35,62] [] 0 0 (by decide)),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (zp false [5,9,15] [] 0 0 (by decide)) u16 16),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,(R (zl 57 1 [56,59,61,49,41] (by decide)) u126 126)⟩,⟨⟨Z475,(R (R (zp true [38,61] [32] 0 1 (by decide)) u62 62) u126 126),Z475,Z475⟩,⟨(R Z1356 u92 92),(R (R (zp true [26,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨bk107.2.1.1.2.2.1,(R (R (zp false [6,27,29] [] 0 0 (by decide)) u28 28) u92 92),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,(zb 3 4 (by decide))⟩,⟨⟨Z696,(R (R (zp true [7,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z696,Z696⟩,⟨(R u96 Z1605 96),(R (R (zp false [6,27] [46] 0 1 (by decide)) u28 28) u92 92),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨bk113.1.1.2.1.2.2,(R (zp false [15,29,53] [] 0 0 (by decide)) u16 16),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,(zb 28 1 (by decide))⟩⟩,⟨⟨⟨Z149,(zb 63 2 (by decide)),Z149,Z149⟩,⟨(R (R Z1041 u88 88) u92 92),(R (R (R (zp true [13,59,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1962,(zp false [39,54] [40] 1 0 (by decide)),Z1962,Z1962⟩,⟨(R (R Z2755 u56 56) u62 62),(R (R (zp false [27,29,57] [] 0 0 (by decide)) u28 28) u92 92),(R (R Z2755 u56 56) u62 62),(R (R Z2755 u56 56) u62 62)⟩⟩,⟨⟨(R u87 Z332 87),(R (R (zp true [19,61] [16] 1 0 (by decide)) u62 62) u126 126),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1213,(R (R (zp true [21,25,61] [] 0 0 (by decide)) u62 62) u126 126),Z1213,Z1213⟩,⟨Z2203,(R (zp false [5,17,23] [] 0 0 (by decide)) u88 88),Z2203,Z2203⟩,bk107.2.2.1.2.2.2⟩,⟨⟨Z512,(zp true [7,11,14] [] 0 0 (by decide)),Z512,Z512⟩,⟨(R Z1408 u92 92),(R (R (R (zp true [35,37,61] [] 0 0 (by decide)) u62 62) u102 102) u126 126),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨bk109.2.1.1.2.1,(R (R (zp false [9,17,27] [] 0 0 (by decide)) u28 28) u92 92),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,(zb 11 1 (by decide))⟩,⟨⟨Z810,(zp true [11,21,41] [] 0 0 (by decide)),Z810,Z810⟩,⟨(R (R u96 (R Z1675 u88 88) 96) u128 128),(R (zp false [15,24] [40] 1 0 (by decide)) u16 16),(R (R u96 (R Z1675 u88 88) 96) u128 128),(R (R u96 (R Z1675 u88 88) 96) u128 128)⟩,⟨bk49.1.2.2.2.1,(R (R (zp false [17,24,27] [] 0 0 (by decide)) u28 28) u92 92),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩,(zb 35 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 42 4 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨Z906,(zp true [11,41,59] [] 0 0 (by decide)),Z906,Z906⟩,⟨Z1781,(R (R (zp false [20,27] [40] 1 0 (by decide)) u28 28) u92 92),Z1781,Z1781⟩,⟨bk49.2.1.1.1.2.1,(zp false [18,29,33] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨Z192,(zp true [11,35] [32] 0 1 (by decide)),Z192,Z192⟩,⟨Z1102,(zp true [14,28,59] [] 0 0 (by decide)),Z1102,Z1102⟩,⟨Z2038,(R (zp false [3,15,39] [] 0 0 (by decide)) u16 16),Z2038,Z2038⟩,(R u87 (zu 54 1 [62,38,22] (by decide)) 87)⟩,⟨⟨(R Z379 u16 16),(zp true [26,35] [32] 0 1 (by decide)),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1304,(zp true [25,26,62] [] 0 0 (by decide)),Z1304,Z1304⟩,⟨bk107.1.2.2.1.2.2,(R (zp false [5,23,57] [] 0 0 (by decide)) u88 88),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,bk109.2.2.1.2.2.1⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R (R (zp true [7,14,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1514,(R (R (zp true [41,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1514,Z1514⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (R (zp false [9,27,57] [] 0 0 (by decide)) u28 28) u92 92),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,(zb 17 5 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 48 4 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨(R u87 Z967 87),(R (zp true [13,21,35] [] 0 0 (by decide)) u78 78),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1859,(zp false [24,54] [40] 1 0 (by decide)),Z1859,Z1859⟩,⟨Z2662,(zp false [20,29,53] [] 0 0 (by decide)),Z2662,Z2662⟩⟩,⟨⟨bk65.2.2.1.1.1,(R (zp true [13,28] [16] 1 0 (by decide)) u78 78),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1128,(zp true [19,26,28] [] 0 0 (by decide)),Z1128,Z1128⟩,⟨Z2067,(zp false [3,29,33] [] 0 0 (by decide)),Z2067,Z2067⟩,(zl 56 1 [57,58,60,40,24] (by decide))⟩,⟨⟨bk1.2.2.2.2.1.2,(zp true [35,38] [32] 0 1 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1338,(zp true [26,28,47] [] 0 0 (by decide)),Z1338,Z1338⟩,⟨bk43.2.1.2.2.1.2,(zp false [5,30,33] [] 0 0 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,(R u64 (R (R (R (zl 63 0 [61,59,55,47,31] (by decide)) u32 32) u56 56) u62 62) 64)⟩,⟨⟨bk45.1.1.2.1.2.2,(R (R (zp true [7,26,61] [] 0 0 (by decide)) u62 62) u126 126),bk45.1.1.2.1.2.2,bk45.1.1.2.1.2.2⟩,⟨Z1572,(R (R (zp false [5,27] [46] 0 1 (by decide)) u28 28) u92 92),Z1572,Z1572⟩,⟨(R Z2486 u128 128),(R (R (R (R (zp false [15,23,27] [] 0 0 (by decide)) u16 16) u28 28) u88 88) u92 92),(R Z2486 u128 128),(R Z2486 u128 128)⟩,(zb 23 5 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 59 2 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z1001,(R (R (zp true [13,35,37] [] 0 0 (by decide)) u78 78) u102 102),Z1001,Z1001⟩,⟨bk45.1.1.2.2.1,(R (R (zp false [27,57] [40] 1 0 (by decide)) u28 28) u92 92),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨bk49.2.1.2.2.1,(R (zp false [23,33,53] [] 0 0 (by decide)) u88 88),bk49.2.1.2.2.1,bk49.2.1.2.2.1⟩⟩,⟨⟨(R Z296 u102 102),(R (zp true [14,37] [32] 0 1 (by decide)) u102 102),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u87 Z1188 87),(R (zp true [19,37,62] [] 0 0 (by decide)) u102 102),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [5,9,33] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,(R (zl 57 1 [59,61,49,41,25] (by decide)) u126 126)⟩,⟨⟨Z488,(R (R (zp true [41,61] [32] 0 1 (by decide)) u62 62) u126 126),Z488,Z488⟩,⟨Z1371,(zp true [28,35,62] [] 0 0 (by decide)),Z1371,Z1371⟩,⟨bk45.2.1.1.1.1,(zp false [6,29,51] [] 0 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,(zb 5 4 (by decide))⟩,⟨⟨(R Z747 u16 16),(R (zp true [11,13,21] [] 0 0 (by decide)) u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u87 Z1609 87),(zp false [6,54] [46] 0 1 (by decide)),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨bk113.1.2.1.1.1,(zp false [17,18,29] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,(zb 30 0 (by decide))⟩⟩,⟨⟨⟨Z161,(zp true [7,14] [32] 0 1 (by decide)),Z161,Z161⟩,⟨Z1067,(R (zp true [14,19,37] [] 0 0 (by decide)) u102 102),Z1067,Z1067⟩,⟨Z1996,(zp false [3,5,6] [] 0 0 (by decide)),Z1996,Z1996⟩,⟨(R u120 Z2773 120),(R (R (zp false [27,33,57] [] 0 0 (by decide)) u28 28) u92 92),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u87 Z340 87),(zp true [21,41] [32] 0 1 (by decide)),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R (R (R Z1225 u23 23) u32 32) u56 56),(zp true [21,28,41] [] 0 0 (by decide)),(R (R (R Z1225 u23 23) u32 32) u56 56),(R (R (R Z1225 u23 23) u32 32) u56 56)⟩,⟨bk43.1.2.2.2.2.1,(zp false [5,17,51] [] 0 0 (by decide)),bk43.1.2.2.2.2.1,bk43.1.2.2.2.2.1⟩,(m.sepC 59 (by decide))⟩,⟨⟨bk43.1.1.1.2.1.2,(R (R (zp true [7,11,61] [] 0 0 (by decide)) u62 62) u126 126),bk43.1.1.1.2.1.2,bk43.1.1.1.2.1.2⟩,⟨Z1466,(zp true [35,47,59] [] 0 0 (by decide)),Z1466,Z1466⟩,⟨bk109.1.2.2.1.1,(R (R (zp false [9,18,27] [] 0 0 (by decide)) u28 28) u92 92),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,(zb 13 0 (by decide))⟩,⟨⟨(R u96 Z820 96),(zp true [11,25,38] [] 0 0 (by decide)),(R u96 Z820 96),(R u96 Z820 96)⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp false [15,39] [40] 0 0 (by decide)) u16 16),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk49.1.2.2.2.2.1,(R (R (zp false [17,27,51] [] 0 0 (by decide)) u28 28) u92 92),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,(zb 37 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(zb 44 2 (by decide)),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨Z923,(R (R (zp true [11,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z923,Z923⟩,⟨bk43.1.1.2.2.2.2,(R (R (R (zp false [23,27] [46] 0 1 (by decide)) u28 28) u88 88) u92 92),bk43.1.1.2.2.2.2,bk43.1.1.2.2.2.2⟩,⟨bk113.2.1.2.1.1,(zp false [18,29,54] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(R (R (zp true [11,61] [16] 0 0 (by decide)) u62 62) u126 126),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨Z1106,(zp true [14,35,62] [] 0 0 (by decide)),Z1106,Z1106⟩,⟨Z2047,(R (R (zp false [3,18,27] [] 0 0 (by decide)) u28 28) u92 92),Z2047,Z2047⟩,(R u120 (zu 55 1 [53,51,39] (by decide)) 120)⟩,⟨⟨Z384,(zp true [26,47] [32] 0 1 (by decide)),Z384,Z384⟩,⟨Z1312,(zp true [25,35,62] [] 0 0 (by decide)),Z1312,Z1312⟩,⟨bk107.2.1.1.1.2.1,(R (R (zp false [5,27,33] [] 0 0 (by decide)) u28 28) u92 92),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,(R u64 (zu 62 0 [63,60,54] (by decide)) 64)⟩,⟨⟨Z602,(R (zp true [7,19,37] [] 0 0 (by decide)) u102 102),Z602,Z602⟩,⟨Z1518,(zp false [3,5] [40] 0 0 (by decide)),Z1518,Z1518⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [9,33,57] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,(zb 18 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 51 4 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z971,(R (R (R (zp true [13,21,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z971,Z971⟩,⟨Z1875,(R (R (zp false [27,30] [40] 1 0 (by decide)) u28 28) u92 92),Z1875,Z1875⟩,⟨(R u120 Z2667 120),(R (R (R (zp false [23,27,30] [] 0 0 (by decide)) u28 28) u88 88) u92 92),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z261,(R (zp true [13,41] [16] 1 0 (by decide)) u78 78),Z261,Z261⟩,⟨Z1138,(zp true [19,26,47] [] 0 0 (by decide)),Z1138,Z1138⟩,⟨(R u120 Z2083 120),(zp false [3,29,54] [] 0 0 (by decide)),(R u120 Z2083 120),(R u120 Z2083 120)⟩,(zu 57 0 [59,41,25] (by decide))⟩,⟨⟨bk65.2.2.2.2.1.2,(R (R (zp true [35,61] [32] 0 1 (by decide)) u62 62) u126 126),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1342,(zp true [26,35,62] [] 0 0 (by decide)),Z1342,Z1342⟩,⟨bk107.2.1.2.1.2.2,(zp false [5,53,57] [] 0 0 (by decide)),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,(m.conC 2 (by decide))⟩,⟨⟨bk109.1.1.1.2.2.2,(zp true [7,28,62] [] 0 0 (by decide)),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1591,(zp false [5,51] [46] 0 1 (by decide)),Z1591,Z1591⟩,⟨bk49.1.1.2.1.2.1,(R (R (R (zp false [15,24,27] [] 0 0 (by decide)) u16 16) u28 28) u92 92),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,(zb 24 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(m.conC 7 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨Z1018,(R (R (zp true [13,37,47] [] 0 0 (by decide)) u78 78) u102 102),Z1018,Z1018⟩,⟨bk109.1.1.2.2.2.2,(zp false [29,51] [40] 1 0 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨bk113.2.2.1.1.1,(R (R (zp false [24,27,39] [] 0 0 (by decide)) u28 28) u92 92),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨Z300,(zp true [14,47] [32] 0 1 (by decide)),Z300,Z300⟩,⟨(R u87 Z1192 87),(R (R (zp true [19,41,61] [] 0 0 (by decide)) u62 62) u126 126),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2176,(R (zp false [5,15,20] [] 0 0 (by decide)) u16 16),Z2176,Z2176⟩,bk43.2.2.1.2.2.2⟩,⟨⟨Z500,(R (R (zp true [47,61] [32] 0 1 (by decide)) u62 62) u126 126),Z500,Z500⟩,⟨(R Z1383 u28 28),(zp true [28,38,47] [] 0 0 (by decide)),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨bk45.1.2.1.2.2.1,(R (R (zp false [9,15,23] [] 0 0 (by decide)) u16 16) u88 88),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,(zb 7 0 (by decide))⟩,⟨⟨Z756,(zp true [11,14,21] [] 0 0 (by decide)),Z756,Z756⟩,⟨Z1614,(R (R (zp false [9,27] [40] 1 0 (by decide)) u28 28) u92 92),Z1614,Z1614⟩,⟨bk113.1.2.1.1.2.1,(zp false [17,20,30] [] 0 0 (by decide)),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,(zb 33 1 (by decide))⟩⟩,⟨⟨⟨Z174,(zp true [7,47] [32] 0 1 (by decide)),Z174,Z174⟩,⟨(R u87 Z1082 87),(zp true [14,21,35] [] 0 0 (by decide)),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z2002,(R (R (zp false [3,5,27] [] 0 0 (by decide)) u28 28) u92 92),Z2002,Z2002⟩,⟨(R (R Z2810 u23 23) u56 56),(zp false [29,33,54] [] 0 0 (by decide)),(R (R Z2810 u23 23) u56 56),(R (R Z2810 u23 23) u56 56)⟩⟩,⟨⟨Z353,(zp true [25,28] [32] 0 1 (by decide)),Z353,Z353⟩,⟨Z1255,(R (zp true [21,37,41] [] 0 0 (by decide)) u102 102),Z1255,Z1255⟩,⟨bk43.1.2.2.1.2.1,(R (zp false [5,20,23] [] 0 0 (by decide)) u88 88),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,(zu 59 1 [57,51,43] (by decide))⟩,⟨⟨bk107.1.1.1.1.2.1,(R (zp true [7,13,28] [] 0 0 (by decide)) u78 78),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1489,(R (R (R (zp true [37,38,61] [] 0 0 (by decide)) u62 62) u102 102) u126 126),Z1489,Z1489⟩,⟨bk109.2.1.2.1.1,(zp false [9,20,53] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,(zb 13 4 (by decide))⟩,⟨⟨(R Z825 u78 78),(R (R (zp true [11,26,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1731,(R (R (zp false [17,27] [40] 1 0 (by decide)) u28 28) u92 92),Z1731,Z1731⟩,⟨bk113.1.2.1.2.2.2,(zp false [17,29,39] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,(zb 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(zb 41 3 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u113 bk65.1.2.2.2.1.2 113),(R (R (zp true [11,35,61] [] 0 0 (by decide)) u62 62) u126 126),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1755,(zp false [17,53] [40] 1 0 (by decide)),Z1755,Z1755⟩,⟨bk113.2.1.1.1.1,(R (R (R (zp false [18,23,27] [] 0 0 (by decide)) u28 28) u88 88) u92 92),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨Z185,(zp true [11,14] [16] 1 0 (by decide)),Z185,Z185⟩,⟨Z1095,(R (R (zp true [14,25,61] [] 0 0 (by decide)) u62 62) u126 126),Z1095,Z1095⟩,⟨Z2017,(zp false [3,6,29] [] 0 0 (by decide)),Z2017,Z2017⟩,⟨(R u120 Z2819 120),(zp false [29,53,57] [] 0 0 (by decide)),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨Z360,(zp true [25,59] [16] 1 0 (by decide)),Z360,Z360⟩,⟨Z1281,(R (R (zp true [21,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1281,Z1281⟩,⟨(R u43 Z2225 43),(R (R (R (zp false [5,23,27] [] 0 0 (by decide)) u28 28) u88 88) u92 92),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R (R (zl 59 1 [58,63,51,43,27] (by decide)) u92 92) u128 128)⟩,⟨⟨bk107.1.1.1.2.2.1,(R (R (R (zp true [7,13,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1494,(R (R (zp true [38,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1494,Z1494⟩,⟨bk45.2.1.2.2.2.2,(R (zp false [9,23,53] [] 0 0 (by decide)) u88 88),bk45.2.1.2.2.2.2,bk45.2.1.2.2.2.2⟩,(zb 14 3 (by decide))⟩⟩,⟨⟨⟨Z35,(zb 47 1 (by decide)),Z35,Z35⟩,⟨Z931,(R (zp true [13,14,47] [] 0 0 (by decide)) u78 78),Z931,Z931⟩,⟨Z1838,(R (zp false [23,53] [40] 1 0 (by decide)) u88 88),Z1838,Z1838⟩,⟨Z2648,(R (R (zp false [20,24,27] [] 0 0 (by decide)) u28 28) u92 92),Z2648,Z2648⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(R (zp true [13,14] [32] 0 1 (by decide)) u78 78),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨Z1111,(R (R (zp true [14,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1111,Z1111⟩,⟨Z2053,(R (zp false [3,23,29] [] 0 0 (by decide)) u88 88),Z2053,Z2053⟩,(R (R u120 (R (zl 55 1 [54,51,63,39,23] (by decide)) u88 88) 120) u128 128)⟩,⟨⟨Z394,(zp true [28,35] [32] 0 1 (by decide)),Z394,Z394⟩,⟨Z1317,(zp true [25,38,62] [] 0 0 (by decide)),Z1317,Z1317⟩,⟨Z2242,(R (R (zp false [5,27,57] [] 0 0 (by decide)) u28 28) u92 92),Z2242,Z2242⟩,(zu 62 1 [60,58,30] (by decide))⟩,⟨⟨(R Z615 u92 92),(zp true [7,21,35] [] 0 0 (by decide)),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1536,(zp false [3,33] [40] 1 0 (by decide)),Z1536,Z1536⟩,⟨Z2474,(R (zp false [15,17,29] [] 0 0 (by decide)) u16 16),Z2474,Z2474⟩,(zb 20 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 53 4 (by decide)),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨Z989,(R (zp true [13,26,59] [] 0 0 (by decide)) u78 78),Z989,Z989⟩,⟨Z1884,(R (R (zp false [27,39] [46] 0 1 (by decide)) u28 28) u92 92),Z1884,Z1884⟩,⟨(R u120 Z2673 120),(R (zp false [23,29,30] [] 0 0 (by decide)) u88 88),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z270,(R (zp true [13,62] [32] 0 1 (by decide)) u78 78),Z270,Z270⟩,⟨(R Z1143 u88 88),(R (zp true [19,35,37] [] 0 0 (by decide)) u102 102),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u120 Z2094 120),(zp false [5,6,29] [] 0 0 (by decide)),(R u120 Z2094 120),(R u120 Z2094 120)⟩,(zu 57 1 [59,49,25] (by decide))⟩,⟨⟨Z470,(R (R (R (zp true [37,61] [16] 1 0 (by decide)) u62 62) u102 102) u126 126),Z470,Z470⟩,⟨Z1353,(R (R (zp true [26,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1353,Z1353⟩,⟨bk107.2.1.2.2.2.2,(zp false [6,20,29] [] 0 0 (by decide)),bk107.2.1.2.2.2.2,bk107.2.1.2.2.2.2⟩,(m.conC 11 (by decide))⟩,⟨⟨(R Z693 u16 16),(R (zp true [7,37,62] [] 0 0 (by decide)) u102 102),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u96 Z1602 96),(R (zp false [6,23] [46] 0 1 (by decide)) u88 88),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨bk113.1.1.1.2.2.2,(R (R (R (zp false [15,27,51] [] 0 0 (by decide)) u16 16) u28 28) u92 92),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,(zb 26 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 62 4 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨(R (R Z1037 u88 88) u92 92),(R (R (R (zp true [13,41,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1955,(zp false [30,53] [46] 0 1 (by decide)),Z1955,Z1955⟩,⟨bk113.2.1.2.2.2.1,(R (R (zp false [27,29,51] [] 0 0 (by decide)) u28 28) u92 92),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨Z328,(zp true [19,25] [32] 0 1 (by decide)),Z328,Z328⟩,⟨(R (R u87 Z1197 87) u88 88),(R (R (zp true [19,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z2200,(R (zp false [5,15,39] [] 0 0 (by decide)) u16 16),Z2200,Z2200⟩,bk107.2.2.2.1.2.2⟩,⟨⟨(R Z508 u78 78),(R (R (zp true [61,62] [16] 1 0 (by decide)) u62 62) u126 126),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1398,(zp true [28,47,62] [] 0 0 (by decide)),Z1398,Z1398⟩,⟨bk109.1.2.2.2.1,(R (zp false [9,15,39] [] 0 0 (by decide)) u16 16),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,(zb 9 2 (by decide))⟩,⟨⟨Z776,(zp true [11,19,26] [] 0 0 (by decide)),Z776,Z776⟩,⟨(R u96 (R (R Z1672 u88 88) u92 92) 96),(zp false [9,53] [46] 0 1 (by decide)),(R u96 (R (R Z1672 u88 88) u92 92) 96),(R u96 (R (R Z1672 u88 88) u92 92) 96)⟩,⟨bk49.1.2.2.1.1,(R (zp false [17,23,51] [] 0 0 (by decide)) u88 88),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,(zb 35 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 42 1 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨Z894,(R (R (zp true [11,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z894,Z894⟩,⟨(R Z1778 u102 102),(R (R (zp false [18,27] [46] 0 1 (by decide)) u28 28) u92 92),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨bk49.2.1.2.1.2.1,(R (R (zp false [18,27,30] [] 0 0 (by decide)) u28 28) u92 92),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨Z189,(zp true [11,26] [32] 0 1 (by decide)),Z189,Z189⟩,⟨Z1099,(R (R (zp true [14,26,61] [] 0 0 (by decide)) u62 62) u126 126),Z1099,Z1099⟩,⟨Z2023,(R (R (R (zp false [3,15,27] [] 0 0 (by decide)) u16 16) u28 28) u92 92),Z2023,Z2023⟩,(R u120 (R u87 (zu 54 1 [55,38,22] (by decide)) 87) 120)⟩,⟨⟨Z369,(R (R (zp true [25,61] [32] 0 1 (by decide)) u62 62) u126 126),Z369,Z369⟩,⟨Z1293,(zp true [25,26,38] [] 0 0 (by decide)),Z1293,Z1293⟩,⟨bk107.2.1.1.1.1,(R (zp false [5,23,39] [] 0 0 (by decide)) u88 88),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,bk109.2.2.2.2.2.2⟩,⟨⟨(R (R Z586 u16 16) u28 28),(zp true [7,14,25] [] 0 0 (by decide)),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1506,(zp true [41,47,59] [] 0 0 (by decide)),Z1506,Z1506⟩,⟨bk109.2.2.1.1.1,(R (R (zp false [9,27,29] [] 0 0 (by decide)) u28 28) u92 92),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,(zb 17 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 47 5 (by decide)),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨Z936,(R (R (R (zp true [13,19,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z936,Z936⟩,⟨Z1850,(zp false [24,29] [40] 1 0 (by decide)),Z1850,Z1850⟩,⟨(R Z2654 u56 56),(zp false [20,29,33] [] 0 0 (by decide)),(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(R (zp true [13,25] [32] 0 1 (by decide)) u78 78),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1115,(R (zp true [19,25,37] [] 0 0 (by decide)) u102 102),Z1115,Z1115⟩,⟨Z2060,(R (R (zp false [3,27,51] [] 0 0 (by decide)) u28 28) u92 92),Z2060,Z2060⟩,bk113.2.2.2.2.1.1⟩,⟨⟨(R Z403 u88 88),(R (R (zp true [28,61] [32] 0 1 (by decide)) u62 62) u126 126),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1327,(R (R (zp true [25,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1327,Z1327⟩,⟨bk43.2.1.2.1.1,(zp false [5,29,53] [] 0 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,(R (zl 62 1 [63,58,54,46,30] (by decide)) u128 128)⟩,⟨⟨bk45.1.1.1.1.1,(zp true [7,26,28] [] 0 0 (by decide)),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨Z1550,(zp false [5,9] [46] 0 1 (by decide)),Z1550,Z1550⟩,⟨Z2483,(R (R (zp false [15,20,23] [] 0 0 (by decide)) u16 16) u88 88),Z2483,Z2483⟩,(zb 23 2 (by decide))⟩⟩,⟨⟨⟨Z87,(zb 54 5 (by decide)),Z87,Z87⟩,⟨Z995,(R (zp true [13,28,59] [] 0 0 (by decide)) u78 78),Z995,Z995⟩,⟨Z1888,(R (R (zp false [27,53] [46] 0 1 (by decide)) u28 28) u92 92),Z1888,Z1888⟩,⟨bk49.2.2.1.1.2.2,(R (zp false [23,29,53] [] 0 0 (by decide)) u88 88),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨Z285,(zp true [14,26] [32] 0 1 (by decide)),Z285,Z285⟩,⟨(R u87 Z1185 87),(R (zp true [19,37,38] [] 0 0 (by decide)) u102 102),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u45 bk43.1.2.1.2.1.2 45),(R (zp false [5,9,23] [] 0 0 (by decide)) u88 88),(R u45 bk43.1.2.1.2.1.2 45),(R u45 bk43.1.2.1.2.1.2 45)⟩,(R (zl 57 1 [56,59,61,49,25] (by decide)) u126 126)⟩,⟨⟨Z477,(R (R (zp true [41,61] [16] 0 0 (by decide)) u62 62) u126 126),Z477,Z477⟩,⟨(R Z1357 u92 92),(zp true [28,35,38] [] 0 0 (by decide)),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨bk107.2.2.1.1.1,(R (R (zp false [6,27,30] [] 0 0 (by decide)) u28 28) u92 92),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,(zb 5 0 (by decide))⟩,⟨⟨(R Z697 u16 16),(zp true [7,47,62] [] 0 0 (by decide)),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R u96 (R u87 Z1606 87) 96),(zp false [6,30] [46] 0 1 (by decide)),(R u96 (R u87 Z1606 87) 96),(R u96 (R u87 Z1606 87) 96)⟩,⟨bk113.1.1.2.2.1,(R (zp false [15,29,57] [] 0 0 (by decide)) u16 16),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,(zb 28 2 (by decide))⟩⟩,⟨⟨⟨Z158,(zb 63 3 (by decide)),Z158,Z158⟩,⟨Z1042,(R (R (R (zp true [13,61,62] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1042,Z1042⟩,⟨Z1964,(zp false [51,53] [46] 0 1 (by decide)),Z1964,Z1964⟩,⟨(R (R Z2756 u56 56) u62 62),(R (R (zp false [27,30,51] [] 0 0 (by decide)) u28 28) u92 92),(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨(R u87 Z334 87),(R (R (zp true [19,61] [32] 0 1 (by decide)) u62 62) u126 126),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R (R Z1222 u23 23) u32 32),(zp true [21,26,28] [] 0 0 (by decide)),(R (R Z1222 u23 23) u32 32),(R (R Z1222 u23 23) u32 32)⟩,⟨Z2204,(R (R (zp false [5,17,27] [] 0 0 (by decide)) u28 28) u92 92),Z2204,Z2204⟩,bk107.2.2.2.2.2.2⟩,⟨⟨bk43.1.1.1.1.1,(zp true [7,11,21] [] 0 0 (by decide)),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨(R Z1409 u92 92),(R (R (zp true [35,38,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨bk109.2.1.1.2.2.2,(zp false [9,17,30] [] 0 0 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,(zb 11 2 (by decide))⟩,⟨⟨(R u96 Z811 96),(zp true [11,21,47] [] 0 0 (by decide)),(R u96 Z811 96),(R u96 Z811 96)⟩,⟨(R (R u96 (R (R Z1676 u88 88) u92 92) 96) u128 128),(R (R (R (zp false [15,27] [40] 1 0 (by decide)) u16 16) u28 28) u92 92),(R (R u96 (R (R Z1676 u88 88) u92 92) 96) u128 128),(R (R u96 (R (R Z1676 u88 88) u92 92) 96) u128 128)⟩,⟨bk49.1.2.2.1.2.2,(R (R (zp false [17,27,29] [] 0 0 (by decide)) u28 28) u92 92),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,(zb 36 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 42 5 (by decide)),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨Z908,(R (R (zp true [11,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z908,Z908⟩,⟨(R Z1782 u102 102),(R (R (zp false [20,27] [46] 0 1 (by decide)) u28 28) u92 92),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨bk113.2.1.2.1.2.2,(zp false [18,29,39] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨Z193,(R (zp true [11,37] [32] 0 1 (by decide)) u102 102),Z193,Z193⟩,⟨Z1103,(R (R (zp true [14,28,61] [] 0 0 (by decide)) u62 62) u126 126),Z1103,Z1103⟩,⟨Z2043,(R (zp false [3,17,23] [] 0 0 (by decide)) u88 88),Z2043,Z2043⟩,(R u120 (zu 55 1 [54,53,51] (by decide)) 120)⟩,⟨⟨Z380,(R (zp true [26,37] [32] 0 1 (by decide)) u102 102),Z380,Z380⟩,⟨Z1305,(R (R (zp true [25,28,61] [] 0 0 (by decide)) u62 62) u126 126),Z1305,Z1305⟩,⟨bk107.1.2.2.1.1,(R (R (zp false [5,24,27] [] 0 0 (by decide)) u28 28) u92 92),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,bk109.2.2.1.2.1⟩,⟨⟨(R (R Z591 u16 16) u28 28),(zp true [7,19,25] [] 0 0 (by decide)),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1515,(R (R (zp true [47,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1515,Z1515⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [9,29,53] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,(zb 18 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 48 5 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨(R u87 Z968 87),(R (R (zp true [13,21,37] [] 0 0 (by decide)) u78 78) u102 102),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1862,(R (R (zp false [27,29] [40] 1 0 (by decide)) u28 28) u92 92),Z1862,Z1862⟩,⟨Z2663,(zp false [20,29,54] [] 0 0 (by decide)),Z2663,Z2663⟩⟩,⟨⟨Z244,(R (zp true [13,28] [32] 0 1 (by decide)) u78 78),Z244,Z244⟩,⟨Z1129,(zp true [19,26,35] [] 0 0 (by decide)),Z1129,Z1129⟩,⟨Z2080,(zp false [3,29,39] [] 0 0 (by decide)),Z2080,Z2080⟩,(m.sepC 57 (by decide))⟩,⟨⟨Z429,(zp true [35,41] [16] 1 0 (by decide)),Z429,Z429⟩,⟨Z1339,(R (R (zp true [26,28,61] [] 0 0 (by decide)) u62 62) u126 126),Z1339,Z1339⟩,⟨bk43.2.1.1.2.2.2,(zp false [5,30,53] [] 0 0 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,(m.conC 0 (by decide))⟩,⟨⟨bk109.1.1.1.2.1,(zp true [7,26,62] [] 0 0 (by decide)),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1584,(zp false [5,29] [40] 1 0 (by decide)),Z1584,Z1584⟩,⟨bk49.1.1.1.1.2.2,(R (R (zp false [15,23,29] [] 0 0 (by decide)) u16 16) u88 88),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,(zb 24 0 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(m.conC 8 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z1002,(R (zp true [13,35,59] [] 0 0 (by decide)) u78 78),Z1002,Z1002⟩,⟨bk45.1.1.2.2.2.1,(R (R (zp false [27,57] [46] 0 1 (by decide)) u28 28) u92 92),bk45.1.1.2.2.2.1,bk45.1.1.2.2.2.1⟩,⟨bk113.2.2.1.2.1,(R (zp false [23,53,57] [] 0 0 (by decide)) u88 88),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),(zp true [14,38] [16] 1 0 (by decide)),(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨(R u87 Z1189 87),(zp true [19,38,59] [] 0 0 (by decide)),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [5,9,39] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,(m.sepC 58 (by decide))⟩,⟨⟨Z489,(zp true [41,62] [32] 0 1 (by decide)),Z489,Z489⟩,⟨Z1375,(R (zp true [28,37,47] [] 0 0 (by decide)) u102 102),Z1375,Z1375⟩,⟨bk45.1.2.2.1.2.2,(zp false [6,29,53] [] 0 0 (by decide)),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,(zb 5 5 (by decide))⟩,⟨⟨(R Z748 u16 16),(R (R (zp true [11,13,37] [] 0 0 (by decide)) u78 78) u102 102),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1610,(zp false [9,17] [40] 1 0 (by decide)),Z1610,Z1610⟩,⟨bk113.1.1.2.2.2.2,(R (zp false [17,20,23] [] 0 0 (by decide)) u88 88),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,(m.conC 5 (by decide))⟩⟩,⟨⟨⟨Z164,(zp true [7,26] [32] 0 1 (by decide)),Z164,Z164⟩,⟨(R u87 Z1070 87),(zp true [14,19,38] [] 0 0 (by decide)),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1997,(zp false [3,5,9] [] 0 0 (by decide)),Z1997,Z1997⟩,⟨(R (R Z2785 u102 102) u126 126),(R (R (zp false [27,53,57] [] 0 0 (by decide)) u28 28) u92 92),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨(R u87 Z343 87),(R (R (zp true [21,61] [16] 1 0 (by decide)) u62 62) u126 126),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R (R (R Z1226 u23 23) u32 32) u56 56),(R (R (zp true [21,28,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R (R Z1226 u23 23) u32 32) u56 56),(R (R (R Z1226 u23 23) u32 32) u56 56)⟩,⟨bk43.1.2.2.2.1.2,(zp false [5,17,53] [] 0 0 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,(R u64 (zu 59 0 [57,63,51] (by decide)) 64)⟩,⟨⟨bk43.1.1.1.2.2.1,(zp true [7,11,62] [] 0 0 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1468,(R (R (zp true [35,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1468,Z1468⟩,⟨bk109.1.2.1.2.2.1,(zp false [9,18,29] [] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,(zb 13 1 (by decide))⟩,⟨⟨Z821,(R (R (zp true [11,25,61] [] 0 0 (by decide)) u62 62) u126 126),Z821,Z821⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (zp false [15,54] [40] 1 0 (by decide)) u16 16),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk49.1.2.1.1.2.2,(R (R (zp false [17,27,53] [] 0 0 (by decide)) u28 28) u92 92),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,(zb 38 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.2,(zb 44 4 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨Z924,(R (R (zp true [11,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z924,Z924⟩,⟨bk107.1.1.2.1.2.2,(R (zp false [23,29] [40] 1 0 (by decide)) u88 88),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk113.2.1.1.1.2.2,(R (R (R (zp false [20,23,27] [] 0 0 (by decide)) u28 28) u88 88) u92 92),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨bk1.2.2.1.2.1.1,(R (R (zp true [11,61] [16] 1 0 (by decide)) u62 62) u126 126),bk1.2.2.1.2.1.1,bk1.2.2.1.2.1.1⟩,⟨Z1107,(R (R (R (zp true [14,37,61] [] 0 0 (by decide)) u62 62) u102 102) u126 126),Z1107,Z1107⟩,⟨Z2048,(zp false [3,18,29] [] 0 0 (by decide)),Z2048,Z2048⟩,(R (R u120 (zl 55 1 [54,53,51,63,39] (by decide)) 120) u128 128)⟩,⟨⟨Z386,(zp true [26,59] [16] 1 0 (by decide)),Z386,Z386⟩,⟨Z1313,(R (zp true [25,37,47] [] 0 0 (by decide)) u102 102),Z1313,Z1313⟩,⟨bk107.1.2.1.2.2.2,(R (R (zp false [5,27,39] [] 0 0 (by decide)) u28 28) u92 92),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,(R u64 (zu 62 0 [63,58,30] (by decide)) 64)⟩,⟨⟨Z609,(zp true [7,19,38] [] 0 0 (by decide)),Z609,Z609⟩,⟨Z1519,(zp false [3,5] [46] 0 1 (by decide)),Z1519,Z1519⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(R (zp false [15,17,20] [] 0 0 (by decide)) u16 16),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,(zb 20 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 51 5 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨(R u87 Z979 87),(R (zp true [13,21,62] [] 0 0 (by decide)) u78 78),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1876,(R (R (zp false [27,30] [46] 0 1 (by decide)) u28 28) u92 92),Z1876,Z1876⟩,⟨Z2668,(R (R (R (zp false [23,27,39] [] 0 0 (by decide)) u28 28) u88 88) u92 92),Z2668,Z2668⟩⟩,⟨⟨Z262,(R (zp true [13,41] [32] 0 1 (by decide)) u78 78),Z262,Z262⟩,⟨Z1139,(R (R (zp true [19,26,61] [] 0 0 (by decide)) u62 62) u126 126),Z1139,Z1139⟩,⟨Z2084,(zp false [3,30,33] [] 0 0 (by decide)),Z2084,Z2084⟩,(zu 57 1 [56,59,41] (by decide))⟩,⟨⟨bk65.2.2.2.2.1.1,(zp true [35,62] [16] 1 0 (by decide)),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨Z1343,(R (R (R (zp true [26,37,61] [] 0 0 (by decide)) u62 62) u102 102) u126 126),Z1343,Z1343⟩,⟨bk107.2.1.2.1.2.1,(R (R (zp false [6,15,23] [] 0 0 (by decide)) u16 16) u88 88),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,(m.conC 3 (by decide))⟩,⟨⟨bk109.1.1.1.2.2.1,(R (R (zp true [7,35,61] [] 0 0 (by decide)) u62 62) u126 126),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨(R (R Z1594 u23 23) u32 32),(zp false [5,53] [40] 1 0 (by decide)),(R (R Z1594 u23 23) u32 32),(R (R Z1594 u23 23) u32 32)⟩,⟨bk49.1.1.2.2.2.2,(R (zp false [15,24,29] [] 0 0 (by decide)) u16 16),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,(zb 25 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 62 0 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z1019,(R (R (zp true [13,37,59] [] 0 0 (by decide)) u78 78) u102 102),Z1019,Z1019⟩,⟨bk109.1.1.2.2.2.1,(zp false [29,51] [46] 0 1 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨bk113.2.2.2.1.1,(R (R (zp false [24,27,53] [] 0 0 (by decide)) u28 28) u92 92),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨Z302,(zp true [14,59] [16] 1 0 (by decide)),Z302,Z302⟩,⟨(R u87 Z1193 87),(zp true [19,41,62] [] 0 0 (by decide)),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2177,(R (R (zp false [5,15,23] [] 0 0 (by decide)) u16 16) u88 88),Z2177,Z2177⟩,bk43.2.2.2.2.2.1⟩,⟨⟨Z501,(R (R (zp true [59,61] [16] 0 0 (by decide)) u62 62) u126 126),Z501,Z501⟩,⟨(R Z1384 u28 28),(R (R (zp true [28,38,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨bk45.1.2.1.2.1,(R (zp false [9,15,24] [] 0 0 (by decide)) u16 16),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,(zb 7 1 (by decide))⟩,⟨⟨Z772,(zp true [11,14,25] [] 0 0 (by decide)),Z772,Z772⟩,⟨(R u87 Z1615 87),(R (R (zp false [9,27] [46] 0 1 (by decide)) u28 28) u92 92),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨bk113.1.1.1.1.1,(zp false [17,20,53] [] 0 0 (by decide)),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,(zb 33 2 (by decide))⟩⟩,⟨⟨⟨Z178,(R (R (zp true [7,61] [16] 1 0 (by decide)) u62 62) u126 126),Z178,Z178⟩,⟨(R u87 Z1083 87),(R (zp true [14,21,37] [] 0 0 (by decide)) u102 102),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z2003,(zp false [3,5,29] [] 0 0 (by decide)),Z2003,Z2003⟩,⟨(R u120 Z2815 120),(zp false [29,39,54] [] 0 0 (by decide)),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z354,(zp true [25,35] [32] 0 1 (by decide)),Z354,Z354⟩,⟨Z1260,(R (R (R (zp true [21,37,61] [] 0 0 (by decide)) u62 62) u102 102) u126 126),Z1260,Z1260⟩,⟨bk43.1.2.2.1.1,(R (R (zp false [5,20,27] [] 0 0 (by decide)) u28 28) u92 92),bk43.1.2.2.1.1,bk43.1.2.2.1.1⟩,(R (zl 59 1 [58,57,63,51,43] (by decide)) u128 128)⟩,⟨⟨bk107.1.1.1.1.2.2,(R (zp true [7,13,35] [] 0 0 (by decide)) u78 78),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1490,(R (R (R (zp true [37,41,61] [] 0 0 (by decide)) u62 62) u102 102) u126 126),Z1490,Z1490⟩,⟨(R u109 Z2328 109),(zp false [9,20,57] [] 0 0 (by decide)),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(zb 13 5 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (R (zp true [11,28,61] [] 0 0 (by decide)) u62 62) u126 126),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1742,(R (R (zp false [17,27] [46] 0 1 (by decide)) u28 28) u92 92),Z1742,Z1742⟩,⟨bk113.1.2.1.2.2.1,(zp false [17,29,51] [] 0 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,(zb 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 41 4 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [11,35,62] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1756,(zp false [17,54] [46] 0 1 (by decide)),Z1756,Z1756⟩,⟨bk113.1.2.2.2.2.2,(R (zp false [18,23,29] [] 0 0 (by decide)) u88 88),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨Z186,(zp true [11,14] [32] 0 1 (by decide)),Z186,Z186⟩,⟨Z1096,(zp true [14,25,62] [] 0 0 (by decide)),Z1096,Z1096⟩,⟨Z2018,(R (R (zp false [3,9,27] [] 0 0 (by decide)) u28 28) u92 92),Z2018,Z2018⟩,(R u120 (R u87 (zu 54 1 [55,50,22] (by decide)) 87) 120)⟩,⟨⟨Z363,(zp true [25,59] [32] 0 1 (by decide)),Z363,Z363⟩,⟨Z1283,(R (R (zp true [21,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1283,Z1283⟩,⟨bk107.1.2.2.2.2.1,(R (zp false [5,23,29] [] 0 0 (by decide)) u88 88),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,(R (R (zl 59 1 [57,63,51,43,27] (by decide)) u92 92) u128 128)⟩,⟨⟨bk107.1.1.1.2.2.2,(R (zp true [7,13,62] [] 0 0 (by decide)) u78 78),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1497,(R (R (zp true [38,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1497,Z1497⟩,⟨bk45.2.1.2.2.1,(R (zp false [9,23,54] [] 0 0 (by decide)) u88 88),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,(zb 14 4 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 47 2 (by decide)),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨Z932,(R (zp true [13,14,59] [] 0 0 (by decide)) u78 78),Z932,Z932⟩,⟨Z1841,(R (zp false [23,54] [46] 0 1 (by decide)) u88 88),Z1841,Z1841⟩,⟨(R Z2650 u56 56),(R (R (zp false [20,27,29] [] 0 0 (by decide)) u28 28) u92 92),(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(R (zp true [13,21] [16] 1 0 (by decide)) u78 78),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨Z1112,(R (R (zp true [14,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1112,Z1112⟩,⟨Z2054,(R (R (zp false [3,27,29] [] 0 0 (by decide)) u28 28) u92 92),Z2054,Z2054⟩,(R (R u120 (R (zl 55 1 [53,51,63,39,23] (by decide)) u88 88) 120) u128 128)⟩,⟨⟨Z397,(R (zp true [28,37] [32] 0 1 (by decide)) u102 102),Z397,Z397⟩,⟨Z1324,(R (R (zp true [25,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1324,Z1324⟩,⟨bk43.2.1.2.1.2.2,(zp false [5,29,33] [] 0 0 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,(R (zl 62 1 [63,60,58,54,46] (by decide)) u128 128)⟩,⟨⟨(R Z616 u92 92),(R (R (zp true [7,21,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R Z1540 u32 32),(zp false [3,51] [46] 0 1 (by decide)),(R Z1540 u32 32),(R Z1540 u32 32)⟩,⟨Z2476,(R (zp false [15,17,53] [] 0 0 (by decide)) u16 16),Z2476,Z2476⟩,(zb 20 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 53 5 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z990,(R (R (R (zp true [13,26,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z990,Z990⟩,⟨Z1885,(R (R (zp false [27,51] [40] 1 0 (by decide)) u28 28) u92 92),Z1885,Z1885⟩,⟨Z2674,(R (zp false [23,29,33] [] 0 0 (by decide)) u88 88),Z2674,Z2674⟩⟩,⟨⟨Z272,(zp true [14,25] [16] 1 0 (by decide)),Z272,Z272⟩,⟨(R Z1144 u88 88),(zp true [19,35,38] [] 0 0 (by decide)),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u120 Z2095 120),(zp false [5,6,39] [] 0 0 (by decide)),(R u120 Z2095 120),(R u120 Z2095 120)⟩,(zu 57 1 [59,41,25] (by decide))⟩,⟨⟨Z471,(R (R (R (zp true [37,61] [32] 0 1 (by decide)) u62 62) u102 102) u126 126),Z471,Z471⟩,⟨(R Z1354 u92 92),(zp true [26,47,62] [] 0 0 (by decide)),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨bk107.2.1.2.2.1.2,(R (zp false [6,23,29] [] 0 0 (by decide)) u88 88),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,(zb 3 0 (by decide))⟩,⟨⟨(R Z694 u16 16),(R (R (zp true [7,38,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u96 (R u87 Z1603 87) 96),(zp false [6,24] [40] 1 0 (by decide)),(R u96 (R u87 Z1603 87) 96),(R u96 (R u87 Z1603 87) 96)⟩,⟨bk113.1.1.1.1.2.2,(R (R (R (zp false [15,27,57] [] 0 0 (by decide)) u16 16) u28 28) u92 92),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,(zb 26 4 (by decide))⟩⟩,⟨⟨⟨Z139,(zb 62 5 (by decide)),Z139,Z139⟩,⟨(R Z1038 u88 88),(R (R (R (zp true [13,47,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1956,(zp false [33,53] [46] 0 1 (by decide)),Z1956,Z1956⟩,⟨Z2731,(R (R (zp false [27,29,53] [] 0 0 (by decide)) u28 28) u92 92),Z2731,Z2731⟩⟩,⟨⟨(R u87 Z329 87),(zp true [19,28] [32] 0 1 (by decide)),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R (R u87 Z1198 87) u88 88),(zp true [21,25,38] [] 0 0 (by decide)),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨Z2201,(R (zp false [5,15,53] [] 0 0 (by decide)) u16 16),Z2201,Z2201⟩,bk107.2.2.2.1.2.1⟩,⟨⟨(R Z510 u78 78),(R (R (zp true [61,62] [32] 0 1 (by decide)) u62 62) u126 126),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1399,(R (R (zp true [28,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1399,Z1399⟩,⟨bk109.2.1.1.1.1,(zp false [9,17,20] [] 0 0 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,(zb 9 5 (by decide))⟩,⟨⟨Z808,(zp true [11,19,38] [] 0 0 (by decide)),Z808,Z808⟩,⟨(R (R u96 (R (R Z1673 u88 88) u92 92) 96) u128 128),(zp false [9,54] [40] 1 0 (by decide)),(R (R u96 (R (R Z1673 u88 88) u92 92) 96) u128 128),(R (R u96 (R (R Z1673 u88 88) u92 92) 96) u128 128)⟩,⟨bk49.1.2.1.2.2.1,(R (zp false [17,23,53] [] 0 0 (by decide)) u88 88),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,(zb 35 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 42 2 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨Z904,(zp true [11,38,62] [] 0 0 (by decide)),Z904,Z904⟩,⟨(R Z1779 u102 102),(zp false [18,39] [40] 1 0 (by decide)),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨bk49.2.1.1.2.2.2,(R (R (zp false [18,27,39] [] 0 0 (by decide)) u28 28) u92 92),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨Z190,(zp true [11,28] [32] 0 1 (by decide)),Z190,Z190⟩,⟨Z1100,(zp true [14,28,41] [] 0 0 (by decide)),Z1100,Z1100⟩,⟨Z2025,(R (zp false [3,15,29] [] 0 0 (by decide)) u16 16),Z2025,Z2025⟩,(zu 54 1 [52,62,38] (by decide))⟩,⟨⟨Z372,(zp true [25,62] [32] 0 1 (by decide)),Z372,Z372⟩,⟨Z1296,(zp true [25,26,47] [] 0 0 (by decide)),Z1296,Z1296⟩,⟨bk107.1.2.2.2.1.1,(R (zp false [5,23,51] [] 0 0 (by decide)) u88 88),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,bk109.2.2.2.2.2.1⟩,⟨⟨(R Z587 u16 16),(zp true [7,14,35] [] 0 0 (by decide)),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1507,(R (R (zp true [41,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1507,Z1507⟩,⟨(R (R (R Z2381 u78 78) u102 102) u126 126),(R (R (zp false [9,27,51] [] 0 0 (by decide)) u28 28) u92 92),(R (R (R Z2381 u78 78) u102 102) u126 126),(R (R (R Z2381 u78 78) u102 102) u126 126)⟩,(zb 17 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 48 0 (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨(R Z958 u23 23),(R (zp true [13,21,26] [] 0 0 (by decide)) u78 78),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1853,(zp false [24,30] [40] 0 0 (by decide)),Z1853,Z1853⟩,⟨(R u120 Z2659 120),(zp false [20,29,39] [] 0 0 (by decide)),(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨bk65.2.2.2.1.1,(R (zp true [13,26] [16] 1 0 (by decide)) u78 78),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1126,(zp true [19,25,38] [] 0 0 (by decide)),Z1126,Z1126⟩,⟨Z2062,(R (R (zp false [3,27,53] [] 0 0 (by decide)) u28 28) u92 92),Z2062,Z2062⟩,bk113.2.2.2.1.2.1⟩,⟨⟨(R Z404 u88 88),(R (zp true [35,37] [32] 0 1 (by decide)) u102 102),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R Z1330 u28 28),(R (R (zp true [25,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨bk43.2.1.2.2.2.1,(zp false [5,29,54] [] 0 0 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,(R u64 (zu 63 0 [62,59,47] (by decide)) 64)⟩,⟨⟨bk45.1.1.1.1.2.1,(zp true [7,26,35] [] 0 0 (by decide)),bk45.1.1.1.1.2.1,bk45.1.1.1.1.2.1⟩,⟨(R u96 Z1556 96),(zp false [5,17] [46] 0 1 (by decide)),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R Z2484 u128 128),(R (R (R (zp false [15,20,27] [] 0 0 (by decide)) u16 16) u28 28) u92 92),(R Z2484 u128 128),(R Z2484 u128 128)⟩,(zb 23 3 (by decide))⟩⟩,⟨⟨⟨Z88,(m.conC 9 (by decide)),Z88,Z88⟩,⟨Z996,(R (R (R (zp true [13,28,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z996,Z996⟩,⟨Z1889,(R (R (zp false [27,54] [40] 1 0 (by decide)) u28 28) u92 92),Z1889,Z1889⟩,⟨bk49.2.1.2.2.2.2,(R (zp false [23,29,54] [] 0 0 (by decide)) u88 88),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨(R Z294 u78 78),(zp true [14,35] [16] 1 0 (by decide)),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u87 Z1186 87),(R (zp true [19,37,59] [] 0 0 (by decide)) u102 102),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (R (zp false [5,9,27] [] 0 0 (by decide)) u28 28) u92 92),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,(R (zl 57 1 [56,59,61,41,25] (by decide)) u126 126)⟩,⟨⟨Z478,(R (R (zp true [41,61] [16] 1 0 (by decide)) u62 62) u126 126),Z478,Z478⟩,⟨(R Z1359 u92 92),(zp true [28,35,47] [] 0 0 (by decide)),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨bk45.1.2.2.2.2.1,(zp false [6,29,33] [] 0 0 (by decide)),bk45.1.2.2.2.2.1,bk45.1.2.2.2.2.1⟩,(zb 5 1 (by decide))⟩,⟨⟨Z724,(R (R (zp true [7,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z724,Z724⟩,⟨(R u96 (R u87 Z1607 87) 96),(zp false [6,39] [46] 0 1 (by decide)),(R u96 (R u87 Z1607 87) 96),(R u96 (R u87 Z1607 87) 96)⟩,⟨bk113.1.1.2.1.2.1,(R (zp false [15,33,39] [] 0 0 (by decide)) u16 16),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,(zb 28 4 (by decide))⟩⟩,⟨⟨⟨Z159,(zp true [7,11] [32] 0 1 (by decide)),Z159,Z159⟩,⟨(R Z1063 u23 23),(zp true [14,19,25] [] 0 0 (by decide)),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1965,(zp false [53,54] [46] 0 1 (by decide)),Z1965,Z1965⟩,⟨(R Z2757 u56 56),(R (R (zp false [27,30,53] [] 0 0 (by decide)) u28 28) u92 92),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z335,(zp true [19,62] [32] 0 1 (by decide)),Z335,Z335⟩,⟨(R (R (R Z1223 u23 23) u32 32) u56 56),(zp true [21,26,41] [] 0 0 (by decide)),(R (R (R Z1223 u23 23) u32 32) u56 56),(R (R (R Z1223 u23 23) u32 32) u56 56)⟩,⟨Z2205,(zp false [5,17,29] [] 0 0 (by decide)),Z2205,Z2205⟩,bk107.2.2.2.2.2.1⟩,⟨⟨bk43.1.1.1.1.2.2,(zp true [7,11,28] [] 0 0 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨(R Z1410 u92 92),(zp true [35,38,62] [] 0 0 (by decide)),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨bk109.2.1.1.1.2,(zp false [9,17,53] [] 0 0 (by decide)),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,(zb 11 3 (by decide))⟩,⟨⟨Z812,(R (R (zp true [11,21,61] [] 0 0 (by decide)) u62 62) u126 126),Z812,Z812⟩,⟨(R (R u96 (R (R Z1677 u88 88) u92 92) 96) u128 128),(R (R (R (zp false [15,27] [46] 0 1 (by decide)) u16 16) u28 28) u92 92),(R (R u96 (R (R Z1677 u88 88) u92 92) 96) u128 128),(R (R u96 (R (R Z1677 u88 88) u92 92) 96) u128 128)⟩,⟨bk49.1.2.2.1.2.1,(R (R (zp false [17,27,30] [] 0 0 (by decide)) u28 28) u92 92),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,(zb 37 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 44 0 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z920,(zp true [11,47,59] [] 0 0 (by decide)),Z920,Z920⟩,⟨Z1784,(zp false [20,33] [46] 0 1 (by decide)),Z1784,Z1784⟩,⟨bk113.2.1.2.2.1,(zp false [18,29,51] [] 0 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨Z194,(zp true [11,38] [16] 1 0 (by decide)),Z194,Z194⟩,⟨Z1104,(zp true [14,35,59] [] 0 0 (by decide)),Z1104,Z1104⟩,⟨Z2044,(R (R (zp false [3,17,27] [] 0 0 (by decide)) u28 28) u92 92),Z2044,Z2044⟩,(R u120 (zu 55 1 [54,53,39] (by decide)) 120)⟩,⟨⟨Z381,(zp true [26,41] [32] 0 1 (by decide)),Z381,Z381⟩,⟨Z1306,(zp true [25,35,47] [] 0 0 (by decide)),Z1306,Z1306⟩,⟨bk107.2.1.1.1.2.2,(R (R (zp false [5,27,29] [] 0 0 (by decide)) u28 28) u92 92),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,(R (zl 60 1 [61,62,56,52,28] (by decide)) u126 126)⟩,⟨⟨Z592,(zp true [7,19,26] [] 0 0 (by decide)),Z592,Z592⟩,⟨Z1516,(R (R (zp true [47,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1516,Z1516⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [9,29,54] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,(zb 18 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 51 0 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨(R u87 Z969 87),(R (zp true [13,21,38] [] 0 0 (by decide)) u78 78),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1863,(R (R (zp false [27,29] [46] 0 1 (by decide)) u28 28) u92 92),Z1863,Z1863⟩,⟨(R u120 Z2665 120),(R (R (R (zp false [23,24,27] [] 0 0 (by decide)) u28 28) u88 88) u92 92),(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨Z247,(R (zp true [13,35] [32] 0 1 (by decide)) u78 78),Z247,Z247⟩,⟨Z1130,(R (zp true [19,26,37] [] 0 0 (by decide)) u102 102),Z1130,Z1130⟩,⟨(R u120 Z2081 120),(zp false [3,29,51] [] 0 0 (by decide)),(R u120 Z2081 120),(R u120 Z2081 120)⟩,(zu 57 0 [56,59,41] (by decide))⟩,⟨⟨bk65.2.2.2.2.2.1,(zp true [35,41] [32] 0 1 (by decide)),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1340,(zp true [26,35,38] [] 0 0 (by decide)),Z1340,Z1340⟩,⟨bk43.2.1.1.2.2.1,(zp false [5,33,39] [] 0 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,(m.conC 1 (by decide))⟩,⟨⟨bk109.1.1.1.1.2,(zp true [7,28,47] [] 0 0 (by decide)),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1585,(zp false [5,30] [40] 0 0 (by decide)),Z1585,Z1585⟩,⟨bk49.1.1.1.2.1,(R (R (zp false [15,23,30] [] 0 0 (by decide)) u16 16) u88 88),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,(zb 24 1 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.2.1,(m.conC 0 (by decide)),bk1.2.1.1.2.2.1,bk1.2.1.1.2.2.1⟩,⟨Z1005,(R (R (R (zp true [13,35,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1005,Z1005⟩,⟨bk45.1.2.1.1.2.1,(zp false [29,33] [40] 1 0 (by decide)),bk45.1.2.1.1.2.1,bk45.1.2.1.1.2.1⟩,⟨bk113.2.2.1.1.2.2,(R (R (zp false [24,27,29] [] 0 0 (by decide)) u28 28) u92 92),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),(zp true [14,41] [32] 0 1 (by decide)),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨(R u87 Z1190 87),(R (R (zp true [19,38,61] [] 0 0 (by decide)) u62 62) u126 126),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2155,(zp false [5,9,53] [] 0 0 (by decide)),Z2155,Z2155⟩,bk43.2.2.2.2.1.2⟩,⟨⟨Z495,(zp true [47,59] [16] 1 0 (by decide)),Z495,Z495⟩,⟨(R Z1381 u28 28),(R (R (R (zp true [28,37,61] [] 0 0 (by decide)) u62 62) u102 102) u126 126),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨bk45.1.2.2.1.1,(zp false [6,29,54] [] 0 0 (by decide)),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,(zb 6 1 (by decide))⟩,⟨⟨(R Z749 u16 16),(R (R (R (zp true [11,13,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1611,(zp false [9,20] [46] 0 1 (by decide)),Z1611,Z1611⟩,⟨bk113.1.1.2.2.2.1,(R (R (zp false [17,20,27] [] 0 0 (by decide)) u28 28) u92 92),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,(m.conC 11 (by decide))⟩⟩,⟨⟨⟨Z172,(zp true [7,35] [32] 0 1 (by decide)),Z172,Z172⟩,⟨(R u87 Z1071 87),(zp true [14,19,47] [] 0 0 (by decide)),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1999,(R (zp false [3,5,15] [] 0 0 (by decide)) u16 16),Z1999,Z1999⟩,⟨Z2787,(zp false [29,33,51] [] 0 0 (by decide)),Z2787,Z2787⟩⟩,⟨⟨(R u87 Z346 87),(R (R (zp true [21,61] [32] 0 1 (by decide)) u62 62) u126 126),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R (R Z1227 u32 32) u56 56),(zp true [21,35,38] [] 0 0 (by decide)),(R (R Z1227 u32 32) u56 56),(R (R Z1227 u32 32) u56 56)⟩,⟨bk43.2.1.1.1.1,(R (R (zp false [5,18,27] [] 0 0 (by decide)) u28 28) u92 92),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,(R (zl 59 0 [58,57,51,43,27] (by decide)) u28 28)⟩,⟨⟨bk107.1.1.1.2.1.1,(R (zp true [7,13,14] [] 0 0 (by decide)) u78 78),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1471,(R (R (zp true [35,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1471,Z1471⟩,⟨bk109.1.2.1.2.1,(R (zp false [9,20,23] [] 0 0 (by decide)) u88 88),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,(zb 13 2 (by decide))⟩,⟨⟨(R u96 Z822 96),(zp true [11,26,35] [] 0 0 (by decide)),(R u96 Z822 96),(R u96 Z822 96)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp false [17,18] [46] 0 1 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.1.2.2.1.1,(R (R (zp false [17,27,57] [] 0 0 (by decide)) u28 28) u92 92),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,(zb 38 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.2,(zb 44 5 (by decide)),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨Z926,(R (zp true [13,14,21] [] 0 0 (by decide)) u78 78),Z926,Z926⟩,⟨bk107.1.1.2.2.2.1,(R (zp false [23,29] [46] 0 1 (by decide)) u88 88),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk113.2.1.1.2.2.2,(R (zp false [20,23,29] [] 0 0 (by decide)) u88 88),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(R (R (zp true [11,61] [32] 0 0 (by decide)) u62 62) u126 126),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1108,(R (zp true [14,37,62] [] 0 0 (by decide)) u102 102),Z1108,Z1108⟩,⟨Z2049,(R (R (zp false [3,20,27] [] 0 0 (by decide)) u28 28) u92 92),Z2049,Z2049⟩,(R (R u120 (R (zl 55 1 [54,53,51,63,23] (by decide)) u88 88) 120) u128 128)⟩,⟨⟨Z388,(R (R (zp true [26,61] [16] 1 0 (by decide)) u62 62) u126 126),Z388,Z388⟩,⟨Z1314,(R (R (R (zp true [25,37,61] [] 0 0 (by decide)) u62 62) u102 102) u126 126),Z1314,Z1314⟩,⟨bk107.1.2.1.2.2.1,(R (R (zp false [5,27,51] [] 0 0 (by decide)) u28 28) u92 92),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,(R u64 (zu 62 0 [63,54,30] (by decide)) 64)⟩,⟨⟨(R Z612 u92 92),(zp true [7,19,47] [] 0 0 (by decide)),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1524,(R (R (zp false [3,27] [40] 1 0 (by decide)) u28 28) u92 92),Z1524,Z1524⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(R (R (zp false [15,17,23] [] 0 0 (by decide)) u16 16) u88 88),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,(zb 20 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 53 0 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨(R u87 Z980 87),(R (R (R (zp true [13,25,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1879,(R (R (zp false [27,33] [40] 1 0 (by decide)) u28 28) u92 92),Z1879,Z1879⟩,⟨Z2669,(R (R (R (zp false [23,27,51] [] 0 0 (by decide)) u28 28) u88 88) u92 92),Z2669,Z2669⟩⟩,⟨⟨Z263,(R (zp true [13,59] [16] 1 0 (by decide)) u78 78),Z263,Z263⟩,⟨Z1140,(zp true [19,26,62] [] 0 0 (by decide)),Z1140,Z1140⟩,⟨(R u120 Z2085 120),(R (zp false [5,6,15] [] 0 0 (by decide)) u16 16),(R u120 Z2085 120),(R u120 Z2085 120)⟩,(zu 57 1 [56,59,25] (by decide))⟩,⟨⟨Z459,(zp true [35,62] [32] 0 1 (by decide)),Z459,Z459⟩,⟨Z1350,(R (zp true [26,37,62] [] 0 0 (by decide)) u102 102),Z1350,Z1350⟩,⟨bk107.2.1.2.2.1.1,(R (zp false [6,17,23] [] 0 0 (by decide)) u88 88),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,(zb 0 4 (by decide))⟩,⟨⟨(R Z665 u78 78),(zp true [7,35,62] [] 0 0 (by decide)),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u96 Z1599 96),(zp false [5,57] [46] 0 1 (by decide)),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u49 Z2505 49),(R (zp false [15,24,57] [] 0 0 (by decide)) u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(zb 25 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(m.conC 6 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z1025,(R (R (R (R (zp true [13,37,61] [] 0 0 (by decide)) u62 62) u78 78) u102 102) u126 126),Z1025,Z1025⟩,⟨(R Z1939 u102 102),(zp false [29,53] [40] 1 0 (by decide)),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨bk113.2.2.1.2.2.2,(R (R (zp false [24,27,57] [] 0 0 (by decide)) u28 28) u92 92),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨Z305,(R (R (zp true [14,61] [16] 1 0 (by decide)) u62 62) u126 126),Z305,Z305⟩,⟨(R u87 Z1194 87),(R (R (zp true [19,47,61] [] 0 0 (by decide)) u62 62) u126 126),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2178,(R (R (R (zp false [5,15,27] [] 0 0 (by decide)) u16 16) u28 28) u92 92),Z2178,Z2178⟩,bk43.2.2.1.2.2.1⟩,⟨⟨Z505,(R (R (zp true [59,61] [16] 1 0 (by decide)) u62 62) u126 126),Z505,Z505⟩,⟨(R Z1385 u28 28),(R (R (zp true [28,41,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u45 Z2312 45),(R (R (R (zp false [9,15,27] [] 0 0 (by decide)) u16 16) u28 28) u92 92),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(zb 7 3 (by decide))⟩,⟨⟨Z773,(zp true [11,14,35] [] 0 0 (by decide)),Z773,Z773⟩,⟨Z1617,(zp false [9,29] [40] 1 0 (by decide)),Z1617,Z1617⟩,⟨(R u113 Z2521 113),(R (R (R (zp false [17,23,27] [] 0 0 (by decide)) u28 28) u88 88) u92 92),(R u113 Z2521 113),(R u113 Z2521 113)⟩,(zb 33 4 (by decide))⟩⟩,⟨⟨⟨Z179,(R (R (zp true [7,61] [32] 0 1 (by decide)) u62 62) u126 126),Z179,Z179⟩,⟨(R u87 Z1084 87),(R (R (zp true [14,21,61] [] 0 0 (by decide)) u62 62) u126 126),(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨Z2006,(zp false [3,5,39] [] 0 0 (by decide)),Z2006,Z2006⟩,⟨(R u120 Z2816 120),(zp false [29,51,53] [] 0 0 (by decide)),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨Z356,(R (zp true [25,37] [32] 0 1 (by decide)) u102 102),Z356,Z356⟩,⟨Z1266,(R (zp true [21,37,62] [] 0 0 (by decide)) u102 102),Z1266,Z1266⟩,⟨bk43.2.1.1.1.2.2,(zp false [5,20,29] [] 0 0 (by decide)),bk43.2.1.1.1.2.2,bk43.2.1.1.1.2.2⟩,(R (R (zl 59 1 [58,57,63,51,27] (by decide)) u92 92) u128 128)⟩,⟨⟨bk107.1.1.2.1.1,(R (R (zp true [7,13,37] [] 0 0 (by decide)) u78 78) u102 102),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1491,(R (R (R (zp true [37,47,61] [] 0 0 (by decide)) u62 62) u102 102) u126 126),Z1491,Z1491⟩,⟨Z2329,(R (R (R (zp false [9,23,27] [] 0 0 (by decide)) u28 28) u88 88) u92 92),Z2329,Z2329⟩,(zb 14 0 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [11,28,62] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1745,(zp false [17,29] [40] 1 0 (by decide)),Z1745,Z1745⟩,⟨bk113.1.2.2.2.2.1,(zp false [17,29,53] [] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,(zb 41 0 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
