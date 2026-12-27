import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s32426 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506497) (lf 747674507178983436) (lf 57349)) (node (lf 10551960982613777399822) (lf 9371720687753653223440) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4362444829) (lf 7379508364282998194206) (lf 4362444829) (lf 4362444829)) (node (lf 1826911) (lf 9372080998813587701818) (lf 1826911) (lf 1826911))) (node (node (lf 79790579942186610048679940) (lf 3359103) (lf 104464342564912) (lf 79790579942186610048679940)) (node (lf 26940786663433) (lf 1008889885857480728) (lf 26940786663433) (lf 26940786663433)) (node (lf 125908377215173) (lf 100063611633704) (lf 125908377215173) (lf 125908377215173)) (node (lf 66527500738633) (lf 1004380791624548364) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 7600770206283894702214) (lf 1597480) (lf 101162049536048) (lf 7600770206283894702214)) (node (lf 133602810945683) (lf 1134990677303558168) (lf 133602810945683) (lf 133602810945683)) (node (lf 13758931085) (lf 9372080991117006307372) (lf 13758931085) (lf 13758931085)) (node (lf 16577880247) (lf 1004407181514620964) (lf 16577880247) (lf 16577880247))) (node (node (lf 1677910023) (lf 1135009371618508858) (lf 1677910023) (lf 1677910023)) (node (lf 9076653868811560468630) (lf 918834384642424860) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2023623) (lf 9371765743541136310324) (lf 2023623) (lf 2023623)) (node (lf 3293453) (lf 9002677715489687502856) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1335435) (lf 3391829) (lf 87970460073998) (lf 1335435)) (node (lf 106113677910161) (lf 7527109330774125920272) (lf 106113677910161) (lf 106113677910161)) (node (lf 69823350956087) (lf 9371783745845017919518) (lf 69823350956087) (lf 69823350956087)) (node (lf 15101272225) (lf 9298086860234290741312) (lf 15101272225) (lf 15101272225))) (node (node (lf 2885787659) (lf 918841536031588368) (lf 107762877595716) (lf 2885787659)) (node (lf 10994736881380184383522) (lf 105563317338136) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 15503843527) (lf 1144019866924613672) (lf 15503843527) (lf 15503843527)) (node (lf 1876141) (lf 122604942589964) (lf 1876141) (lf 1876141))) (node (node (lf 10035244958226898321416) (lf 123156241842216) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 3825639461) (lf 1144001175226662940) (lf 3825639461) (lf 3825639461)) (node (lf 44535523123217) (lf 116560447045686) (lf 44535523123217) (lf 44535523123217)) (node (lf 8523833403) (lf 1004403883382341674) (lf 8523833403) (lf 8523833403))) (node (node (lf 1253401) (lf 927853686511222860) (lf 1253401) (lf 1253401)) (node (lf 66524279119897) (lf 954868679756480540) (lf 66524279119897) (lf 66524279119897)) (node (lf 14564368585) (lf 9371846808334429126708) (lf 14564368585) (lf 14564368585)) (node (lf 3391773) (lf 738665112659066888) (lf 3391773) (lf 3391773)))) (node (node (node (lf 9463472261) (lf 3539297) (lf 9002749779680795328532) (lf 9463472261)) (node (lf 417827) (lf 711652306021744664) (lf 417827) (lf 417827)) (node (lf 140200551833759) (lf 1134993975838441502) (lf 140200551833759) (lf 140200551833759)) (node (lf 1892515) (lf 8265069198701746569292) (lf 1892515) (lf 1892515))) (node (node (lf 15944059559941) (lf 10939072540) (lf 882795691481890852) (lf 15944059559941)) (node (lf 24741897609229) (lf 7527091320773662916632) (lf 24741897609229) (lf 24741897609229)) (node (lf 99135754527527676485861384) (lf 123153356161064) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16577896691) (lf 950352989795991572) (lf 16577896691) (lf 16577896691))) (node (node (lf 3422740499) (lf 12482797626) (lf 3422740499) (lf 3422740499)) (node (lf 134702591025301) (lf 819749693805658140) (lf 134702591025301) (lf 134702591025301)) (node (lf 102762974726248130400632852) (lf 113262583201856) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2089087) (lf 116011630624816) (lf 2089087) (lf 2089087))) (node (node (lf 101715094446217) (lf 6715299469142098378768) (lf 101715094446217) (lf 101715094446217)) (node (lf 4228341811) (lf 123153356161052) (lf 4228341811) (lf 4228341811)) (node (lf 1810643) (lf 7527136373262611120182) (lf 1810643) (lf 1810643)) (node (lf 3162411) (lf 828737105206640648) (lf 3162411) (lf 3162411)))) (node (node (node (lf 2617434119) (lf 3309941) (lf 90170691747876) (lf 2617434119)) (node (lf 1026919682161262724) (lf 86871619387416) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 106115624272032) (lf 17046683688) (lf 106115624272032) (lf 106115624272032)) (node (lf 1876133) (lf 1004379691844468744) (lf 1876133) (lf 1876133))) (node (node (lf 918828891648401540) (lf 116561319460892) (lf 91264834207782) (lf 918828891648401540)) (node (lf 1369129474381414440) (lf 9298023787849274884120) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 13758980235) (lf 9371756731943835041836) (lf 13758980235) (lf 13758980235)) (node (lf 139104664576213) (lf 122607493185586) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 83418980840616371656237060) (lf 16913031292) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 101717107957927) (lf 983068) (lf 101717107957927) (lf 101717107957927)) (node (lf 679959) (lf 123159530176596) (lf 679959) (lf 679959)) (node (lf 139654889996480) (lf 122608298033214) (lf 139654889996480) (lf 139654889996480))) (node (node (lf 3959660571) (lf 6715326490739862650896) (lf 3959660571) (lf 3959660571)) (node (lf 1126004372998013082) (lf 6715389548831227346974) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 6510321741) (lf 7379562422871689527354) (lf 6510321741) (lf 6510321741)) (node (lf 3424567) (lf 738678309214519308) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 155659) (lf 3293511) (lf 765688909446594572) (lf 155659)) (node (lf 105014166282391) (lf 105562780467216) (lf 105014166282391) (lf 105014166282391)) (node (lf 8389042221) (lf 9371756724247253647390) (lf 8389042221) (lf 8389042221)) (node (lf 778271) (lf 8265042170506912530496) (lf 778271) (lf 778271))) (node (node (lf 84122371432581) (lf 3473791) (lf 134151156957232) (lf 84122371432581)) (node (lf 57727112241161) (lf 94568200896536) (lf 57727112241161) (lf 57727112241161)) (node (lf 7822338331541218279556) (lf 954865381221548072) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7449960491) (lf 950349690724188172) (lf 7449960491) (lf 7449960491))) (node (node (lf 927828394254614662) (lf 107214463729704) (lf 9002839868166017318962) (lf 927828394254614662)) (node (lf 133603213598867) (lf 774706000279355420) (lf 133603213598867) (lf 133603213598867)) (node (lf 61028331806735) (lf 109963242962996) (lf 61028331806735) (lf 61028331806735)) (node (lf 1144050111280365750) (lf 1099000915631702052) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 3691241495) (lf 918841539252813888) (lf 3691241495) (lf 3691241495)) (node (lf 31339772813337) (lf 1135007169977434140) (lf 31339772813337) (lf 31339772813337)) (node (lf 1777753) (lf 837768494790950964) (lf 1777753) (lf 1777753)) (node (lf 3490065) (lf 801728703729385480) (lf 3490065) (lf 3490065)))) (node (node (node (lf 7158066364012550996100) (lf 3359063) (lf 78070694674446) (lf 7158066364012550996100)) (node (lf 123705863905425) (lf 7600923328666862616592) (lf 123705863905425) (lf 123705863905425)) (node (lf 69823216705567) (lf 864777997927317534) (lf 69823216705567) (lf 69823216705567)) (node (lf 942181) (lf 9298113881832055013440) (lf 942181) (lf 942181))) (node (node (lf 80396297311661228071944203) (lf 13087473688) (lf 6272640672762163413028) (lf 80396297311661228071944203)) (node (lf 102815948431499) (lf 123155503644696) (lf 102815948431499) (lf 102815948431499)) (node (lf 1646665) (lf 1008916274136809512) (lf 1646665) (lf 1646665)) (node (lf 16980418765) (lf 1004392886386851854) (lf 16980418765) (lf 16980418765))) (node (node (lf 79724190736521) (lf 1144008874291871788) (lf 79724190736521) (lf 79724190736521)) (node (lf 3557072917) (lf 102258474024988) (lf 3557072917) (lf 3557072917)) (node (lf 53331750395921) (lf 139650191573046) (lf 53331750395921) (lf 53331750395921)) (node (lf 16980598971) (lf 1004410480452206634) (lf 16980598971) (lf 16980598971))) (node (node (lf 10330573028832560988180) (lf 1144030866671910996) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 66524279021593) (lf 1144019866924613660) (lf 66524279021593) (lf 66524279021593)) (node (lf 14564270233) (lf 1008905280631341108) (lf 14564270233) (lf 14564270233)) (node (lf 3440927) (lf 747672311913824264) (lf 3440927) (lf 3440927)))) (node (node (node (lf 10000375941) (lf 3309923) (lf 1098959680723877908) (lf 10000375941)) (node (lf 1466531) (lf 810731499300290584) (lf 1466531) (lf 1466531)) (node (lf 1144019871287689374) (lf 94566053412904) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 1990851) (lf 1135019264605880396) (lf 1990851) (lf 1990851))) (node (node (lf 42334217805837) (lf 1335324) (lf 1098968476816900132) (lf 42334217805837)) (node (lf 3288702989) (lf 9371765728147973521432) (lf 3288702989) (lf 3288702989)) (node (lf 110514207752328) (lf 1144052852273938472) (lf 110514207752328) (lf 110514207752328)) (node (lf 16846315699) (lf 1004407180440879124) (lf 16846315699) (lf 16846315699))) (node (node (lf 7748434236364146507923) (lf 12885450816) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1098979476296319124) (lf 1008900880973791260) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 121510330671253) (lf 138551351017536) (lf 121510330671253) (lf 121510330671253)) (node (lf 14093884494345342271550) (lf 14966177840) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 119307817394313) (lf 79167521783824) (lf 119307817394313) (lf 119307817394313)) (node (lf 8254873651) (lf 139646433427484) (lf 8254873651) (lf 8254873651)) (node (lf 1827019) (lf 864791192066850870) (lf 1827019) (lf 1827019)) (node (lf 3309867) (lf 882780299124572168) (lf 3309867) (lf 3309867)))) (node (node (node (lf 11208302727) (lf 3424633) (lf 801732003874881574) (lf 11208302727)) (node (lf 10847144904496058220550) (lf 7526983234382605828120) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1630403) (lf 900818886352863272) (lf 1630403) (lf 1630403)) (node (lf 1892455) (lf 950352988990685192) (lf 1892455) (lf 1892455))) (node (node (lf 17043571204103) (lf 138551552344092) (lf 828753597881057318) (lf 17043571204103)) (node (lf 1466419) (lf 9298059816646293913624) (lf 1466419) (lf 1466419)) (node (lf 1679437) (lf 9371765739143089799212) (lf 1679437) (lf 1679437)) (node (lf 139104664330421) (lf 122608298491966) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 99516071190661) (lf 1144021519816441908) (lf 99516071190661) (lf 99516071190661)) (node (lf 135802505339063) (lf 837768490630152220) (lf 135802505339063) (lf 135802505339063)) (node (lf 103367511432038938879508502) (lf 15033368672) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 3260675) (lf 134155384815720) (lf 3260675) (lf 3260675))) (node (node (lf 10671579283) (lf 9297870661063897497616) (lf 10671579283) (lf 10671579283)) (node (lf 4362559533) (lf 100066161770526) (lf 4362559533) (lf 4362559533)) (node (lf 8389369941) (lf 864793391090106426) (lf 8389369941) (lf 8389369941)) (node (lf 3244349) (lf 828750301762093068) (lf 3244349) (lf 3244349))))) (node (node (node (node (lf 1204357) (lf 3457353) (lf 76971183046668) (lf 1204357)) (node (lf 8191075032088930599054) (lf 9664659472) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 11658900736126495391788) (lf 8264961087021922041886) (lf 11658900736126495391788) (lf 11658900736126495391788)) (node (lf 1826975) (lf 7600977398250670227520) (lf 1826975) (lf 1826975))) (node (node (lf 684626317392527492) (lf 107212047613968) (lf 97867273142322) (lf 684626317392527492)) (node (lf 31338833158153) (lf 7822194189957278826520) (lf 31338833158153) (lf 31338833158153)) (node (lf 1630279) (lf 1144016568389681192) (lf 1630279) (lf 1630279)) (node (lf 16846250155) (lf 116007872364556) (lf 16846250155) (lf 16846250155))) (node (node (lf 44531361898509) (lf 105564055535656) (lf 882809985938522174) (lf 44531361898509)) (node (lf 8929061900174174208146) (lf 837756396002066460) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 122059683872966) (lf 123157382692916) (lf 122059683872966) (lf 122059683872966)) (node (lf 13872496543863466033208) (lf 1004410480183771174) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10268893319) (lf 954870336271843392) (lf 10268893319) (lf 10268893319)) (node (lf 66524816023607) (lf 918836583665713180) (lf 66524816023607) (lf 66524816023607)) (node (lf 5973385241) (lf 7527136372163099492404) (lf 5973385241) (lf 5973385241)) (node (lf 3293461) (lf 87970057879560) (lf 3293461) (lf 3293461)))) (node (node (node (lf 2483101701) (lf 3391835) (lf 87970862727188) (lf 2483101701)) (node (lf 1008894837821472912) (lf 7527172381168909221904) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 106115691405471) (lf 9371846796239801221150) (lf 106115691405471) (lf 106115691405471)) (node (lf 1892581) (lf 1144019866925072448) (lf 1892581) (lf 1892581))) (node (node (lf 13624254603) (lf 918841536568459288) (lf 747687705076613156) (lf 13624254603)) (node (lf 1053936882281627786) (lf 6715425574329711493144) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 57729796874309) (lf 954875276826345512) (lf 57729796874309) (lf 57729796874309)) (node (lf 69826438324303) (lf 1004403881503293454) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 720655664502898824) (lf 12080144436) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 101716973740197) (lf 113254932480028) (lf 101716973740197) (lf 101716973740197)) (node (lf 1745107) (lf 113262180548666) (lf 1745107) (lf 1745107)) (node (lf 16846250171) (lf 122606955855914) (lf 16846250171) (lf 16846250171))) (node (node (lf 84122774184073) (lf 1144037461594194016) (lf 84122774184073) (lf 84122774184073)) (node (lf 106115288703129) (lf 954875276826345500) (lf 106115288703129) (lf 106115288703129)) (node (lf 761883) (lf 1144013269855305780) (lf 761883) (lf 761883)) (node (lf 3195173) (lf 765686710423339016) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13221666949) (lf 3342697) (lf 1098959680724140052) (lf 13221666949)) (node (lf 88255274378863047984037892) (lf 900803493189877784) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4362592313) (lf 12885426216) (lf 4362592313) (lf 4362592313)) (node (lf 7852597349) (lf 9298167936022699835476) (lf 7852597349) (lf 7852597349))) (node (node (lf 112709673787531) (lf 107214463729692) (lf 828752496758816804) (lf 112709673787531)) (node (lf 11611234445) (lf 8264979098121896673304) (lf 11611234445) (lf 11611234445)) (node (lf 1663051) (lf 105564659515436) (lf 1663051) (lf 1663051)) (node (lf 66528306159701) (lf 1098994317488193556) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 15944596496389) (lf 13826023502) (lf 15944596496389) (lf 15944596496389)) (node (lf 31339772796967) (lf 12214255644) (lf 31339772796967) (lf 31339772796967)) (node (lf 8117540287063797563540) (lf 138551887888456) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 17114833089) (lf 122607492726834) (lf 17114833089) (lf 17114833089))) (node (node (lf 7969714099905612644488) (lf 819734300642738192) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 138001528610995) (lf 819741997224230942) (lf 138001528610995) (lf 138001528610995)) (node (lf 2056403) (lf 9371846809433940754486) (lf 2056403) (lf 2056403)) (node (lf 3244337) (lf 1098953083654373384) (lf 3244337) (lf 3244337)))) (node (node (node (lf 11208417415) (lf 3539321) (lf 1098969579281874982) (lf 11208417415)) (node (lf 126455045701766) (lf 9371657641756916432920) (lf 126455045701766) (lf 126455045701766)) (node (lf 55531042054213) (lf 98964099989544) (lf 55531042054213) (lf 55531042054213)) (node (lf 7449927751) (lf 1004403881100640264) (lf 7449927751) (lf 7449927751))) (node (node (lf 87420906365067) (lf 774706001822973982) (lf 93463857463338) (lf 87420906365067)) (node (lf 92487031319406406334308386) (lf 9371864807339775852568) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 100344237589254090412032012) (lf 9371846803936382615596) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1135041812513849524) (lf 14966587502) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 810731505810817156) (lf 954870335600754742) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 100617327796375) (lf 954862082686615580) (lf 100617327796375) (lf 100617327796375)) (node (lf 2023641) (lf 17046683768) (lf 2023641) (lf 2023641)) (node (lf 3350935) (lf 630578717843881992) (lf 3350935) (lf 3350935))) (node (node (lf 12550627467) (lf 918813493921382416) (lf 12550627467) (lf 12550627467)) (node (lf 3959857181) (lf 112160789856286) (lf 3959857181) (lf 3959857181)) (node (lf 8389369885) (lf 9371846811632964010042) (lf 8389369885) (lf 8389369885)) (node (lf 3211583) (lf 6272631652368769122316) (lf 3211583) (lf 3211583))))) (node (node (node (node (lf 1204359) (lf 3457357) (lf 882782498147827724) (lf 1204359)) (node (lf 8191210140077751713934) (lf 7084360451406527102992) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 35738356244535) (lf 7084387480700872769566) (lf 35738356244535) (lf 35738356244535)) (node (lf 1585320401457348696) (lf 9298077853035035983936) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 900803498022609030) (lf 878301992559493136) (lf 101165808025656) (lf 900803498022609030)) (node (lf 57728186064937) (lf 9371720692151699734552) (lf 57728186064937) (lf 57728186064937)) (node (lf 98531217785703672605851654) (lf 954868679756480552) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1925293) (lf 950363984375562252) (lf 1925293) (lf 1925293))) (node (node (lf 26939175837705) (lf 109964249595944) (lf 26939175837705) (lf 26939175837705)) (node (lf 3557187621) (lf 954849988058529820) (lf 3557187621) (lf 3557187621)) (node (lf 44535523156041) (lf 102266795671606) (lf 44535523156041) (lf 44535523156041)) (node (lf 8523849851) (lf 116009885630506) (lf 8523849851) (lf 8523849851))) (node (node (lf 10671546503) (lf 927851487487967304) (lf 10671546503) (lf 10671546503)) (node (lf 35737953542169) (lf 1135009369000722460) (lf 35737953542169) (lf 35737953542169)) (node (lf 8120901705) (lf 864790092555223092) (lf 8120901705) (lf 8120901705)) (node (lf 3473689) (lf 738665108900970504) (lf 3473689) (lf 3473689)))) (node (node (node (lf 4630618117) (lf 3440993) (lf 1098966279941685268) (lf 4630618117)) (node (lf 1008911880453030032) (lf 1008885489422041104) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 140200686117023) (lf 9371873817837565493278) (lf 140200686117023) (lf 140200686117023)) (node (lf 1876131) (lf 8265096218100487585864) (lf 1876131) (lf 1876131))) (node (node (lf 13624500363) (lf 1135014318682636312) (lf 765702103586127908) (lf 13624500363)) (node (lf 26941055131685) (lf 810731503863889944) (lf 26941055131685) (lf 26941055131685)) (node (lf 99135754527527676485877828) (lf 1008919572671741992) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1648386740300103758) (lf 122605076807694) (lf 1648386740300103758) (lf 1648386740300103758))) (node (node (lf 87970662170760) (lf 12214362166) (lf 87970662170760) (lf 87970662170760)) (node (lf 134702322573477) (lf 138546786926620) (lf 134702322573477) (lf 134702322573477)) (node (lf 1744981) (lf 138550948364346) (lf 1744981) (lf 1744981)) (node (lf 1711436586065756252) (lf 122607492284464) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 101715094462601) (lf 684626310076760080) (lf 101715094462601) (lf 101715094462601)) (node (lf 101717040857240) (lf 1144026463994478620) (lf 101717040857240) (lf 101717040857240)) (node (lf 614427) (lf 837769594302578742) (lf 614427) (lf 614427)) (node (lf 3326245) (lf 74773770403848) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1006706695) (lf 3482023) (lf 801730904363253796) (lf 1006706695)) (node (lf 125906229502117) (lf 83570937004056) (lf 125906229502117) (lf 125906229502117)) (node (lf 1441187619047669808) (lf 14227767336) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7852564517) (lf 1144037459111116896) (lf 7852564517) (lf 7852564517))) (node (node (lf 774698310208405636) (lf 107215269134364) (lf 882795693897973796) (lf 774698310208405636)) (node (lf 26941055115281) (lf 7527136356769936703512) (lf 26941055115281) (lf 26941055115281)) (node (lf 7181295691) (lf 11543707692) (lf 7181295691) (lf 7181295691)) (node (lf 66528306045013) (lf 122606956314666) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 46731190509573) (lf 1597560) (lf 46731190509573) (lf 46731190509573)) (node (lf 93696104730989123407855638) (lf 13690830876) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 729159) (lf 138552156323916) (lf 729159) (lf 729159)) (node (lf 2072801) (lf 122607895183416) (lf 2072801) (lf 2072801))) (node (node (lf 7969822190145161560200) (lf 79172890492944) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 138001260109995) (lf 86869471985694) (lf 138001260109995) (lf 138001260109995)) (node (lf 2056347) (lf 9371954895824997842998) (lf 2056347) (lf 2056347)) (node (lf 3277107) (lf 6051198665889813790732) (lf 3277107) (lf 3277107)))) (node (node (node (lf 22541666230281) (lf 3391869) (lf 855777398426681386) (lf 22541666230281)) (node (lf 31338833174565) (lf 837753097467265048) (lf 31338833174565) (lf 31338833174565)) (node (lf 97926681115941660810297348) (lf 864791188308672552) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15503777959) (lf 116007604191240) (lf 15503777959) (lf 15503777959))) (node (node (lf 113810124972175) (lf 1144003926154002462) (lf 882798992432857130) (lf 113810124972175)) (node (lf 100617462112403) (lf 9298113859841822457880) (lf 100617462112403) (lf 100617462112403)) (node (lf 12249052440094493409292) (lf 9298167914032467279916) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 8523817079) (lf 1004396186398179364) (lf 8523817079) (lf 8523817079))) (node (node (lf 954862087049461892) (lf 1144021519950659638) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9076653869361651925158) (lf 1144013269854748700) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1728663) (lf 7527091336166825705524) (lf 1728663) (lf 1728663)) (node (lf 3358987) (lf 720654014831771656) (lf 3358987) (lf 3358987))) (node (node (lf 10478164980977407000588) (lf 1143993478645350416) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 8389091357) (lf 138549069316126) (lf 8389091357) (lf 8389091357)) (node (lf 14832804045) (lf 9298167921729048674362) (lf 14832804045) (lf 14832804045)) (node (lf 3350935) (lf 738667310071709708) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 90117) (lf 3522881) (lf 765688905688498188) (lf 90117)) (node (lf 10551960982613777367054) (lf 98965710602256) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 8389140525) (lf 8264952079822667284510) (lf 8389140525) (lf 8389140525)) (node (lf 794719) (lf 7527172407557188288576) (lf 794719) (lf 794719))) (node (node (lf 79791760605864921497911300) (lf 3383707) (lf 107762877497392) (lf 79791760605864921497911300)) (node (lf 57727649128487) (lf 83570937102360) (lf 57727649128487) (lf 57727649128487)) (node (lf 117111478853765) (lf 1135007169977434152) (lf 117111478853765) (lf 117111478853765)) (node (lf 66527500509225) (lf 1004384090159480844) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 927820697673220230) (lf 98959536488483) (lf 107757508788272) (lf 927820697673220230)) (node (lf 102816619585683) (lf 1143997876692516888) (lf 102816619585683) (lf 102816619585683)) (node (lf 14832738445) (lf 100067638165556) (lf 14832738445) (lf 14832738445)) (node (lf 17114783975) (lf 1004410480049553444) (lf 17114783975) (lf 17114783975))) (node (node (lf 3691192343) (lf 1135014320964337722) (lf 3691192343) (lf 3691192343)) (node (lf 1515577) (lf 954863182198259740) (lf 1515577) (lf 1515577)) (node (lf 1630359) (lf 7084387492795500675124) (lf 1630359) (lf 1630359)) (node (lf 3293455) (lf 738678308946083848) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1597579) (lf 3424597) (lf 801728704132038670) (lf 1597579)) (node (lf 123705863954577) (lf 8264979093723850162192) (lf 123705863954577) (lf 123705863954577)) (node (lf 69823350956063) (lf 7379562407478526738462) (lf 69823350956063) (lf 69823350956063)) (node (lf 1013431976714764448) (lf 9371873836529263165504) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 2885804043) (lf 1135014318145765392) (lf 134151156957264) (lf 2885804043)) (node (lf 10994736873683535806474) (lf 109961363914776) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 13893165191) (lf 918844280247222312) (lf 13893165191) (lf 13893165191)) (node (lf 2072781) (lf 122604942639116) (lf 2072781) (lf 2072781))) (node (node (lf 10035389073414974177288) (lf 138549404860456) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 3825639445) (lf 327708) (lf 3825639445) (lf 3825639445)) (node (lf 53331750412305) (lf 123157516910646) (lf 53331750412305) (lf 53331750412305)) (node (lf 17114833147) (lf 950363986388828202) (lf 17114833147) (lf 17114833147))) (node (node (lf 31337759285257) (lf 954875284275494988) (lf 31337759285257) (lf 31337759285257)) (node (lf 35737953443865) (lf 1008911876090232860) (lf 35737953443865) (lf 35737953443865)) (node (lf 14564368537) (lf 9371864822732938641460) (lf 14564368537) (lf 14564368537)) (node (lf 3440925) (lf 747672308155727880) (lf 3440925) (lf 3440925)))) (node (node (node (lf 10000343173) (lf 3195235) (lf 765693303735009300) (lf 10000343173)) (node (lf 1351843) (lf 83565568294936) (lf 1351843) (lf 1351843)) (node (lf 864796144299327646) (lf 1144001175227400222) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1990891) (lf 1008918474770874444) (lf 1990891) (lf 1990891))) (node (node (lf 24740957921293) (lf 13086556188) (lf 90165322580004) (lf 24740957921293)) (node (lf 3020251149) (lf 8264961083723387158552) (lf 3020251149) (lf 3020251149)) (node (lf 110514274869385) (lf 1135030259721961512) (lf 110514274869385) (lf 110514274869385)) (node (lf 16846332147) (lf 1004396185324437524) (lf 16846332147) (lf 16846332147))) (node (node (lf 10403094675) (lf 13087752250) (lf 10403094675) (lf 10403094675)) (node (lf 134702322458773) (lf 837764092583575580) (lf 134702322458773) (lf 134702322458773)) (node (lf 134705007239381) (lf 116561118134336) (lf 134705007239381) (lf 134705007239381)) (node (lf 14093884496544902529118) (lf 122608700391472) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 119307280490633) (lf 8264825971336519286800) (lf 119307280490633) (lf 119307280490633)) (node (lf 4228341803) (lf 1135030259721961500) (lf 4228341803) (lf 4228341803)) (node (lf 1810635) (lf 7600923349557583544374) (lf 1810635) (lf 1810635)) (node (lf 3195179) (lf 7231979435594699227144) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4765048839) (lf 3252619) (lf 1098968479770247204) (lf 4765048839)) (node (lf 8412526040113556504708) (lf 6641539518842936737816) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 565315) (lf 819754091852234792) (lf 565315) (lf 565315)) (node (lf 16443547845) (lf 1004380791356112904) (lf 16443547845) (lf 16443547845))) (node (node (lf 1171471) (lf 123151745048604) (lf 91266444820518) (lf 1171471)) (node (lf 1369121227708629008) (lf 9371810764144247308312) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 15772278987) (lf 7379517379178834346028) (lf 15772278987) (lf 15772278987)) (node (lf 139104664576181) (lf 116010826072120) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 99516071190675) (lf 17047249022) (lf 99516071190675) (lf 99516071190675)) (node (lf 101717107957911) (lf 16912449564) (lf 101717107957911) (lf 101717107957911)) (node (lf 974919) (lf 14228062292) (lf 974919) (lf 974919)) (node (lf 3162371) (lf 122608298082366) (lf 3162371) (lf 3162371))) (node (node (lf 2080595987) (lf 6862900443329807499280) (lf 2080595987) (lf 2080595987)) (node (lf 1126002723126591642) (lf 8264916051025648255006) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 8389402717) (lf 7527136375461634375738) (lf 8389402717) (lf 8389402717)) (node (lf 3506487) (lf 747685508469276684) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375433) (lf 9002776796880513089548) (lf 77978150488493595035746308)) (node (lf 105014166282383) (lf 109960827043856) (lf 105014166282383) (lf 105014166282383)) (node (lf 8389042205) (lf 6863008537417445982238) (lf 8389042205) (lf 8389042205)) (node (lf 1843423) (lf 900825486644019264) (lf 1843423) (lf 1843423))) (node (node (lf 110510650499205) (lf 3506559) (lf 828760198708920370) (lf 110510650499205)) (node (lf 31339370061861) (lf 6715389545532692463640) (lf 31339370061861) (lf 31339370061861)) (node (lf 8412634141899923931268) (lf 1008908577555300392) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 2056427) (lf 1004392886252634124) (lf 2056427) (lf 2056427))) (node (node (lf 1187857) (lf 107214597963816) (lf 101162049732664) (lf 1187857)) (node (lf 6863008549520194945170) (lf 10603446300) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 61028197556239) (lf 112162266251316) (lf 61028197556239) (lf 61028197556239)) (node (lf 66528306077753) (lf 950352991003951142) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 3691175943) (lf 954868679756480547) (lf 3691175943) (lf 3691175943)) (node (lf 66524279136309) (lf 1144014369366392860) (lf 66524279136309) (lf 66524279136309)) (node (lf 6510288981) (lf 9297996781644673400884) (lf 6510288981) (lf 6510288981)) (node (lf 3522833) (lf 828750301493657608) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1089541) (lf 3424599) (lf 828740402130911246) (lf 1089541)) (node (lf 123708011454617) (lf 8265006115321614434320) (lf 123708011454617) (lf 123708011454617)) (node (lf 69823216672799) (lf 9298023791147809767454) (lf 69823216672799) (lf 69823216672799)) (node (lf 876647) (lf 9371900858127027437632) (lf 876647) (lf 876647))) (node (node (lf 9597722763) (lf 878301993096364056) (lf 747687701318516772) (lf 9597722763)) (node (lf 129205167038635) (lf 10201530392) (lf 129205167038635) (lf 129205167038635)) (node (lf 57729259987013) (lf 1135017065582231592) (lf 57729259987013) (lf 57729259987013)) (node (lf 15369609389) (lf 1004393985898496014) (lf 15369609389) (lf 15369609389))) (node (node (lf 88520417992845) (lf 1144021519279570988) (lf 88520417992845) (lf 88520417992845)) (node (lf 7852171301) (lf 105557411561500) (lf 7852171301) (lf 7852171301)) (node (lf 53331750363153) (lf 105565599039546) (lf 53331750363153) (lf 53331750363153)) (node (lf 17114816755) (lf 116009885892650) (lf 17114816755) (lf 17114816755))) (node (node (lf 10330573028832560988168) (lf 123156242038880) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 106115288719541) (lf 109959216431132) (lf 106115288719541) (lf 106115288719541)) (node (lf 761939) (lf 9298167918430513791028) (lf 761939) (lf 761939)) (node (lf 3490079) (lf 765686706665242632) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11074117765) (lf 3342691) (lf 6789203541226405904404) (lf 11074117765)) (node (lf 1351717) (lf 819738698689249304) (lf 1351717) (lf 1351717)) (node (lf 1144019871287656606) (lf 12080021544) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1990819) (lf 1144026463994839116) (lf 1990819) (lf 1990819))) (node (node (lf 80999653353768227677749252) (lf 548892) (lf 6789203550022498926628) (lf 80999653353768227677749252)) (node (lf 3020201997) (lf 7084387477402337886232) (lf 3020201997) (lf 3020201997)) (node (lf 972888033719779464) (lf 98967589650476) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 9224480056519836713138) (lf 1004410478975811604) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1220629) (lf 13087801408) (lf 1220629) (lf 1220629)) (node (lf 1098977826827436180) (lf 94566053412892) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 134705007206549) (lf 139650862661696) (lf 134705007206549) (lf 134705007206549)) (node (lf 1148555360443547838) (lf 134155384815664) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 119309428072601) (lf 774698303697944592) (lf 119309428072601) (lf 119309428072601)) (node (lf 34638576115755) (lf 1144052852273938460) (lf 34638576115755) (lf 34638576115755)) (node (lf 2056415) (lf 9298023804341949300790) (lf 2056415) (lf 2056415)) (node (lf 3326251) (lf 882780300735184904) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13355786375) (lf 3449251) (lf 828753601639153702) (lf 13355786375)) (node (lf 127005875298439) (lf 8264852997332330070040) (lf 127005875298439) (lf 127005875298439)) (node (lf 1663171) (lf 918833285130780712) (lf 1663171) (lf 1663171)) (node (lf 7449944167) (lf 1004396184519131144) (lf 7449944167) (lf 7449944167))) (node (node (lf 43432789811215) (lf 139648916504604) (lf 91266445082662) (lf 43432789811215)) (node (lf 32439284441139) (lf 8265060162915189489688) (lf 32439284441139) (lf 32439284441139)) (node (lf 42336231399437) (lf 7822257251347178405932) (lf 42336231399437) (lf 42336231399437)) (node (lf 134705544077493) (lf 116011631378500) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 117108257235077) (lf 878307492667850806) (lf 117108257235077) (lf 117108257235077)) (node (lf 101717107859607) (lf 864790088797028380) (lf 101717107859607) (lf 101717107859607)) (node (lf 1777875) (lf 138553498501216) (lf 1777875) (lf 1777875)) (node (lf 3285391) (lf 5239505895649074839560) (lf 3285391) (lf 3285391))) (node (node (lf 10671579275) (lf 9664004112) (lf 10671579275) (lf 10671579275)) (node (lf 4362559517) (lf 102265185058846) (lf 4362559517) (lf 4362559517)) (node (lf 6241820701) (lf 9298023806540972556346) (lf 6241820701) (lf 6241820701)) (node (lf 3277117) (lf 87970326118412) (lf 3277117) (lf 3277117))))) (node (node (node (node (lf 1335429) (lf 3375437) (lf 76972793659404) (lf 1335429)) (node (lf 8191210140627843104918) (lf 138548129792016) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 11658900732827557789724) (lf 819742001653530654) (lf 11658900732827557789724) (lf 11658900732827557789724)) (node (lf 1843297) (lf 7822338327135587500096) (lf 1843297) (lf 1843297))) (node (node (lf 7379382255801213173892) (lf 89619861667856) (lf 97867273191474) (lf 7379382255801213173892)) (node (lf 57728185999397) (lf 8264916047727113371672) (lf 57728185999397) (lf 57728185999397)) (node (lf 5302198343) (lf 900825483422728232) (lf 5302198343) (lf 5302198343)) (node (lf 15772246187) (lf 122604942131212) (lf 15772246187) (lf 15772246187))) (node (node (lf 26939175854089) (lf 105557613084712) (lf 882809987549134910) (lf 26939175854089)) (node (lf 8929061901273685835922) (lf 900806791724777500) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 122059683872910) (lf 12080578612) (lf 122059683872910) (lf 122059683872910)) (node (lf 13872496543862660726840) (lf 122606687223846) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 12282175639) (lf 1135014321366990912) (lf 12282175639) (lf 12282175639)) (node (lf 31339772715033) (lf 954865381221548060) (lf 31339772715033) (lf 31339772715033)) (node (lf 6510288969) (lf 7600923348458071916596) (lf 6510288969) (lf 6510288969)) (node (lf 3375385) (lf 1098966279136378888) (lf 3375385) (lf 3375385)))) (node (node (node (lf 4630585349) (lf 3318163) (lf 801728704534691860) (lf 4630585349)) (node (lf 1008911880453079192) (lf 8265060158517142978576) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 140200686117051) (lf 918821193455861790) (lf 140200686117051) (lf 140200686117051)) (node (lf 1925349) (lf 9372081002112122585152) (lf 1925349) (lf 1925349))) (node (node (lf 10403045515) (lf 954870333587488792) (lf 765702099828031524) (lf 10403045515)) (node (lf 8633913990596238000266) (lf 7084360455804573614104) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 44535120437257) (lf 1008918473160097832) (lf 44535120437257) (lf 44535120437257)) (node (lf 69826438291535) (lf 1004407180038225934) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 720655664502898824) (lf 13087703092) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 101716973740181) (lf 116553870016540) (lf 101716973740181) (lf 101716973740181)) (node (lf 1728707) (lf 116560715481146) (lf 1728707) (lf 1728707)) (node (lf 9372081034555501134010) (lf 122606955905066) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 101715094462613) (lf 1144037463741677664) (lf 101715094462613) (lf 101715094462613)) (node (lf 864792845495992472) (lf 1008918473160097820) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1007699) (lf 9372080995515052818484) (lf 1007699) (lf 1007699)) (node (lf 3227941) (lf 828737101985349640) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13221798021) (lf 3162479) (lf 747687708834709540) (lf 13221798021)) (node (lf 88255274414891845003001860) (lf 918817891967795224) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4362592305) (lf 13422362664) (lf 4362592305) (lf 4362592305)) (node (lf 7047258181) (lf 1135023662652391508) (lf 7047258181) (lf 7047258181))) (node (node (lf 95117487743109) (lf 100066497314844) (lf 828752498369429540) (lf 95117487743109)) (node (lf 11611185293) (lf 837753101628162072) (lf 11611185293) (lf 11611185293)) (node (lf 5302231115) (lf 109962706092076) (lf 5302231115) (lf 5302231115)) (node (lf 68727597867109) (lf 122606553661476) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 29139004497941) (lf 14228676692) (lf 29139004497941) (lf 29139004497941)) (node (lf 34638307680295) (lf 12482723868) (lf 34638307680295) (lf 34638307680295)) (node (lf 9003002018649834406036) (lf 139651399532616) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2089185) (lf 122607492775986) (lf 2089185) (lf 2089185))) (node (node (lf 7969822190145161576596) (lf 837748699420655632) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 105015911211163) (lf 837756396002148382) (lf 105015911211163) (lf 105015911211163)) (node (lf 1728667) (lf 9298077847537477845046) (lf 1728667) (lf 1728667)) (node (lf 3162419) (lf 720654015100207116) (lf 3162419) (lf 3162419)))) (node (node (node (lf 13356032135) (lf 3187075) (lf 93469226172458) (lf 13356032135)) (node (lf 1035927981061849222) (lf 10200875032) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 55531042086981) (lf 1135006070465789992) (lf 55531042086981) (lf 55531042086981)) (node (lf 7449927719) (lf 855758701561626632) (lf 7449927719) (lf 7449927719))) (node (node (lf 113809185431691) (lf 13087522846) (lf 93465468076074) (lf 113809185431691)) (node (lf 92487031319405306755432466) (lf 9298086838244058185752) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 12248998395249496195084) (lf 9371864818334892130348) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 9298262528114529304756) (lf 134154579869812) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 954846693886673028) (lf 1008906383028650038) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 105015642742935) (lf 1008905279020367900) (lf 105015642742935) (lf 105015642742935)) (node (lf 1777815) (lf 139654889193596) (lf 1777815) (lf 1777815)) (node (lf 3547567) (lf 6789032397843495747592) (lf 3547567) (lf 3547567))) (node (node (lf 837756402512576650) (lf 927820693310341136) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 8389091381) (lf 116558836432926) (lf 8389091381) (lf 8389091381)) (node (lf 15101305045) (lf 8265096210403906191418) (lf 15101305045) (lf 15101305045)) (node (lf 3244351) (lf 738667307924226060) (lf 3244351) (lf 3244351))))) (node (node (node (node (lf 1335431) (lf 3359055) (lf 882782499758440460) (lf 1335431)) (node (lf 88521357598865) (lf 7084369458605781860368) (lf 88521357598865) (lf 88521357598865)) (node (lf 35738356244511) (lf 8264979101420431556638) (lf 35738356244511) (lf 35738356244511)) (node (lf 1585320401457348688) (lf 9371864829330008408128) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 900803498022609028) (lf 864780748316999696) (lf 101165808074808) (lf 900803498022609028)) (node (lf 57727649128457) (lf 98966247473176) (lf 57727649128457) (lf 57727649128457)) (node (lf 13893181639) (lf 1008911876090232872) (lf 13893181639) (lf 13893181639)) (node (lf 16980467917) (lf 1004407179904008204) (lf 16980467917) (lf 16980467917))) (node (node (lf 44531361882121) (lf 116553870016547) (lf 44531361882121) (lf 44531361882121)) (node (lf 3557187605) (lf 1008893184392282140) (lf 3557187605) (lf 3557187605)) (node (lf 53331750412365) (lf 105565330604086) (lf 53331750412365) (lf 53331750412365)) (node (lf 8389615675) (lf 122606955397162) (lf 8389615675) (lf 8389615675))) (node (node (lf 12282224791) (lf 954873085252239432) (lf 12282224791) (lf 12282224791)) (node (lf 66524816023605) (lf 1144016568389681180) (lf 66524816023605) (lf 66524816023605)) (node (lf 5973286937) (lf 9298023803242437673012) (lf 5973286937) (lf 5973286937)) (node (lf 3490073) (lf 6789140484234552836104) (lf 3490073) (lf 3490073)))) (node (node (node (lf 2483200005) (lf 3473761) (lf 738671705970737172) (lf 2483200005)) (node (lf 303139) (lf 9298167898639304491024) (lf 303139) (lf 303139)) (node (lf 105015911309471) (lf 1008893186003435550) (lf 105015911309471) (lf 105015911309471)) (node (lf 1925351) (lf 9371900862525073948744) (lf 1925351) (lf 1925351))) (node (node (lf 7453250302387237781643) (lf 1144021517937393688) (lf 801730896981262372) (lf 7453250302387237781643)) (node (lf 3288703019) (lf 9297969744653746339864) (lf 3288703019) (lf 3288703019)) (node (lf 99135164195684672269221896) (lf 1144027563506122792) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1990771) (lf 122605076856846) (lf 1990771) (lf 1990771))) (node (node (lf 87970662154376) (lf 13087719478) (lf 87970662154376) (lf 87970662154376)) (node (lf 134702322573461) (lf 139646432772124) (lf 134702322573461) (lf 134702322573461)) (node (lf 64327135043605) (lf 139650460008506) (lf 64327135043605) (lf 64327135043605)) (node (lf 2072827) (lf 116010825220144) (lf 2072827) (lf 2072827))) (node (node (lf 88520954912905) (lf 5829855753602429288464) (lf 88520954912905) (lf 88520954912905)) (node (lf 105565532897432) (lf 1144027563506122780) (lf 105565532897432) (lf 105565532897432)) (node (lf 1007643) (lf 9297996782744185028662) (lf 1007643) (lf 1007643)) (node (lf 3162407) (lf 801715505831755784) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2617319431) (lf 3391859) (lf 828752502127525924) (lf 2617319431)) (node (lf 810742502000967812) (lf 1134990677302804504) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 12953575609) (lf 15033172008) (lf 12953575609) (lf 12953575609)) (node (lf 6778560549) (lf 9372081019704308629600) (lf 6778560549) (lf 6778560549))) (node (node (lf 918813498284261508) (lf 109964249595932) (lf 90166933454884) (lf 918813498284261508)) (node (lf 35737416605713) (lf 7822284261949826400280) (lf 35737416605713) (lf 35737416605713)) (node (lf 5302214667) (lf 138550008840236) (lf 5302214667) (lf 5302214667)) (node (lf 66528305913909) (lf 14161281072) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 46732801187861) (lf 16912449571) (lf 46732801187861) (lf 46732801187861)) (node (lf 93696104703966975552176150) (lf 13825064988) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 974937) (lf 139651667968076) (lf 974937) (lf 974937)) (node (lf 2072769) (lf 122607895380024) (lf 2072769) (lf 2072769))) (node (node (lf 1269787) (lf 1134986279256293392) (lf 1269787) (lf 1269787)) (node (lf 855786745484361882) (lf 1134993975837786142) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 9224371956932425629850) (lf 1135007169977974838) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3309875) (lf 6272559594774731063308) (lf 3309875) (lf 3309875)))) (node (node (node (lf 40133852274697) (lf 3416479) (lf 93469226631210) (lf 40133852274697)) (node (lf 22542605918217) (lf 864774695634141208) (lf 22542605918217) (lf 22542605918217)) (node (lf 97926681115943859833552900) (lf 918834384642424872) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 135255433986214) (lf 122604673957896) (lf 135255433986214) (lf 135255433986214))) (node (node (lf 113810124955787) (lf 1144021518340046878) (lf 93465468338218) (lf 113810124955787)) (node (lf 133602945179827) (lf 1008889887468552216) (lf 133602945179827) (lf 133602945179827)) (node (lf 13758980293) (lf 9371954890327439704108) (lf 13758980293) (lf 13758980293)) (node (lf 8121147447) (lf 116009482977316) (lf 8121147447) (lf 8121147447))) (node (node (lf 954862087250813060) (lf 864793393975787578) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 9076653869361651925142) (lf 837769590141796380) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827015) (lf 8264961099116549947444) (lf 1827015) (lf 1827015)) (node (lf 3178765) (lf 639585917098639368) (lf 3178765) (lf 3178765))) (node (node (lf 1302559) (lf 94567664025616) (lf 1302559) (lf 1302559)) (node (lf 4362510381) (lf 139648580960286) (lf 4362510381) (lf 4362510381)) (node (lf 16980353237) (lf 9371954898024021098554) (lf 16980353237) (lf 16980353237)) (node (lf 3375425) (lf 738667311682322444) (lf 3375425) (lf 3375425)))))) (node (node (node (node (node (lf 155653) (lf 3547567) (lf 6789167508031340363788) (lf 155653)) (node (lf 88521357615247) (lf 100065222246416) (lf 88521357615247) (lf 88521357615247)) (node (lf 8389140509) (lf 810734802398773278) (lf 8389140509) (lf 8389140509)) (node (lf 778319) (lf 7600959383852160712768) (lf 778319) (lf 778319))) (node (node (lf 84122371432583) (lf 3408255) (lf 10738073648) (lf 84122371432583)) (node (lf 31338833174537) (lf 1134990677302902808) (lf 31338833174537) (lf 31338833174537)) (node (lf 117111747289221) (lf 1144014369366392872) (lf 117111747289221) (lf 117111747289221)) (node (lf 13282128667113555558440) (lf 116009215295500) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 927828394321764490) (lf 98966985670696) (lf 107759119401008) (lf 927828394321764490)) (node (lf 133603213631667) (lf 9372080980121890029592) (lf 133603213631667) (lf 133603213631667)) (node (lf 990904631520952460) (lf 102266661453876) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 17114783927) (lf 122606553006116) (lf 17114783927) (lf 17114783927))) (node (node (lf 2080563219) (lf 900825489529700416) (lf 2080563219) (lf 2080563219)) (node (lf 35737953558581) (lf 1008906378532012060) (lf 35737953558581) (lf 35737953558581)) (node (lf 2023575) (lf 7379535397975390371892) (lf 2023575) (lf 2023575)) (node (lf 3375377) (lf 747685508200841224) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1335443) (lf 3473749) (lf 87970460336142) (lf 1335443)) (node (lf 123708011454623) (lf 7379562399781945344016) (lf 123708011454623) (lf 123708011454623)) (node (lf 34638576148511) (lf 7527136360068471586846) (lf 34638576148511) (lf 34638576148511)) (node (lf 843877) (lf 8265096213702441074752) (lf 843877) (lf 843877))) (node (node (lf 2885902347) (lf 107212584484888) (lf 10738319464) (lf 2885902347)) (node (lf 90068884532266470469812234) (lf 112160387203096) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 15503777927) (lf 927851479636181032) (lf 15503777927) (lf 15503777927)) (node (lf 2072749) (lf 1099000914021089292) (lf 2072749) (lf 2072749))) (node (node (lf 10035389090457605750796) (lf 11544059948) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 7852204085) (lf 98959536488476) (lf 7852204085) (lf 7852204085)) (node (lf 53331750395977) (lf 12214796342) (lf 53331750395977) (lf 53331750395977)) (node (lf 16980599027) (lf 1004407181917274154) (lf 16980599027) (lf 16980599027))) (node (node (lf 10330428896601853558792) (lf 1144026468625399884) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 66524816023593) (lf 105561169854492) (lf 66524816023593) (lf 66524816023593)) (node (lf 15101272265) (lf 8265096207105371308084) (lf 15101272265) (lf 15101272265)) (node (lf 3359007) (lf 6789149491433807593480) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11074084997) (lf 3228003) (lf 801722100888240148) (lf 11074084997)) (node (lf 1368227) (lf 774702701744455704) (lf 1368227) (lf 1368227)) (node (lf 1144019871287689398) (lf 9372080983420424912926) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 1925315) (lf 9298167931624653324364) (lf 1925315) (lf 1925315))) (node (node (lf 42333143965709) (lf 107213926793244) (lf 90166933192740) (lf 42333143965709)) (node (lf 3288703013) (lf 819738703118647320) (lf 3288703013) (lf 3288703013)) (node (lf 118760746303684) (lf 1144037459110920232) (lf 118760746303684) (lf 118760746303684)) (node (lf 16443662515) (lf 122605479002132) (lf 16443662515) (lf 16443662515))) (node (node (lf 12013707411) (lf 12885426211) (lf 12013707411) (lf 12013707411)) (node (lf 828761849185206420) (lf 900814488306286620) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 134704738771093) (lf 123158187999296) (lf 134704738771093) (lf 134704738771093)) (node (lf 14093884496544902398014) (lf 14965932080) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 119309428007061) (lf 9371630615761105649680) (lf 119309428007061) (lf 119309428007061)) (node (lf 3959840811) (lf 1144037459110920220) (lf 3959840811) (lf 3959840811)) (node (lf 2056413) (lf 7822284278442500816950) (lf 2056413) (lf 2056413)) (node (lf 3244331) (lf 855758701360300040) (lf 3244331) (lf 3244331)))) (node (node (node (lf 9597689991) (lf 3375481) (lf 765703206855852070) (lf 9597689991)) (node (lf 10846928731713944436742) (lf 6715326495137909162008) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 581699) (lf 837768490630152232) (lf 581699) (lf 581699)) (node (lf 16443547813) (lf 1004392885984198664) (lf 16443547813) (lf 16443547813))) (node (node (lf 17043571204107) (lf 123151745310748) (lf 7010591501604692099110) (lf 17043571204107)) (node (lf 1369129474381414416) (lf 7822320290746845429784) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 13893197963) (lf 8264961094718503436332) (lf 13893197963) (lf 13893197963)) (node (lf 134706483601589) (lf 122607895838776) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 117108257235091) (lf 864790095440904244) (lf 117108257235091) (lf 117108257235091)) (node (lf 135802102669491) (lf 17046683676) (lf 135802102669491) (lf 135802102669491)) (node (lf 581655) (lf 138552693194836) (lf 581655) (lf 581655)) (node (lf 3187075) (lf 1099000917779185732) (lf 3187075) (lf 3187075))) (node (node (lf 2080595979) (lf 8264852992934283558928) (lf 2080595979) (lf 2080595979)) (node (lf 9224227823600260169882) (lf 774706005379743774) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6510321693) (lf 7822284280641524072506) (lf 6510321693) (lf 6510321693)) (node (lf 3178813) (lf 765699906978791436) (lf 3178813) (lf 3178813))))) (node (node (node (node (lf 1106053) (lf 3408201) (lf 828739301008605196) (lf 1106053)) (node (lf 87421577519247) (lf 116557896908816) (lf 87421577519247) (lf 87421577519247)) (node (lf 8388976669) (lf 7084369466302363254814) (lf 8388976669) (lf 8388976669)) (node (lf 1827023) (lf 9298059838636526469184) (lf 1827023) (lf 1827023))) (node (node (lf 110511187370117) (lf 3539327) (lf 855781796473192498) (lf 110511187370117)) (node (lf 26940786647049) (lf 6862963498122637312024) (lf 26940786647049) (lf 26940786647049)) (node (lf 8412670170696942895236) (lf 102262634922024) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1925323) (lf 950352989259120652) (lf 1925323) (lf 1925323))) (node (node (lf 9346855575561) (lf 102265520603176) (lf 101162452385848) (lf 9346855575561)) (node (lf 8929061901273753084066) (lf 810734797835190300) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 100948774286038799349235726) (lf 113261777895476) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 13872496543863466164312) (lf 122606686961702) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10268893331) (lf 954868685058244672) (lf 10268893331) (lf 10268893331)) (node (lf 35737953558569) (lf 864793387331960860) (lf 35737953558569) (lf 35737953558569)) (node (lf 5973385289) (lf 9371783757939645825076) (lf 5973385289) (lf 5973385289)) (node (lf 3178773) (lf 855771899257929736) (lf 3178773) (lf 3178773)))) (node (node (node (lf 872488965) (lf 3490135) (lf 738678309751390228) (lf 872488965)) (node (lf 123708011454609) (lf 864770301345923088) (lf 123708011454609) (lf 123708011454609)) (node (lf 11732417495893935570974) (lf 9371810767442782191646) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 942187) (lf 9371954901322555981888) (lf 942187) (lf 942187))) (node (node (lf 10403029131) (lf 878307490654584856) (lf 6789149506826970382372) (lf 10403029131)) (node (lf 837764100167843978) (lf 138548666662936) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 57729796874311) (lf 1144024264971190312) (lf 57729796874311) (lf 57729796874311)) (node (lf 16980222125) (lf 950352989393338382) (lf 16980222125) (lf 16980222125))) (node (node (lf 88520417992841) (lf 12080021539) (lf 88520417992841) (lf 88520417992841)) (node (lf 7852171285) (lf 109955994943516) (lf 7852171285) (lf 7852171285)) (node (lf 696403) (lf 109963645616186) (lf 696403) (lf 696403)) (node (lf 17114816699) (lf 122606955659306) (lf 17114816699) (lf 17114816699))) (node (node (lf 10330573028832560971784) (lf 1135030259721961507) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 101717107974297) (lf 1135017065582231580) (lf 101717107974297) (lf 101717107974297)) (node (lf 761931) (lf 9371954894725486215220) (lf 761931) (lf 761931)) (node (lf 3522847) (lf 7231889363602151653384) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13221601413) (lf 3211625) (lf 9002812830075578630164) (lf 13221601413)) (node (lf 88253503491431971867082756) (lf 837753097467166744) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1144019321196298398) (lf 12214255656) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 8929278100447367282850) (lf 9372081008709192351820) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 81000834017453136196747268) (lf 1597468) (lf 9002812838871671652388) (lf 81000834017453136196747268)) (node (lf 95119232770189) (lf 7379535382582227583000) (lf 95119232770189) (lf 95119232770189)) (node (lf 118760746303624) (lf 100067101294636) (lf 118760746303624) (lf 118760746303624)) (node (lf 2007157) (lf 122605479460884) (lf 2007157) (lf 2007157))) (node (node (lf 15944596496403) (lf 13423370312) (lf 15944596496403) (lf 15944596496403)) (node (lf 1098979476296204436) (lf 1144008871808172060) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 134704470204565) (lf 116561655005256) (lf 134704470204565) (lf 134704470204565)) (node (lf 2089213) (lf 1004403883919212594) (lf 2089213) (lf 2089213))) (node (node (lf 119309428007049) (lf 9663905808) (lf 119309428007049) (lf 119309428007049)) (node (lf 105015911276715) (lf 10603528222) (lf 105015911276715) (lf 105015911276715)) (node (lf 1826971) (lf 9371810780636921724982) (lf 1826971) (lf 1826971)) (node (lf 3178801) (lf 74773770665992) (lf 3178801) (lf 3178801)))) (node (node (node (lf 11208351879) (lf 3473785) (lf 855775199403425830) (lf 11208351879)) (node (lf 100066766635142) (lf 711652312061558808) (lf 100066766635142) (lf 100066766635142)) (node (lf 1613893) (lf 954862082686615592) (lf 1613893) (lf 1613893)) (node (lf 7047274567) (lf 122604673695752) (lf 7047274567) (lf 7047274567))) (node (node (lf 43432789794823) (lf 139651063988252) (lf 828755793683021866) (lf 43432789794823)) (node (lf 63225878470707) (lf 918817894920978456) (lf 63225878470707) (lf 63225878470707)) (node (lf 44535388872717) (lf 8264979109117012951084) (lf 44535388872717) (lf 44535388872717)) (node (lf 1135041812513980628) (lf 10738098256) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 117110136316053) (lf 900827140072210486) (lf 117110136316053) (lf 117110136316053)) (node (lf 135802102669479) (lf 900818886352863260) (lf 135802102669479) (lf 135802102669479)) (node (lf 1827033) (lf 139653010145376) (lf 1827033) (lf 1827033)) (node (lf 3293443) (lf 720652915320127496) (lf 3293443) (lf 3293443))) (node (node (lf 12550660251) (lf 864770297587630096) (lf 12550660251) (lf 12550660251)) (node (lf 8389140539) (lf 105563719991326) (lf 8389140539) (lf 8389140539)) (node (lf 8389369933) (lf 9371810782835944980538) (lf 8389369933) (lf 8389369933)) (node (lf 3309885) (lf 87970326315020) (lf 3309885) (lf 3309885))))) (node (node (node (node (lf 1597573) (lf 3391821) (lf 1098955282677366796) (lf 1597573)) (node (lf 8191210140627843104910) (lf 139647641436176) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 11658900736126092673052) (lf 9297978755151535980574) (lf 11658900736126092673052) (lf 11658900736126092673052)) (node (lf 12986944728738600517712) (lf 8265060184905422045248) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 900799099506311300) (lf 107212047712272) (lf 1098976176351641650) (lf 900799099506311300)) (node (lf 57727112224777) (lf 774702706844860440) (lf 57727112224777) (lf 57727112224777)) (node (lf 6912860231) (lf 918839882200645672) (lf 6912860231) (lf 6912860231)) (node (lf 2072811) (lf 1004400582834143244) (lf 2072811) (lf 2072811))) (node (node (lf 44531361898505) (lf 107215269134376) (lf 104460584615998) (lf 44531361898505)) (node (lf 1482805) (lf 918821190502694940) (lf 1482805) (lf 1482805)) (node (lf 122059683840142) (lf 138550545711156) (lf 122059683840142) (lf 122059683840142)) (node (lf 13872496542763149099064) (lf 122606687420454) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 10671546515) (lf 1144021520621748288) (lf 10671546515) (lf 10671546515)) (node (lf 66524279136297) (lf 1008908577555300380) (lf 66524279136297) (lf 66524279136297)) (node (lf 8120967257) (lf 7822284277342989189172) (lf 8120967257) (lf 8120967257)) (node (lf 3408153) (lf 6125057697579801018376) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1409392645) (lf 3375457) (lf 828750302298963988) (lf 1409392645)) (node (lf 1008911880453079184) (lf 918813496874467344) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 106115691372703) (lf 9298077834343338311710) (lf 106115691372703) (lf 106115691372703)) (node (lf 1990885) (lf 8265069196502723313736) (lf 1990885) (lf 1990885))) (node (node (lf 11476787339) (lf 1134990677302861848) (lf 6789167521225479897124) (lf 11476787339)) (node (lf 1053944578863022218) (lf 7379508360984463310872) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 57729259970569) (lf 112158239719464) (lf 57729259970569) (lf 57729259970569)) (node (lf 1648386740300103782) (lf 1004410478573158414) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 79724123619464) (lf 12214255651) (lf 79724123619464) (lf 79724123619464)) (node (lf 134702591025331) (lf 123151745089564) (lf 134702591025331) (lf 134702591025331)) (node (lf 1990867) (lf 123157785346106) (lf 1990867) (lf 1990867)) (node (lf 2072701) (lf 1098994318964588586) (lf 2072701) (lf 2072701))) (node (node (lf 88520954929289) (lf 138549404860536) (lf 88520954929289) (lf 88520954929289)) (node (lf 105565532897460) (lf 112158239719452) (lf 105565532897460) (lf 105565532897460)) (node (lf 679963) (lf 7084387493895012302902) (lf 679963) (lf 679963)) (node (lf 3260709) (lf 882780298319101960) (lf 3260709) (lf 3260709)))) (node (node (node (lf 7231862348606289805445) (lf 3285391) (lf 765702107344224292) (lf 7231862348606289805445)) (node (lf 88255274414894044026257412) (lf 954846689523630104) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 35738356228145) (lf 13690830888) (lf 35738356228145) (lf 35738356228145)) (node (lf 7047258149) (lf 9372081013107238862932) (lf 7047258149) (lf 7047258149))) (node (node (lf 112709673787525) (lf 107214597963804) (lf 9002839860469435924516) (lf 112709673787525)) (node (lf 95119165653132) (lf 9297996766251510611992) (lf 95119165653132) (lf 95119165653132)) (node (lf 7181279307) (lf 116559775957036) (lf 7181279307) (lf 7181279307)) (node (lf 68727597867093) (lf 122606687879206) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 46731190542357) (lf 15033720928) (lf 46731190542357) (lf 46731190542357)) (node (lf 93694038668630720082395158) (lf 12885426204) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9002984002601856041108) (lf 116561923440716) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2089153) (lf 1004407182856798264) (lf 2089153) (lf 2089153))) (node (node (lf 7969822186296669536392) (lf 864770297587531792) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 138001528610987) (lf 864777994169024542) (lf 138001528610987) (lf 138001528610987)) (node (lf 2056395) (lf 1008906380142968886) (lf 2056395) (lf 2056395)) (node (lf 3195187) (lf 639588116121894924) (lf 3195187) (lf 3195187)))) (node (node (node (lf 7305658333200028598407) (lf 3219847) (lf 801734202898137130) (lf 7305658333200028598407)) (node (lf 1035927981061849222) (lf 810731499300388888) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 46734412128261) (lf 1144013269854748712) (lf 46734412128261) (lf 46734412128261)) (node (lf 6912794663) (lf 1004407179635572744) (lf 6912794663) (lf 6912794663))) (node (node (lf 87420906365063) (lf 810737553727979550) (lf 1098971775351783466) (lf 87420906365063)) (node (lf 92487031319406406267060242) (lf 8265096191712208519192) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 12249052440094493458444) (lf 8265096202707324796972) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 1135041811574325428) (lf 1004393987374891044) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 954862087250813074) (lf 1008913531129298998) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 135802505322663) (lf 98964099989532) (lf 135802505322663) (lf 135802505322663)) (node (lf 1728711) (lf 6863008549512073887796) (lf 1728711) (lf 1728711)) (node (lf 3211529) (lf 7231754255613330292744) (lf 3211529) (lf 3211529))) (node (node (lf 1946378253) (lf 1008885487810969616) (lf 1946378253) (lf 1946378253)) (node (lf 3959791645) (lf 123155906297886) (lf 3959791645) (lf 3959791645)) (node (lf 15101305037) (lf 9298113878533520130106) (lf 15101305037) (lf 15101305037)) (node (lf 3277119) (lf 6789140486433576091660) (lf 3277119) (lf 3277119))))) (node (node (node (node (lf 1597575) (lf 3457359) (lf 76972793921548) (lf 1597575)) (node (lf 106113677910169) (lf 819734305072136208) (lf 106113677910169) (lf 106113677910169)) (node (lf 69823350956091) (lf 837756400163045406) (lf 69823350956091) (lf 69823350956091)) (node (lf 1585320401457315920) (lf 7822347334334842257472) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 1138699) (lf 878307490117713936) (lf 1098979474886524984) (lf 1138699)) (node (lf 57728185999369) (lf 100065759117336) (lf 57728185999369) (lf 57728185999369)) (node (lf 15503794375) (lf 105561169854504) (lf 15503794375) (lf 15503794375)) (node (lf 2072805) (lf 1004410478438940684) (lf 2072805) (lf 2072805))) (node (node (lf 44533509398541) (lf 116553870237736) (lf 44533509398541) (lf 44533509398541)) (node (lf 7852171315) (lf 86869471903772) (lf 7852171315) (lf 7852171315)) (node (lf 44535523155985) (lf 109963377180726) (lf 44535523155985) (lf 44535523155985)) (node (lf 8523833459) (lf 950357389318963242) (lf 8523833459) (lf 8523833459))) (node (node (lf 12282159239) (lf 1135017070347386952) (lf 12282159239) (lf 12282159239)) (node (lf 31339638497305) (lf 900825483422728220) (lf 31339638497305) (lf 31339638497305)) (node (lf 8120901657) (lf 9371810779537410097204) (lf 8120901657) (lf 8120901657)) (node (lf 3522841) (lf 7231862342004387381256) (lf 3522841) (lf 3522841)))) (node (node (node (lf 4630683653) (lf 3490145) (lf 6567779561946705330196) (lf 4630683653)) (node (lf 319523) (lf 9371954874934276915216) (lf 319523) (lf 319523)) (node (lf 140200551866551) (lf 9298167906335885885470) (lf 140200551866551) (lf 140200551866551)) (node (lf 1990887) (lf 9371954905720602493000) (lf 1990887) (lf 1990887))) (node (node (lf 1155085) (lf 107212987154460) (lf 828752495148138532) (lf 1155085)) (node (lf 26941055131661) (lf 9371756720948718764056) (lf 26941055131661) (lf 26941055131661)) (node (lf 99135754527523827993837576) (lf 1135023662652096552) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 7852679219) (lf 116009215361044) (lf 7852679219) (lf 7852679219))) (node (node (lf 1204243) (lf 12482723875) (lf 1204243) (lf 1204243)) (node (lf 101716973625493) (lf 11543085084) (lf 101716973625493) (lf 101716973625493)) (node (lf 102762974726248130400632900) (lf 109964048269376) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2072821) (lf 122607894986800) (lf 2072821) (lf 2072821))) (node (node (lf 101715631349909) (lf 6346364587667236257808) (lf 101715631349909) (lf 101715631349909)) (node (lf 105565532881048) (lf 1008922871206674460) (lf 105565532881048) (lf 105565532881048)) (node (lf 104576584825608356753915930) (lf 9371783759039157452854) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3211559) (lf 7010591485112017682440) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2617368583) (lf 3195253) (lf 855774099891798052) (lf 2617368583)) (node (lf 1026919682631049378) (lf 1143997876691763224) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 12953575585) (lf 983080) (lf 12953575585) (lf 12953575585)) (node (lf 2007269) (lf 1144052852273938552) (lf 2007269) (lf 2007269))) (node (node (lf 918828891648401546) (lf 112163272884252) (lf 765703199339659302) (lf 918828891648401546)) (node (lf 35737416572945) (lf 8265006119719660945432) (lf 35737416572945) (lf 35737416572945)) (node (lf 13893214411) (lf 139649520484396) (lf 13893214411) (lf 13893214411)) (node (lf 68727329169461) (lf 14966587440) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 83417800140907063963435012) (lf 16912769148) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 93696104730989123407757334) (lf 14227767324) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 729111) (lf 116562057658446) (lf 729111) (lf 729111)) (node (lf 16980385985) (lf 122607895429176) (lf 16980385985) (lf 16980385985))) (node (node (lf 2080612379) (lf 1143993478645252112) (lf 2080612379) (lf 2080612379)) (node (lf 1126004372998078634) (lf 1144001175226744862) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1810525) (lf 1144014369366933558) (lf 1810525) (lf 1810525)) (node (lf 3326259) (lf 666609713886167052) (lf 3326259) (lf 3326259)))) (node (node (node (lf 40134926016521) (lf 3441021) (lf 97867272699952) (lf 40134926016521)) (node (lf 57727112241189) (lf 900803493189976088) (lf 57727112241189) (lf 57727112241189)) (node (lf 117111747322053) (lf 954863182198259752) (lf 117111747322053) (lf 117111747322053)) (node (lf 66527500755017) (lf 122604674154504) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 113810124955783) (lf 327715) (lf 828760191729549360) (lf 113810124955783)) (node (lf 102816485367955) (lf 9298167903037351002136) (lf 102816485367955) (lf 102816485367955)) (node (lf 13758980237) (lf 1135001672419835948) (lf 13758980237) (lf 13758980237)) (node (lf 8523800631) (lf 122606552743972) (lf 8523800631) (lf 8523800631))) (node (node (lf 1237015) (lf 878307492936286266) (lf 1237015) (lf 1237015)) (node (lf 9076626847213796245654) (lf 864791188308672540) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2023647) (lf 819754096281436212) (lf 2023647) (lf 2023647)) (node (lf 3244301) (lf 639585919246123016) (lf 3244301) (lf 3244301))) (node (node (lf 10551960965571011592206) (lf 6715389541134645952528) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4362510365) (lf 6715425577628246376478) (lf 4362510365) (lf 4362510365)) (node (lf 16980353229) (lf 1135009369001230394) (lf 16980353229) (lf 16980353229)) (node (lf 3408193) (lf 9002749775282748817420) (lf 3408193) (lf 3408193)))))) (node (node (node (node (node (lf 90119) (lf 3293509) (lf 7231889365801174908940) (lf 90119)) (node (lf 88521357582479) (lf 102264245534736) (lf 88521357582479) (lf 88521357582479)) (node (lf 3557138461) (lf 9297969747952281223198) (lf 3557138461) (lf 3557138461)) (node (lf 1040479) (lf 7822320312737077985344) (lf 1040479) (lf 1040479))) (node (node (lf 110511187370119) (lf 3441023) (lf 10738270256) (lf 110511187370119)) (node (lf 57728185999399) (lf 1143997876691861528) (lf 57728185999399) (lf 57728185999399)) (node (lf 8412670172896167502018) (lf 864793387331960872) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1925227) (lf 122606285062156) (lf 1925227) (lf 1925227))) (node (node (lf 927828394321764486) (lf 98960543219752) (lf 6979977264) (lf 927828394321764486)) (node (lf 133602945163411) (lf 86864103194652) (lf 133602945163411) (lf 133602945163411)) (node (lf 1695823) (lf 105565196386356) (lf 1695823) (lf 1695823)) (node (lf 16577781943) (lf 122606553202724) (lf 16577781943) (lf 16577781943))) (node (node (lf 2080563207) (lf 900827140743299136) (lf 2080563207) (lf 2080563207)) (node (lf 31339772813353) (lf 100063611633692) (lf 31339772813353) (lf 31339772813353)) (node (lf 9076798002143725928598) (lf 8264979113515059462196) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 3457297) (lf 87970057420808) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1597587) (lf 3539285) (lf 738668407435853838) (lf 1597587)) (node (lf 106113677861009) (lf 7527136352371890192400) (lf 106113677861009) (lf 106113677861009)) (node (lf 69823216705591) (lf 7822284265248361283614) (lf 69823216705591) (lf 69823216705591)) (node (lf 876645) (lf 954868682172563520) (lf 876645) (lf 876645))) (node (node (lf 5033517067) (lf 107212584583192) (lf 134151156957288) (lf 5033517067)) (node (lf 10994736881380117200906) (lf 116558433779736) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8486430125394151096454) (lf 954873077803057192) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1679533) (lf 122606285078542) (lf 1679533) (lf 1679533))) (node (node (lf 10035389090457605734408) (lf 878300894926897196) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 64325255864341) (lf 100059182333980) (lf 64325255864341) (lf 64325255864341)) (node (lf 44535388905489) (lf 138550679928886) (lf 44535388905489) (lf 44535388905489)) (node (lf 16980599019) (lf 950367284923760682) (lf 16980599019) (lf 16980599019))) (node (node (lf 10330573011789929414664) (lf 1008922875703066708) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 66524816023577) (lf 1135012667535654940) (lf 66524816023577) (lf 66524816023577)) (node (lf 15101272217) (lf 9298113875234985246772) (lf 15101272217) (lf 15101272217)) (node (lf 3408159) (lf 747672310303211528) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13221568645) (lf 3260771) (lf 828743699055116308) (lf 13221568645)) (node (lf 1400995) (lf 10200776728) (lf 1400995) (lf 1400995)) (node (lf 9371810785588751548574) (lf 11543085096) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1925283) (lf 9371954907919625748556) (lf 1925283) (lf 1925283))) (node (node (lf 42334217707533) (lf 286748) (lf 90167335845924) (lf 42334217707533)) (node (lf 26941055082509) (lf 9297978751853001097240) (lf 26941055082509) (lf 26941055082509)) (node (lf 972888033719779464) (lf 138546787581992) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16577880243) (lf 1004403881905946644) (lf 16577880243) (lf 16577880243))) (node (node (lf 12013756563) (lf 12886237248) (lf 12013756563) (lf 12013756563)) (node (lf 1098979476296319140) (lf 954857684640038940) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 134705007206597) (lf 12885884992) (lf 134705007206597) (lf 134705007206597)) (node (lf 14093884496544365527102) (lf 14966128688) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 101715631349897) (lf 711647907975233552) (lf 101715631349897) (lf 101715631349897)) (node (lf 3959840795) (lf 138546787581980) (lf 3959840795) (lf 3959840795)) (node (lf 1810587) (lf 8265006136212335362102) (lf 1810587) (lf 1810587)) (node (lf 3260715) (lf 855758702970912776) (lf 3260715) (lf 3260715)))) (node (node (node (lf 10134560903) (lf 3408249) (lf 91270202916902) (lf 10134560903)) (node (lf 10847144912192706764834) (lf 6862900447727854010392) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 1614019) (lf 864790088797028392) (lf 1614019) (lf 1614019)) (node (lf 15369543845) (lf 1004393985495842824) (lf 15369543845) (lf 15369543845))) (node (node (lf 43431850270731) (lf 10939727900) (lf 828753596270444582) (lf 43431850270731)) (node (lf 11215908654132547092496) (lf 8265042148516679974936) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 8634004080183119200394) (lf 9297978762848117375020) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 139104664461525) (lf 116011228725310) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 117110136283283) (lf 878307492533633076) (lf 117110136283283) (lf 117110136283283)) (node (lf 105015777091751) (lf 819754091852234780) (lf 105015777091751) (lf 105015777091751)) (node (lf 974871) (lf 139652204838996) (lf 974871) (lf 974871)) (node (lf 3252619) (lf 14966177896) (lf 3252619) (lf 3252619))) (node (node (lf 3959676955) (lf 711647914015047696) (lf 3959676955) (lf 3959676955)) (node (lf 4362559541) (lf 98966650126366) (lf 4362559541) (lf 4362559541)) (node (lf 6241820749) (lf 8265006138411358617658) (lf 6241820749) (lf 6241820749)) (node (lf 3195197) (lf 87970325856268) (lf 3195197) (lf 3195197))))) (node (node (node (node (lf 1138821) (lf 3424585) (lf 882782497342357516) (lf 1138821)) (node (lf 105014032031887) (lf 123154966773776) (lf 105014032031887) (lf 105014032031887)) (node (lf 11658630516849915559964) (lf 7822239229252087496734) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 2089183) (lf 9371846814931498893376) (lf 2089183) (lf 2089183))) (node (node (lf 110511187435657) (lf 878285499884830736) (lf 97867272945714) (lf 110511187435657)) (node (lf 57727649128485) (lf 7379472332187444281368) (lf 57727649128485) (lf 57727649128485)) (node (lf 8412670172895966150788) (lf 1135009369000722472) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925291) (lf 1004396184787566604) (lf 1925291) (lf 1925291))) (node (node (lf 26939175854093) (lf 105557411561507) (lf 1098979471933636664) (lf 26939175854093)) (node (lf 8929043885775664726162) (lf 819741997224149020) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 113813078204559) (lf 116560312827956) (lf 113813078204559) (lf 113813078204559)) (node (lf 13872496543863466164280) (lf 1004407181648838694) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10671562903) (lf 954868679756505152) (lf 10671562903) (lf 10671562903)) (node (lf 35737953558553) (lf 900822184887795740) (lf 35737953558553) (lf 35737953558553)) (node (lf 8120901717) (lf 7379562419573154644020) (lf 8120901717) (lf 8120901717)) (node (lf 3277077) (lf 87970057682952) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1409359877) (lf 3359067) (lf 747685509006147604) (lf 1409359877)) (node (lf 864779649745617040) (lf 9298023783451228373008) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 106115691405495) (lf 9298059819944828796958) (lf 106115691405495) (lf 106115691405495)) (node (lf 106994141370981130044981282) (lf 1135012667536113728) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 11476770955) (lf 900827138058944536) (lf 747687703466000420) (lf 11476770955)) (node (lf 1053944578930204834) (lf 139648178307096) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 57729259986953) (lf 927853678659469352) (lf 57729259986953) (lf 57729259986953)) (node (lf 1135035764260307116) (lf 122605076348942) (lf 1135035764260307116) (lf 1135035764260307116))) (node (node (lf 88520417976457) (lf 12080930868) (lf 88520417976457) (lf 88520417976457)) (node (lf 64324987297813) (lf 112155286634524) (lf 64324987297813) (lf 64324987297813)) (node (lf 942163) (lf 112162668904506) (lf 942163) (lf 942163)) (node (lf 16846315707) (lf 116009886089258) (lf 16846315707) (lf 16846315707))) (node (node (lf 88520954929301) (lf 1135030264486920288) (lf 88520954929301) (lf 88520954929301)) (node (lf 106115288719513) (lf 1144024264971190300) (lf 106115288719513) (lf 106115288719513)) (node (lf 1007709) (lf 1135006070466347060) (lf 1007709) (lf 1007709)) (node (lf 3178789) (lf 765686708812726280) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11074183301) (lf 3309929) (lf 9002839851673342902292) (lf 11074183301)) (node (lf 88255274414894044227608610) (lf 864774695634042904) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1581121) (lf 12482723880) (lf 1581121) (lf 1581121)) (node (lf 1876069) (lf 1008922872817385556) (lf 1876069) (lf 1876069))) (node (node (lf 95117487743115) (lf 98966985670684) (lf 7010591500505180471332) (lf 95117487743115)) (node (lf 11611234469) (lf 7527109335172172431384) (lf 11611234469) (lf 11611234469)) (node (lf 118760746287240) (lf 102266124582956) (lf 118760746287240) (lf 118760746287240)) (node (lf 68727597867123) (lf 122605479510036) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 46731190509587) (lf 13691805772) (lf 46731190509587) (lf 46731190509587)) (node (lf 1499191) (lf 12080021532) (lf 1499191) (lf 1499191)) (node (lf 9003002018649834406084) (lf 123158724870216) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 17114833121) (lf 1004410480989077554) (lf 17114833121) (lf 17114833121))) (node (node (lf 6789122479188201341064) (lf 810727101253779472) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 105015911276699) (lf 810734797835272222) (lf 105015911276699) (lf 105015911276699)) (node (lf 1728715) (lf 9298059833138968330294) (lf 1728715) (lf 1728715)) (node (lf 3211569) (lf 74774173319176) (lf 3211569) (lf 3211569)))) (node (node (node (lf 13355835527) (lf 3506553) (lf 91270203375654) (lf 13355835527)) (node (lf 126456052375714) (lf 9297870665461944008728) (lf 126456052375714) (lf 126456052375714)) (node (lf 46734412161093) (lf 1008905279020367912) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047274535) (lf 1004400582565707784) (lf 7047274535) (lf 7047274535))) (node (node (lf 9961593089371192508422) (lf 774706000279396382) (lf 882798990016774186) (lf 9961593089371192508422)) (node (lf 92484965266054652776169490) (lf 9298077831044803428376) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 12249052440094493458500) (lf 837764096744439852) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 1135041812513980596) (lf 14966587496) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 117110136283269) (lf 918841538581725238) (lf 117110136283269) (lf 117110136283269)) (node (lf 105015642841255) (lf 918833285130780700) (lf 105015642841255) (lf 105015642841255)) (node (lf 1777863) (lf 16912449656) (lf 1777863) (lf 1777863)) (node (lf 3318163) (lf 6272523563778688778248) (lf 3318163) (lf 3318163))) (node (node (lf 12550627475) (lf 900799095143464976) (lf 12550627475) (lf 12550627475)) (node (lf 3959857197) (lf 109961766567966) (lf 3959857197) (lf 3959857197)) (node (lf 6241755165) (lf 8265042167208377647162) (lf 6241755165) (lf 6241755165)) (node (lf 3162431) (lf 1098966279404814348) (lf 3162431) (lf 3162431))))) (node (node (node (node (lf 1138823) (lf 3440973) (lf 9002839847275296391180) (lf 1138823)) (node (lf 8191210140627843072142) (lf 6715425569931664982032) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1564735) (lf 9371765731446508404766) (lf 1564735) (lf 1564735)) (node (lf 12986944728738600517712) (lf 918839885153534016) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 900803497552822404) (lf 13087408144) (lf 855785095008075832) (lf 900803497552822404)) (node (lf 31339370061833) (lf 9297933715856727310360) (lf 31339370061833) (lf 31339370061833)) (node (lf 5302181895) (lf 927847081589604392) (lf 5302181895) (lf 5302181895)) (node (lf 1925325) (lf 1004403881369075724) (lf 1925325) (lf 1925325))) (node (node (lf 44533509398543) (lf 109962102112296) (lf 107759522349124) (lf 44533509398543)) (node (lf 3825639475) (lf 927828389891653660) (lf 3825639475) (lf 3825639475)) (node (lf 999912930287337614) (lf 139650057355316) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 2056315) (lf 122606687469606) (lf 2056315) (lf 2056315))) (node (node (lf 12282159251) (lf 918844288233209928) (lf 12282159251) (lf 12282159251)) (node (lf 66524279136281) (lf 102262634922012) (lf 66524279136281) (lf 66524279136281)) (node (lf 6510288921) (lf 8265006135112823734324) (lf 6510288921) (lf 6510288921)) (node (lf 3424537) (lf 6272631650169745866760) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2483134469) (lf 3408225) (lf 87970863185940) (lf 2483134469)) (node (lf 8265006124671624741008) (lf 9298077826646756917264) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 140200686117047) (lf 9371864810638310735902) (lf 140200686117047) (lf 140200686117047)) (node (lf 1876163) (lf 927851482454802504) (lf 1876163) (lf 1876163))) (node (node (lf 11476885643) (lf 1134990677303123992) (lf 765702101975515172) (lf 11476885643)) (node (lf 1417261) (lf 8264952076524132401176) (lf 1417261) (lf 1417261)) (node (lf 57729796874249) (lf 1144026463994478632) (lf 57729796874249) (lf 57729796874249)) (node (lf 1648378493627318350) (lf 122605076611086) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 87970662170764) (lf 12215148598) (lf 87970662170764) (lf 87970662170764)) (node (lf 99517816152213) (lf 8053391388) (lf 99517816152213) (lf 99517816152213)) (node (lf 1728659) (lf 12483231802) (lf 1728659) (lf 1728659)) (node (lf 8389566557) (lf 1099000916034355242) (lf 8389566557) (lf 8389566557))) (node (node (lf 101715631349911) (lf 1144052856904466556) (lf 101715631349911) (lf 101715631349911)) (node (lf 864792845495992472) (lf 1135019264605519900) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1007691) (lf 8264979114614571089974) (lf 1007691) (lf 1007691)) (node (lf 3309861) (lf 74772159791112) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1105927) (lf 3342703) (lf 90170691289124) (lf 1105927)) (node (lf 99517413499013) (lf 1008889885857382424) (lf 99517413499013) (lf 99517413499013)) (node (lf 4362543153) (lf 13825065000) (lf 4362543153) (lf 4362543153)) (node (lf 7852564549) (lf 1135030259722158176) (lf 7852564549) (lf 7852564549))) (node (node (lf 112711552868493) (lf 107214866432028) (lf 882795692287361060) (lf 112711552868493)) (node (lf 35737416605737) (lf 9371783742546483036184) (lf 35737416605737) (lf 35737416605737)) (node (lf 5167996939) (lf 123156845821996) (lf 5167996939) (lf 5167996939)) (node (lf 68727597867061) (lf 116009886548010) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 46732801155093) (lf 15033983072) (lf 46732801155093) (lf 46732801155093)) (node (lf 93696104730989123407855654) (lf 13422362652) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9003002017000365523092) (lf 123158993305676) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17114603713) (lf 101160640446520) (lf 17114603713) (lf 17114603713))) (node (node (lf 7969822190145161576584) (lf 1008885487810871312) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 102816351084699) (lf 1008893184392364062) (lf 102816351084699) (lf 102816351084699)) (node (lf 1663131) (lf 9298167919530025418806) (lf 1663131) (lf 1663131)) (node (lf 3227955) (lf 639588118269378572) (lf 3227955) (lf 3227955)))) (node (node (node (lf 1122313) (lf 3375485) (lf 828755800662409258) (lf 1122313)) (node (lf 26940786663461) (lf 819738698689347608) (lf 26940786663461) (lf 26940786663461)) (node (lf 97926681079912863791333380) (lf 837769590141796392) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577781927) (lf 1004410478170505224) (lf 16577781927) (lf 16577781927))) (node (node (lf 113809185431687) (lf 89620801847326) (lf 882798990822244394) (lf 113809185431687)) (node (lf 102816619602099) (lf 954846691940007960) (lf 102816619602099) (lf 102816619602099)) (node (lf 12249052438445024641036) (lf 1008900882584829996) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 2023543) (lf 950352990869733412) (lf 2023543) (lf 2023543))) (node (node (lf 7822230218758660702340) (lf 1135014320695902262) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 7010591510958326464662) (lf 1135006070465789980) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2023635) (lf 7084369478396991160372) (lf 2023635) (lf 2023635)) (node (lf 3293449) (lf 630578719991365640) (lf 3293449) (lf 3293449))) (node (node (lf 1946329101) (lf 79172890591248) (lf 1946329101) (lf 1946329101)) (node (lf 8389091373) (lf 10604183582) (lf 8389091373) (lf 8389091373)) (node (lf 16980386013) (lf 1008908579166224442) (lf 16980386013) (lf 16980386013)) (node (lf 3326271) (lf 7231862344203410636812) (lf 3326271) (lf 3326271))))) (node (node (node (node (lf 1204363) (lf 3375445) (lf 765699907113009166) (lf 1204363)) (node (lf 123705863954585) (lf 9297978747454954586128) (lf 123705863954585) (lf 123705863954585)) (node (lf 35738356211743) (lf 9297996769550045495326) (lf 35738356211743) (lf 35738356211743)) (node (lf 15101304993) (lf 927847084408291392) (lf 15101304993) (lf 15101304993))) (node (node (lf 1006739467) (lf 900827137522073616) (lf 104464342908990) (lf 1006739467)) (node (lf 10994520700901422022666) (lf 102264782405656) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 13490512007) (lf 1135012667535654952) (lf 13490512007) (lf 13490512007)) (node (lf 1876173) (lf 122604942393356) (lf 1876173) (lf 1876173))) (node (node (lf 44533509398537) (lf 116561319460904) (lf 44533509398537) (lf 44533509398537)) (node (lf 64324987412501) (lf 1134993975837704220) (lf 64324987412501) (lf 64324987412501)) (node (lf 53331750412361) (lf 112162400469046) (lf 53331750412361) (lf 53331750412361)) (node (lf 8523833451) (lf 950360687853895722) (lf 8523833451) (lf 8523833451))) (node (node (lf 6715326495144419672198) (lf 1144024269602144328) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 66524279119913) (lf 918839882200645660) (lf 66524279119913) (lf 66524279119913)) (node (lf 15101272277) (lf 8265042163909842763828) (lf 15101272277) (lf 15101272277)) (node (lf 3375389) (lf 738665111048454152) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4630814725) (lf 3514795) (lf 6789140490831622602772) (lf 4630814725)) (node (lf 352291) (lf 1143993478646005776) (lf 352291) (lf 352291)) (node (lf 140200551866527) (lf 9371954882630858309662) (lf 140200551866527) (lf 140200551866527)) (node (lf 1892547) (lf 1135017065582624840) (lf 1892547) (lf 1892547))) (node (node (lf 42332338626571) (lf 2684641308) (lf 855774093315014692) (lf 42332338626571)) (node (lf 3020251173) (lf 7084369463003828371480) (lf 3020251173) (lf 3020251173)) (node (lf 99135754527527676485877768) (lf 1144030862041055272) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 111830139851395719213236274) (lf 1004392886789505044) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 3422724115) (lf 12483584058) (lf 3422724115) (lf 3422724115)) (node (lf 134702591025317) (lf 810742494416699420) (lf 134702591025317) (lf 134702591025317)) (node (lf 102762089264516544363790356) (lf 112163071557696) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2072797) (lf 122608297689136) (lf 2072797) (lf 2072797))) (node (node (lf 119307817394325) (lf 83572547584016) (lf 119307817394325) (lf 119307817394325)) (node (lf 1531963) (lf 1144030862041055260) (lf 1531963) (lf 1531963)) (node (lf 1827037) (lf 7379562420672666271798) (lf 1827037) (lf 1827037)) (node (lf 3309863) (lf 828737103596027912) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4764852231) (lf 3277173) (lf 882795697656070180) (lf 4764852231)) (node (lf 1026915284114751620) (lf 711652306692849688) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12953526433) (lf 16912449576) (lf 12953526433) (lf 12953526433)) (node (lf 1876165) (lf 116009886015530) (lf 1876165) (lf 1876165))) (node (node (lf 918828891447050372) (lf 116559171977244) (lf 828753594659766310) (lf 918828891447050372)) (node (lf 11215908654132547092496) (lf 864774699392434200) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 15772262603) (lf 810742498980167724) (lf 15772262603) (lf 15772262603)) (node (lf 112434676543674628493180980) (lf 116010423418930) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 83418980840616371454885892) (lf 16912449603) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 105015777091763) (lf 15033171996) (lf 105015777091763) (lf 105015777091763)) (node (lf 680007) (lf 138552290541646) (lf 680007) (lf 680007)) (node (lf 1843393) (lf 122608297836606) (lf 1843393) (lf 1843393))) (node (node (lf 1946378251) (lf 86871082516496) (lf 1946378251) (lf 1946378251)) (node (lf 1126004372998078618) (lf 94568603549726) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6510321749) (lf 9372080996614564446262) (lf 6510321749) (lf 6510321749)) (node (lf 3359031) (lf 9002677717688710758412) (lf 3359031) (lf 3359031)))) (node (node (node (lf 40134926082057) (lf 3506557) (lf 101165807632432) (lf 40134926082057)) (node (lf 31339370061863) (lf 918817891967893528) (lf 31339370061863) (lf 31339370061863)) (node (lf 112713432342661) (lf 1008906378532012072) (lf 112713432342661) (lf 112713432342661)) (node (lf 66527500754985) (lf 122604674203656) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 711647915559436422) (lf 548904) (lf 101160438923312) (lf 711647915559436422)) (node (lf 133603213615283) (lf 9371954879332323426328) (lf 133603213615283) (lf 133603213615283)) (node (lf 14832738501) (lf 1144008871808794668) (lf 14832738501) (lf 14832738501)) (node (lf 17114783987) (lf 1004403882979688484) (lf 17114783987) (lf 17114783987))) (node (node (lf 2080579607) (lf 1008913531397734458) (lf 2080579607) (lf 2080579607)) (node (lf 9076653869361651826838) (lf 900819985864507420) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1826967) (lf 9297978767246163886132) (lf 1826967) (lf 1826967)) (node (lf 3260685) (lf 666607517010395144) (lf 3260685) (lf 3260685))) (node (node (lf 10551960982613777399830) (lf 9297933711458680799248) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8389140533) (lf 6862999530218191224862) (lf 8389140533) (lf 8389140533)) (node (lf 1135030266232471756) (lf 1144016568390189114) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 3440961) (lf 6272640659568023879692) (lf 3440961) (lf 3440961)))))))
set_option maxRecDepth 524288 in
private def p32426 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb1401d824d0f66218c3be86bb1eee07dc04f8f7d016a0ad235dc0af0569027e04f810f019509961a88f9f04763edc1628f7f007609343d888750f9e3e9c1df916110be3eba000c7bb06a23e7c11d834f235e0d7c13286251f8a00048be82510f6221d43e786baa2fb0d441628f9e891f3e9c7db824906a23e7c247830b061e1b147e882c506a23e7c1df823b22c23ebc1e68fc508a60cac8c451618f821eec150829f0c56001c134485f879a3f1435dc45305c1123e3e08fb704920d447cf823b003e0044013813d028e05147bf803b2362458418686350c861aec36486c51fa2196419782530f6a21543c7918d10be0acc1a88f9f065e00ec73c8e7b05a23ddc0fb815f0a7214ec7e484ff091d217e1a88f9f007608ec197865904a61ed442a885f0f1e1f047d782a1054602847bb917d0dbe0fe40af518d86a23e7c15b82b905663eba8b0c3511f3e0b141df83511f3e08ec1508faf079a3f148b0918ca3630d447cf81451efe00ec3e087bb1f4e3edc11d86270c5609a400391b1077e46cc7d783cd1f8a4584162845304a646d63d888750f9e0b828d9c23b05720a7a8d8c3511f3e05147bf8249061a1b147e8832f189546be1a88f9f04760d3c1b08fa704ee099a8d6c5a10b0d46ae34c864ca34f01cc139514980a245228d2c1f103de00a28d0c23f0f761f0413480070545467e22b82e08ec71d8c005519783de0f7a8c6c4532313341c22f8f8e90bb217443a884ca2fb14e429d8fc91893119c3e9c501091d11ee23186570a7611ea3b2c5a10aa513fe27f84fb0bb50d467db824306a20adc330918904bd0d4633083511fa231248be801100963ddc0278f7f03ee3efc8c68fb704861d9435d86bd233e3eec7e283310622114c12e83bf059e103c8d08fae8ecb45f40278f7f06a23f440298fc90a76012c7bb81f70056003c6248fbf231a469412b83311f76090409f815f0f1a1d943e982f3078a465c7d751a586a23f448be802b00963ddc0298fc9009e3dfc29d81f7231a3edc121825d059e3ebc11f91a1234e3f148d28fbb027e0f140af82f30f1a46a643987d2a34f114c1e1840ea34b31247df845b23470d7c1da519f84861aec35e8fbb06620d7c187479d83561dce3b9879c90c31b7c0af876f10c145f68cf8f7f18923efc1a88fd1231a090c330825f04c20b3c1988faf1f7608fc1e286bd027e0bcc8be87d710c61f128cfcc491f7e090c19e866104c131261a88fd1231a3edc8cf8fcd05321c2c63882571891467e8cd8f77232a0b3c7d780a1047e3edc22b919f05461f043b287cd05c20a647e651a1814208fc3f287650f820a8c8cfc6891f9d4676233848ea337012c16991958486198412f4351a32a0b3c1a8519980da09c28bcc8750f9d1f66136826f002e18ec15a4351a32a19948c68fb70486097412f8343067e0ce4007804b1efe3efc7dd8f7703ee115c1209197081e1f943b291790fa63e9c1a887d8a32f090c1df82aca32b19948c68fb704863ebc11f919504ba097c1a1833f0672012c7bf8fbf1f763ddc22b83c522e946567d78665048646541df83c51f760ce48b4801104c146561698f771f5e08fc8c68fb7232a0d0c19f8f7f1f7e115c8ba51959f5e19948c6824304c2312c1698f77009e3dfc0fb802b014208fc8c68fb722fa45d43e082dd0eca1dec065518f8486463a8c9c62f0f7a21d4421519190e61eea8c7c66104b9463618a82430cc209840278f7f065a0c6c7e88fbb0d8a1cf4377518b8486014c33382608ee318bc3b8884aa313012c1648f76a30f1a2c34685daa2fb45f47db518585c2460e3dd88730f994606326802904d619340148707033a0dfa8bfc6c50ddd45f68be82d31eed45f605082bd053d45ee43a87c2a2f3003400782710c760ac28bbc68f05611f6609f82ee8ed71dac3ec5171848645c28bac1f701420b0c207829f22de1f928b9c24304bd45c6025825e8f23119c029866709151dbe3b78790a2df21cc3e0516d8f7a1f5643a87d484b7090c12d516b8b5213323c0c8330f0145a63628310a2cf090c029866704bd459643187b2908b1a4c05c82b28ecf1d9c422862ea2c717cc2cf8622820f220c3d24105820a005c08351619f3e0ca47bf515f874a0e441d38a76a2bb0e541d48abea2b7016c3378268a2b302d434782b4a2af1be4389915588b221a443587fea2a7216440851518c16169431151358c1614c42cf85869e870a0c13b8fa09e83183489a4e9b9e863d042c34e999d323a6c2c3514f8d220ac28a6c3e322971cc4397864c899f07ac01444c9899e15bc264514988ce1534331848ea28f16a40ea51458b52075a8a1c837228321ec410513f8bd614fc0fc8823904621ac3d1513d8bca07e430b913b8f4221ec41b513989a613c289bc60b226b126c28a51339f463ecc1438fb8a26306ac897c7a511061e4a896c74507bb1eac41f888a83b31a4c2ed41cf83b215cc0e743db87ba17641ed4ced8cd61a2435b4b4999da2e541f48b4899db0fac2008ceca25718240ee9124a25307b410942eb85d60d62893c59d072e1c42892c41f223d448e301858b0bbe1862890d123224237241c48d98a2472b7c5628385157144861cc838f1af9447e0c481fea23b178430185290c2b165c30a40b1815a02c42ed511b828a0c3a7fbc23b04a100b6016803700623dd2016cff7005a3e7288cc04901b5) (ReplayFast.packedGroup 6 0x1be41fe8cd7199a2a24665818306b20ba492e4925882e181c6238925043649ba492c18f0c0e311c3088211124a49be1d289fb19ae0b748e8d1d12451249630386f901ea311c1d2892519ae09b42ca9229107a20fc400886f08b21c4c341829b0506334c0478f84a4db20d49148cd6a4d7060c1ad828903553df61d68f7c90f314c4910437986f221e2934c429225b181c89652518b3a4942933c59d0be214b40aa86d50a8249969208710a48f14b40aa9246a4c705bc0b38028a4c318440cd81ed0431497e2c1858106f549762ca86030bca186441e883f10de1c449179210a4b703140fc525989ba176a92bc711065a06a292ac59522461b6c8be52258c06178c38c9224a4a71e9444081ff0b761d12928c1a901c21c421bcc87b10cd0dde1bb858506f144b689681fea49f064c926c5a303a5492e2e285c707bd492629692478daa15028f1c61123c53f3e0ff8fcf08b1491621e91eaa487023c8a25241a282219a91fc089010a00a291ec8830fbd48ee4338710a47347b44324829910620a42b446ff8dfe1c0c32651d1a3a2116291bc5bb23c9154e2d18552a46b0c6482d4803900a200a40ec859103948ce0aa86d5239d48c603d81aaa45f052c36683489ee7031403d8f72a45b05540d443dd8c1210ac1ee522b8dae1c42175c6fb07160baa914c5950bca1862913c6030df61c8421392258e8a47bc30c414186ae0d740a082f2a447184421f9128a44305b42a9521f8a6a176a90ec71923c9486e23790a0a433184490c43dd8e320f7488f5219886244a290bc5e523c1470e29891c2a42b47840bf884103fe1eb640287aca42717d431147e190d61f82908c5e50b2e47840d4920f90724836435879687bb0f748f2520b8ad21e4c4418828a4131fec4008883107e1e9441e81ff0b6218627bfcf7f110147d68fa87a4a40f183c396843f0e95481629885f90aa5480e2988552a40311f42a751ff8a62153a8fec83f107947ee0a2830a813744bc0d440998132003404d51f985ee0f6a8fbc2f707bd472e30391caa3eb220c41a51cb8c3220d444187a51102472a8f9c1eb01e208428e7c5910a5a473a8e8c83d107e2002410d1d1104147c638c912323ca47be41a91ed910622028f5c2f706f547a630386fd08421d128f3c15b23a9479630386fd08561d128f1c43b033644a28f0c5970c31477e24d84cca3bb21ec43c51db8c12106c0f381fea3b320dc89151d7818a01ec7b6480d904221ec40651d58bd6474e296858b0a82450c89151d190f622128e7c54103524736410887b0f29472e0ff85670e8947260c981d28f5720fc3d551c1882e07fa8d3c87b0f4145f63889163907a20fc4374fcf8f4a3dfe44187fa9efb064c382837a8f3f1e94441879e90bf063c89447d38c16458a128c03f04a11f062fc847d0aa11eee1d3859d03551ece33c86770b0d191e1228679234d123e12283b506da161c33c91c088ab191c31d806904e1099e02480de81c321bc41f879a800311547d3917d091e1ebc43980011f7e0d447cf8fb705161ecc3e08f7d08aa3e9c070917d091e1ebc43988530f7600047df83511f3e3edc14582490476472405a8fc5056a1a1c7e78673239a099c35a844f069e3dfa3e0c4551f4e45f424787af10e61eec0008fbf06a23e7c7db828b0476017413486731f9d1156070917d091e1ebc43987c104920d447cf823b08aa3f141b7885f0fa6472c15a8f7d1f5e1f0c7e751cb80da09b28bed17d1f6d1aee34786ba88ab00047df83511f3e3edc14591c91f5e11548e551c980023efc7db845506a23e7c14591cd1efa47240578f77058e043c2479179a2f20b7a8e4c0e100023efc1a88f9f1f6e0a2c12491c8a39b03840008fbf06a23e7c7db828b049202d48e4c2ad056e47228bcd1790f6103861a88f9f1f6e0b1424787b110ea1f3c0008fbf01c23f1422a828b05c1472e15c91c9a36a123e0008fbf06a23e7c7db828b0642123a070c3bf00023efc1a88f9f1f6e0a2c11d83cd1f5e0ae4190848f0f5e21cc3e08fcf0d120a8205bc0b70bb5037606e800f01c1471e1a883211f3d46f634782ae9fa3198c37747c38d12471a247c3511f3e08ec247462b80ba08ec3e182690c4a18ac12791bd238d1f0e11d87bb0f7a21cc43a87af0f86093c31391c6891f0994126848f1fa11fae42a87eaa38f028c15151c58416110a8e1c5f30aa547060398270a37f02d415851bda2de1eba8ddc00d01fd46e612483350d8a0c3a403c833100d46de8c887aea367037c8d8c4fd0a06176a8d7c27d1f4d31966338c6507d62c928d0c145231301240b85161893e00a23bec4630a7611e2000cfb706a23e7c000828f1f9900067db800122c20d84124826d077e0d447cf800d002e01b47be877d0f5e1ec443988750f821f3c8c48faf231b028c8d9518986a23e7c16283cd1f8a114c16f810b021e3ddc16880d8a2c300041b0824922c218f4137516184920d84189801904d93dfe3a0844490bf092431d864304ea006418947d38492005c00f82750c7a0c4a000cfb7000221cc3d7877d86a23e7c16282651fa20d447cf823b091e094432a8fcc891f19741a88f9f005600fc01d80371f923dfc7bb84670a9a1f4a132c23b0cb20cac12740019f4e3edc12483511f3e0004247831506663dfc16282650efa1ece7d78fcf0ce61a248d0477d8d1e0d447cf823b1f6e)) (q (ReplayFast.packedGroup 6 0x18248924be38bf62f8a939c5a924e547ee12491fa88f700f423d47c3847e1f0a8dfc247237d46661229198a2b3091c8ac5169849245a28a7c247229d098e121826284c3090c130448788ce121a246c46709191b2e29a86ca829314dc0a4425d8486097213ac24504e90ab612382ac8c47182c3114271848a09c2137c24504dd09b6122826c8aaf14c42ab45518a6215422aac5310aa9139e23584e68913119c244448b88ce122a253c469094d0ad612382b4855f091c15742b3848e0aca158c2470561144e30685128a23183428845158c1a145228bc60d0a2d1d2e307874a9f3f0d447cf4fbb80023eea188c24906210c4e1248312861f0924187430b84920c2a186c2490619446e124911a842f184410b42118c220842894c6112251084e3088212842b184410a52618876498235dc2470d7521161238844a53706340e84ee38a4e3b8a10cc61104314a6624e85868c2b060c2cb86030356483c30a52978b2e448c3cec79d10814a568f08028a51348e43885217808202425f1c5310dce2f8a2a7c6830a9d484e306849b0b0d47ce0e981d702ca48fa8f0c61123e520f63059212902307741ee47978c06478441e8839107e21ac437879724f11e6e30192168a9f14c403f859d07524a242b3856303561e643cd8859107e204443784bd0e2a11b4366854ea52703c407a8028a48f16742f89246a4f316741d4807f0d0649e2948c18f244518663018618a51f023c0e8928d8b061332945c3950df61c42944c5310b3a0ea434192870e261594436886f10b220fc408879b097a0694236814b0aa14a1e2ce83a900fe1a0c0d580e10e254a1610f91e290bf182c10f885ea5070eb40b6924ea50318240bf81fe9eff3dfc22c527f8296480a93ec14b03a51c9e39387250c99203e435880ea4f7483c0d2526d8d3a49b293cccd3035549b634a864c828305049368cd0a4e7063c10d808f03a149b61f58cce91031c4c43288639106181c44087448faf218c3eb525ba2c61c4a929c7210c0e109c37e8744a42b179439081e10852472e8e5855d0ab644b28e0c1e9099d3f3e1ca8f7d8df61c4a771c68300fa11bc26047a58b461e92679c125052e048a678c0d5005114fe296853e99c705548e741418eb20502670c6091f9d334e2b387129517124c25f4a018bde496a4fec243068d27ee0278172937b0d1c93683488283050466b48ef88461be41d2860902fe167447792528edb002c419876c925310f47be414182823362478c5e503ba1f7e30492148f4b1ba447847a182fe06a22a9c5310bf6154a0a0c14119a21824914883d107e21bc41a88830f4a311c1d2859503ba07ec3a687a1046608d493981931252338c1d682f712561c4c38886830d9a33c41a3808f0fbd24ae30491c092531824914883d107e21bc62383a50b2a1be438883fd0d9a332c1d682f706920d1c0b4825f84861a7412f47dfa2ce13223d0c74d02821824914883511061e94895883910d61e5c62383a50b2a1e843ef8cf312520bdc1ed824719ba1824914883d107e21bc41a88830f4a311c1d2859503ba1be421187131f7a07fc34182dd05360a3c0bf8a8f137a3e3482e869d0116097a494c3bd212e108c54c8ce102fe054c0d447df8c122a2c674817f0df2108c92947a18e9a05043049229106e21ec3d08c47074a17940ee872913fa064c39f87df075a3b9477189fb125624a484c868319e216a48a281d3011e021c046814b02c607e40148a0103e213842ed49fb8c1248a441e883f10de0e942ca86f908461c4c7de868305360b746698f8b011e27ea671c3fd19c127f63049229106a220c3d2912b107a20fc43783a50b2a077467486f908461c4c1008fbd0d06038c16e8ce313fa49de0478138a3831bdc2b391c106f549d605e8134a4e71824914883511061e948958ccca4e301e40d54cf38c1248a441a88830f4a077420b81ff02fe2a22500ca01018a33ca88fc6090856447a937c52d02961502936c04f04bd497620b9200a45b126c28852218b52023c09d81390156037c0268049100b131c2c181d082831d640a0478b900a1e2a40dc8831035480639491f6a2ef010406c41ad848e45da0d2c1ad0aba069241dc5230bca180c26990e50f0a1e1c4418859103620ec28685590c2d4746296858f02b61b6c2f58540a26714c490050e5818a147409247c18a621f02867c6830b3201f42498521097d05063a681409efb0bdc7be4fbd8c0647425f1c4810a9d1d9629885fb0dd21d925f0c705240d05060a08cd8924b164491648f18a6217ec9104273831e184410d821103ae074c07882729097438c14e913284e7058c91f414199ba33440a08bdf0e5207b41ef824905d209cc17b87df87fa332a139c27308423332139cc47074a1be4303884b077609cc6728a930b3a060c1ac87df11df220c3fd88650f261164389829b035509ce1d28595245220f441f880110de1164389829b05060a3c7de90e5219e01a413980450c62097a425c6110df2181c42f821b19ae0e942ca9229106a20f4441883f0fbe200443784590e260b74141835713f905060a0843b17bd050620b8c470df20e9430383bf124a23bc4788be317c216549148835107a220c41f87df11022004437874507fa116438887130e3a1c7c328867f050618bc0a0884b0ff21f72492c417188e0e9430381ed24da220c3ef89250776) (ReplayFast.packedGroup 6 0x2a5636a8710952733443ad8cd119ea2cf42f58a9919ca2f945498a9722461c6441b8a9523ba337e36a873897cb2f9466d9247228220dc66f4be582aa17ac67b8cfd224620d441b8839020e469c5f2920d03f607740bf823103fa07e467cc1a701c602f4673c077026933969cc8cff0eaa34049cb8cfa95332cf42f58cd119ca2a4c54b91230eaa20dc54a8a9923ba1b5438c873899cb336467c8ce5272e339a67cc183072e33e29ccc75515314e5e8919143248d33e60aa91cf10d633e267fc75519fd4e56897931ea727054c1d0886aa723012c06c538f816a00a266fd12319ad2f968a0924726160fe45f28cdf19de4e3621a92eca70f05549c3538b8e5a4e26382874aa70f0e5c8e75385874249529c1c2ff0c994e061c481a8a4e30ea4938537fa46e20d29bec04723394dee23585daa62b1b5c98a53798cca1bb2914d22926ef458c89153758bbe185a9b9d1f522454dc6083931ea6df448c21281e7106a041c94f536d8d2602e415851eb8ae615c421791eaa6d71f8c3f087ab223f221c88f536983da48024fdc2f724020d241a3814313f54d9e0f384290e42472a9b2c6f90e214d8e31982b0a6c3458c893535f85ee4d7639683de8b7316e427a535b81d6048a9acc0eb03f94c460f3931099eb4d64548859719e94d662c8858b1525185603c8614a6af197c245535583d603ec108535383ba07fa9a8c4a70b0d4ac60c492b09033179c89c88190a79490629e92410e194d3e418880f0ad21c4c25f817d26770e0c99d47698ed221ba990d32103f94d363b387e8a69718f437753498f5a21c289dd13b0c314d1e43791fd0c314d1636186eea68702ac06c534187161c4299fc8310e214cf6396874aa67701dc0eb53398936144299bd1e110e54cd62db84f4a667134c2de5331809a1222997c58503a54cb6331848ca58b177c2c5852508de4b12963d2c70a814cae3418fcea6530c1436553278dfa4af2992c17d03f9199e333919ca647063c0eb53218aca143298fc42503ce4a7a98ec46d0d9a47fa98dc795018a4bf298cc183072e249298bc44104254c561d08710a62749942a0531188524a02987c04d09154c368a08540a51f4a3c2a0530b8bd2055c36e8540a6131c14220874aa563079c958530780ca024a982c093260700640b8526f8d9a49ba980c3a103524bfe2b38710a5fb17bc8d3881503f216e427852fb8092036297cd1cd03494bde8e886db24c94bd638082fb0d954bce2dd8744a46f041c8f6911fa46e447a978c64d25df138c28852ed83da0bdc93083df07b61cc48df47438e321be43a152eb89561c3291cd1e52472449a974c1ed04314b9e0218092a5cb007c0b852e38ee62232970c63d0dd92036406853ca56b065c95a40e1a5ae038489352df8e424b7637c8744a4ff1b3493f4f7d872e3df296dc46f259d4b662708504a5af060c1cb81aaa5ab1be4912484d89261432404c80910994b4e2b9821890f702ac06f419d833a21ea968c17f03ba07f2967c5df0daa448c966d1430a794b2e2f2861903ba20d408381fc8f3f1e7c0fe52c9a3de1862963d141106e186240cc81910494aae2ef86db25554b1629f9141258720dc30b52c1832a00a295fc6f9257b1c643a252bb842207b422252b9817600a295bc07709754ad617c8148a567198c245413381c604ca91dd2410a791bd626e85108de31bd431a86f0a39f164436a85e90a82473c8a0856724754ac63908425225945e68bc8ff6a55f134c28652ad8b721432955c61722861502954c19502914a9e2ab8791069920ae3b6882aa54b126441552a38b3a0554923928fa39a069a93ac0af01bd49ae07192748ec71d8c3c652298daa449a913c0530cce098a908c107106a1872904c2f706ed47ce20b9224a3a7014424551bd89ba145a8bac49b09894576907879a8c2b0e4c30a515b8d9a1ce289fc043008e154289ec19d1e8701ac2c34ee38d9a052c2aa4883809e155243dc197005121d61c9926a90e7168c8f9486b8c064842434c603241108fe11f917490b714b489f48598c0644f242bc5a9251d21562c68ee290a7177c8e948518b2a489a128c65b04a1212630192288fb3091c3ec4847848e46f2421c3a522b920fe1408f4290670a248ad42018c12080230ec6030c390bd612082f485e3090417842f384820bca177c24105dd09a611e8268854708fc151429f847e0a7a152c23f05490a8611f82a0854f08fc153447788c611da23cc46308f1093e11d824e84ab08ec12a450d8c0a14322a0c52d0a8114f6296853c8c37180c30d47458c0e1d120fec60903f9080e30482028e8f181c3a347438c0e1d0a129c23b04a5093611d824c8ed320fc3b44789907e1e22404c87510111f9e43a87e68f6321d43d8481990b220623c3c8590f0d15a64358568906321ac43446bf90f61afa3bcc87b0ef1205643d88148b7b220c2de40a9910602a23fcc7f910ad20be3fc8850893320cc24c478390661e0a3bbc8330eed1fd642a87f48f1f21543c7476390e61d8a416c87310a51fbe43987ee8d7f216c35f462f908e18ba415c8490c5d2026421862e8b7b20bc2de4779906216f22b4c82b0ad11da641685688933202424c40a98ef202a2005c76900154a8637c92698e42079c934529f831207fe30481fe8c2f180c30b51338b4217e4899529d831e084a3a4c6070e91449e37d9126a24b))) (q (q (ReplayFast.packedGroup 6 0x3a5c730860b0afe15b474181d50346290c54085e514f131de1698ea51d1e096412b85cd0b9616fc2b68331067a0f8c74a8e8324060f146448c8f0a761ab48ce8e9c8e6f183c30587350e6e117c3b04737a8f23a9439b87351cc23a3c2e685cb0afa183c2bf86110ada3a5c22b8a7903aa0cdc0b683e31d2a51d4a3683c508ba2f4c6488c8906f647c463b4a799d2e3a3c2e685cb0afa183c2bf861128f60cdc1f18e9528ea0f145e98c9114f2321c2cb845d26fe0dec63b547b8b9a172c307860b0c223a0c11981a308ba297c5438a8107c24d9c53c54799cc23a3c2e685cb0afe15b419f83390686075474b83e31d2a3a0c0d183c514f151de0ea8232a8eb3a3c2e685cb0c160f8c74a83c5191551ce2e685cb28e54dd62c59374a8e70bdc1f154718c1a18445e680eb18ad51be37e858b244951b65958c9f07f2321aa34c065020127c6306860b13ea27cc28d89f0a287183c305861128d10b7e8a182dea8d70b4c743546998c22f3462d92151645519e01b824ca8cb183430880b528c701b4084435786ae3d6c79e828f1dfd0d5e1ab8f4705263bf21abc28b05323c1a1aac3570ace0d52a30c28f052a3ecaa2fc3470a9a0d12a2ec661059e516e3ad86aea8b31a241719143a2860a8aa2bc05d0cde460e171918304d1412ea2b904b0652432aa2bc31b063240faa2ac153073a21aa908c0eb0a46484410054538926147c28654518d8a0c3aa11c0410252508aa27c4a10a214d6e28e935aa89b15044118a00a897164c28f86168167050c0598028a837164ca0d54498b261872a23c06d273515662ac85650c2e47d40ff54458b4602240b581d0a85f50bc1c38389150550be55c839318e13e86a1790d321620a147d0542fa85e09e41488fa8a85f3f0413d90e8a587004c01080d89f4714949614f959f460a3c141829b1f293e8ea17829504fa3e8aa17d42f1f31510e86482cb202946ee8dd80daa883004406d50b9a8820aec16290b8a883431415f90f29ff7510480982c51ff5510616582c9218950fe0218096a87b0d340a28312a877003c00f8172a873003400c8172a86f176c102c205016603fa00dc01b003a1bfa85fc27d050642faa1ac78b108150ce10e8212824f0314093425d8cca0972510d4330192030c510543393a6031c5c8543181624bea9d7d3af0e2550be14490aaa4b7496c30c542d803e05e2a15c277188d50a605893ff01b1509e2ca8618a84b178430b40fb81fa03ec01454238156036a427c6cd22651266232866d0932213c342480990121a12a10c04f0aad507e02780530aa14e6e13a87030e954e060c486fb0b2a10ac9cd937fa6fe18623b1c02f2502080c2da81dd03ca078c02c856902be11943b1527f9062483493f47c18b4244cc3e086cd02964e02a0ec23d04820d6aa0dc5e30c2d50662ce81a8a4ff1674893927f035150462cf85f3281e1b1488d9410a7031bec9c054178d8a505632e86eea81b47fca069202a82707b411854118dde198c2a8540fa40647fc0a2940d80a205c2a05c5c50b8e0f829e9c7b304e9482e0628527024539ce30281830df61674249807b27a639cc90554098b06066428b940789ca00a2a02c5150a26160c2eb8218a80716843e054018b4213329ffc049009a1542949d3ed2526133e9f68217042a066426753bd80964ef29fec5970c314fee342882f0f714b0e23785df2272205496153f98e4233929fbd07d078a41ca9fac43103da0f7a9f9c1ed04294dce9b9929ea2c7449c8b1879aa7e305fc54b40f7894603dc28b53bb8df24eea92bc619107220c49069256a7df1bf491253ed83d2065410953eb8dba214a9f4c5df258d4aa60f492a88eef10c410a40838d0a020c3bb884ea7cf060c67e53e5830621aa9f1c04101b54f3e3669250a5ef163c97b42eb85d64f3c98f53e183de0c3a9d1c18327454f7e364830ea583066496053dd830605fc58753db8df61be45c553d9881635923b4c7690e254f5e2d284cca4cb1b549324ce38bd6060c67153d583ba4a029e9c59d00f64b5a9e8c077098d4996932853c85d7062417553cf8f561f8a175c42505d54f3637d9396a797456416a50038df61be46ef4ff38dae1b546d24ff19fe20b1415f82cb20053fc67f88ff3058642ca7f8c2bb05923fc287ad015058643d29e4c04f04c7199413153c7a78e2fa42148d18a78f109c2158bea95eb165457a409b82fe026c94053c580a246729e1c88724a54f063a491ef0c2d2bd62c7859d15e9393e2f3854095ef2bdc2cb8e4ea743205427a539fa73e4e829dfc6fd19cb339430b539f863a4e7a9dec66105a6098a9ddc5df26254ee60c181a8a7434e8484a53b78db6179c98953b58856348291cc7190dae48e29d9c6d725131c649448744a7631c449d7d1630c2d4eb637c86fb15914eae37c86fb1bb14ea62ce8831241a1c4c2b381a8a74f0f7c8a783daa74b003c15853a382fe304a40cc46f10314e8618c9062a73f0cac82c539d85a206b29b1c0af26c54e6e2d885af22594e66155864ca72f163c36a85e926254e060c19250a6fb35f436a8d7ea28745ec3e74d019fa63de408c902095272a4c66a4cffa6fa131267ec15310d533ee21588f099ef054c9c04cf5885e0bdc9254a9399a21d7c5494ce590c620d25f2d14323a106961d4817b80f206920bac17b002205d254cc529018a216254bc15510d5) (ReplayFast.packedGroup 6 0x15f4307860b0afe0d5c1bd83371d861d84285c60f1ea61c643058f2d0bc61844230850b1e662c2a285c5e30c1a180430883f9197234c45f58d33044e07742969123153e20d40aa85bd0a163b3a7a9cd3b07f22d9274ac0031d2a0b3c1ab4f4f85320a6c7384f319e7e3d5413f829705323d3a74acef10e6a000c2e685cb0c1e182c3b0845f1e620f7c1988e949e9f29e47874f318c1e182c3088f2d0bc63cc479bcb0b16ca3cce9b38b529e63183c30883f91a762fac69b93811a313cb65af8f2987f234d278bc60b0c2208ca78ac5cd0b9647da778cef11e231cd44f84ef188b63bc422e8ee49de3000ca39829908ba3bba76cc06904e13a5676e8ed304ee0a3c1468ed514f309b40348e7c8fcf01a4136477587c61132076c3432569020604080ed1dea0a3c78a40ed850609dc78340819dfa3d1c13e8f0c8007000c73f80811d2a0adc3f389eb0eea02f476c813116463bc453c84170c1a182c3088bcd18b6315c8a180ed11e21acc6278a731dba460c217808504da3b5276cce7f01021f9c4f584170c1618441138bcd18b62c8c4788a729d2b000c05e80811cfe11743f389eb1d2a040409d4e959dba0adc04e80b51db2516477847e78c1a18440859471020a1dd622e8ea6810339fc2278003056e17342e5860f0c16184474a83bf07be0bdca3587e70eea3c5c7888081198a2f744788a869e2f172c2e68e9507be0bdca3583e1077e39fc2278003056e0c5420787e922ca519c1678f009e274e0458340818342183430881f71dd23b241138337037604147808e751d6600dc086805901011f9e18a87b10fce519c2078f0103ee0cdc7644f118b96173474a83df05ee182c3088bcd18b631349c08c5c9d971bf49584ec38b7e15b419b833924053aee2be857f06f60be417d91809d6f46dca3a4eb588a6114479e4ea38c1e18441e684489cff183c30586a50ec139062c98e069c6b178c9b34c0b8c2238d42118421083a302a71ac60f0c222fec20f8d289947182c308823498ef3b7422b8ee49833164c9bf47c584e2007432646b99e92115c7ae46718e32472a315c42b084e306223bc60f0c22111e6958bed0852352a16fc05b1d0509962128dec849b1af417840058c1e18442244003856e09940018005062a328c018824d0f621f3c171860d0c22042c08981051d750016001826519460b7c18a847705aa3ccc73f82b70c523aec3158f170c1e18447b38655049e1ebc3d8916f0f9e46341df83c507863d4c7b1836f000a111a314c60d0c2251e223bc00305a23a8a080c60d0c22029e0328108800751ec1688002800b113c1704003862a328c132947b1e6e0adc00187af0f6e46448b7882d100e1f14002860d0c220b8c0858113023e3adc055810100ae01b47418f12814b1a241514005856e001401f865b1e6e029c25486290149029e15b80a708ee0adc053860d0c160b8c08586710a4214ac3538e408ce318343088670814f183430882e30216029c338cf2d1cf61a243e182a31d6e0274a3440a78c1a182c294851d0a4e38d2052c005095211e423b852d0bce13a479886890f860a8415180a7014a18041718c7709ea204c40d85bd0e421ae435a86710a1931de2948c76800b00143448f288f8b000c18a804d0a02197c24584a90c521f12001c315049a000c12747c5809a140479886890f5e45bc151809d01b6042c17146298caa19ac9fd824e800f047c17140058c1a184479487c305463ad404e80071d06518c78840038cb2195432d86290c4e193c18a8003000a00ec76182a30f8a1f5c7b48ecb1eca0cec7a783c505e53da62808ecd22923da279bc23b056e1f443e6916522de0944126824f000600ec32786270cb20b441518ec39e523b0c79b85010a9a4f12a3dc26519460adc18a86a528fe1f448b2947b049d51fe307860b05c251f62278760a8f71954750547580ba3a0a657c60f0c2232bc225426599460adc18a860d0c223a4ca3a8f1b04ca1ebc8c8916f1e921f0c75780ab021201b402b8e831e1951e60948104a8eb0b44749547388ba3b72a35c60f0c223d2e6268bcd0856318274dc4251a75099611d857b0afa15fc2b68251049a099474d803b1e9614048a48ec49d4b313c630842917993a7e02e82689d3b0eb41194e95a286313a747c3ad03ad3a0e3398268995f51cc2244ca385be3c1c6578ef91d1618342e685cb0c22328c7418e8f020a3aa4769845d1e020f841e18cb89d1f0ec42bf856d01ae089c92181d302da3c149988f030962314a741cf070af6182c308856d1da608d40978e651e0a133425b8c529cc318449e34cb98c1a18445f58d3101d6281a651cf070c1a15ec30586110ada3b4c11880d7025e3c142668e65096e32a4652851b194532ce0558100995f0b7c1688e8a991b0174337826899130eac1bf4a798c1e318216fc2cf05bd27c6307860b0ec11cde0ee85e503f10b7e16987371d1e51ac15b860b0c2229e422789f10462042c0968e931d02028c16f86891d4527c6a3582d30e6e29e41138e9f0c1a27c43538c770a4614a46574c778c1a182c65c851d196527c635389f094f318343058611046608d40e3808f1d2e3a7c74984571936325c28f8c928e6f0b4c7498e8f28d60adc18a85cd0b96183c30894791d4a1cdc63b8e9708ae29e419b83e31d2a51d41e286bd17a6324420887e90fae32349c082f094f3)) (q (ReplayFast.packedGroup 6 0x18a44f88105046e3c5430042378af615f42bf856d046d04164f886290b9a172c08283e107be519419980030c2230342298e931d8a27440fb862a981b15ec2be857f0ada3a647808f0f1e7e2744a15410593e218a422780030af615f42bf856d020a08de7748e991e0208dc1658e751e7e0a3462349f18c52113c00185cd0b960cc419e83df181a113c31485cb0b9a0cc41ef860b0c220eb41198eaa8c53113c30786110896113c3058611075a08cc7438edd13e20b243144e6d86ce112a150c689054139ae35e82f2846f182c30881c7025a08da732c44b07bd398e4e88e93058a3a2a4e8c2cb05923bf22e4c9d10b92113c071860b0c2208d411981c7026930362bd857d0afe15b40828e991d9207dc6068e6185923cfa606c60f0c222d0c5848b4b169a2d0437c92b09817005c1584a798b323e8a4e8c5c901c6113c4e8866100061fac09a8ca293ff182c2bf86110ada51da4e8c7ed000627fc79e82c913a127fe3f6800308ae3bf416589d186ae311a3f6ce9708ae3a4a3f5c04522e50f2e1e58c468fd30bdc22547d79d6a1dd679f84571ea918ae584841f168118a622780030c1e18441d68c47028229145848b4d11de2d2a2e4c0e3026e3a1c2e482c91db91726743844f00063b7408789cb080a05044ff450b8a1639f41468f068a170a3c76744159da60a3c77743cb8796105477e82911cd9105614b828b1cc90f2e79e8eff051a39c2151c9c713a227644ee938113ad09ae0968ca284cb3bf473682951e8d04f6613846f18450416307861118160414315826518590416605860f0c2230346e684291b69040603482748007040415186110c1e112c001810514f209ac09e86288547000c0828a79020209ac2e685cb1e62398416783e084d704f42e685cb066209ac1ef8e611d2909ae307861104d504f6307861104da01a47338331027a09ae22d844a827b17342e583ca820329e41678003020a04f41d5850b020209ac3ba84151cc63bd42278a7904b2095c15b83150b921f5c14b8f210d12028c15187c70fd610441e183c51eaa0dbc7a645c98756090c2e685c900d2115413880910c7e04bc05d845d1d751f5e735868901460a8c3e387eb08220f0c1e28e7506de39ba3bac003020a04f41d58ef08a17000c082813d075618a4285426b827a0eac53c857d0afe15b4135850b06fa0cdc22e81d284d704f40018105075609ac77844159ece0a647ae426b827a0eac53c857d0afe1fb409e8227000604141d58e63089e29e412b824302020adc18a85cd0afe15b495a81d500d209c431f8029013a0b4c13582991d423b3408781f7139909ae7638e97006a07dc0878414827b29e4121810500061734307857f0c2215b409e826b075a3c4422b8449195e3a8c77282a9059a328c74b87751d8e05240ea81f7119a48fa3bac3ad0376399a135c105027a182c3088f0d08ae08cc772413d827a0eb4786413d9cfe0d3c53c825904ae090c082810100060adc18a860f0c223c442248caf1d460efc15482ab08221fa43eb813d04d61f143ba86e31a9104f6138863f005204f41778f4d05323d42788cf1508ee3d5414c8f609e1b39fc53c85cd0b960cc41b383df1e2e3aaa73fce7f1dab15f42bf837f06fa3a8c6574e7f94f215f42bf833107020b3c6574a79820a000c0408e7f04da01a453c8f071d9f0a6c7324a79851e0a3453c4e7f86ae0eac1b38f1508ee3c041478f60820b041473f4eab88ee3ba2082c10508be3b72082c105089e040400182b7062a3aac75783571e7a3d247a3829d1cda01a41368ecf059e3c6a3f6c33708ba0dea20ac41501961e043f64ecf8f861f1c3f5841107860f1479f836f1e713ae60b192b49d573cf40018f0d050e3d1a644c75b16c50416001860d0c22038c0828f3d1cc63c341428eb88c53117476a827f1dc9142e2be857f191108fe036826c8203142c00185cd0b963c44731823f02023aac13f82771d623aa41d5833108b63acc1ef8e60820308fc001850b1e22398c2e685cb0102040473383ab0662116c1e5c3df1cc23b3a080c0030102096412b82430c22183408285cd0b9615ec2be860f0afe04040968065004602d434c86a70c52118433d864d07961dd62e5857d0c1e184497a86cb05fe1132314c57b0b7e15b41d8833f067a025c901919d09890f2e19c837d0ee908fe001850b1e22398c7578f0d089e0c547a38081050e0a2479e8e6d06620cf431481011e723b1474980b508b63c6c79f83cb047d398e30686111cc63abc082806d04da0eac7a38f3d053a3ae6736812d1db9398e77a8eb905320a6c7588e6307561f9a77ac60d0c220414036826d0756399c0968ef19dde0a647724e679cce3d3c73e4ecf9cea0a6c7b04e6785360a5c7ad44778c0211da676cced1e1a39b413d8efc99db33b413b82811cc933b6733828d1de911de30786111a9611dc78a8cec9d872fb46a080eb141133b665c8bed08422fa265cc4230856346a300c60f0c22180469d842317d518063078611083610745fd450b9de218042e685cb07c2000c2be857f19da398465c835706f63ad419b8ec30a1611da74dc429161532e639a860f0c1632e2730c60f0c2239845fd8e9b1a513a5678782831ec133b677886011e4a0adc7b187c30f961fe47b08f5f0a1233b2300c7350c1e182c74a860119730eac3b046019de23a5478a87350006) (q (ReplayFast.packedGroup 6 0x143280ac42925bd3e8e2ca8619107220c490693009eff1c646724f7d8cbe4f127b4c49b10653d9e37d93409ecb47742f68cde9ec7149423792cd0c2d3d8633286ee9eb73d6c9014f5f872e1e827aec17f1d7d3d6e2d092a69eb314946724f5584860d127a9c6db0a813d4624f84cc9e9f17849fe4f4d88524fe27a4c7a1241e4ff27a3c39b074e2ad27a2c17f24d13cfe006800f01fd3ce62d291de9e67108c431855d22ad3c960bf86f91e4a3c8608391ed1e413cc62d793349e5b1c1c25091349e4b0e9c2ce88650f261c4419689f090c71be4211845919c21fec2dd88629e43108c78dd2dd0b764a0278bc41d1efe3a1a788c10723da08042dd92dc86f30de439c4f0f8df61be46e64f0d9e1a1b5c36a8d949e1b366c36d8e289e1311a429985869e0f033c06980289e0b168c0b2929a9dbb163c76e4f0385fa3bfa780d0150a763f7277fc18d02913bf62b8932e9df30924122837c9deb019402080949de314b42f3877891bf237c470802891a723544698028901b203425c4eef8ed618ba747c1931d1d1c3e387855b0e293b7691d87149dab0d341a286c506253b4e2f6846f24c9106620e841917153b3e30391ed105216cc96e4ecd8c4615bc2b985170bae08423e2c2450f893b2614194569d8f17949bf4ec58b2a4eea67bc18319ed3afe2ce927081c316740704ebb8b264b6a75ac59525553ace14994609d631a3ca2e4af795ea2bda757c58b259d3aae21e935e9d5316747be46bf8b3a4b5a297c52f0d7d1f5e33187d69d4f1c648f44ea3831e50ca750c04504b53a7605a82ac9d330eac8f54e9783364c5a74ac43b26d13a4e2c8930a84a3183c916423b8476094273ec18f1cf91fb62cf87ec9d170d0c9e44be38b422f8a743c721083a4b72740c5f1246539fe28a85130946501a73ec21d243139de29891ac89871c14922406b80d6130c2534e75869a0d1436286ec9ce307b430887290bfa176a737c1ed0421399610d818f03ae478491f4e6189a6514a6f6c27106f932be1d88460994f2214651d1dd0e7131de95f8c49882e1182515c59f0be647fa0d8c1b10b0d20fe7ca8a2b107e42c41468fa8984710a43a289ff8ace07fa1e9c3d30bb52686307853308d21c144ff49998e52176a4cbc9970a3614944cc49979342147c4cb4c0d88ce11a404785a9098d2f5623584690a2128ae7ca8fb9218a09ec87149ff8326161a4cfc9a5133e11bc4d449f1874e50624e8c6f9270920ce07984e50a2d1fb62f985508faf153424646958f3647bc92944158006105434a8c468eeb077433846b98b5e16ec3ef46958cb2142c73146598cb20aec1628ef88cb33bf415f8f1a882b132c1ab845f0829193e026865f1891132e001800519a2132c731864f1dfa0afc2858f1a8c9f000c0028cd10996398c32782bb0a163be2327c003000a0b1466845bf945638542938e088997000c8ca856d0006459c2df864f067a1544198800519a2182c308804b008a180411983ad0cb2182c3088233075a0e0c001800519a217342e5860f0d2a132c5d483f51cca37b2265c5df0b1618442658c2926fe372234ac60b0c2208cc1d68003000a33442e685cb0c1e2e8c1fa8e651bcd132e2c786f90af618442b69123107220c438984cb0d2a4e0463c86831b7d1a565ea868318451966307860b0c2238ac7128c271b8a4e04713464f80060014668866122e6012c027804513fe180676e82c91d0d172664e8c990daa327a2bfc95d12c2193223bc57f0561020619b83de800b020463b844f1946000c00280810b9204ac30086b90a1211dc3068c4708022cc2315c249048e0f8a285c0af27390f2e76e82c51da508f611e883284d748043b0425f80d20242040c08104d6097c1e5844f0afa0bdc1dd8265038e105620a8edc84cb142c132457d8b9a172c30786111cda0f7a135c3cb000a000c2e685cb00960cc48b9936307c5097e0018c4701020f2c002844f062a15ec307860b0b7e15b43b0825f001a00ac9ff8041009a012439e84cd06960bdc13a86690afa09ac12987b9105e193c31582c51e8d18ae31586848c9f0b147a2462b896e12c473b457d9e123c1c75f8f031e0a14ec2588ca681030f2c002844f0af615f4307860b0102004c00a804b00921d8434a873d0d3a19ec9c1834a8103020412fc005089e183c305876104be18ac351800500060aec16292751df118ae12f80031dfa0afc35192751e3502060018c47089e183c30587610102097e198833d067e097a1e5c44f0c1e184422483ca84bf000c12f834a8c53004c06f45c99e8a115c7ac44778b920d5a1e5c7d70796001422784771dd23c5c0e38e750c523c041468f3e8c53000c2e4c04b232915fe319917288ef113c23b43cb8006311c20083e9165109ae327865b0cb23d940268c48846f02bc1564105825e08d2002c5c9020a18041e58237000a0414227826b1d6a3982135c5cd0b96183c3088e6304d618a44ff43cb820a1fb211bc10518ed001608285c9046e0f2c7538ee9089e15f4307857f0c22001422582f706fa519465743cb846e04142e4844f0c0209ac4ff87750b9a172c3078611079618a619b800507c6519476a844a879709ac00183ca8c033ac422b8eae846f3ad4082c5c90c5227c40828eb31d523a0475382370596113c001860f0c16184431581410ec108de227860b0c223a72082c44f0006) (ReplayFast.packedGroup 6 0x317a65eccbd29de017c62f844f10ba1d04a5b83ad0b4e47240b18423212e3a3c02f81fb05ba1124a73896112ba284c17b923f03e20aa431185c507c532f6a77885d00be2ab40bf859d25e623bc79086cd0f261e840a58b39124a470c65e54ef90ba1d04a3e54ed87d62e22a75c3a50722320aa74c58f0e25539e16b8cda99c3107c0c48ce090bb217402f91db8ea635ca42ec05f1ad6476ca738849106a041c895805f1a4d11de02580af059a11da36fc6df10ba1a128edc05f23b635cca7383eb296e24a4a7451db80be539c6b9805f155a1c144248835020e05fc47891db082e4cf4a74c05f1a71539e02f8b62a6bf0214783813680bf10149af805f080a539a8b6c3ed0b2a530c4208803107220c441a923d020e1bec1c8916ca9cf539c1c88b50a9cf52dc18a83ed0b2a530c4208803107220c441a923d020e2d4437d916d883e06243f194cb224a0d74389845904061b3c0f1805d0cde0a0c134c2f322da09a2a72c9290ec1529620294e2a83b112c925405f880a538c02f844f29494d7e02f8b5e917f1b94365474587f22a7a231c65504a9017ea5b83150e8a06842d384630df252144428887228220c420288bf0b1e17a436a935f00be1c440a583a523922c9a231c463080a0fb43a98b9a88c71d140d094b7062a22fc202805f16a224a45b2405f8daa17a42c7852d0c121bec1c8841f031251dc932939710ca118c01e8107247a20a48928203283a017a8e4c3ad239122fe3e9840516b91d16a72948511161eac21194b7062a539c3a288ef2502077445f54e7a9ca53a43e994e6a9d3521444388310df2163c36a8711080a0e9452154e7880a2952a72c7530fa62abc5b283a702fe3a046b354e387da2d4aa70c06d01fd537e9ff80da80ab120c89f93ff283e0152a6ec59508461be40bf8f210d72536e41a94c7225953662ca94c2a9af17a49af54d58d061c3aa69c47d011e1322a68c0d70275533e1d38a9aa993169c31147e38df606241ac87e323fa1eaca6454cd815604eaa65d47710ca21bc08391fd29934494a63c5b10c31531632e9344a987178c30c54c18bc64ec62ca93b0a97f055c8e752ff8aba4bfaa58d4b11b1552f620283ed16d13f462a88fd1240552ee1fe83ff07ce2e62764c6fb0722107c0c4835d0e2611647648202a96f52dc5a794b3880a52caa5cc6130ec152de1ff94b2a96b2c8c16e89cca96734541fe8b62a9630fac5bb54af880a0ffc5b854ad8846345aa55c3b7213952a61d282dd08b14abe28d92aea94f184ca52d4950ec1528e1d2839b18e552862de84d31c0931f61d2839118f931b61d2839b18d9527e6ce839f194152766c7839f192514f6237853ca2ab108c8aa549b9b7e0e54649548f94320e2c50d453d8b1e179c29e51558df2218c2ae91549fe7523c7f98daaa5331c1c94c5499874a0e4463f5497a27e0752a4ac705292710f499e44878cbe121aa48c6832481523e18a8ff30db63942a46c5990bce11bc29e870b097149062c79240a67f0c9438652698df23a1c93488870aba4cfa8aad1550e21522e34984e6a913147489c5487a296176aa42c423257d520e23684b8a9031b54966547f80ca13328e1c59f238545862349160895f12bc2b4522b8df248aaa3dc46d0fd933fe24d85a519fe3ce298ec831101e1c5498e84b8a8f31ffc22c52f3874e167437c842325e507966c192a11b39017e02f81e303ca002c3c7815ca8ef1bec1c887109ceb0e9c418920d0fc23aa489389f10f760d641ae86bd027e39d2a3ac423083e3762a34c41b28d139d6179916d04791fa61a6865d1ce91f562118d6c8f7b1ef43ea82f28ec70f8c3f483e08e8b0e9c0bf859d0c121be421187190e8a3c6c443888b10ca1e4c3d587110f7606a436a8762a8e7129433d4f1b820e47b478d5471894601d2a35d46b1bce108c6fd546b883610a47165469883e36daa33c07f03554d2e318934aa8cb0ca486a54638c6e19243774f098c7e19243848f08a8c30e546bd53138b1e4c4aa2ec06501fd51661bf83770e020c42a2bc08f027550f68f687488ccf014c3335433867a50ae0278260a80f4dac2158358a5e71c44432810723da4bcc94053fb829646da9fcc04f04b54f26a1e834689f30aa427c53c58d821bbc3188708a77709b413780710f654ece2cf91c325661fb29cec27100e20dea9cac0b9056939de24f8e76a70b090c12382d489f30924181918089e713cc2d684f8a70706741bd53698dd23d6a87ec31b21f94d8e0a28333061d4d7e2c79248a6834d0455e83971b014d061d0838b159108ee3308260807f00fc32d8479100e1edc11d840904a54cd637c817f250d4cbe2b8857306f54c5e1cb9250a6171b0c399530182fe494296dc6330c861bba96bc06501214b3638c92cca59f1bec37c8c84a59b329c95f52b18d8a3d82955c65d0cbe155a919c58f0b3238e290ed2332439393e3668e4ea54f1b5c7d152a58db24a9294dc51b284949c61c59200a48b0aa41f0523b8cca0982919cf65110948b66b684291a69480637c93b2a3d719743764eef86b20d7417986751ddd447e3d4911ea36f0e5c37d88310fc2449c1ac86cd235b0ba41a4518d8f52483475f5183a72a3afa8bec6f91e894596306849b1ced3b7634185e708de3b728a4c6f9250d157e36b855ea2870e7c38851358b2a178436d8f628abf1be48be450d8abe))))) (q (q (q (ReplayFast.packedGroup 6 0x52c3d0886b241a2ee441c8f4e90cf1d340fe4825904a353c5519123107248340bf83a7124a2d5a412c1fd10ce20945738d9f1e4a2942412c1fd104a3d1c49583fd156924ae0bf94dd19fa1d346d0486790ce16542ce8ae690cf07f44338ae51c7253743a68e3a90cf24ac0fe886715ce32a44778a518e9a38f2495c3a5074e29f2433c1fd0d4607f443383eb109220d441c8107241a24ac0a587a108021a94547492b8bf61ba42ab879112560eec9b4492b925653ac566492b85ee0d2a436c0e30271219e0fe882594a253743a68bae83fb07f4a7a480b811e07440a587158e6e02f4a2b41fd80be07f438a94b6900b0e0c3894715881a1a9c66844bd81ee46920fec05f1a7e07f499285ed100a017c3a984bd1e1e350c36a8715101611bc9208683194224ac63c47158b1e1b5478785a70bda023c41288671eca1c6438a4825811e1c441c192430b064f5a38ac58f0daa14b478786091942373494583950312219438a92649017383c4958dbe897b07f499285a70c46170c3a985ed100a017c0c9880b097a2a2c412921d10da11bc5d1949f0df2102c920868318cd2e8e76e8ba29517023c92181d10706052c54593970df22afe5d4840b1b392a2e5d0886d88163652412cabf173912f60c985ed03f63a3c8e483ad00ee0224042808f0296058c776859910da4924237882522a638745458de3097a1a0c48a8911005112f62cc92410ac612f270ec4930a3212ea545ce232286325a436c599132226347158c9900521be43418de30e1a3874436851922a62a2a90ecba116562ea423791438d061be49204eed8bda18240fd8b9d1c0e261c4c28e0f03ba14b42c7924900521c6440f8de32941202e0fe93250b4e064c31185c30ea617b4402805f0c1207ec36a8f0d174226444c68e2b19323a3c8e483ad03ba1c6403b8089010a023c0b18e07005216643418de31c3a134c28c8a8b10163bb42de4de39066513c2c0827106fa0dfc17b844892571c6490e48058fa607f60fe94f68e2b11b44148491098d07f62ca871500be1824992892b100a2e7c6e08e1303121bec29686d51d5e530c41a883903fa20a441892eb1c0520162ca88052986378c0fec837228220d408381dd0bc6165404785a90272450c071814b03fa49240c48dc49bc71654a6188391062178c6a186d51ec636fc9458c92900b2e84a0e8b7d011e1bec4028395165524ae99285950e2a017c0c99493173e384c0ee86d50816530c1fc8d91106a20e46f183ad020e20c417b92431256380c38686831929524e0c985e30b2a017ca7286f11e1a524ca618ef307f220dc3b091410e0a529c04785a921460744909851b0296492470e54a7a94e5352a49c19316d62e84a0e83f3011e490c2d48b8d03a20e0c0a59493272d539602f8193075a490ca0e83f929ca53566f28ebb1bc1215e32f865d23fd1c5638a885700be520e2058d069aef363c6338af31aed3bf636b8f669747102c6334abf8816363a38ad4ef00be1c545d18efd157e1d8277ecdc7072a326a55fd4ef10ae1c545d1838303ba1654a618835020e2afc99285a302da074c77e817d03fe105c99e5325a9de53b255fc595298620d4083805f157e4c7c1ca8c86957f0fe46da471580be3514a7788571746077402f8595298620d441c810710621c540c486fb03fa1c4c0718abf1a7a1a0c6284abf8272023c55047158b2a530c41c880f106253bc02f8abf1b82168c0b68c79228636fc29286830e2a1c4c3668563290615528a1c835020e0774047813903a2038c9924ba380be4a0c5504857a9de017c5d18a4f0b2a530c41c88310b2a215c5b586d707e63d9c5c68b7d1656450ca49d4d50dee524a42bd28302da2cac5be8af310ae2e72a7fc04902e553be02f94ef1a9153f62f781dd0f261e5408391a703fa07e407180bd026d53ee1fc8de2a9f317e42ed54f780be3512a77d4b700be53bc3e994f702fe3a046a154ef80be53bc6a24ba380be2e8aa77d4ef29e953de1d48c50a9df184ca7754f580be3522a79d1bf026d53bea5b94ef0b2a530c41a81071072483402f94eb075253c61cb8c78a9df53bca5b88f1082e4e2e9c58760a9df017ca5b83f91a5553b602f8aa0a9d707740bf81fd01c606aca74c0770271535e2068cd0a9ab1be45d454b780be2d52a0ecba11d762e72898d13110dd20162d485e30b2a4e5c932814b08da2012995c88710621c3289bc39f29a9208695f882129ad44c68fe94d89e9312142824f0382fe44c40fe4ed38dca4bd23efc5e30fbd37d62f18f48997b1e5c6284a958b1e2a5257cc5991da52bce2cc932a95d3163c45b4ad58b1e1b5494548b78daa51da42ec17f03122b1a2aec5a71079017e02f855d29d6017c62f855d10ba017c45b88630312349a45bd4ef00be2174211855d11de22dc56a85a70c46217402f8d270df21d0422781fb0312501c174941c95ab53bc02f885d0846157456a8ecb29d92b5637c8dbb0312447c9b5835d0fa620c414194e91be922de37c8ac70312447c9b5835d0fa620c414194e915f122d60f78f028abb017ca738cbd10ba108c37c805f296e116478b886322aa3ccc3fd88010aba05fc0c2865123da3c448fe92dd0e9216bc38f871d0c3222d41d6907e916b19ac071834f062a2bf45428ad5116a22dc34182f70c5e2ba43b5913705de423c2848af2997b017c65e94e7874a) (ReplayFast.packedGroup 6 0x38ac9508de4909f383c9508de0904b12142ab47d78cbe46723e8ce1b1c06325499a8ad88c5f12ec53d839f156512ee1d083a918cd12be0bf83a919424a84643448f908653c453d42f5813a2d52175c04f02f10b8e02887d682674e04525409d813a07f43ac848f18b5027641281dd091e0bac09981fd109220d441b8839020e4504407912b05c60e6c3a6809d190a318c21187a503fe31f42b2886d0d4631ea04ec1fd0d460bac0c981fd0266123c41281dd109e212441a8107106e450441c880f05c61d341cd83830bca166430487d10df2108c8e581ff0b661c7c38e8565030e061417a89051206241c4848c6b0a4a523463685a3249e21cc0eb934f0296027403b86810cfa2164415803909750bd641281dd109220d408381fd02661664175848f109e17941718383073620dc8a08839101e44ac3a687d1084607fc0c2856523961c7438f83bf0f4a0bdc25786810cfa1c2c17a8cb123aa052c39e834885eb1494a46891b123a18bc3b582f5211d1f4663a8cb70f4a0bdc65f92c5245e3d8a171c1fd0266123c412874d021631842f281dd0b32108c8e587bb1f7a1c7c38e86810cfa100417187d111fa23fc3b348818aa24acc901484f891e213c412486d8a4a5232427c3eb189d20962478b228ceb0ff468b448f826616643418675091e07741d282eb03fa1d6442783fd10da212469188251a2121b641a8839020e20c466981fe909f04cc2cc86830cea123c43384231a5207f4351842303fa1d644338d6d084619d443383a502660bac22983fd20fe42141d685251b4520961d690988fab0fac69d467583fa219c099875916be19d41d286830b322d943ddc6f90ef21c4c2d793468ef31be4440448fa2564d247e742eb83fa1d6424782eb14e512be22b908685d7123c55483a502661a0c24782eb10ce1664424883910621c4c37c8aae891f04cc17581dd095e219c2478779198912be1d3817f0b32182437c8f21084644b44328793250216cc38987bb095e1ea23bcc13310ce0bac24783a702fe07742cc807f03561e4c08387d503fd123e2f294dd0f2e3182175c2eb148e219c09981fd091e2cd4a6e8b3a891f23bc5e2859902fe01fc0d5920d107223bc7a786a317710f9e1d283a714e50da61cd94ce85d70e941d38a42826704cc3ac81fc8267209417583e70266219c5738c0d0b52023c0fe87a51d1e0fa45af836908020504a2b8f511e0d0da6a4c93ab28ea26c44d3892112e6163c1b443e982c622d21b4c189223e4dac431883106ba0a0c7e7413387ce20944338369109220d4083813307d2212441a810703ba023c436820087d344ac2118d288267212441b91a7106a041c0ee85a9011e064c74781d102960ff439b80bd295a04ca1b4c595011e123c1b483e90ef24e045b383fb168253445c085e10c3220d478880e324ed1de65bc8a8f17150fa620f842317150da624785a9011e064c92181d10706052c1b483e90df22d3c92a8b5c87d316545288b79177e20dc2ef86db26190da60c992430706123c33a884f08b219d40fe8be3032651141308c0d1646023c78285310326490c2d483e90ef20d9c1b48ced1ced213e2ca87fb0ffe200443491ed106247f42b387110c321b342d785e122664b745dc477985ae515c59e88c91e0d0fa677483e91f1919d62118b64891f16a404781fd0f4a3a3c24783830722490c5c58b8302fa108c8918835020e47b4545448f811e16a474781fd0f4a042c5a885950312107c9c0886914a22cec22c883510720b5c083923d10623b22099c1330401106e2d4816b00a90fa682e848f04f641b21f3c1fd16ae1004176c6a502810bae41281fd19520fa442783eb0b52023c1758e8f07ce2dca175c41b03ce023c30488e311ca2e140c486fb07224c7c17587a70f522dcc5a488310fc21e94a68835906ba2ef45d983c905da14b42c785e70ef215a4a3b84d509a619d403192a4909f16a404781fd172a213c5ca81dd1b6e51a40c486fb072244ac67083fd0f52361c41887e10f4a0d746f9858f0e260a0c645484f9d1e0ff46c343e9904a32a40fe886717220fac5d88595011e35342ef85e107d21e945a3839b109d353630c9367106a4dc45c54bb18b52023c0c98e8f24860e0c1f58bb10bbe1784427c3e716f22dc45b7884f24d12ec69b383e716f12e465c88bb1109220d4083912b1a312ec65cd938116f52e460478d4d07360ff45cd86f924aa2e4c5d885e129a62e425d8c4230b2a186441a886d1e212d1e2ca8b470bbe17942f08b7116ce2dbc42794ca968f186441a8107263e0fac5b343e987d62ec46cf931f07d2041c41a94d122462d1a6cfc3e929a22d025d8cb8126de2ec26a6c08f0b523a3c6824ca99a5a0fac5ab482583fa20942fb9151154620940fe85f722a232a43a78d9f1e4a3422654c1fd074e167441285f722a21d3c6f18b5703ba026c0a58155195235326f1c4231aa5367e6d083fd175d32a637491c295cb1b348e14825904a2b945544ba383ba054c04d4ae796be0ff46884ae5904a219c6b688ef18b52b3614082de904b20940fe86a5148e2ad62008a88951f0e6c2ca841f29960c743f14a8ba5ba16ec0ff4825874e5374412886716ca05fc67e8d1694fb2de40ab8bbe9257092412383da904b2094a6e83a702fe16540fe886712562d9454b8d6694a321248918bbe925705fc37487652266)) (q (ReplayFast.packedGroup 6 0x171c28b8d9f8b0608426cec3af2485365e41a91ed1d0e20e437c8183084239d26cac18f043e085a6bbc011001a0c3c31e82749a9b0b3c12d4ceda09e0cac81f4ce199b6101459e427384e607a47324cd38d1e46fa65fc155013532f69c0875519b932c61a691670aa932a60bf939299434c7c8fa94d88cdb19b41a44c7d9db2075a63dc75b19b531b61bb863d0e024e72611c2231d992f96380932897c716549194bbd82523bd25d8c69327292e7e2cb925697230e5c93f4b838bd651325a4c53128511f061cb87c0968f0654a044b418b224a3a573c1e723da041c3908c22923b062448e4a8f816a5382101c5230c36080c41a4747820e47b43a387490b7627fa379c6650de52a2e11d82d494a3483c0d349fb88be42f24d8cfd7023240a24d3ce5d12ca376a4b9c5370a6a0c3a48ac079122925962cb817f08561bf49bf86b90b6244b248ec6fd2259246e2cb8df4922b0e4c0d542039036041c07582030402159495649078b2a2452434c6b902fe165437c8f1b29b5078e54781e28fc715cc1c047e182fe240a36fc53326f519b69bc83448c1350f441a45ab944a148c702452f8a56147c51444ad8a5e20aa20fc2491ea90b5e043914684d31b6c7b341e38b2a532c1c8841f0fc61af40c4886908b2241c37d860903c61864891861d0b6216ac89287a910621f842b4871306ba12b4328866d05061b7a0f1c391083e116437d8189106a20e4083923d10624c7c89282031d920d7438981e300ba0b5c3378268922b177c7a9490982fe27c2483ca8f22d9240e1d086f90b2a178c92b48ff89ba144a34ec5310c1a1374a27869c90db183492c4867890a1542427d3fb107120cea019133100b052c9e744df89be0ac23e8c4dd26711c56306944f09e51a7634f948689e719348a5921e8983134c07593208973128428a430387520e5c63d42f58606052213dcfcd21b609ec87541fd8bca44ec39b409d8fa20bd404e81fd0eb23512245c4a10b0d0bd6245861305ea13cc0f2809d097213047098b9f0ab32f9489144c1813a079430984f305ea122c25c91351a8512fe341839f0e2512e62ca8d911b2a14942f092c508de185c0a588391062203c633868309722014260448b8b2a02740fe84bf091637045cf874d1d8e386a245c4bf03ca07f42fd861305ea13cc2ca809d0a4a178430b88391062168c25485951aee156436691ff2406462c028848b0c6a446c9cf4559a26e3d9c63c44bf83fa184c17a84f30b2a02743a684bf1c36364464a8b9f0df21a0c1cf85e524b512fe2f08595013a079430982f503fa17ec0c985a309e61d342ac84bf0df214947a68617106e469ca22871507060e7c0e98911122a2cac643814b10e61cdc05e80c919a21a74154826105a91c562fd84a911fe4ec225fc5950bc2149430b883910623284341884f0ac612fa2acc5950bc2149430b8839106207f42fd81e5013a36744b2896718ce1be43418713097e0e0c248849310e620cc6c944bf8b2a14942f086171072203c2d1931d267612fa17ac09d1a8a219c279855905ea13cc38a480b9d0619cc8c9471583ca023c2d483b5251a075a17ac1e50b52165404e819305ea2e7c2f28619106e469c40542f58bc2079404785a9032607440a5859505ea186441b91a70e2915662ca809d1c1e21b42ac8dbf1d8e2e72436c6f9013a380c6c7859503ca07f4044949d10da1be470185e10b2a17ec2d189028ab3027470189071c0e02746c786db0bc216540f285590706073c0a592c68ab31b6c2ac8ec4920f07940c986f9013a380c2f0859503fa17ec2d19445293a240e30c883910621c4447fc6cd0d3a122c8ff48fd9a0e238e1f88d2a90db381c9db855982b62e72279c09d1a8a219c279809d1a7e07940fe87a5095221b40448489010a01dc2cc809d0a4a178447181dd214211bc7158ec70b32185c41c880f132238ac4c68dc519321be47a686831bca12fc8d2925d0ab1238e2cc85e10a4a185c41c880f00ee1e945d0846f11c61302436c09d1a7e166404e85250bc2185c41c883110da2bcc6508ec7165521b62cc85e10a4a185c41c8831106e469c0f281fd0f4a027443692c50296073c1c183ad1e1e1c4c3418c7890db37141d681cf029621b439b80bd0275201603b8563100a073a472c3c520f5238e3418b2a90db052c5cf92c5174113ce04e8d45013a0bd4433859509e63b1c6a544f3813a0794279808f0b523a3c68d484fa67e1c4a2a0c1550a8107960f287d18d4607f23b2c40719a107960fe875903c913ce04e8d3c83cb02740f28aa0897702c406f448f83ee13ca0f2c17f05ea027443381e509521f442f7848f19364524716448f813a32f20f2c1fd013a0bd443381e50b3a1d94471848f1936385471283a902aa2392247c4170b3a0bd404e81fd0f3620dc8a088fd0706123c25d83a9192a32644fd81551c9d1d960fe809d05ea219c0f2859d10da213c70a8e0911ca052c0a987651b2d23960bf94fd0f4121b61c1848f09760ea417b86e912221a7435289bc909f1e6c41c883103fa17ec2ce817f013a33f4435814b1a7a16843b292031b3a12be366936483cb16740bf84af11ca213c0f288ff029605543b2886c91ff05fc0ee886b28d6026a47ec17f152e350a472c17f074233f41f88de691c705fc0ee928111e21ea464d8e25241a0ea449248b5a406155c2d0879090db) (ReplayFast.packedGroup 6 0x21aa4dec9fd13794dc63418778a6df4e9c1588643061d4da61ca879e9ea310840c18f511d9e1e4a23fc4cd099211fc8b0472582a617ac919427984f24402371c6e30e4924260a58908a6c31c04182837aa6b705b42aa4c7d85ee48241bd870718f91e1628e87849027204c27a5351874e4c32404c6d90da2202265fc3ab108916d62da856884c7507c131480d874e32fa2c6c58d08de1464249880c83b307641f247378d8a1cda87fd35121fe439c13b90d0a6a34d44861827f215d4d4613c828b21c14d3e7c587e720d548d691a908aa69318f4383831106f54c160219304a68f02ac88c533fa1d20a3c86f5053a0a60a3c8374cbf83ba164465f533b847e04e299ac59719ed24562cb869d830624520e2c5f90d3906ce0e281b30b0d20b6137823f04da18fc00684ce854f077404d40ef8146142407782a68d6f20b435b53318b4647fa3bec03d0ef94ca615b9166a5ab17e496a5325812639ae00b80d8946b04fc7354a3189da046c51842bd857a030c0638bb4858f4c7c9949324857b28d406489d885730af47f282b91fc10af616382bd20a94ca616482bb1fc94c9698f907305863f9a990c6430d5d4c7e15b80dc90c314ec01e813f0d7a0c7c430531d84520272986c155239d4be611191e2a5b305b48e14b9183062e4296ac05328413a5e74b85d92611222611c8235031e4ba240ec3af0e0a0dfa2d6c5950a3e16b4a29881b103a20d444486170b5e4b722d6c5950df216dc2d68ce4a58f165494452bb8b1e4a2636a86f925111c9639292f4a5674d84a1352ad82aa14fa0f2c23303c91826304879aa5571b549f452a784421182952c5f102a64a9a950c1ed0bb515062f585408f0b0314260878526b501560b78054a523005c06d528f8bd605540fc45218a422132946c5ef018a522293fc5fb0bb549ee0f6818f0436084a737c18f043639ba850c4a908de149c7f59331214120662cc86d5103149a60718120a4bb20c454a4801a41a51e23c4c7891001496e0f387de8ccb19941ed833922fd36560c78d949d1f19947475259849209141bb525783da1cb421f83e0a4934924857828904f54926125829504f53c0e0ee80eb1e0543de37c87489f5f43dc25a8faea48b0e9434186f90f3d00ce019802c90b303142dc8858a48349ec30c52338db60e849894845885e1182159c8450d1e02dc1595231821a069a917c14b2385487e124824707c948767f3810d1f0d0b0682b907305823f9a8facf0d1c5e389c36e8d9899af338466b51d58b363d52670c7590ebe338466851c987ba35aa8cec431086a0c4a676cced065a5192865c32b2195464e18e8e3ca2db051488d842f0621454e043808d22a300a48d29244a293021404781b926a1451610d9290836f072c0db85868eef08943bb5143831e087c737513b8b2e4892892c41725b94426341851f0f3d43562ca92d49b2b087c2d390d51b2901ce0398270a1ab02cc1094e878b2a4b2474341a983060e5c0d450cd8d3e1932847d13f110141e62f9913f2765417e28d94251bce20d2826d2ab0aae480c28085a1261d40e68269035064a40e2826c323065a4272773cee91dce161a81fc3c1078a41e275bc64704ea01c42c342539d6e094a814c017001e02527ebcfd7206240b413b902e9faf3f5c0fb8fe09faf07dc7f382771fc53f367e6832906560c648264fcd9f9a0c6c19690cc9f9b40f418e90409f7b04447f347c9802e003c04847838d821b1c1a540ef81de1e0c3e44f8d83364e242ec82189eab0e3c9dc4f518b3648c277ac5a922c200a404384c683d307a41084df587560bdc904837b0cee46624aac15725f23a4a260c81b020e077426048f58322086c07a82108837023c2d485f908fa500c20d84c702ca458406892d8919f1bf4a03415d827e057239bc33b22351bbe271851682f3050c0f94025844e0094606817903220634783945682f305e40698ef48c730fcc5cb4179844e490c1d8808f0b5207443778179003e00648ef927708b64fb408440258dde089c04794d10b5218e40098025233a233c1d8873702f2074239bc08f0b521cda467c08f0b52451439bc583098d1bbe113808f1ea2515c93b80bd01c625547aa9145039e37d40be814b02da1bbc47a8737119d3d561138f51076224bc377c64b048618e412486a50dde4e7a4aac2271ea21f4c4aa479f8b2a4eba39bc1dd0f3e1cda7a9cd6b1dda2d7a7a8c08f044e3c1477a80d3019e45847a7c08f22d53d1e601840b18793c962f28737234e20dc30d4f21998e31c42058b369e37344c2058d6e9deb089ca2b4eed88163442766c6d7298138562ca92ca824b37cca1a81249c27384c70a4ec987f23452059c1d703a6019402180b298eb36041ca8c749d8b14dc29881789d1f0d0ca154e83816a0ad273bd2632385393e9cd94470332086243cc5a310f101562d08054997b335c6668cd9197a2f7a71ece3d219a0c848844e3d862e0c6486a4e3b9c7647bc7434e3b8b2a187271cc6d525e52b960a58ae49c5b1a3c34583e0819700d40fb80ca9c4b0cfc91d4e2380d2025a70ed0bd21a60a0c8564e15a0ae416c14c90609c27384c147828b2131384e843829320fd383e831902d0a76417a1aec6fd06b9382634882ae9beb063c10e91449be71784294861a9bcf18142f093329bc7050c0b84de1843e063c95d8d94984703e461182230b86))) (q (q (ReplayFast.packedGroup 6 0x1856a37888f002a009c011801d1162237c44894650bbe235430a88c2916351bca32888f007e25643cd8839241a22c45069319113122c63cd8839241a1794a3289590eb622c44b88615123d22c636a931912ed223e01f946f12b216544a8888f116222cc36a875b117122c629186cd08a244cc45c88a51162178c269929b018a4e8441b403fa8de238422885a1129e22a42d0843108ce009c01f91e312cf259c4b48551249646e42304969868211824b3c4670aaa47fc925833308c100fe4ac84510b4210c40f685950c2225442338015004e008c00e822128ca00fc48594030aa2177430c883710722054418912711a622644b7852312c3134c06284f49217052c19d83df0e5a3c240be890b11aa4c5c476490ba2c621ac1d4890a807f168429c84a90b2a119c00a802700460074899855523fe036c2e285dd2496020430c8333106e20e440a8831224e234c4bb889912de4a3406290171ffa0ea401f494f88ce0054013817128c61552470d46f12b222a445d822111ba519446d48dd92b21654392912310725194418912711a9236e4b8916311c122ee90c857308ce11a426248ab92b222cc2ca8221224620e44189465115522de2068a92915722ac94588a68e4b05549f4426991e651bc30988b704d21d84228c5fb27f509a6392826927f6252c4b0895312b2178c37c85950c32435441c845124b91c9613493fb116e52244ca4269916e52e44a5846b0a6639c413485dd116e25644a888bb129e256437c859512a200540138023003a4a6c41a881b11b624ec93080e31cc21c9457488de8e4b3a5446e88a912a61c9449948dd8b52253246dc8cd12a225642ca929b107220c41fe8d97115216a44a68af3123e4b140fb8a78917711ac2998e710b2a26a44d288ed09a6146c94d8837107220548a0920d23a225a474a8979263222ec2d4899f09dd09a645b89590b2a184c308895113e209a44d489a5253620dc41c9141241a17fc47691d112d23a547848979031e4c6445d426993e222dc4ac89510df216543098611002a009c011801d0bfe259c46d88dd11be4a6c41c883115d23c2446a818f04d2365c4524ae99d2a23441cd925491b7254c42488372282474441c920d11b63a5449948db8c223c240be818f11b622a24b3c5950c22262446c8991253620dc41c9141241a47444b38e951e1205f40c788db115927c645b861308d614cc738876092db26544d489b711da4d4445d48e98c8a192431f86370afe51e44a5488991124fca45bc74d0e5a4f3c2ee89590b2a119c30c88391062483445b8be112da502446c88e911aa3b8c77e9477114a4ee4468496d8e5a4f3c2ee89590b2a18645f088b7107220c43a68015004e008c00e88d911d2235457488de916f1cb498488b713e21d3421f81ed004600744b688b893e322dc21f81ed0046007420289f0916f22dc39693cf0bba25642ca861910724834418846712a6502449d8ee3a24e3b8c0d454098ae2481a45bc72d279e17744ac85950c3220e4906883722821d345f088b72632491c4bb48b7887e07b4011801d116e27c64b688ac916f1cb49e785dd12b2165430c883910621d344cd88b9116e22aa4cdc43f03da008c00e896d831e4514a0448db82aa4c644f8896a915f266c46d896d263222ba48cc2f7075619b244ac91911292666187924a8bef182c23585330bee2662100c1dd040152264db840511d951d6a3a8982981b22a4606894ca90f0a641498f98a8f310144665475880a235aa37d407128551ae0aa8f54a8d310142008cdaa8cb008c00e945782064982a26c6450c9218fc31b857ea80f2334a0386450c9218fc31b875b07f215fa751c4391d4550f64d486d5136d50964db8979136622ec4d289a90df60e5c28d86d5298142de87882c5216d268ea1293751345131e233801508d200742d284c6a853086c0c79242a84311bc94649199232229aa03d40712951e263c48458898f0244263541d84461d643e9899324ce2642a0cc2230fa53e362208f8c923301ec03c8918a813040c10c4f638b163d8a865d03f2119227e28f889e9c7b38f486583251c79501e1f588cca7f71ca49e753d78b4615429e7c61103da1b7a955c59525554ee6366935b8b464d6a9dbc63f003a09c29cecc0d132d172e2e885cb0b0d022e045813aa73717ec8ff51ab8d4246aa9c4c20b28b94dee0b69402909f1d7c4274f6d821e3db242dcb5716b211bc5ae459b83c2166c23780c502aa216a944c3972511314e9bd8a7300f6314a9bdc07900fa2a8a427c45d086210e420b884f1a7634d469b875b21aa34e28f7c183072e50649079426909f213c8f78b5f07f21d6c6b551ef831e10d421c937b0762105c3ad91ef16ca4b1e1fc8d72a3df493439091ef258e4e6c6b78d2528de358a963cb6116a20e5459151efa3de2d845b192c716b949360b6924ca3df47bc1fc8d6ea3df179439091eea6f7105c3ad937b27124e749d7cb63273f0fcc5a7539da4a6222c8fe83f11a2a5364689537ba6f62d929cdc5e523df4b748f79426909f10c421a84390eb6213c5af937987f235aa427c417109e2abc55690d51555213e2cb8417109e4e249f79378a713349c86a8d24909f105c6948b651ae24e2422d884ea62f060c37e9316a72b1bf489d8a468ab7530c2ad92bca71334ec9bdc3f11a2d4de634a8b62909f060c1cb879b109e) (ReplayFast.packedGroup 6 0x1ebc8c881611e4e1a143348f0a88f73cbc00380470f7220bc298865f091a12a423d46699e5e19bc13e86691d3e3ab2334c007008e19a2342c007008e093c78f806911c2024223dc65504fa19bc342416185160adc01d8f2f0caa0cbc12a87b7100e1ed43c780070a7611ec3be84a909d214c45068099205206840b080c527c63a323d8c00700862362334c24f1e3e238496b4007800e3c62018cf0b233219a434240079cd200c414582b7051a237c3d887cf000e3caa46fc28b056e237c7fb48e986ce1f9a470c1c71dad0a2e78c82c51e5e0a3c623424f9e320a2c162845706423cbc32a91b5049d237e32a8f2e91bb05cc46dc1bb1dad236676b85310a6e06ec0b948d78f223a3c8ff48d5874a528c2028b2491a710146b248d1874631c2467c4b31461233630685750a1e176a462c0b501fd230e418920d24f122ee2938fc891730c547e691a307a922ce706846f1c5122c68c98e3c87ab33b41918321064a41021e9c3d507a522be0a2817285833c0480742b985720b02456c1ed26b914f636a853c90c316747af47bb8b2a1eea322c5e90c891c962c58724835316740d44657816a4e222f3c65710c116362f3858c903b064c40e48ab8b224ab2453c59f20f122962f08f6291470c7c51a403380ee00ca2a0c5910a81228627193388efb195c3be405f8e6a017a44fc0451c4902e605c948a912f2f5400a4895a33218ec8df48918aca3bba433c183236d212e1d08b9e900b49648c047778df23b3a322c58f24c912fe2cc84be8c7f167498a46378312233a317c5970f410da61b4862e824b14a4092461d831e51149494615957a05545bc45fd8e5e2f922fbc04f067a096a2c2c445109e11322bfc04d0c9e1404a0093568a1b17e443344cf899e1434861828321b5143613e8277220d133e87590e1051e42ba263c4c7099e212c14c82971f51133e2638fa521be0a6c87444c7898e133c14082831f81133e2638fb305124402263c27f050e0a147dc4279898e09e470e827f050e4312263c4c7267e0a2c14990e2898f42b48558299216109e613b827d04f10ab630885db0af2084a011c247001e008c05a84ce83d73a740f542158b5202340e841eb842a07ac15643fb833651620accc2b184e1b5461440c1a4461614903403f8a36134c286905e804f17ac060815903f1005601f86450c9218fc31b857f28f200544a5401d87621914324863f0c6e10bc3e29208802b256400a946f007e23343af81dd0eaa007401389af12ea0f744d9401d803a51342058932803b10bc31f801d05ee0eac1388376807f00fc3ad894a84d30b1480842039fba0b147ec403f8eb251bc394801512b2254423585330e9a255c2ca803f000a258c37c842329ba09a40ed85b10b7607742ed820319ca229444885fd273909a63a6895712b200544a889630846165490886a329ba25644668897115217949ce8c0d248a240201fc6a5007e0ff41fd88c4807f23442008926804f24ec9c08962802b501c00a803f12fe1d6400a94071306501c00a803f12fe235c202875f12f9005630e88f30046007400a91e3113e498200ac61512b223cc13480150ea61d7c456896b11b23c3c1cb941c802b25444ac88f304d207b444a8573280e009c30a883d00460074263801502061dda00ac015003a024c01180db115a262446c889d23ae261a104c7ed068228aa013c17d03da17dc111822504122284013872d0c3e4f3a013c02711721014452402788ce0e9c451802712da25e43f68a2b0df62012013c015004e008c00e88a7080a234a453c6f907fe10847538e75110d228e00a801d114625dc4db8421098e024c739899c914308940f685f708ce22b44c9896b11b21bec1cb8e8113221fb44028a2a912b23cc011801d112a10fc91192e9113f088c081489591e607b42fb82690c22256478485890b4a167c30a8895243244a4456899312d626444ca8417251122561118225113a22b44c9896b1322261c46c807b03064a8a30ac44f11e607b42fb88e884d323cc308818f04d2185430e85a7250a3c2230ec03f12ad1856479899b04d300fca03897f280e1d7c4be875928e900fe479803f04d102061c1927c807f501c01f8e7d128500fea038943007e25642ca89510046007421886150442020444f861d106a20e4906810324c24ba444a88af02fa22843ad89590eaa50f2450c4930b2a181437c88290a5a254a44fc523113d225604086150442256445588dd11b5020630a822100460074a2b84510c2a088421881ed007e18444ac84670046007408192e90ae6253c040889523fe1544366890b1151225600a801d0126119c01385f92496265c1748fbb112a46e41998554912b007431f827521fe2252040c8990b8a492c04083390aa922668ff83430aa1223e19b83390aad185601f801d002a10c404b86370c7e18543ad91e304ea48640be875508c20e0c44786a722e620fc461891f152e229a447c9590b2a184c4a88997284a268c37c883910621c4c48086831299185690c857323c610c4233802708a2259c4a7403fa8de00fc11088ba807f223c01f86cd28de25642ca895108ce00540138023003a519430a85a1226615548ff814b0bba228430b883710722054418920d11323b8c469896112dd22662ca81a911312286291851b1141185601f895912a21854291851b141a228435186d51145)) (q (ReplayFast.packedGroup 6 0xaec805497d92fe25f4823497fa1fa25f61918317208925e600f801101bd25de13c897092eb010406f497198b6318462e8a7310d22f324b7c53124fd0c1e325870100520c1c36541b183863b140d84937a4b224da131c5a30bf6489c131939a92db17ec2ab496b90d229224b4cd05084e340a4b3c011028e46ca4b1c79b284e2b4a4b0c7b304f1036600f801101b125660bf945492af003ca1645798376010c0b845778af215dc1bd4953823e044c4d849518c624b8240ec4371039253e1fc8c4e92973a643a5c19318f91cde0b681ce8e571cac360874a86531ecc76c431d86360c74194903900225142192c01f28810c7618d916d0e6e18d4a15894a86370c6c18b894f06420c9482c8e8f21290c6e845923506360c7481a8e8f2139253e845832320650ca681c923b065125361ed93df07c10ca64a6905b065240d24a6c321064640b24a5c94b06560c9482d494ba13a0c8483149438c6a09823dfd0cb207e0f0c83a43fba7da066c10b83fb269246623b6cc4d189e109c6304099876202623b5c2270112073a16bc19105ad0a463b58291052e43123b5d101051a434a11ecbcd1286313a02cc6fb22c60e5c754814d0d7e0164005876d0ed61efc451823d06b5250e4a183f91669250e6268ca107f22cda49dc3f9191524ce2178927875e089c230491f881634e2485c421277d24062028d388ab747b48fe855a91e74834433814b035123860ba88af068d237e158936d055e07c42ed48dd964e0e945c348d98f6a457c46c48db8162099a46cc3a3071a2b12456c141167d20be37b874a8ff328ac8e991c28faf10fc45647cf867248ea3e5c0b502051f1e3e38117023e3de23e3cf87022a40823dcd0851f1e04647f547b58f6a29ec8af8a828f6b1ed463c87b7872e32723dac38f22be32023d8c3010d951e3e2fc886c85eb46940ce82f48f1b1bac901477f95ee2bd42c5859115f51df600693028e47056c0a98ada8d0b003c972466991ea4a52246c669091a0fe434243818f660e02342c72d1a0a123420586698d0a19a235ac5950dae44c47b34685969e0fcc24646698e5a2d4a2fbc157174115ae1d081570db6413a246c72316c61234391872d0ad5179e1f88dea8ba316542c58e528ad70fc469c453380220252275c22703263672246c7231a2911ee91f81d08793168c7e84213831e087c10943c780da4f4a1a1c2dd18bd0c462f288490c32164c71f42eb93fe4af214fc3ad03a9068e29a853103450a2e1a6873d0fd1097e08e917884ab071c04c424b8c7646620d1c73d0dd905de1418c8c82bb14c42ba856b0fae121c02384cc813f0d9c11f403b8d12029433587cb0ff21ad2018c8a30ed61f1c14f4007800e3bdc8cd803b000e3bdc2e985d10a623a3404f815d02ee00c4198833f1d823c741f18f3503ee092c298853b17260f0422d8f2282ef001c77b815d008a14c429b88dd1e323c7c7978299013e3a3401d80071dee174c2e88ec103ee3b5c0d183391e3a0f8c59483c102ed068e78c8f1f1e5e0a6479a870b166d05767468e691e32046404f82c90076001c77b85310a6e057412b82551e3e0a5c0d183431e6a3cbc3858ed713ee089c0b941a39cd23c6478f82971d1a15e42b58ec103aa07dc0d18a4284ab3cbc74680071dee00ec19e8ec103ee17442e9833107c63c7404f8f1905362ca41e08ed702ef1174791415d9e3205dc623409f9e323a34164803b000e3bdc04f8257008a311c0bb8e68813f14c429b809f02e60572127c12d25ad057604f8f191d1a001c77b82430ba6173c29985371d8207dc0ae8f1f08ae293c0d18b2b1cd23b5c13f8f0b00d200a4048812d017505767468ec103ee174c01d80071dee17442988331067e3c741f18f3502ba092e79386670d4e459a0aec53b0bce2e4c1f68ba0813f3c6474682c900760c540038ef70ba617442bc856b0342092c760803503ee093c198833f075a3c741f18f35027e057435e878d0f1e46a43bf82f3013e0f047568f2311c247140e8424f9d1a092c76081f71e323c7c22b8b2b05323cba125ce8d11b6001c77b803b1e320b2419e8f1f08ae33442e885d3066e0f8c78e8e5f0a6215e42b58e6903ae046414b8c8713da2cac64c83c9078e08a41fc8c9b193e1ab47be8c951e4e13ac77891d88077001c77b85310a6e0bac29b85350ba2174c01d83e3061e0f841af842f04963a3478c8f1f08ae3b0419181f716d500ee01d8e8d0497001c9de8ef68077001c77b803b1cd20586022823a807702f429a853706223c740038ef700760584125804f151617da125cf191d8207dc592817785363cba0b0c077000e3bdc2bc856b1e3e058476081d503ee068c52441618a6214dc175403b800e3bdc18d831d1d823a3c79a4031808a14c429b833d038205da003c0070f623b02003ced7049e3c7c00381c700623ab401d8f2f0516092c78c82d5051e010409788df0f5e4644646825f1e1500c60188ed7049e3c7c00381c704960a2c12a80650ad61f2404c9175020500c600381611e6a00ec2988047265a12a479786551e320a3c46f87b908f620bc018425582520b520b0c00702c209540968ed6865f011c3eb425582c20a2c15b803b1e5e195419782550f6e201c2468f270efa12c4795448d800e0a2c2e985cf0a6614dc023847b1e1609140348f072571058614582b700763cbc32a832f04aa) (q (ReplayFast.packedGroup 6 0x2cfe21f81ed07c9130628e84c095f7419c84382891f0d2bde2028d2695eb10145094ae98f664662108c5d304212b6e2e38210954f08f466149f182b64faa4c5c3eb1a7125ce1f58ad0920303e48de48ff87d62402477c40517f1224e2028aac8dc71b8c9364861a6aa03f401446099ac62a9c4498861065a182411985b917e6017c3a68d64912716e443088928c1316e430488619ac62a9c43085b90e9a234a430c8ff0b722184477832d1ace35844b98849106a206c4c58d2123c6498474a80e31a1e4e4c2b292af047203e46ae498b907248342ce8cf71b2d23fe2dc88ef065a1d82477c75911a522261f68d3280eb03d403a474f887e2222304c6090e9e224e6b38bf311de3162430c5b907d634ca304cd65080a16e66a1832d96ba0cb42dc889311fd174614d8fce865b1d6c47f85b9131635544f8832d0eaa1822196c3af03261d544998a0d018a14a46f98f251072052c4188a9310c2102c19683231caa17449b28e5290c321846d34a93885e0bdc48c8a918e020dea4c8d4cd027123fe699875b13e226443aa88fe9517225c949490582d21daa47fc90511fd26462dc89911507087421a83af08c127c63af8d60932334cc5f989910eba27c490a8d6093e3359c3a889908b731d7c2dc4813801a4a42260c0c50bde134c2608812932326446b245b98b722d720bdc39d02f5049606281248cab08c423045b98eb616e22fad20d0d3916e65538d610b7217d44f886551a4116e6553898b13e217d43238d5523c6088450680c50bde2a0c2948df30b2e20dc40a88611b4e054c2dc8a98950727c42fa86471ca2102c6d24647833649842188df48beb2a9c32387551ac217d46b346478c8e2fcc4f8842f05ee0eac6b0817f1ac6316463683a91232052c4354a778baa175c1ef4a7587064d924f8c9f10eb6359251ac221131d27c65ae899187f234ca4a5c3b1085e252a4c5c75f1315263e21a83ab08c126364278460931713a46b08973803a2d72490c3a926c9245e2e285d50a0924163ad8d210bca21441fc8e5291ff0fe472a48d7823241fa45cc041012522de0c18ebe803b007445b875b07f2359245bc3eb1a85007600e8b5c8e97086c8f1401d9a66355400e874a905b1a5c866474b9a861a8c46946a988020502304cd211ac64e046b342df86460cb49b2401d9aaa0b7c73e8bf30c120ebc217925903261aa417b8e99241215dc1ed837b0e963c543d98701044e1d6c48c801d029628346b1859503fa030c66a82ab0d561932304c6091cfa20b45f948939cfa2fca416c5e503ba1d6c9da91cb0e32359216fcb5d1a6620b416f8613112622dc21d938a916f184c1198d4317e6359402f8d6291271a8c6aa482d905a34ca430c40b1a1d20b616f875b1aaa1aa421783ab1aca113c23086a7116d1aa63ad8647a7b2343a16fc2df0c8e1aa45ae47bd81a233c2354cd65080a350a323cd330c8e348234dc7c922ed191e5ae8aa70c8e1956218892b0f3620e490688311ac63aa435f8c59122a0a6c1448a0d044220b48334647954e191c304c7551acd0b7e6aa875b0caa2d744498d2105be379420086ad19d50b7e16f84010d5a335216fc31505be26344c88e2b0c121aa434d86ff240d18264c7898b03061e6c41c920d106220d491e85970c2608cc61392cb1c4e218404e8151141a039402c42df83061e6c42088031072483441a91ed247a165c37e8d43071e3d5421091e90c1206ac1ae814d06b2116438e82810f7a0b7a449ca5515b610043568a908cab2d745538d210f3620e490693351a1d17d632385f5181d191e4b28bf28beb4ed447843bd877a15e63c8889887f7478c1fd43bda83e235c91d88b48767169c10f818f03a10e262fa886c870b090c12284c9107e224c48b852b12410c2e3918a7684a71844187830b12e61b24950402b946a0e2457483bd01f215e411083b308d2308c47f8f410a2a191c45c8a8b070a318c48289f114ea0e3c73f90d1221640ac873910d00561954129438587660f541c29451209515e60b88579009204d21dec389146a08841de48b9848608ec8c7804515050ef607c92610336308ca0285130a2a3e342e1856f0b02128c2508271077a2a4c545940d18ca05d43b088b90d4a463a574c389146a088407c8c230a2a128c2508ae924c209c457a83bd15152bd66338b2b07e2321a574c3b304ea2a2c63c8c6714f62cac64d838527cd2a4e93091691bd92a2e13c8161098d1c8ea5e94b08bef1c8c2fb8a4e94ef360c6cd83f916d50e6629294488713086c51a438587120e641c28a76871331e41c48a7a950703e409a80d31e0e2d1ca384a798b2e490251ac0f90a2614542eb8d9e86d30da489048d186d22ae44688d988dbf005430686de94631bec3cf49ff93fe0b14a2149ffa1920b247fe49f78a624ffc25d49f198de31a42928c6a934742dc15f89a2936f1b04384466f839a4522041c00d002e037a02dc05b0cde020a4d9c2bf1f5526be2b785710cf526a639483e288d311ac23449a5a01e0b0c87749a3a16e0aec861499d933a267e15f82c520e5267682b82bb20a9266e17f83b8932f0bf48cb4975815e25d24cad3a522e509a61348ff893270b2c81d4989931243b416290b493130afc15d90bc8d1342a415d90aa81df0b1415f90dc80bb017434480ee88d311a428b80148c5300843144983a45a2fd24bfd0f50592) (ReplayFast.packedGroup 6 0x64c2618184800b0d0c6808835020e00148958401080a349c3528ccc800b0fac00240638e16214a002c06317d60ff4002806304d619d41a78193075a0bb420b8937112e1b8c47742ed968e19cc1a18063089e0bb233ac67306862d1c031844f173e0bb686a840105da2fe2339c06317f6018c202874d17f111167648d0487fb0ff4a59844f08021a944564343889e10041768027880a009c6b5406386861d0422784010889018603180610eed17ae3418dee8abb005407c8468892b038c957434388020d0a1aec0c31465037606e85f916910d0e1a1835d0e9a23fa22cc6b51a710d763ea834384d60d0c1ae874d125252ca1aed2610876063c308867505ee0eb4997857715d248221a1c35d04d611643a6914515ea52cc1f4844f228a009c3a780e303da1cb421f921f1a0221043c5883910622d1c202946924ae0aa46938c5f06862bcc6a888970b5233ac8ef84951abe43946ac44958b5233ac23f44938bf221e222cc44f088b0bb40c2438f81c604921aec027080a35b43a68d6a84e748143c8426b956a09ac1398b4706ba17947438a9e84e709ac013897284d7009c227826b04662d1c139809d14c109ce1398d011082200c5a3826b06ba29844df8423295229ca135c1ed06ba1d04013844f088a10ec1c7826b15350e3e205838e888b09cc5a3835d134243541c7c6a515590d76449874d155d09ce0138aa8830f05bc2fc8824830b009ca3e40f58d6a299204dc5eb0bde3552013c7590e0203d42028b47089e009c98e8423013620343044027968e1014a73840514261c0407a8185080a256c4af8343004d061604d88d2804f108c0ee8b4710c645547998459030a061c36886d90ff61ff48f687471e22469c96e866b01ca009c38f882a83b74d7c09c4121843e157207ac7010e820ff422784050242169c1ae822917f2257468a889704e60eb46f080f51726076c9f6435d824210145098bf906ba4a144c5435d8b4e087c41e8d59031e2d1c04d8d650b1e225c1fe8d1512ba1c043a0844f1a4e37841c8842101c60fac69c83e90686317c8ab835d0d06357c6a88861011a477a1aec78921c9076e1f484448243048404d86090bd62d1c2c784050e021be41fe8bf912b6257c5568c23044605541d383eb1abe4c4c69c91e31a4e10841c79319030633c43c987730eee221c91e88710926125496e835d1d521c7c14188088243026c3048405168e0ff43398a1317f23454556819b02aa0fac69c926108760bdc0718343249629dc62f81a500f21e543cc91a722821e1c45581db024211b450080bd0a0a3562339cb47013618242c784050e021be41fe83eb1426256c4af8aad1a4e0e9c210838f2632338c0c18cf105ba1e4c3b98777124a221c91e887125ba43dc1ae87130e3e19cc2558808901b2ab44068b4688830eb4220409b8eb2026a453d305114d2a1e03d807d150d187610d861c942f285ca474d21912e39fa391d4bb0e45236622788d8967f1cb459f4905876224120d1c65d0345343e19c92b08caf04b432b48ab8bd622aa5d0c32d174131c62d18c709a0321245a348918ac62242678c1831ce933b62ce8ee299d724ac8a94ce58a72428240cc0772491146628c881882af055c91941139a0248740898f6c8137026c3e947a3815e537a04dc09b080a14345098405168e539c3d14cd58e0e0e023d1c7a3013652cc2f988790d9a10145a38701068645523ffd16109991e8e202809b043e2fe2397c6c5079103de05894de813723fc07b8b4711260e9c380809b11dd03de5a38893080a52cc07b85f30b3e225c0ec86eb1456120466a40f7880a349c0f68223168e1c0444983a7080a17cc2cf842117221ffc3d18887102e11648f485bb0b5e16dc38b93cf0c56284c07b8d59018a28040a587ed238611b436684f1023e038207bc6f90b3a0e9c22780f70f82357c6a884931ea11c0620291da83b307b42f9859f0c1614c417b819b087624ac0ec84f38e5e3b4a04dcb470b3a077497984230d9a48bc04d43818b021c0497840f7838a17640f680f7045d07660ec8707070107c60f884e109e50a7e0c9829e942f0e441cd8a1699ab317c2a78d509943102c6814c9d829651ec27842fd85fa4aa2286c2290fa50e260b7850c81ef17cc29884dd071203dc0f787bd1e924692306d2a908f5122e306870709153236270940308fa059477a484d89a6213223dc18f0436478423d4c87960223c46204c819cb2375461d88111cad07668a581d90c99213628c884c98fb36b42058e5a98d3102c6344c7182d61432635c3db27c20f82634cd7b102236b2633c40b17cd3196241855498c7014c2644883a44e220a56dc4810aa907d656d862283b7076c0fa9269043118de1748636972708a40c791e1184600545c946058c0a4cca5c9d23f005205a41d941e983d200aa5a3cb930d4a2d1a2c8c591068d1f1617b91f906ee4cbc2bb82ab0f661f12371c2f706ee4cbc2bb87b30dc531664088d2298530fe460d4c0f90222a72519c0c91465303644b802897e71ac4359877097cb03e47374bd5a6fe34625cfc44f084232e45f4437d80e60df254bc17d152d20067638ab083af064404281d68b2349bc1a240738b0e1ecc039438f884216441c788009343108454e45918b2251aa220c5a71342064c3828ef9088236525c9c40119b12d1e2028d6e924b17ac49291cd1155)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x48641c180d302fa06ac03b813a9153317448a8a108edb1d545578aab0b2a1a1c32388a90862066438c94d910722104418878b0eda1d9c1968a9d14e626fc9458af30d9a2a8c8998aa5081a2a2449e894101c6117c9f94941818a14a42ca81250ba2048a49ec431125607b423084c704f21f2412b824f849e234a3b6caab0d0e191c9d688a929b220e44188431000a0884953876d07062a54678476da43215cc218846127e6191c0cc892b03da4a4c078838902de29cc3b6833f066a3f5c06993a68edb24042aa8791009a3f5a3b3d4d9106e47742f28cde8d0f1d5434383ab0e8a0fe469d83831a6e4c34196879b1072483441885e521aa1db446185310b2e184468c87671a5a1afc45b8e690b4201dc11093bb15f522de2e886be8fe7103466746878eaa1a1a3b3cd37189e22dc68c46878d0e1d143cd8839241a1d9c1fc87f30eda245468c476787f21d9a3f9c7f31b7a23cc6ff47f3a1aa34da3b3c84f254e281a343c745086a4a9c64683f90d0d049e29481268d0f1e6c41c920d106220dc8a0843524b2066c1a785970c2207ec2f28005112e250449e8d37189e34ec3cb92470df20ea40d2913b1a5a0cb43888713029610b42d085310d9a1b4c367867f0fe64a641a48ab30ece0bec343864c991b0fe45034b19829646b252ac40d19b1259e2d18e2891570e84a5f4689850222aa0bbc28302ed13860568a5489bf138426f446b88d61a22421c3a310850ef62f983bc91230cb458c42638f4a098a441c5011105016602c81a888cb119444841f1804207c218ec3150639235600f89668d1331c4646405b8512016a0d8c04303610e6e1cd88d48c9313a467243078c920c1a077c0ef0d110e36002838c8d373ecc34d900c9cd3281c72f8a04833308fc136819925d139861fa8d389cbf4b249294e55963e05545374e538b3a0ea4a3340b3831e02cc94e4e51902236da616cb21000a30b2720c0d3011521fe6218c31182e21fc37d868326d130e686a8bf690ff30c428f8c388ab721dc2ad887e9c7f38cc0028bca9c7b2e5c8f18b1c9b73089c9414d91972e36e44088c1c967f162c720497b8a76420a430c249048e2cfc4bd4215831e4aa410a886098cb14ac2948e0283cb07ec0f244938d9a1b54249832c84ff0a6413f906e830f1b3436a818706592b6e0b789018b42319210bc0f91202160c10b4ab38b422b6a176c6fb05d923766c88a1915663dcc6c7438d91ba0e341c88b368e8f1d1c6684e2f8e321c845cc495b8a7200140aa895a9c57001469f4e298376423a713c6d50db62dda615cbc7000a38ba40fcc2b000a2c7a302c605103d387636b8b4e9c2f00145a941c9800a2d3a035c06b0391309e0028b5c9633309c0028b189beb422438590869087068442183931b910e2e586838b161d15ae2b58bc69bdf2f245cb8429163937b67c39087052a415a46bcf8b11ae3fa26f5ca2d141a1b6c50c456b96ee15ac52d4de5885210ac5bd41859ed20612438c00510e137860028b589b4f10ac9384cb9997207748964da58a4e486a6cfc05f1b3b00145854d83a146422408f8f929acf1d646994d65800a2d926b1c117023a3daa08dc11b1fa9358642187b49abb00145b04d33800a2d8a680c423161533c63048ba0995b00145234c538a4e2eba5c9cb930a29302e5168e0b0a4e385a5c9c5130ade170c3114b49813a2fb25a3cbab00fe2962543ca8719592bde0028b2295eb00145ab4ae98d0634f2566c17f0b2e4b2a532c63114c9224e1b58892956b198416986ae94cb18ec35749958d1e0b3c330899494ab03640f94a378d1e28dc42342af885e0aba51bc72911bd28ce16682368c6718c43198c0b04e1282e0068e6a85630adc15849a1815e0b349c8498b9b520e5c55b4973941200144e6495f812e019e0338f4282ef46140bb495d945e01f4706495b8bee2aca49bcd45000a2d7a186d3c9061921b6629886d137d249628d8ca4877b167c1de491d94ba01ec5d741c9839206d42c348ffa96a2d52477c2b7055d234e9608218915b2b8c1cb8dcc847b08f459c48aba30a2b32449c36d0b0d220e32f930e904b209452a4419910610645cd842116f5220e5c68ba9084e2df2438cb53083a2d92436ca0b00fe27aa431cb3725762ce2412ca5914ba4aec52d40eb939a03ac5ad480d977211bc5d7480996c2291c1cb8b50816f1a3c5d880b705691ff606180c9146d1fee34887328be300142f785f11c3104f609e8c248fab37946f486d51bd51e6602093248f2b3a8412d804f039d097612e888304b51e4e21a92a68f1308848f147878c6a4c823bbc18d10e512f626e84bd10d91d1e00280c30192289a397c0d110e606340c887bc816702cc10b471b83ba472469143278b461cbc901431f863e0c9c1ac47018856247207bc53101ed1b8e0028d408db3213c95346d188624a9a354c7190e3637fa33ac0051a8519ce0028d4889872e44443438187024592202c39f25ed100636e86db1cb90ff60028d0687d700146a343438dae2f9a176c38b25ed09ae0028d4a82832a84002c44f000a10040a09468830b06748b240058d4a10144c58185292a0012013c48d261100163528af7004e340441c920d106220d491e8107030a00145a3859d0df644ac135840511fe2fe43eb82e910ea317a135c6fb07221c4a002c005089e1aa4352800591fe001413583fd075a) (ReplayFast.packedGroup 6 0x50422285e507f20fc46d78d7f10a236ca22cc7190ecd1116005821d07622632216cd8d1b7a1ad470042e185c211646c5896921a90b866dd840b1ae9084668b8d730d6a34a20cac1951bf906c604285a310e6074c320864b094e1c240d84195881636220c0c611047e08449dd417b82b60fc442986db1bf90506541800a824b0fec013c21d131d002e002800b024a05043cd80270b2e13da013c613004e002c11c91e3024a0014471414180160502092c44500171d543ad8181024a06543cd8839241a002c0a9817b18bd002e0058d14830304940138a12824b102c092800b1a2d0496205848d092e06543cd8839241a20dc8a0800b1a26491c19686870f3620d48f6874321aa24bc496889712621c640f683bf106e47740fd85e5000a0d3c930842d01c61fdc3f787cd081a049468581c503023432092c79b10821e2c00280c50a520494091807905c11a1e68189151895125e20580270016280a246c48d07e234e4205848d8016345400583f91a0907a6298878e83171ac4415818b092e15a2013c6890d0e002c0f4848d0bca00140138369076e1a540a983f127ca29e46da807703da10fc72784c718f1009e005802703d11a5634381408d13002c1fe86878eaa07a227bc839241a1a1a0f4c1e900160ff427b80050d4a1d9227bc00508163522222c00b07f907a60058221032a11140f48431243205f467e838308c107a63cd8839241a165c67b83f103d23462222c00b032a07a411084450862135e1dc8460888b13dc68b41e98eb61e240f483f1123d07a63c4875b08890656344875b09ad00ae0f48195005507a607c81e88d13002c54d468799ee346a2b0c00511f913de68186951a09135e2058aac871f4dbc4a64359800a2b2c1fc8ae0819300141ac8de8807f0014a7d8e1880170324352803f0016184c2b0838f047203021c7c561001600fc064925705521cb45f081ed087e393c1df800510c20e3c3cd8839241a165c44b83bb0182135c6288183108606ac03b84c689af31e413c84c704ae04b446942fb8aaa11b4247403f8016001401f8d2a824f0eec1a4403f85f61d341c7879b107220c401f800b06b2135c37d839722c63aa436680050776049c1fc8c9e89af00141fc8dca86b30fe461542fb85f6158201fc03f05f71a94064403f8016001469581e1071e1e6c41a881b0b2e03240058613000a52e41fc82fb0d4e38649848f8d0e2e038c07c803f1c410bee11c8e9685b30fe433940c98192002c002838f0b2e1e6c41a8839247a20c490682fb17c21f5c3a682e905b2372c61586fb1d5221d464f41f98aba2272064c2fb03da00140058cd10c2217942de838f0f3620d441b923d23da469c40a94b90e52135c30485310bf625bc3518a3709a226a41f082e9082e03246e68e31030622b4787835881930ba437480050192060c37e835910861eda064c0051b92370496e80c909ee16ec23681f9029625b22dec43b25d9158600594b889af1e6c41c920d000a346c98c8d46871f002c0a042fb800a002c66883f51a550b66005800529ad0a8644b926281870bec548400b8eb6030c00580f081871d6c00585e5018610c43238199155a165c6b79427107220c49068c5f017e349a061c2a10186002c5568d6f1a721e6c41c920d106a165c2f2860303c21c845098c5f1d7e1e5c2b08d510b7a1a9c2688d592672417c6af42a18186002c3ad82a1127a2ab2150ca350eb6002c26b8d6e824f1e6c41c920d106a48f42cb93e5163221d2061c0c300160a82078c7551ae5030e0058c7b0eb6030c1d58383001617941c78aad1ade509c41c920d01e2284c093891518bd049e2f28c830f2e0b6403c81a51b9e049c0a581551ba6500c19640f18bca509c41c88310b2e08840789219152e0cb21c7caad0b2e0e3c26bcd270bca214469c438f8bca37f472f8dda8187002c0618c7a83bf0ea41cb8c828187077c218800b08c208843ad8d6f155a284c0618c5f07520b6403c869a85431d543ad8d7283bf002c63d800b0eb63982093d11d286a049a0c0c7390da61b3c5f940a9a2ce223a005c6870862191c0cc876d0b2e179445494d9106e20e440a914110624834923832d001602a449e87551a521afc05f807713f22a1c3e085a1196e33b48ef8529018a11b489c8cba815320e490688310862191c0cc87550152318405fc6bf00ee22dc263845f15f502a62068ce8801722a43b694d9106e4504923832d10724834418883523da48f434386470b2e10c449581ed0bca001437c874315460adc49e800b03064acc1cb8ea90d7e06a4366886d0296225c3e089010b422e44925940b05d20aa443a835b11a627ac62a8689071d002ea6c883523da1d0c86a88372282491c19688390862165c9068831077e07ec0028a05085a313449a8939034a1fc43fa83a911863afc0a8814d22f64d9468e817d03020a84366913325d2002c68f80e303be135c05f80a8954722a43b694d9106e4504923832d1072483441888150d0e10c432381990b2e17940788aa325663aa435f81a90d9a01dc436814b0f82240455985a122e633b48ef8f9508da315c4f5928d18a92a8e2068ccc81e310c449582210aba4a9c90c93f325260e0c2b980f102de4d943669203035a502a49ec59722ba24f2454c6870eda165ca618839241a295449e88a90c8e349249ec431125608842ae92a72526)) (q (ReplayFast.packedGroup 6 0x325c002801d00161e94344846b125205046e183eb109221043c588391062006c30991450e9e038c16c88610c222bcc4a08e0501ba384200dc141003a002c3d286890c2611ac8a2874f01c6495c396892903da00140b68611145a28bc50d8a290b2a212441a8839103620c405c8a2513da4a2c20686cd19a22acc3e582ab0036481a00ec01d0e9a005200ec14108fa03dc0a0846b0c26002c34491450e9e038c002892907d6212441c884110621e2c01e801d1b8a250464c403d80ae11ac00586890282184c8a2874f01c603dc01e92070b021bd42b8800507d6212441c8831106e450437b8929011a327c64a8eaf152a14f423691752935023642488410f1620e44188595000a02346e589411c31023600286d5152a125c0628cf280af11ac005818f0d12050430991450e9e03dc01e92070b021bd416c800510c20fa439681ed0bfe1b7c07d83eb109220e441886f7125214a42958c65003a38640468180807b05040028d43028211ac309800b0d1245143a792570f960504235861300161a248a2874f00ca015c0c783eb109220e44188835103620dc2ca9257016a1f5c174892907d203dc071872d087e00140b4882f0316327c2e48913121e3abc95581810e1a00f4238814f0cfa039a0c5c84910821e2c41c880f10620b6400281410d122184005818f219e06046e58e0d128216a423f4181a5562a540a58383228e526a0b4cdc31c421b549458c9681ef0504235800b0d1245140028a2d141a11145178595109224a436a8839143620c494589ec81cf514c2db84d909b612b205cc53128a6213426894f9144d005600a826a80eb07a425191c0802b002c0a086110bca001423581ed002a16a403a80e7038a1ca42fd896f09a21a8c07b8df30a52031441a8837234e2054278846d0aa2052c50085bb22ea47b405c8d47224a0f82073c075001611ac3a08141000a1a2422889470d0d01d60a080051a86005407380f700ea448c420878b107220c441b914108d607140a0800518a2351c8e88d071d2a346c4a080e31e8103de0fc81411c55039e0a080051a8601d489188372282205441a91ed1072162c29681c503f211ac005818f0282180c0028d411a7e25144a48d47251a1be48e8847308ea341c74a8d1b01ee038c07392e9082e4b743a485bb0e3a2a640a7818a81ef050403ec8410f1601f203ac741028200144a38074802b1d04235801501ee05a40c0800502823194246859305c1154e21d892a85c3179430d8839106220dc00585a30a6207b40c781410c2200144a388971a7e1a2406282e10e521e9436686e70dc225bc6838d4709c63d9c326848b1a3512362f280050282319430d8839106220dc00585a30a6207b40c78611130e26147018689018a0b8439487a50d9a1b9c370896f1b1e382c27185950c9a3d9c2458dbe830314c43a084dd1ce21a220b4c005028200540fc85e5167e186441c880f030205040028d431a8e123469f40f788d607b400a8141021600140b481c50e5218442d5896f09a2002c3d285e50c3620e44188835103620dc2d680f71a7a341c69f859328a6154c6a380e30d9a49847b38d1a81ef18442d58015021611ac0a0800502d2071439485fb0016168c07b81ed12de13443d285e50c3620e44188837102a38147088d930b2603142a984f11c3e3fac36686f912ce4d9438684b5238d16b60a08005038a16ac00587a51a0e101c3568cd08b57050400285e5002a042c0b4861b106e20546a181f90b56001469e94211a7d07e635181c58e821a2200ac46b03da1d0400581410bca001400a8be503f2226c512868900ea07142c987a5144e28b450c85250df2185c41b8839106216b49308a1b1ece1b342a945ad8bca0504002800b17ca28942c981ed1136071451385250c2e20dc51687290c2217ec3d285a30a62063c46685870aa61b3437393b119aa285a2a9c00505c21a943a34015828200144a3846b002a1d040a0800b000a1a1c03a418b8d66062a297c2df15310b862d185532736052c23692fc80eb002c03a846b088a2f941704445828200145068a191bd6479a170c00b05c205043a583b528510b860a08005088a28b45068a1902d20b82222c14100160014737927b0e96038c20b86751a8e11142d68d8f05da36fa03ac14100160014235852f001611ac3448141002a1a5403a89728cd3063c10d86688d2b00142f281411d2a351c69e8d412896346c41c883115e63142344c61302821d8203ec5e5000a350469f8c510a46031441d812319e60a6c3cf4029800a225c69e802918e234fc628807d241511fe23f8e1881bb4dec06e4687941207b40c7821b23c21d2ca22887311ea00a41f483b48ceb050433a45ab82821b8a297cbe5141113de292941a894f0504002948284d70504135447d800a350c68389f11a9111ae002814105b234aa06ec5a90d4617e423e913308d61414a6286a701b9125e6e0928b19290b6616c8141000a0fd43528cd0891b215462841698a5e16aa0b1cdc1192a0e547018dc1192a384437d910880eb023ca1492730b52063c10d91e102d2058c1d68074888b00146c982ed1b85060600281411a7901d60c0807487d705041f542d982820b62216c24913f901d6014916100e905063aa814085c3056c75a41418eb612342228141001639f424b842d0282002c73e82e0892f002c73e8d37091b) (ReplayFast.packedGroup 6 0xeac0ee851b1a761c646f38c4f07523d5a222c5e512c50fae02b8d2e85f720540a582fa85eb030c32641c580162fc2014c1c50b2a00a2170c40b1801015e02b8d3900ae1a9c3f942d987560d22128cc2f0f2e2f6a0fcc60f032620743828072834f1d6c00e418b8bca2162074c0190a65005619689f10029007619681a7002b005468a8755065a005468b84591a2500563aa832d0b16007400a800b0bca2fe401ecd2726fe35ca00ec7550316077400e832d0b1614b42f286030c3220d441c8107106200f49bf818925964d646b880e90daa3abc37d928b0e1a20a432984ab093100f619680151a5211646924015865a162c2f28619106e450400a83b1007a0bdc21783db03d326542c8418b865a002c5fd845917ed00f60c58d39031600f4078d21501e107166c88dfe83170cb41fc818b0eaa34ea0c5c4591a6d06061758d3a80532f5469d4015865a162c00e8015224600a40c08a9b065a448c2c5801d00522ab42f2832d0b16184c005801d021608c48918cbf107220c4014818b07061d542c581e9275a2a520c5c32d0b160074309800b021608c48918029197e2aac16c8aaf086611820c0c32d0b16007400a912300522ab4196858b003a448c3a280299072483441b91a7106a041c0ee815502fe4b44918928e802b00f40058be7065a0074309800b021608c465f80290bca0cb42c5800b0c3220dc8a08a61248e0052027cc41034a29ba01ec00b007a2faa00ec32d009e00742ac8a10803b013c00e8a0281730b244c9404f8eb607143ad832d009e448c41c8831106a00742c5852d0c0602e40c082271a26062c0fc81890df64b2c41480e324ee1d542c58db31b421b549758eae83f31d546c0418b8b163b1c22c8d7e83031d6c8918839241a06040c593191535062e558937d0e4906066be8ab902aa062a05cc75b065a013c00e80b90eaa10bc0c0892703f218549558db283f3448c41b914103f24fc492383a918e507e622c8aba83d32b149bf8b02838b0cb40d3c9f10ab235ba0c5c58b03124b2c07181fd017a448c41c920d1572339c0d34181803a344a0a7c0d3019e0bd478340dd960a3b1c563408d9a2e3b1c681404f803a0234196815b0016214c36d8bf6803b1d5419680b9009e053c00e8181031628542c580dc83170ec4217819301861d6c48c814b2556284a0c0c04f14210076027801c829f07140c59123106e20e48a0920d029e1d4450881f903d1053e2c5814f140a448c41c920d0b1617949bf93191389053e51f8ec71439013e05c8755065a09448918839106220d408381dd0eb6162c0c0804f0762089c0a78461082e4a7c9a9817d0ace490c1708c851bbe374436a86830e190b86083929f23da0bac693404f830209443ad832d224620e490688372282179402782d9155e055492381a91bbd0b6689188372282162c7638d27248e2a720c0c32d04a2448c41a91ed020e07743ad82d90762089c0a78461082e0604175929f1bb50b66128875b065a162c2f2804f1ae209ae7638d24809f10bc02742518eaa1d6c196800b002a09441d88227029e118420b826b188a002c60b86d50b162f749bb928a84d7002c86a8bf884a30054196800b04a2105c21780290daa1c9486a8a7084a30054196800b0bca013c01486d50e4a2982027c32d0b160bdc74c83ab24123c542bb8619106e45042c88c6d123250e4027827102e6065c3d941f9a63226fa0f4c9c1248e287a0c5c00b0316279a0e2c613001606561188cbe8317002c3098231137605543cd8839197e48340d489e082f7002c309817a8303105c21993731bb905ee2068cbc82c70114021834c8053002c014414f844e252a06ecec7140902e63aa814f065a02e43ad80dd032a102c22c8d8c8173053c1968163140e1d6c69c9123107220c441a91ed020e07742c580b90762089c230841726e607fc1758dbd0ace37fc27586d51be21c343418c908173448c41b914101721c64354924715ad02e689188372282162c0bd8f65248e103456786a7017105ee41c920d106e469c41a810703ba2b4c0aa817f25a233e49474169882e23c454f41638016278c0b187551841058e005875b183e162c2058bff183a1b5437c872514ce0ec411391f308c1053e3ad805780ae1d5490a92c680af1d6c02b40f792a209c2073c40b1a0903760bd8d8a817333bc9238a8c811b002c5f3407d80162fe202bc00b007b0fe45fc40299caa29bc60a8c41072e4f9200ec00b13bd00565fb800b8282001400a874d1a92002c253401b945e102c50c400b801600742d182d90282184c00287a502da1a24430846b07d245143a7925701c602d400d80fd240e00f41f5884910821e2c01488a104a2225c37f85c30f1900f600e846b00161e94344872d003605048a2843f12520fa400285a3145a28bc44e8a1b109220e44f6840d10622bcc6688a2519d6477a00dc141003a002c3d286890c2611ac8a2874f01c61cb449481ed000a18442f2801b07d6212441a881b007a015c03e85311926148442684d129f2058a02bc01d00161e9434481410c2611ac8a2874f01c60fac424801b007a20e4407892902da168c867805700fb1844005801d0f4a1a24235914505b200140a0886101ba184c3a780e307d62124396843f003620bc03e4057909221043c58839106216542f280051b7e4a2c4a086cd240a058a01ec0050282))) (q (q (ReplayFast.packedGroup 6 0xec41c184d1042213666338bf8842313641088d27270235ba26cc40b042220446814211842235c2268c4d9163a2c3458f8b13162a4f6c26844d996c6136438c8b5123ca221c4188b6115e62d5a26ccb8b16f22f245d78bb90df613462928ecc86572cec5218b0712ca2c9a027c04f056e1d541958b23095b12b41d58f4b12e112b662f84698816312a027c2b70eaa0cac02783ab08d22d7c255cbf508fb1c6c6b644698eaa0adc195804f07560e0c234826b075616544248839241a11c453089df122a2fa2238c5e5024600f2234cb6116c62c2c2f1846908d74e045a8404f809e11f41c1846b0bca11c453689e7180a054c03c8a7888e3344c4ac8aaa88d72f1c4ec8b1d08d62962027c04f1ea50fae7768d6a809f0e0c1f58849107248342388c6713d229bc6038153009d11c62388499955a256468a4471909220e4906840b15363d7450143eb88e22c845208b0d163e1be41f5447196c616542f194d9107220c42348e1d26c911a652e846913b91146a6c88391062165419686f108e21b54955908905364d9430a895514b90cae22f845b0706113c1d883af08a214c42d182cd09323d2c8408ee920ba4eec836820102ef05dc62e4201998a2f5c63f8b351022330a0bbd2cf0b2a129c42488351072041c41887130e2205dc1958201179d129e59d8f13164d12661a18b6104d72fdc1358d6e86870d0c24bcb5f1e8e31a46b543438b2a125c4248839106202345fc834326ca4a2c60b408d909220e441885e50b2a00f404686f9042102362ca87110dae16540464497969e2c2c9ed8595092e20e441887110dae2d8a24bc5950c3253642d885af17121c045e542ed85da0cb2228c475065a163c228801d1fe64eac38892f710ca36b460192371af51146196858f08a22dcc58d8b851786369c5e24451a7b61142246c33d067e0cc4925920288eb11d423e447f9982069c59b447d9782395c2058da8859b168c166434985063e12166c349059911d60d38b6088e737b4147828d1f21114619681a724aa2d3a176c2ed034e114459342ed98de31fc1768b3488e30cb40d39123107220c4713870e88d7178c234c07905f5119e6378b350816330a22cc5e316c511466258c5b0d6a317a1f5d1310c7d0e4e4d38b0086ff0e4c2ca837f02fe0fac5c4890317150fae4b286b517950e4e5e28b8514ae48e45e1437f94ba292c6d38a5a86ef4c6c0d440f5801603d42cb800b0bca186441c883101ea054c67e93e50ace4e8c31f8c1481eb29bc07a8a6c8693462c747923b0aa20044a28924a859b168c8c593310aaa492c0b589432235015e50180571a15035e06b82cd281622d20fec0290eaa0fac3aa817b03fa0774205837683fb00a40bd837f08a21df40a5861300161184118892b034e17f444b91ab072650fc1a48597159a49ac0fe43938e0e1a142d0849d098a1524028940f27050dfe014817b034e0e4c1bf8451a82a11161828c6c86ff17941ea8a9b27fa2b3441c80e310624834234837f0bfa168455989011fa2492ca05869909f10e4e0bd83931ec2343c6364393a316069c2aa85890b420e4a1f5c417085e06721c9d4c3107220c4906840b06ff2a6c6898c4b24f234221bbc08d0b2e2ac41ee8abc8693102c54d417b8052069c03f812302f606061d8816d0b460bdc67a829f068a1e343f54123834e00a403f83b103021d540ee8349082e048a1a4c1a7005201fc1d881810a62168c3aa82590d9a09ac2ca94d9107220c41a48811251631821a4c00327760d2413c8c4c86930b3c332426b9a4a20446b8425987d205b42d1887926b60d341a485c508ce095c12c82d706ed060621780f0824717943388d7129b220d4083929f1a5101fe03f81230eaa060203fc07f02460e0c0ee800b0bca1f7c17d826b0eaa0dfc7a5426b8bca0e0c17d8077159a038c22f813880ff048c0bd812300161d540ee85e50fbe01fc03b826a80ff07743ef875500060e4c2f293fd1072483441881dd0fbe165c0d3800b1e9601fc29883eb102235c46a9841f817e16849dd43eb8a6234742d093bb098d0e4e00587550bca09ae17d8f4b0b2e0ea41c9826b1bb90dfe03c8a1510222812181c30319690dde495915085f7165c0bf879d27f909ce2cb817f14a24ff212cc33704e615520cec1dd0fbe06066078aae824700a409194d9107220c42ca8755034e0eac21782f706ee47e40b48633137a1b342068181188d062e1d4891a830333744908a8882d310bc1d580f08247069c21783ab14aa03c617b8377276e47e415582a905ee13cc0738345068e05bc0b386eb1009039e8fc82a91e2a24ac12b8259033a1f12061c3ab085e0bdc53b91f919ea1a9c03e916728bd01f62858504805300a403e80c3005203c2061cd3900530fe40144057818a14a440a85e50186062a014c00b17d60fe407383f90eaa015c00585e50051030e8ee88151e62456c17d405787f2069c0b482f52506089c1d881dd00ae34bc69b94d9106a041c8f6840d199e225c3508181082e064c06194d910821e2c0b685a3053e01dc20f8531140e14a40628785024634c4071848b0c9a1bbc2c0845506fd0bd60b685a3053e064c298860f0e0a207489e87b304e105a63aa83f9001617940148445081a20d408383ab02d2496454f92d107d6333c07184690d42145425c85130b06138c17a43eb87d634c422288351a6e) (ReplayFast.packedGroup 6 0xf601e8dd9182231646eb403d8bca16540ce803d182906760ce86528ba317446408c87033a2fda2e8c6fb072a12ac83f8595109220e441887130ba20a0c9a746899baa23c46094637809e1d545af8461082e2d8c5b290d516c1172659a8b3916522cec71a8b068b77213c11e44338bc63cda18dc387063618dc6b943438b762cd459c90d5167500563af8014824b2f045e38b97163a38d45e44015824a005421941258686013c2e48435024917261a180150b921a145b18417086e1a2434d8b5e8d530e7c900469b886e2c2c34ac5e326ce2d92344cb9b172a43545cc45c9802a1724344802926f11726344875516c62c2c5af85e3195e1722344c01516a600a469a468797a62f6c1fc8b0686871d7c00a868516c600541a18b530d0e161421c8b0a8d0f32bc9cf4343802a013c0fd83430d0e08f6553802904790d0e3af83428d0f11843ab844c868700541a1843396c200a46b4434383f600543aa844d195e0d0c1cf8395086600a45b346858052159a219c39f28c1005602788451cfa013c3aa875f08c2105c219801517ba2f645ed90d517ad005673e87550ebe10cc5fb804f1cfa1d543af843308c2105c00a8c151822194e86a8c16802b013c73e80150b4614c43aa875f0866118420b839517f63b9483f93bb20d60a0c3dd8bf48867013c2308433063a2d8423e86531bb637540918d7c8ca720446b7447d9cb239740918db08867105c02783dd063a10cc329847d21aa316223ecdd708fa35fa329cdd91b0211f62ca84708867077494f8107106a212423e43dd96be2d449c08b64859b09641664015809e211473e83dd17ee0f741968e7d009e118420b84330ebe0054332867d25760e54587801d18210f76196804f0ebe1d5423084170ca61a1400e81dd1cb237541ee8e568d0b2f245c38bc723e22f0233ec4a7003a0802329c32d0ca6007423e46538b1e2d7c32990d516c90a1e14390668ceb077437c87192259199661e81a7163d194e2ef803c8c7f1be436a932b257d00566228c3f002a2c8231cc5e12761185e0bf8ebf225e07fa30acc411d963972307d17d1cad17fe60d8e511bf517ee1fc8df68beb232494945c9a6ce16b22ddc02919160fe466145b7975a212c41985e1176d16c659483f31671013e3ad804e8b5f165c2ce8bc08ab326e48be89c681b7156492940138042004c9c286a701b516b61f98b788b572c7c988817f231912362d58b0f1642271c520925327ba12322d5c5ab22fa3b2c52545ab93ba2e2c52e81892305013e3af804e884f10a42138b0e8a6714cc5a845598bea221a2a4cb97149a274c5cc8b7b122a483ca6c404f809e15642d5854907560fc22d5c04f0ab22d7c2a4c3ab0a911566027855916be159e9bc8d348abf36dc1fc8dd68ab3013c014875516a214cc2a483b116c64e545b24549805214f69d78b528a672d4c2138b6487e314cc6fc83f11b5514ce20583f91b0d14ae31c8bc688e737b42398f8305364182290c5e514f113e65928b35166e2cbc89a8b2c89e340bc1419036809f1d6c02744a7966e129c59a44ad96ee2dd495d8b78861f218c59d404f8ebe013a05fc26f04da18f400c830e809f12b405f804f1ad60eac776404f817e013c6b5448da5c63afa027c0bf1a4602fc62d804f09e212b405f86fd09f210c40cc8e7d077224ac1c188971ad2499c196848d04424a4c12b80d302de3f5a246c897030624ac0f68a0f250e01e46a780e10b421b34246883f15b61f2496b88d289f339f455444f1817e1d546b644ad96be02fe027800b16c6013c0058b61095a013c00584f1075613e42cb94c310724834418843103322c8c05f8b5089f3002c73e8a4689e3002c73e8b6300160e0c26d8b4f0b2e530c41c883100162d84271c6f90c7d136e2f18a59149216542af9426895b013c00584678eaa2d921bcc6f90e320de2228cbcb163e296c4b28b8886f31b541bc8a9484232e2c5bc86b5179105de55685971a4e10ac5d18d14829f07741ee8ca081bb2c2c5b28b6316c22d445a785951b4d013e3aa804f16be0fac1d584aa81af29c460b93e71811013e0a781770eaa12b43aa814f003a05dc027845f08b60e0c06b80dd00060eac1088bf7003a165442486f9107220c490687130d0616542988a6117d2107e20f8bee842314c42f28c4314e2305c2ca88490f2e20e46188831241a107a06ec75508b6117c0278177029e035c2f2838318ce29bc6038c410f361e5c0a98839185e29e49d48077053613248c58dec81af179400e838304220eac0bd839310ba165480188491c2a037441c80e305f621ac418807702961c4438981310d9a0a6c06b8dec84230e0c24c85e508162a6c56682fb01c653a20c2c42b16a1053e591875502ee2d8c0a783ab16162d94235815794b225945c3414f8eaa013c35381770772116c495845f077e0e0c2f1814f1c7a2c845208b0d117a2c5437c81571d9a0cb4292851b16262c5c99c8e41030a0d9453b414f8bc6084452e8bc90f2e053c5d7421196c2291c3f08b4e829f178c4768a5d1792246c17d8451029601dc2d081390276053c03784cc82ef013c3aa82b707620094353821102ee119a268ccc3081631ba0bbc3af1e960ec422f845b0706134400e85a3059a3d2c268801d0a62113c8408ee920ba4eec0bb906c89a32cec59b8b39164a125e2ca920084230ebc1d88497075e)) (q (ReplayFast.packedGroup 6 0x47840d84199963e2c340cc8b2081bb07e400a8227009e118420b87550d4e00943ad80dd086210020fcc015044e013c230842f082e1d5435380250eb607e47178b6125ba222c8fe846916ee2db427b8b6e88d338bc2d88595073e1aa43bc8683175907e60fc8bca880314e427c840108d22db45ba8ebb16dd1006200852b0b161aa436d8bad114a2eda200cbaf17721004452464783f603763aa875b01b918de5408c8b22fa2f5a30bc585254d0fee1fd8e9b16210e8652e8b2117162e6c213852e87170e2c1d04615802a013c368460f82fe1ae4896413382662902213c4271716109459045ff931635ea29ec5f9266111d629e8de512ca11d22e8ca6b1586204457f453d97162e6c212853c88b3116479b45bb949a29049b38a5c8abf3d2c2af45af94ba3a4c5bc45ad91161eac9ea8bf48b570fe42ff456787f237ea2b2d2bf07f2222c60d87ab27a9156657e8ac7160a29bc2ca8ec68a93435429ecb9b14ba496c590452f8b2a23cc3d48839298e4a7a23aca4b161e496c5bd43a1961a2dcc4b58b78864715246548bda81eb0e8465480f485db0bb423a4321a0960c8419183172079138e4ec81a71471136e57f814114b913664ec800b147112ae37c86fb1a5100563ad8014892f27740d38a3c8513439c88582891f7d12560278619072a20e420b88f2872b013c2304393872631021c3c395073e0e1c609439597fa0e54602447d9bfa18546ed4471834e2d8a234cb77003a36aa233c8b123f60f52202ca4916ce0e5c5ba43eb94ee01f41ed438b96ce10ac586434382ca0522135c00b18cd093e62c8c3a845708445b08b4f29b21ad441c8a4b1062138a0fcc5ad1735066658e838b092d03de1a68145068d023634a8b52807b448c41b9141169e3a4c5234015807a317c3af808d007a03dc0468755007a00540148ea50686330200ac03d002a023462d804f085e069c078846881cf20cc1964015807a317c01e8c4d01ce005401e808d033208945e6881118c106663ab80e7807a039c0d080150462023407bc14118b5039e01e801501ce08ac53940e7807a005404680f7007a039c5e640f7843a050454040e7807a316c6268c5d02461ad4625408d807a2c8a02bc0e7287203dc1a3403d8ebe00f402b808d028235a2046c03d00ae05046b5803d00ae050404681f91e51023601e805702823ca4009803d0282005410e804f0862504c0cc8aa9011a283c03c88971a46038436684c702c61f2412741f98282191c776408d82823bb202bc08d00ae159c01e408d80ae35a40468057085e00f402781f901e20faa0fcc04f011a10bc00a823100ae1d542228193007a0cb40fc80030d421f120fccc7d0df210147768daa80af023400a823100ae00f4014842f009e069c0788f1a80af00f4014842f009e069c07884d9007a212441c88310b2a00a4217804f034e03c40fc81dd00ae35cc37c8d15073e12fc9b286cd14263544899852f1ab1015e01e8029085e013c0d380f10816212441b85a30b2a1a9c02b41f98b4614c40fc408d8eaa00f40468029095502363aa803d0956005401e87550462023413542cd97ee10ac23e408d88ba069c02788490b2a20e4418808d059a34a45f48d2708e2053a166c5a30a620b343f38e672775023622e808d072a0e7c2ca8be908e2340a046c849107220c42ca81a70b4614c40278f3d27760b345f4859508e20232166d28b0d9a0b3413c403d8ebe00f21c0c9d313ba15644ec403d96be2d8c00a803d0b5608c4233804f086a273492c819b0c22178c26d8a470b2e530c41a8839103620c4906889716c214f437c83a90f2e3afc0d286a1152a1c445ab856502960cb436686a70a6216845ac8f5b2532171c1c08219092a2d6a26dc2310c8e136c2cb94c3107220c45b084e3169d16ae01e875508ce005410e8b0b002a08745b185ab024a0fec86a8b5e8b572d7c2f1889716c253642ca883710724504418819d169e10de1cf922a87f710a45a943dd9e7a3cec039419d809e10bc22280f105ee039c2c8832c807b1d7c5a8803d16be2d8c4e68b6129b2165441c920d0d3a291a01ec015043a1d545b083dd16150056027803d033a211400a8461082e10d421b8b2314e61a1c9ea87ad111a253c6648cc725be323a0cec75f07f600f40ce91e30282159a0cec3fb0eaa00f400a804f108a00a423084170b5635b40ce8df915fa183c61e419d833a30a40ee86171ad116ae5118a3d138627948be8a3887f71d7c01e804f0b5610d44c783fa8b5716ec2d787550ba201e409283a90b5618dc58d8b9522fa2f122d5cbcb0b562e6231bc5e305f62c2a2e8c9d3138e276c4eb8e3513b916ee01e804f108916be00a8a4689b7292452c839f09b5123689f92d6807b1d7c027803d0eaa123423085bb009e11842188200891b1d5401e8015091a002c7a585490b2e23c45ee8bdb0abf4fbc5e845498016013c52f81fd1509123601e8b2287e32bf40cec3f915a1036e6b6842b17e900f601e80db033a157c5c240db802a00f43aa804f091a036c1f885fb1cad0fc60278d3508c2105c1f8854907f223cc9e18e5a8a930fe457e40db94ae2e544eb80db178912360148549091a29644ec8bc901b716bc06d448d805215241ca848d0ba2213c84b45d1805214ca0cec02916a100f6027803d0862118201ec7550c6e013c00a8461082e174401e86891589) (q (ReplayFast.packedGroup 6 0x9439a88530296246431a91710fd604d2013c32d0e6a007401380790e321cd400e832d004e178c8918ca3106d01e652e8a7d10a5015e0128015075e13ac02b8735044e118420b832d003a2d942c583f7172e2e3c59486830c7d015e4998025804a015a01ec3f71735009639a8015003a036c39a802515060054196801d00064e3401e40258e6a005400e8003004a2cf202bc0150e6a00ae00e802a804b1d5439a861300ae08c400a8025197e007422c40578eaa064c00a832d0e6a00745b086d5002a0cb40128735003a214c0a5808d07562a4a013c6d50dba2dd2012c0150e6a0074012401580ae0eac06e80270eaa1e4c03c80030bc61cd400a407981ba000c6238057004e0eac3c98db9085e0bdc67a80a9068a052c03c8b4b1612062c52240798e6a000c0bd8bde804f037402b83ab0bc6000c62381250282009c3aa8b4b13962d34522859500f20ea43cb861914f22d1441c814b0b4220c42578cb0824b037402b85e30e6a000c3098755002a0eac001842f0302195206ec05701ba000c9c6814101b502a60a780a9265d037602b81250eaa10340b48db901ba15241fd8b64824b06ac02b840d02d2178c39a86130eaa04941c085c90b7601e41d482fb07ee2c420d5c057081a05a417a808d87ee02345884169885e33d417b8f1523f20eac39a80031d3214c40a7834701871bac06181690e621aba0b4c68f11bd015e0b4800300ae2cf20ced07f05363e2a079c40901e505de2048b2482d31034012414fa2ce2262091cffb046e42e2079c3f716d1036e1fb8b52802b00a45a180151611015e20680030816332a027c16b292d00ae0018b3c804b10245a74015a6ce2d32001c0030eb61d7c6b580150eb61d7c015800301b61d54079804f146a260c01283f100ae15942fd40578ebe159a012c0db0eaa00540158a350ebe000c027898301e6089c0129283065a159c49d85fb17c60fe42f5863e809f036c015842f05ee0054027816924121d6c49984451232225c02b40db81b6005402786d881b7036c07980030ebe1d542d540db81e6000c3af87550c2a048c6b6824f029e036c62c8c10829f1c642d692dc824718543aa80f300061d7c09185d10e3200543af8227004a0e5420b8d231ad24b74443883118b62bcc6a741238eaa1d7c6b640f3829e000e0158015009e000c1108755131e185430b4003800600543ad812300522e6458f81e7178e00ac079875517961be480a84291116183c8fe8a5b044e00949418bad065a1a9c9ba8525176d03ce001875b024600a45e38b1f173200ac0278b89084a03cc2978a5a81e700540798123805600543aa80030eb6048c1138c89003a17940b483931ae61654693937f17f1048e015804f0eaa000c3af875b108a048c64483930bca16542ac84951a4d048e00a875b00560e5420b804f000600945b1801d03564932001c75b000600a43aa812301ba05dc1fd90d482ef1d6c3aa802916c9048e0918755002a1d6c00180290bc600ac0278227004a4a0c65786a7065a105c2c5819917922c745cb8bab02ee2ed4962846f107214940a5880f1e9a073c2b192b68333178c36a92cd175e22945dc41238eb6000c01485e30056013c091875501ba16541d086f90b76489423a84271621048e00a800301e700ac1138755089a32ba001c5e300561d7c00a8003126605a4196877f224620dc8a088970339000e3aa80f30332048c001875b009e07f401583150ebe29b46098597059a4fba001c75b009e07f400e859514c2157c5f494d91072483441885e30f2e1654298802b0006107a091c19902462d820ccc75b009e2d940fe8bfa824711ac58540f3805600543aa875b044e0fa4657841701e61a9c0cc81231871066638c802b002a089c6578417004a24142f18199264e221c445883123fa05dc2ca9481065a4d5c9ad86cd25162cbc27b8b2c81e700543ad802b044e00942f1804f16ca0074091873717ba23ec47c923f01e621fa0d8c5e30e32156c39c41ab82fa2fe40ee81ff020e20d41884199970e2dfc5c0859527b63d620bbcbab09ee2ed20a7c75f16bd00ae3af875b029e35ac0a7802b0ebe3bb20a9c18f266d03ce00f80f303b5053e01580150eb6013c014814f126621140bb8d151ade212441c920d106216543ad875500160c8c1cf81990df212fc389849914de30bc0a9852100ee0a5414d84c9231627ea0ccc00b160a31140a9862e82ef0054027875b005600a40a789330331053e3ad802b0eaa002c3af814f035606c46928e5d188250bc0bb41b18016156407a8d148357053c015875b009e06660fe826a829f00543ad802b009e1d540058227072a053c0cc8d251882331c18d8dae83331d6c3aa800b0b2a06646038d7f1d8e36ca0ccc04f0639053e00a804f044e00ac3aa8395082e1794005814f063a30143ba8db0829f0054027822700561d541ca8417004a002c18e819918ea053c1c38bce833316540058d17029e1c641709371179d00ae3af802b16bd037652c8def163a496c5cb402b81ba1d540158b230eb62d8c5b08b4f29b220e49068831106e45042ca85e3009e10dc1cf86d70b5e297497f8fa3226e1c44387832d0356052c5d786f700ee0a6c2d084c712fa0dc41ee40dd8eb61d54015822b16c500ae0fc8647002a089c0278461082e1d54012875b01ba0cb42d181990c2200ac0c7855d2646) (ReplayFast.packedGroup 6 0x5de0058b5882d7062c89141698ebe01745758aef14a600540058ac1102229a20b2ce45176e30d400a8cfb1ba5054e2f4948081132d8c5a9800307ee053a042c40d1a2901763aa816500ba000c0a7808507620c6c0bb4085844e3124044816500ba1d6c3af808502a611fc19692bf06362cd40d58b24811301743ad875f010a054c0b2832d0bd202241138caf082e11fc24992cc82a72cec00e8cc4810b0214124824303fa0ec40b68344810b225c0448c710ebe1d6c02e82270006021439780d107620ebc0a98f0502721ef40b4819100de08f40b5845b071d05ae2d185310b9a161c9e285010a79054e44b83af076202242fc875f0eb601740e081b9247e0c9c1a192a903de08f2042c897011217e463885a30a621d7c3ad805d044e000c0a7813b010a0ec41d781c104ba481419393c5298a4d2c306823d097a398c3374085844e022409d8085026e31c4001814f02a60ae444b80b50eee08aa0b2c0890ebe1d6c02e8cc31246332459c801d0bca002c20d8bdb002a32ac60c8c82811305941d783b101121d7c3ad805d05d90596113846101121d6c1968227000648843af805d029e105c3aa847f02ca00742068cc282cb2ce40cc8b3482a7168c11380030f2a24140b68cb10dd645ca044c089044e000c0a992210b461d7c3ad805d02ca1dac0e9924f26ae063c2aa875502d6080462f817b179905ae001878728290596001875b0f0e054c0b6816b223605920b5c75f0eb6017400a84d082cb225c04485a302da09cc0b28e65000605ac3ad8a65044e075c3af805d047a46940c0889707c645342e28856830307a41494089912e089c00192210b461d7c3ad805d07620ebc139808926ae116c3c3861d282a08f42aa933103824d8c2e285c707ca07a40e84089912e168c1d88273075e1d7c3ad805d044e0044044816b08f608f42d18311031a0f220a9c75b00ba054c1d88003029e05dc59c4153912e1d7c3ad805d044e000c460922116722cd45978153165a005458385250b262c9c3aa8b3b08561bf40c04317881a317a149c22700061e5419142378a163ec20e1c2bb1f2d017602e83af044e000c11b8461120a070a02ec2270006017465789050762070e8ca81c280bb089c1498357063a0c5c1df8003029e3fc44d180ef021642e441f828304fa023c5de90b3204e017486343578006463a18ec2270006142c18e410182722994080426584ca3ada18dc003081a053a18bc003231e08dc22d82270006053c0858293107e023c42384cf02463fc40778283177a42fc13e90b3204e431c1e1805c852708fc3f38138846f089c001879508c2070e3ad82270006053c191831b085e064c2758357046e262444190b904f2268c14e829305320dbc1ba90c11df642cc7cc90bb06fa12c476c8317078a168c0e1863d0cda361218dc31b044e4cec13c43238006053c7f8831d8d1e53ca18dc08504da09e2188c6430c6a0bee001945a85eb36a40d38b7485c317e4a0a8556841b4fcc156820d22510b7e662863719810b6687982c920110b36352814e84e709cc13dc005119109ce0fe894684d7091c124841707b6107449f424f848e090c9c28ff1029d07f6001814f125e07f41238249049e0f6c20483ef1301093e0fe892f0c96090c124845b282a22c20fec1fd125e090c124845b049d07f60fe824704920f6c49f41fd83fa24ba127c73d116108ae44b8247271d07fe1fe8b4e83a3334c098418d83a2073c0c6845b133107f600183ef029d07e62588fc683d30b4493a41e78e7a1bc20edc41726c106ae2c58885110e450441882df120d062e37c8835107247b44188c7707062a520a7cb3d029e2cf40c58ce1000a32f46684195831210ac33a418b967a0014668801519ad06062f18f7e82d3086c334820f2525053e0058cd68283521497988870d9a483448491c2824b130c75340f39bd200145cb40e79222001446040dd848e4e6206dc00b169d030e57b8c508153398c32c83cd0d75023640c827b235e3e7a03cc63b0916139a027c2bb1fb614ec803402b85920b0c821853b21dd00960bc91b0802b1d6c00a8029011900563aa875b002a00941d580dd00f2013c3c483830006336c0158b7717962c7c52d8bc70df205fc943884b175a17845db89d101cd009600a804f0f12037421780030c26009417b8e9919ea497c061916701520074196866514b62f1c59c85df02fe1e5c1d48bad27a24a5a061c42f05ee15dc67a8f1523f2000c1a2834702961b3442980c30659009600a80dd01b601e40278789000600945bb8bcb163e296c5e386f9073a05fc94385b681bb24cc02740db803a0cb40ba86f10ad501e603c8b38809f000c309804f271a036c0ca842f07560bdc8fc87a5065a162c2ef9123106e45040f440db809e000c9c68613032a000c0278015030211c2027c75b009e023600a8b62809f00540018c7b0eb6013a03cc00b18e62f6c5428ca9198d015e7f382c51fc1013e00a802b880e3452013c5a3009d009668a840719b5005639a80150056009400a8735003a009c1108789131e03ca013c7550e6a009c00a801d0865009e02b8015065a162c39a801d0bc6000c309842f004e0eac17b8e9924be448c41b91410b22459c03c86cd0daa0b6458e847f14b2052c2628b4704e501e6001842f075648248fc8015065a162c2f19123106e450444a82f70b22))))) (q (q (q (ReplayFast.packedGroup 6 0x22cc5178c9f12ba22ea074cf4101d23482088c10d06a2116408843a7874a0e8c52c4121800a2cdc52183a70241046e002875302362d921f5c17f0b3a16d4940411182223dea0d5c16d004e4eca08dc7590ea6046c1878005089e2d845b18b0b02824afc02f8a47111a08a440181aa861f00146808b6483eb292411489ce83572734a5480c2828300145858b6516c62d840a0800516c22d8c5b28b5d1c722c2a090c30f1665046e3ac80050ea634cc08d85a7043e063c09081f50c461f4c2e3929d082e35740d5888901020fb45cd41ab882e087c2d38005048e4a141e68b5d000a4f6c0c7808117160e449e68645029606ac4064081a5760204410411b800a2d84699800529c634cc3a9811b22be0fac0028b5d16ca2d4421092ba87d700142f9859f16ca291c092c12516a1046e3a9824724c202d407e811b04b60f9e22783ff03fd096e0bb86eb0321046e21d8005089e309c1f3811b0df20ffc32281ff08da0bdc9258a7707d64ce442d411b87ce1b5493080fd087607b4002824714ba22ac8e78b7902960f9417b82fd04b6492c53b822b167605aca27825707de46641a58d5b08ca198c76e9175175d0436086811a87fb324c2938c9485df137434f816a80af0bbc164805685df015c1659056854b0ff45d04009a2de46a417782f1001218b4152446982660f8a22cc45912a60d42232c5710fc511664a98d62889b0bdc1d68344888b371c0058b7c886f0c6c09a44339a96346c5f688111a9110ae3648732885306ec11c44278a8a1bc2212c4c9220e404c88288cf1f71045698487608223045c0888f70821b0454086411b9362047c08d40bf86c202fa14ac291084a0a5485e442585360a4220fd0851fd6043c812441da30e197c108441b82923032209c00303fd10461ac8a4e8813104c0028410821b254c4d8810d2021101e330831102751006330825104290ff65d28ba702a62ea21fdc00508062d8a079c3ed01e50fd642b8210856f05fc5a041cf856e073a080c2b70201053e15b878681bb03740a74123856e048a009c013029d0fc69e5814e87df1aac0a7425984b2053a078c0f1029d000e001814e87cb0adc2de43dd856e29921e4c2b70f310f0e15b917687430adc319439d856e25d21cac2b725850e3e15b8a0a87170adc51b42af856e0aba1c4c2b709c10e1e15b84de84c70adc1314381856e4bea1bfc2b713ed06b615b81ac86fb0adc25d4375856e21ea1b8c2b712f10d5e15b862881070adc0414343856e236a195c2b728610c9e15b88de81b30adc06c4323856e23520f5c2b703d50ace15b82b2863b0adc44a4187830e053a18dc2b719a50c4615b87ea86070adc91342ed856e382216ac2b726d90b4e15b93f885a30adc423416982d2053a167c2b726850b0615b918e85570adc7454267856e099a154c2b7229d0a9e169814e84af095c0a7429385a2053a12ec2cf029d096e155814e84a30adc8b94227856e096a10bc699029d0856353814e84230adc35740df856e037a0fec6a1029d07ee16a814e819f033c0a740d381a6053a0f8c2a9029d07be356814e83bf10bc8fc41cf8ba617342ec80ad286245dc0e74007800e0aec15f8efa83b30c0c53f41d7950231fc1cb8cc083a7074c16482bb1edd074e7b882c31f55013e6fb83f5178100ae4bf802b009e0b020e8c56f0b0616041be41c593ea002c4e441c19cb610345e241b9881a395a00ec01d0ebe2d7c001814f081a1d7c6b5414da2fa07740bf859d0df2181c1cb842b0e0248dc88f936b054e16cc38f871d10ca05342b487110e26194423240dd912e037203ac89700e903ee44b80fa8167225c05941ab912e08520d4c89719a9066644b81f08323225c0ec418d912e1ef20c5c8971059061e44b91aa830b225c6ca4177912e39da0b5c8970e2905a644b8f068267225c8d240f5912e1c9a06bc8970dfd022e44b914a80ff225c8a6403d912e193200ec01d007a213c110805d002a135a01ec897003a08840b2803d109e11841c1800b0b2a2d8c03f92bf110e20c49b281870be901fe44b8165007a00740058015109e08845b1853311924864949857302d60e24196401d8b2a059401e875f00ba007400a808b00fe035c2ac817b14c1035e02e8165007a007400a81328117022c1bf8a408117102c2ac407f94c62004524401d82ca022c01e875f00ba000c0a78015003a01fc206838a80ff059400e807f06362c2a03fc165003a00f402e801510d201fc0c2401d80ba005401e845103be212441c88310bca00742ca86f90e221b348998251003a212441c88310b2a1be438886cd226648344b2817f1b9e394c641408b80ba000c0a78409002a03d4228403d9ae61d7c6b6875f00ba00f452e84db002a29c4564807f0d6a2af201ec003029e05a420680d7002a000c0a78b2117160e5c04584310079022e44b8221002a4f6c47585e32526085c0c380d517764ec428f808b175d035e02e80150006053c9a080d708122de206bc00b01ad05a600a8003029e05a4206821082d3178c9fe8839241a07ec02e801502f62e2c0d4922902960cb4a018baf0f2e0caa0b2c75f00ba05945788e4717723934952800b1b4605ec61b41658ebe05a40bb8e45176e002c0b2417782ee1d7c6ab417782d2000c0a7840900ba06040c581771629062e02e8003029e10240e28181802a25945c0807f1af1) (ReplayFast.packedGroup 6 0x13a400e8d68804b10ac01242fd810a01740138003062a0b5422f824285ab0c5445891a107a90aa69e383c11c0108361ea808483d70d1c042402385aa07ac01182a904190bae29b814309fd0b067758ebd0a763bca15fcb35002a129a157c7fd018e276a0f8c00303e202140a793c884d7053c8f5425ba00a0aec80642478576404a0e4c1c916d503ce34780f28487090c16482c5057641549de8fe4848741cc16182bf1fce4ef482b41ff835a003c6a641fb8582009a042c0850825036e0d4931e810b07fc06d8d11169e1d7404240db83f6036c5f341fb9a26090c0fd8d168487000c5a78751010907ee9c080151a0507462bd81d080f3173c03c41f5861e2d520f8c31508cd06ae11d8026830b17a41bc417b8e6a05ea0b7c3870005050602e931c823f1b2408f412182564d1a081c2af000503ce1588002810f10b4139405f84921b1401e40218a6e0c8a00bc7590352040c2d3805f024217cc96c850d0d9a1f4c10f8021002e001404380dd07da03cc1d28b2881bb00142278c2b074a2ce2043c005089e357447f91551e2e2c42010c0210486091ca6f80279fe207ea00bc2b51ace17b438c810300be0fa409087d3043e4b6436685f30b4e06a400b8027173e329c00292bf1d4e2e1a013c5a702da17cc3c685310352182c0c983ad05ee113401381ab02664a6412880dd00fd005e0b6800d002e021c44041218eb200145b18d5d0206017c0908141000a054c5ae41418e820014227841704d6217c0c283ad083104863a0830f0206001422792bf111a200c0a98891263a2834a548b3280bf040c3ac8741000a359c6ae812100be52bc1ff8b69024a2c34211839b095904962d3821f031e217c20b808080bf040c2d385f30c46359c1ff8103043e357402f8d67000a2c342119485111a200ca548b2482430fb46b3405f9ace040c002805f07fe2dd202fc5a7034200141ff81f5139e017c2868b0d0c462dc40c785c70102105c94e4103800a1d645b183e7195a359ca5281030282506409280050aa610ec09040f3889e03ca0a0c741028104960818d670b3e17cc002812516c104862cf85f3032249848fc878d016a05bc0b392d70ffe2d84591854f16ad040e6b381030e821d6409081030eb21d0400281f114b20e9441241f18206309c1d192bb1ab9040e002842116a200146b38b5d000a2d843a088710daa105c15a874123f2046c201841723f2001422781f1061e2c8c12d926123c64be476e81030c422d5c24f947e856b00145ac81a98ebe1d640d48d49032a1d7c5aa81a98eb200140d48b62851326cc7cc425b8186096c00283a684b72a841d48d4683b7538c5b140c988ae076c20883a901922e920edc45728d9021e8b08087099905063ac81408353100c10a417787aa1fb4378411f87b21fea08ec7b511b235840ed401b8eb2006a07ecd550a4e381a03ece190a4e383200dc0750de205f408d875f23ea006c2b785730b4e18849779355056a478c0d4401b8ea6046c3af801b00ea47d4378817d023a087c678817508b203f40bb807c81fb01d4378811b0ebe47d43a9801b023a05f410f817508b233c407e860b134201f42fb83d51f9a3b448289049076e0d8c08f858724263e0425188b880fb366437c807c823b046c3af801b00ea47d4378883d023a02bc9f18d8281fb160407e85c30a2104767f790a3023a42220d4c369295503f637b811b0ebe006c03a91f50de205f41238623043e33c40ba80fd134201f40bbc5f720a23f7c08e904881fb1d4c07e81a906d20edc82783d512b62daa07ec6f70c6218d4384807d07aa0d947e6407d96d6366c6cc895b11a24e5a03ac17d0c16091c29885f30b3e01f403a819b0b0e215c0d440758eb205f403a807d25de1f4c10f94110a2a03f4741401b8036275207ec5110a2a082c53b407580fa4bbc2cf85f302fa01d43d187d3043e1d7c298811b0c16091c1448515016a03f41028e83040e082c150817702d6096c53b82fd0fda4f4c19c91b901f6120c0238a0905d602347d08ae918150bae5958c93192a29ec3da8f728513167c2f982470f1a059c0b780fb0a29076e4218ade80fb167c2f9817d00ea1e8c3e9821f0ebe1d6408d82470b061604251849b094201f42ea86930a1e13945d892e924c20f3413a81db054222fc3c6803c83b7229c1b483b703b623745b541db85d60ef41448b2b0816327a03ec4a10946167c2f9817d0fa614c4305824700fa076c0f685db10ae022a144c2891f421a0c60542eb973a102c70641db856a1a44a1b851280fb091c007801f016a348203ac5f3048e137403e869f289e121437a80750d22022c477821482fb1d7c08d8b550eb2046c6a4817d032b103410a417d82361d7c0be8d4302361d7c5aa811b0ebe2fb42f9875302361d7c3ac83ef0b4e35246a5881107f2346c695840d03263cb4a4180dd82da13cc3c680dc82fb05f43af811b1a8d05f63af8759023635241f7875f0eb2046c3a98d4b0df21c645048bed032a2d540be81931971065638c86d50b1e14e469f8b5508160fe40ca81dd03fe34ac68d8f6517060bdc1d687a7110a052c33681db05d50fbe3af811b1a8e046c3af822f0eb22e4c11787d319e2282405a8f3f151e46eca2e8f3909120fbc36a87b91b060ff4378883f067e131a08bc41f022e3f4c08e9020822f045c7de4459957e38ca1f7ce0d1c32)) (q (ReplayFast.packedGroup 6 0x1a3c001804f0cba1cf4108404f8eb6000c04180d11d6206bc0278221044a060426c81b11cae002c5e341b1881a2f045da852904d106be068804f04421a3c04180030eb60844330865d03020af2027c75f009d05ee15787fd176d013e758875501a2117c34780d10106000c027875b042219740c0404f809e1a3c0bd419f9d220b14744417b8106000c0b880d104621d6c1088ffb0cba021c0dd815702f63c82027c68f01a2020c17d86610cba013c0c0c00313fe3fec385845f02e305c416582c9217905c680682c51fe9013e3ad80d10cba198431a805d0006117c04380f7033e05c40c093c9002a013a0cfc00f03590606330865d08be03dc04387550c6201740b8834705ee09bc13c817a81ef021c07b814511620212068c08300060344347875b0422198406a4101800610c416840d580ae000a068c00301060ae4001866104a20114041800302760b1a04cc2510005025e015832c8107466c001931f013204bc1ab8041073a0344230875b029e037c02e83710106007421a843123c246740f885730b06025c8f5941528be1312068d19b08b62a2c00e4099a336000c1ab80d10eb60f740a780d5263e02643c9801c81ab1a3c0f4803d00921974043409980061d6c98f80d106e21964003801d04422644230813904ce10c410780871daa0262068c50b0006466c22f899c804b0a24162802480ab330c1fb8c8a80530d2c7e68084804b070c7cc401d800619640138007004a1cf43af875500aa00a432083dd269613a42818501029a0404068801d01aa1514150834102f609e4038896081ab1d7c02a80250e7a00a49a5802700060f742818501029a04043aa84e9003a035485c94030aa215bc2b8867b02f6388c239815708be26220bdc2bf19822f640bd8cc6829b05b49eb410180aa00a401380250e7a000c1ee84fd289e14049a589a30eaa1d7c08081df046205320abc29d290d0536001838f242e11cc6598201242e13243e389f30a3e27ba080c02707ba18f431d80070cb21ccc1c491b080ab1d543af80250cba1cf40018007004e196437886ed04d61b0c36285032362015419587e908b60f6c1c4405589d2000c02e801d00aa00540d38b1d02ae2f2202ac1b9178100a600187550ebe009439e8007004e196402a80990dca06bc01484e9031600740804029800619640138007004a1cf43af8055013206bc02e87550cba1b3410891870bba00a40c081c1062a000c0cf89ad1786395c57e8c3d0df23d140a68df903be375a0cfd2cd081a2f020c0c4171c5a260a014c0250e7a1d7c3aa80030cb2009c003805501320c540d7865d042205941b88083230e151c2a1854b0bba01743668015136e067c2c38491030216540d880290e324b3439c841710fa38b44188a751da900a637c8595002a180c2ee84510c3200a42ac88351072502c9598107082e0fac60a41b18b2a005400189a30a3614942ee8755004a1cf430c8839036200a4206940b160a377c20b845b10cd06c65d791751775060600a8393030206c45e4817b1885060620b8e2d005237ba0b2c05d02ca06020d7c003263e1b9400183950315026632e9415268a46c40a740558006268c3af8025000e009c32c85c70bb2015419581af0a024f5c04c82310485026632e869700be500c3728345031602641c241af804e4c7c00140558006268c3aa875f004a197439e86cd004e19640d7821125b606fc0b281d90a4a146c05685d90bae171c00180df01060dfc00a804100aa15bc2888275107e32920ecc0250e7a000c32e821125b6009c05687550ebe037c0418371008207cc0ef8275107e08020dfc31500ba06040df8e571cb230ec2f687190e7221dc8f691e51baa077c5738df6837f02b42ec85d70b8e000c292851b01be0dfc02a856f0a2238da0c0ce491c86392c619818115d906be02e87550ebe009432e80030e7a009c274869701aa007402f810103161b9404282431bc6117c190410184e623dc4da88e702f626aa077c34d0109018e0138003065a53fc07740258006018c22f824300c6117c22d8027004a000c98f8503071e1d6c3aa875f07620eac90b8473057e08f410083db034e0ccc8264063804a009c001931f0d2e1a7c2808503072a42e43ad87550ebe001c32c898902020d341a3814b065610ac04583d103be118411881af037e14f44b0832d08fe018c1004101a63e021416a83d50a7a255c1c04087869a0832012c2fd004a0d3422f80270006021c2818501209a0cb4077c99f1c1d021e00190b90eb61d5417e8025069a0eac22f845b06961d7c01383dd029e020c1b8831304ea502c077904d0c9e19f4196827d1c1d009617e875f00ba000c00380270cb2021c22d83470eaa1d6c01283dd029e04049e4836f002a09e416f4101882e10bc1378976804b034434b802507a20f3c8d84087804e012417e808708c20ccc1ed846107561d7c00187550eb608f485c810109d200743df847d172e30740bd8df682030f6c0138375020203bc85f827d050614cc85d840d0551021e013804905fa1d7c02e8003000e1964097845f0256268c4c4808701ee1d543ad8d2106460f7404180df04e202b441f82bf03b200a416f41d98006502c0ef841d03ae0764264852512490c8e01382fd08be1d6c3aa805d068e000c4c4875f000e196427480d10d2e007401281df06460e4c20688088647) (ReplayFast.packedGroup 6 0x19c01e80558682079a01ec06700aa018c00e82ab1ff605c40ab803c80cf0aac00e80270d1e1cf432e8211033e398c2a6854b122e0c9a01ec2ab003a009c347873d0cba08440d486cd0296015401e81df0016214c599406385560074013868f0cba1cf410881a90852015a02ac2ab003a009c3478055011e50ec15840558556007421b8026807b08d402b401d8e7a0aac2858659000e019c01e865d042206a49a5895106760d042a280710bb2015406b87030ec24c2c031801c80ab197439e806704220aac1c7810300a9035e0b3816d0c82001c32c82a1031a02ac06b87b32776066c00e80f281af2624003867b0b06074408e899d003a117410c40718c821cf432e80670422140c02482ab236202c419581430206303402ac4a50c8218f40d4873d0cba25443b0854501ae161c038805480cf1cf432e86430d161a5c1a1854b0dd900f628582ab007a09cc1ca83410206039a01ec73d0cba084428184fd0556142c0038659009200f436186c101620cac2ed8143181a040c0808341084e1df403381bd036601bc09c4103803a088402941018e7a142c15589890cba084427e80070a06196401e86c30bb602c40d487610e56040421e826f071a09e4056410182f2045413782790185039e122827901cd03ce11a899c81730c2c39180b881df22c40f540d9860a266a06ac45f00a5031e14a822c817305942f38ba6815b327c2068b2a81330d4c7d34097812e02647e240a9812e0d4404cd111096a445204bc0971f8612dc8894097896607e2041c0830371018e21883da80a7018c285805280c7000c029805ba3362672029c00300a6008e01182c9058641ca029c00300ba180402d802b00ae1984027868f02de031c03187550ebe014c2e2924b0bf24fd420b80f302060cb405a81170546125c27181a702a628ea029c50500a60262031c0030e7e0e2a02ece8505923b6a02dc003080e015a02ad473031500ae010919b00290086001801526520082011cfe505763f9a010c023002a0cdc001804f00420154196802b035a013c007840080ab17e44474023809e00540018021044e4b541698303012e07fc001402185561b1419c873d0de60c0c17040158006008c00a8027033e398c347873d009e197402f875512a2047c2fc8326802b008c3628003002a1cf402a84610152142c00e8439086246740ec802080ab1cf419a9416802b013c01186c500061cf4281805b0d76196400e80070442036418980152362461c3aa930a802b005435d801d0442000c22f89890e7a02b41e182250006048c0ab805480b7000c02e805b03da007202ec5010a06008c32e873d08be117412480031c5a017c3af82ef12a24d2c0d1814d082a0cec17b805d280600744c489a3217208841e48157038a075c00585231661017635d83d92361008e027800300c614c42fc802308ba017430882210172009c280904d00920cac8ff82cf0bb24b4a05cc02300ba117402780630bf2000c02d80b923fe15cc118405d80c6007402e80b98006016c02785f90a62140427d8e630bb60f64063405d803a000c10e8063009e17e48ff856d000600743478531064d008e02780630bf214c402e80030046007434780d523fe02e42b6846103020f3436482b281ab140402b40b98bf2155c0a283332312015a011c04f0bf2000c05c8101004502e602785f9004e41348d083331319018e02e875f000602e406a806308c20b54285801d131210d40e7823d060253fc1a64063809e035428084fd0a0602e4196805d0006018c00e86bb07b2016c1e580210bb653fc160406388b6013c06a850109fa140c05c805d00064fb4031805b0d760f6415640d581aa02e602e875f08be03bc28580b9069a23840b181468173000c0b8832d02ea0f5411e801516e62adc0aa80b9040508f62ff81a7080908c618d821881df117c02e8003003a009c11082d501b253fc07741cf886210d4186418188c20f34081830c80bb1d7c027805d0a0617e406a845f0302051c0dd83d5069a0bd20a3c003028e05c202ec00300ba009c0e7821d87b20bb20e7c05d004e1a3c0018e63033e0c9a0a3c0031ff606040ab847e80bb142c027805d0006196400e8007230e39f475191b10e7610aa02ec05d0006171c2eb814700b60074013821d039e0ebc1d8825280b717642e685d30b8e0f5c159402f805e016a116cfc11d663e6a107c00318a10836527800b15b908066a281fb80162d520f9c28d22f107c600b89dc83bf326c0028b3483b31a2c39941bf8a82208c947417b82f606fa0e1c04518c507062d3829e83630c841a28084835f31942df419f833e0b241658efa81d73b0c00280ea82cb0fcc2058b8c829f0f8418940d18532467a063c2d10005020e16182d8809f031c0018083009e07ea063c0d10106013c0d7875b0006053c013866104221a2c063822d04420c540b2802700060b2416190f109da4ca44d241658eaa0592063c45d018d05ee16489a4818f000c0bd80270ebe031c00a845f03620fdc51040c786ba2ecc06389d6837f269415d90068373091c80441b180060f6ca058c6b1a1e0cdc7ad832d0cce00aa0d7c0d108be06c400181af0eb609441ee8311009e020c001825b001a09c40df81b9057640020dcc00304b606e414281d2837306e400141bf9ede3ffc14281b9862e2c8a0d8c661035f013c0418026809f))) (q (q (ReplayFast.packedGroup 6 0x436c08c865b03e500960d4800f1e72004c00f87590422198432f831b0049007e07e868f042e009c041879103a612d40bd40138eb2003c79c81a91106004c285802500962ad434683750a25004e01f85110b86003c3ac82a7003e004c05582930352017c0c380490c4604ac090832529be204c8f5802901fe175c2ea8207041601e40a7404980061d4c0078759054e007c02f8187007e14442ea801301560a4c79c8883017a03f40d4859f0b4e26bc8f5806d00a2012488c88af11c2308c2348e6d00aa025a028c0030b3e169c4d780650c42050c79c834d0706014401e8c23013a36745f640518c42169c2cf875901fa1d4c0d4805080cb1d64042817502ee3f341b083b880bf00fc28885d70b9e170c00782a7003e004c14981fd00be018e31084730185017e00180ab0eb206a430586230256048419294df00be161c103822f036e064c0d8828b28a2021a02fc0030c7a1e0c363807f017100fe00782a70aea16042c1856f007d01460288005002e019c5df880d123a3f22028c14319e219240a0403f8c16030c039883e803f0914021401380060a9c0078f390eb21d4c28a85131726128c25085c30baa175c2728013048a18ac41f890d12460fb448840138006061c2c08583054e0a4c0fe821711061d6407e81a90026034c0b48229003e00fc3fc8209011202e201fc03f0f620c1c1dc403f8de20d0402f8148803f000c0a180f70186022434180c7052203247dc40138006061c2c1856f054e0a4c0fe80bd0eb206a401e94df2232004c1178219003e06c4145917f010d007e20b8383007e01fc01486cd003e0144021c83f0185007e00181430eb206a400f82a5104a005c03d80e1171500fe0018383082e050c3ac81a901b20d7c00f82a527b6005c6ad8e3f15f22efa00fc003000a182401f835900c6166c3ea40138006160c2b7875903aa004c0f380b90bfa0ed2009c56f0b02070403580c2801f06a40078041003e010ca11832500263482021c0db003f04a40978b92801f003c021804503fa007c0d4806501d233fc049930709461452074c1a90be6167c0748579114d03a62cf85f3091a3d02032c043008a093c00782cd035201943e985f3038e06d40dd896723860b5c99c8d0f0bae139420d406580860114127800f03fa007c0d48cff012a019407440438006093c00781fd059a007c01e87530352182c013811b027a1f4c5c98cff00ca456446291e3022e07b400d81570b4e063ca64821307d2170420b80fb078e0a940218fd70185055e07e832f25ce33c414583831b4a050209ec027049e003c0fe8217003e188430f813d0086011c89f91750036095414541418006386c0c28e1880a7000c07e852700a62b640708dc0827b04f40328657040a4564115816b0baa265c00d413d9e82145428984a31762024c8a1817c801f093c096800f1fe104b63308310803f007c3308753025a005c6b2412d8006050c02287590c1604f40a0809d025a18847a085150b0215d44af413d8006050c6118753035230b437c80c3027a1f4c1de812d1e8104f6001881f184a17b40a18cff112204f40ac949101f9007e0018c23004e046c0a1801f025a2d2200fc003004e050c08d8759184601dc3a981371e8212e428a86210452187c07e84910b32058c89f80c31db233c413c86830a5a007c1c186070df206140ab876882c714542ba85810c16257a0abc81f02fe2b8200fc00302ae30b2007c68f05620c6c007801f1a41055e0018e3f17522b8c0bf92a282a7054c2e385d30b9a1764280869726520c9c0134153a65214040a98e63033e13fa0a9d3290a02009c0d480bf05a105360018d4080af142c02b408f811e03f2012c025028f132407e4145800610ca0a1cd5d022d048e0f6843b23ed047e1df80d5000a076a08ec00322be11141cb820c82071d3408e800502062d8a08ec75301a9045e0018d468207040c08ac0030ea624da082c0031c2e34aa081c103000607ea081d4a5087e24ac99e8703000600141ff81c908061f5c17f81868203000c4b940fd95ea000c69e40f3811a030a077c0030471039e0018c5081bb17cca6440c38006030a06bd08912f640c206ac003040102fe001872d0e521d82012c9a3217212dc01240ad80061d82044c05f00fd01f6001810480e3000c68d406b8a6a18f4132883e80cf1d4c00282b5002e314a029c00300fa302c36a80fc809f1034015c0031a9100760018936802b2d54001c0530ebe019c0278015003a00ac53b924b00064ca4282401d802a11dc3af8067005601aa00ac015000603540d8801d01dd01ae02983da80cf1d6c342875b0111014e22e805280c706fc67181e11b690156438844680a30d9c1b781b0807b1d7c3a98a09000a07c2010c331017d007632e82ab003a093c0138e63033e1a3c39e8211007a019c031816f00420f4c378834108c2254437680550116066436082e300a20bac3e8916102e601ac8b54021803a00f4031802100a61174925406385560074168802680ab05bc282403d85560074013868f0cba1cf4108819f1cc600f425482e3122e035c155801d0e7a01540b88ffb00c6055c056840301b900f6155801d004e1a3c39e865d0422067c731803d05c6245c03880d78a960c9a038c03d003a0aac7fd805502e2018c0ab8b2d000a324a031c2ab003a009c031831b035a04dc0dd943a807b) (ReplayFast.packedGroup 6 0x1a422a81cd008a11dc74180b98122027202ad09f20ba0a3c840403f86da0d841b3836b0b963b9c01f88930ba63b7c1ef8054807f00fc770805587820412023c04700a902de2ce8831241a4d9457287a0816301ac28a40af83ee4062056c00307f5016608580588123042c048403d821600f2055c10b01dd02a609d8100813b04dc080409782720402047c08f020102561118100811703e40804087819e040202dc21b0201008e02d80228107005c056401f8016007a02cc4a901290156254848880a3133407e4033890203f2016c02d000a231a014c27b0051009e01980051195007e00f800500e20044013808502864e0435a800f009f1d340314027800a0044019802d003e01c41df802700c61e94009804f0285009e002801103ba007c03881890e6a0514013814329b2385441a8839020e20c494f8417267a038c2c080c315e603f47a08f4f00a9013e309879b107248344188835247a2b340c485e523de01440a8810101ca0162013c01f000a01c400880c30c260014009879b1072483448a810100a2050a00fc08300c6050ca6c8839241a01d43098005004e007c027801300a205fc0808ebf0185013e03a8083009e018c0ee85e5000a24a41d6800f01e2105c33840278c26001418a802681071d34040c613008101d6002801080bb169c3ac81430102018a026c75900c5012e00181ee804f009c020c0070159009e3a6808500c6102c00a4007859a000e00386610622000c003c6a30e7e012c01340038d46001c0808759009a0444001866704c603bc18d802280070404264804105b60b240018074809b1a8c025d31f000f001c025812f00ba220c280864f009a197c2bf815d0af612741ab85a10e7e021c1be405d800e012c09780410576132407e805d0106022c259850b21f5022e28590f8810704bc15d823680bb04bc15d84c901fa017425884b70a163eb202ec12f0a163eba020c4c901fa010402e808b1f6d017625884b71f690106264804101f9012e025873f004d012e02586610139012e33083110096265407e81d3096e025c0a987908083441c0208fb88097020c0968436808312cc88240078d460174025804101be07a48cd873f000d012e02e80a90d46264402e80df0096267202ec73f0c02008c02e838a812f132404b80fc815302bc0d6409d8386094204bc09700ea0b0c7d74097a03a0b0c87d4075a0323ddc80e84c900e9018e0318b62812708a4080408d8b5203f2027c005009d022e88184b5220d02265ad80050299021e2e2868b01ea0fd203fc1310226040203dc6830285001e32c80070e7602c203cc155056d01d625a80fc804f009c731819f071501ae24d80fc80cf169407e402f86b619440174043808a3b64194863100860982032cde10035000e00181ae80c7000c339405f8006158202ac00301d5014e00181f480a3000c0f24049800617c2021c003099500fe001857c807b000c11a403380062522016c003128900a60018946804b000c119401f8006341a00dc0031a7d00660018d448027000c550401180062fb2007c0031a9500360d4800f1e72004c00f8759004a173c2ea85d709ca006c330821104ba003400c80030cee128428a8759047e004405c83e306de0f82008c0030ea63ce407e81a90f22145411f814301861a0c036824f0eb2182c12b80290022065c75c82f906f6161c23484490c42308c01e84250192235a00cc00309423ce407e81a90f221d4c33d87070186131ca1983b507760cc41d983e30059003600d81a9001e3ce4009801f0eb21984108825d004a13942eb85d5049e061c00c8f3901fa06a43c881430eb21d4c1de80c30d06131c0088033001a095c01f80488067000c1308e251a4203ec97a8763005b110c02a80a88023000ca19801104c2389419892b51dfe049a00cc02d04ae00a400c827501da4bd2016c003017201fc18283091aee00a6606806d1a41006e01284e50352003c79c8013003e1d6401382b103fa010c014801b027604d41148033269600b2019c1a90ff2121c0324029801e010c01285c30c16173c00980270baa02dc01484a10a2a08fc25085150baa173c3a9812305ee05f453b813b0c42000c250820b08961c1c24583730cf500a601285c30c16173c00980270baa02dc27281a9001e3ce400f82b102861d64031802d026a00f403a810d090e00a42e18623005a000c013811b02863ce407e81a9026a145401e817d0946087c9308cf100a609d4237808d192900960018013049e1d640078f3901fa1d4c0d4860b289e1444289856f0b0616042ba802503fa061c01985d90d861b2404587f9090e02e41f8800304ae030c028833d029203ec02a8449015100cea278013049e144c01281870a22128c2ba85810b0615bc0a18759001e3ce407e87530352182c019825d007e0ef4061868300920144198833f0d95014603984c68093000c0618143010a02e43788f0d073e17f41da910e807f000c3ac8005002e38fc1ff83ed010a2e6c12b82ff08d100ce289944f001e00b601980c28053009c08d8f3901fa00a40164033a33220fa016c02d1f963dd47da8fc91f3a1a0c340825e8053009c08d8f3901fa00cc014803f0d061a0425b91032032435c08c9178807f3ce407e8027023600cc014850720364364882911702320a3417391790f9a189431386b6805312cc25a9107203a)) (q (ReplayFast.packedGroup 6 0x41201ac72d020900ce0f6810480630bdc082402b874a030a001c2150006018c201800480530304082401f887e041200dc7d702090066018806280030004029401580022d42009c001148d00460008b64801f00045ae400d80022c2a005c0bf07bd001600a8001800a0004042840b0099001600081a9000200340058029000a006c260808880170014005801b00021d4c00780010026050c00f86f9002211b451587ed0d9a052c06183a9260200a2008c143003e00ac00081430eb2018c01b8743003e00cc26985ef0032001401a87a9102e13bc2848010806b00040098143006a007a01bc0010026050c00f8887006b02dc0144011a5a20042007c005001d007e000801f012600d2009c0010ea6000400f80930c120014009801900220774005801b0286026c019800f009a14b492387190c0900ce044800d000100a600c8074803f006400080050fa6002c04d8011003616e40148063003e01dc0008005001a02240a186d500f2004c04780c300f6163200fc0050032002c00d802900c600043e985b9028602a405e840d010e003404480970a320424033806f00a1006600f8019006e00043ac814300c600140388033270e004a01bc001012a1f4c00285b8806b0014009401f8002007c10f80dd000a16e40a18033800200143ac80630ea60fe400781250209007e00081a9001a00640028143003e00cc8e18a2b029611b4009801b00e2022428e8376806700040d487590092006436680010be6167c0d4800d000a004c00d80710112060c28e80c509a60e5c37d8b9124a2205c64e401f8286006400080050c12004c0388183072e3a040264019806a050c00f80050026000400c85b902aa0fe49238105104e0f948f18773012a06941074019806a050c00080330dd60062019c005000217cc2cf801f002600cc2a780c28067000451580330033064400c4035809a0002015c3a9018500a63ac8000803f066c00080050b4e087c22083ad250616e4014800f0166105c02e401987f20412000c0050002006c005c04b000a06540154001801600140098019000214a4292851b011e0234044806b00a1002600380628003030c0008077000a00642f280d50c3620dc8a0800b0026007c2dc858b0012023401a853f08da051a01ac005003e16e42c585e50c3620e441880110296056c042829f00e23b1c007874d022e2b5401540098bca186c41b8815258a11bc2474001800a0354000803d0011000600280190bca035430d8837228200440ee800b0026008c00f85b90b1600d47dd80011cf60d447cf8e79063202142c883ad039601c49dd809926e500d6002801901aa002c009801f0b72008c274808f00fa011c962846f015d007e00f810500be0fe43d280628017068400e800b004a008a018c3ed07f20052011c00901850086a4a8104801300d4010803120a6008c0108473006a00c4829800911d2008401a803120a600ec0514031850609dc8304023804211cc0048023052600ec4748055006e00c405a823f233229dc8f186790a22029a01bc03b004211cc03b803500120e0c02a845300624fcc53b87e71db2525433c8053007e145c2c481cd011200440098f03013900c608283c100e5008e02b802180120084018919b0cc200dc011831d062201fa01bc25d01460d9c04f80b900d900c60108035001200dc44f8043008a466c330823b28660c4418a84f104ba01641418fed20f6424405083c5006101668348fe320ca1af409f80a103ee0f1417987db23521e043f280cb05ba103a010c03500120cc40108161006d010e8388283214d00de01b829b069100de83782811f2100d60049087006e2bec833827d20ae227c8448045132a008c839919b0cc208ec7f39433062a0cc4050903120fa4fdc09f803503ee228c3ed87810ede03340af84e90a720cbc06b4037a10e002401d907d00860d3c1b3836b014642041e081052252265482b949500ae0c641e082931fce014c01b81f708c6021481887af068246a4126908880871f9c11f8473233601fa01dc00906c200843f384728013384c02c803b210e41fc14e8f87008a010c8cd866104763f9c188831504ba1f9c83980a1008a0d3c03487cf1d1e41f49fb903100121dec0654069a0fe37d40a1403b80b2384c8cd803b08ae0a6414b8fed1f220b24021825d20f6028485280a522de1f34172403b9c26016484c819d0086466c7f482c904ba41dc05090992136029401d916f0e82001c3e6808305c9016602c827f21320a0c8354059a10e0a1c83f40439c2601a4022809100b2023405d80c705ba0a9c2008043002a006c0628e84818f384c0228069012201640468edb00871f9c0c9804281770c441d0802281730914153807f00d201140d584690266175405d8c0d07d202e2036c23f00da041406383c5203d031e036810527ee0414472828f020a031c1e2919b20a9031e06480c71fc903261e28104818f043c04e40a38f7e0f6c082406d80e641d483e81050f7e01b481180230146424c84887c3007645bc3a087cd0b0a03441b3908a80db01b4136909106ce422c22b829901cd01ce039824b1d0501ce082907d018e424403980c3211a0a64474908a818f030c83e8f8900fe0a34519905880e7030c1e0907d0532422c20b87bf077e1f641e0907d1dc23b7c20b87bf077e0db41b580c300e60a6c1478f8920b2) (q (ReplayFast.packedGroup 4 0x12ac0038001009237cc4208803106a47b491e85e10a52165400a8027005a10844858355295201843a4871f0e3a202a004c6d7001100362ca800326ca0042003c011000700143a6806307ce1d4c00e800300ca00643a680630286001c006801f0026063c0218035006600fca23801b000a000429484030b2a530c41c8831002a1bec1c89477152a1b340078045038e0cc407940198e9a001c00c802880271d4c0038001015600a4006c04f0e6a1d4c08f8007800a050c00087530e9a018c01e8d9e8003008c002801300b6001c000800d0286011c86a8008801b0044003c01300b6011c0a18007001a078c01080148027011c3098013004a040c0084013808e184c0128143006e047401786f90092149431c83991072483441a923d0df2004c00a91d50306108418f8d96806f000c0178007008e184c012803701c6022c0328399106a206c4268088805f001c0238613005e0084020402f800601940238143009a012c2ca85e10a364a6c41a8839247a20c490680470c26009408e80070026004400a801b0df6060c8f78a31224e1afc174802e809b011c3a08080809702240238613004a022c058404980060192023c005002f007400b81150021001e00380188017002c082404584b20412021d2e9020900fe755810480773a540824037a4c2) (ReplayFast.packedGroup 3 0x28017028600ac000800310de47f46f9804880071654001800d09561c44389865100161af412080010092004429485e11be620d48f680ad000e002400a80270842242c75393c10e3e1024335934c801b002c12085950002000c1a78049002214a42f08df3106e210440a8803001a1af400386f90012009c38982f10ca21f6c3ee80c3100e1a0c33f94a90ee20c3c26a801309de13d401c84788017003400086130006003c0248df31082200c0088009010a00c406194a9082e0c3c019800a80271b5436d806300760212008c001009214a40018e3b0021003e0068595000612ac38986510006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32426 : (runProg 6 (evenMask 217) (s32426,get4 s32426 0) p32426).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H3 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2193 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4289 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4291 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 28] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 30] [40] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 54] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 54] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6545 := (m.poolC false [27, 39] [40] 0 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  intro h16 h23 h30 h64 h78 h84 h87 h118 h120 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u56 := (R u120 Z2840 120)
  have u119 := (R u128 (R u120 (R u118 Z2868 118) 120) 128)
  have u116 := (R u128 (R u120 (R u118 Z2877 118) 120) 128)
  have u104 := (R u128 (R u120 (R u118 Z2880 118) 120) 128)
  have u88 := (R u128 (R u120 (R u118 Z2881 118) 120) 128)
  have good : Claims4 f s32426 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3618,(R Z6947 u88 88),(R u1 Z3 1)⟩,⟨(R Z748 u16 16),Z4812,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u30 Z1533 30),Z5238,(R u30 Z1533 30),(R u30 Z1533 30)⟩,⟨Z2382,Z5752,Z2382,Z2382⟩⟩,⟨⟨Z162,Z3880,(R (R Z7335 u16 16) u88 88),Z162⟩,⟨Z995,(R Z4947 u84 84),Z995,Z995⟩,⟨Z1771,(R (R Z5360 u84 84) u124 124),Z1771,Z1771⟩,⟨Z2642,Z6032,Z2642,Z2642⟩⟩,⟨⟨Z348,(R (R (R Z4260 u23 23) u84 84) u87 87),(R (R Z7647 u88 88) u116 116),Z348⟩,⟨Z1290,(R Z5054 u124 124),Z1290,Z1290⟩,⟨(R u118 Z1988 118),Z5508,(R u118 Z1988 118),(R u118 Z1988 118)⟩,⟨(R u107 Z3041 107),Z6320,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u43 Z521 43),Z4546,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1412,(R Z5130 u78 78),Z1412,Z1412⟩,⟨(R u107 Z2238 107),Z5597,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3378,Z6762,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3708,(R (R Z7056 u16 16) u88 88),(R u65 Z29 65)⟩,⟨Z811,Z4851,Z811,Z811⟩,⟨Z1579,Z5267,Z1579,Z1579⟩,⟨(R u128 Z2480 128),Z5772,(R u128 Z2480 128),(R u128 Z2480 128)⟩⟩,⟨⟨(R u1 Z200 1),Z4020,(R (R Z7377 u16 16) u104 104),(R u1 Z200 1)⟩,⟨(R Z1064 u23 23),(R (R Z4969 u23 23) u87 87),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨(R u107 Z1827 107),(R Z5381 u84 84),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u120 (R u118 Z2773 118) 120),(R Z6084 u116 116),(R u120 (R u118 Z2773 118) 120),(R u120 (R u118 Z2773 118) 120)⟩⟩,⟨⟨(R Z374 u16 16),(R Z4294 u84 84),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u30 Z1318 30),(R Z5072 u78 78),(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨Z2056,(R (R Z5526 u23 23) u87 87),Z2056,Z2056⟩,⟨(R u45 Z3121 45),Z6412,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z565,Z4624,Z565,Z565⟩,⟨Z1429,(R Z5151 u78 78),Z1429,Z1429⟩,⟨(R u107 Z2270 107),Z5624,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3452,(R Z6788 u116 116),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3764,Z7200,(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4904 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1617,(R Z5310 u124 124),Z1617,Z1617⟩,⟨(R u113 Z2514 113),Z5818,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z258,(R (R Z4126 u78 78) u84 84),(R Z7427 u88 88),Z258⟩,⟨Z1101,Z4994,Z1101,Z1101⟩,⟨Z1863,(R (R Z5409 u84 84) u124 124),Z1863,Z1863⟩,⟨(R u113 Z2921 113),Z6182,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4379 u23 23) u87 87),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1349,(R Z5090 u78 78),Z1349,Z1349⟩,⟨Z2178,(R (R Z5544 u23 23) u87 87),Z2178,Z2178⟩,⟨Z3211,(R Z6466 u88 88),Z3211,Z3211⟩⟩,⟨⟨Z605,Z4739,Z605,Z605⟩,⟨(R u30 Z1467 30),(R (R Z5184 u78 78) u124 124),(R u30 Z1467 30),(R u30 Z1467 30)⟩,⟨(R u109 Z2314 109),Z5664,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3517,(R Z6843 u116 116),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3848,(R (R Z7302 u16 16) u116 116),(R u1 Z102 1)⟩,⟨(R Z933 u84 84),(R (R Z4923 u23 23) u87 87),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R (R Z1672 u88 88) u94 94),(R (R (R Z5339 u23 23) u84 84) u87 87),(R (R Z1672 u88 88) u94 94),(R (R Z1672 u88 88) u94 94)⟩,⟨(R u118 (R u113 Z2555 113) 118),Z5956,(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩⟩,⟨⟨(R Z299 u78 78),(R Z4168 u78 78),(R (R Z7506 u88 88) u104 104),(R Z299 u78 78)⟩,⟨(R (R Z1223 u23 23) u56 56),Z5019,(R (R Z1223 u23 23) u56 56),(R (R Z1223 u23 23) u56 56)⟩,⟨(R u109 Z1925 109),Z5442,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2978,(R Z6252 u16 16),Z2978,Z2978⟩⟩,⟨⟨Z485,(R (R Z4416 u23 23) u87 87),Z485,Z485⟩,⟨Z1388,(R (R (R (R Z5112 u23 23) u78 78) u87 87) u124 124),Z1388,Z1388⟩,⟨(R u43 Z2218 43),(R (R Z5572 u23 23) u87 87),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u128 (R Z3313 u124 124) 128),(R Z6612 u116 116),(R u128 (R Z3313 u124 124) 128),(R u128 (R Z3313 u124 124) 128)⟩⟩,⟨⟨(R u45 Z628 45),Z4772,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R Z1516 u94 94),Z5210,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u45 Z2331 45),Z5708,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3575,(R Z6917 u16 16),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3649,(R Z6966 u116 116),(R u1 Z12 1)⟩,⟨Z756,(R (R Z4816 u23 23) u87 87),Z756,Z756⟩,⟨(R u30 Z1537 30),Z5246,(R u30 Z1537 30),(R u30 Z1537 30)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z5756,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z178,Z3884,(R (R Z7341 u16 16) u88 88),Z178⟩,⟨Z999,(R (R Z4952 u23 23) u87 87),Z999,Z999⟩,⟨Z1779,(R Z5367 u84 84),Z1779,Z1779⟩,⟨(R u49 Z2694 49),Z6042,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z352 u87 87),(R Z4264 u84 84),Z7695,(R Z352 u87 87)⟩,⟨Z1299,(R Z5058 u78 78),Z1299,Z1299⟩,⟨Z2006,(R (R Z5512 u23 23) u87 87),Z2006,Z2006⟩,⟨(R Z3047 u124 124),Z6344,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u43 Z531 43),Z4560,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1416,(R Z5136 u78 78),Z1416,Z1416⟩,⟨Z2242,(R Z5605 u124 124),Z2242,Z2242⟩,⟨Z3397,(R Z6768 u16 16),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3716,(R (R Z7112 u88 88) u104 104),(R u65 Z34 65)⟩,⟨Z821,Z4861,Z821,Z821⟩,⟨Z1588,(R Z5274 u124 124),Z1588,Z1588⟩,⟨(R u49 Z2492 49),Z5777,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z218,(R (R Z4068 u23 23) u87 87),Z7398,Z218⟩,⟨Z1076,(R (R Z4974 u23 23) u87 87),Z1076,Z1076⟩,⟨Z1837,(R Z5385 u84 84),Z1837,Z1837⟩,⟨(R u118 Z2777 118),Z6112,(R u118 Z2777 118),(R u118 Z2777 118)⟩⟩,⟨⟨Z380,Z4366,Z380,Z380⟩,⟨(R u30 Z1324 30),(R (R Z5077 u78 78) u84 84),(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨Z2064,(R (R Z5531 u23 23) u87 87),Z2064,Z2064⟩,⟨(R u109 Z3141 109),Z6424,(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨(R Z588 u16 16),Z4692,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1433,(R Z5156 u78 78),Z1433,Z1433⟩,⟨(R u107 Z2277 107),(R Z5644 u124 124),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3463,(R Z6801 u116 116),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3773,(R Z7236 u88 88),(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4908 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1622 u87 87),(R (R Z5324 u84 84) u124 124),(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨(R u113 Z2518 113),(R Z5835 u124 124),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z267,(R (R (R Z4134 u23 23) u78 78) u87 87),(R Z7432 u88 88),Z267⟩,⟨(R u30 Z1109 30),Z5001,(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨(R (R Z1886 u104 104) u116 116),(R Z5417 u84 84),(R (R Z1886 u104 104) u116 116),(R (R Z1886 u104 104) u116 116)⟩,⟨(R u113 Z2937 113),Z6204,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z455,(R (R Z4383 u23 23) u87 87),Z455,Z455⟩,⟨(R Z1356 u94 94),(R Z5097 u78 78),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2199,(R (R Z5549 u23 23) u87 87),Z2199,Z2199⟩,⟨(R Z3236 u64 64),(R (R Z6484 u88 88) u119 119),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z609,(R (R Z4752 u78 78) u84 84),Z609,Z609⟩,⟨(R u30 Z1473 30),(R (R Z5191 u78 78) u124 124),(R u30 Z1473 30),(R u30 Z1473 30)⟩,⟨(R u109 Z2319 109),(R Z5669 u124 124),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3524,(R Z6863 u104 104),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3860,(R Z7309 u16 16),(R u65 Z117 65)⟩,⟨(R Z959 u23 23),Z4929,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5343 u84 84),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2575,Z5978,Z2575,Z2575⟩⟩,⟨⟨Z305,(R Z4184 u78 78),(R Z7526 u116 116),Z305⟩,⟨Z1254,Z5027,Z1254,Z1254⟩,⟨Z1943,Z5453,Z1943,Z1943⟩,⟨Z2991,(R Z6264 u16 16),Z2991,Z2991⟩⟩,⟨⟨Z499,Z4468,Z499,Z499⟩,⟨Z1393,(R Z5116 u78 78),Z1393,Z1393⟩,⟨(R u43 Z2225 43),(R (R (R Z5578 u23 23) u87 87) u124 124),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3323,(R Z6684 u116 116),Z3323,Z3323⟩⟩,⟨⟨(R u109 Z657 109),Z4782,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u30 Z1521 30),(R (R Z5223 u23 23) u87 87),(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨(R u45 Z2335 45),(R Z5714 u124 124),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3601,(R Z6922 u16 16),Z3601,Z3601⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3656,(R (R Z6976 u88 88) u104 104),(R u65 Z21 65)⟩,⟨Z772,(R (R (R Z4823 u23 23) u87 87) u124 124),Z772,Z772⟩,⟨(R u30 Z1541 30),Z5253,(R u30 Z1541 30),(R u30 Z1541 30)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z5761,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R Z188 u84 84),(R Z3980 u78 78),(R (R Z7348 u16 16) u116 116),(R Z188 u84 84)⟩,⟨Z1003,Z4960,Z1003,Z1003⟩,⟨Z1784,(R Z5372 u84 84),Z1784,Z1784⟩,⟨(R u113 Z2725 113),(R Z6054 u88 88),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z357,(R Z4274 u84 84),(R Z7797 u104 104),Z357⟩,⟨Z1305,(R Z5062 u78 78),Z1305,Z1305⟩,⟨(R (R Z2043 u104 104) u119 119),(R (R Z5516 u23 23) u87 87),(R (R Z2043 u104 104) u119 119),(R (R Z2043 u104 104) u119 119)⟩,⟨(R Z3075 u64 64),Z6376,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u107 Z547 107),Z4568,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1420,(R Z5140 u78 78),Z1420,Z1420⟩,⟨(R u43 Z2246 43),Z5609,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3418,(R (R Z6774 u16 16) u116 116),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3735,(R (R Z7176 u16 16) u88 88),(R u1 Z38 1)⟩,⟨(R Z825 u78 78),Z4868,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1601,Z5284,Z1601,Z1601⟩,⟨(R u113 Z2506 113),(R Z5787 u124 124),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4092,(R Z7406 u116 116),(R u65 Z227 65)⟩,⟨(R Z1091 u87 87),Z4979,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1849,(R Z5391 u84 84),Z1849,Z1849⟩,⟨Z2801,Z6132,Z2801,Z2801⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z4371 u23 23) u87 87),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1335,(R (R Z5081 u78 78) u84 84),Z1335,Z1335⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z5535 u23 23) u87 87),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u109 Z3151 109),(R Z6432 u116 116),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z593,Z4706,Z593,Z593⟩,⟨Z1451,(R Z5166 u78 78),Z1451,Z1451⟩,⟨(R u45 Z2301 45),(R Z5651 u124 124),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3489,(R Z6813 u116 116),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3800,(R Z7281 u104 104),(R u65 Z70 65)⟩,⟨Z906,(R Z4912 u78 78),Z906,Z906⟩,⟨(R u30 Z1626 30),(R (R (R Z5330 u23 23) u84 84) u87 87),(R u30 Z1626 30),(R u30 Z1626 30)⟩,⟨(R u49 Z2524 49),Z5855,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z277,(R Z4140 u78 78),(R Z7447 u104 104),Z277⟩,⟨(R u118 Z1131 118),Z5007,(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨Z1890,(R (R Z5421 u23 23) u87 87),Z1890,Z1890⟩,⟨Z2949,Z6226,Z2949,Z2949⟩⟩,⟨⟨Z470,(R (R Z4396 u23 23) u87 87),Z470,Z470⟩,⟨Z1362,(R (R (R Z5103 u23 23) u78 78) u87 87),Z1362,Z1362⟩,⟨Z2203,(R (R Z5557 u23 23) u87 87),Z2203,Z2203⟩,⟨(R u128 Z3294 128),(R Z6516 u116 116),(R u128 Z3294 128),(R u128 Z3294 128)⟩⟩,⟨⟨Z613,(R Z4756 u78 78),Z613,Z613⟩,⟨Z1505,(R Z5196 u84 84),Z1505,Z1505⟩,⟨(R u109 Z2323 109),Z5679,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3547,(R Z6872 u104 104),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3864,(R Z7318 u16 16),(R u65 Z128 65)⟩,⟨(R (R Z985 u84 84) u87 87),Z4936,(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z1745,(R (R Z5349 u84 84) u124 124),Z1745,Z1745⟩,⟨(R u49 Z2587 49),Z5992,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z328,Z4195,(R (R Z7572 u88 88) u104 104),Z328⟩,⟨Z1276,Z5035,Z1276,Z1276⟩,⟨Z1965,Z5480,Z1965,Z1965⟩,⟨(R Z2995 u124 124),(R (R Z6284 u16 16) u119 119),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R Z506 u78 78),Z4492,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1400,(R Z5121 u78 78),Z1400,Z1400⟩,⟨(R u107 Z2229 107),(R (R (R Z5585 u23 23) u87 87) u124 124),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3328,(R Z6719 u88 88),Z3328,Z3328⟩⟩,⟨⟨(R u109 Z664 109),(R Z4791 u84 84),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u30 Z1525 30),(R (R Z5227 u23 23) u87 87),(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨(R u45 Z2339 45),Z5724,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3608,Z6933,Z3608,Z3608⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3675,(R Z7016 u104 104),(R u65 Z25 65)⟩,⟨Z776,Z4828,Z776,Z776⟩,⟨Z1573,Z5258,Z1573,Z1573⟩,⟨(R (R Z2458 u16 16) u64 64),Z5766,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R Z192 u84 84),Z4004,(R (R Z7357 u16 16) u116 116),(R Z192 u84 84)⟩,⟨Z1007,Z4965,Z1007,Z1007⟩,⟨Z1807,(R Z5376 u84 84),Z1807,Z1807⟩,⟨(R u120 (R u118 Z2764 118) 120),Z6070,(R u120 (R u118 Z2764 118) 120),(R u120 (R u118 Z2764 118) 120)⟩⟩,⟨⟨Z365,(R Z4280 u84 84),Z365,Z365⟩,⟨(R u30 Z1312 30),(R Z5067 u78 78),(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨Z2050,(R (R Z5521 u23 23) u87 87),Z2050,Z2050⟩,⟨(R u45 Z3108 45),(R Z6402 u88 88),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u107 Z556 107),Z4596,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1425,(R Z5146 u78 78),Z1425,Z1425⟩,⟨(R u43 Z2250 43),(R Z5614 u124 124),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3436,(R Z6781 u88 88),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3760,(R Z7186 u16 16),(R u1 Z42 1)⟩,⟨(R Z829 u78 78),(R Z4895 u124 124),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1608,Z5297,Z1608,Z1608⟩,⟨(R u113 Z2510 113),Z5802,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4116,(R Z7418 u116 116),(R u65 Z239 65)⟩,⟨Z1096,(R Z4988 u124 124),Z1096,Z1096⟩,⟨Z1858,(R Z5398 u84 84),Z1858,Z1858⟩,⟨(R (R Z2811 u23 23) u56 56),(R Z6152 u116 116),(R (R Z2811 u23 23) u56 56),(R (R Z2811 u23 23) u56 56)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R (R Z4375 u23 23) u87 87),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1342,(R (R Z5086 u78 78) u84 84),Z1342,Z1342⟩,⟨Z2155,(R (R Z5540 u23 23) u87 87),Z2155,Z2155⟩,⟨(R (R Z3179 u54 54) u64 64),(R Z6452 u88 88),(R (R Z3179 u54 54) u64 64),(R (R Z3179 u54 54) u64 64)⟩⟩,⟨⟨Z599,(R Z4733 u78 78),Z599,Z599⟩,⟨(R (R Z1463 u84 84) u124 124),(R Z5171 u78 78),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u45 Z2310 45),(R Z5660 u124 124),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3496,(R (R Z6824 u88 88) u116 116),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3830,(R Z7296 u16 16),(R u1 Z89 1)⟩,⟨Z927,(R (R Z4918 u78 78) u124 124),Z927,Z927⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R (R Z5334 u23 23) u84 84) u87 87),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u49 Z2531 49),(R Z5867 u124 124),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4152 u78 78),(R Z7469 u116 116),(R Z294 u78 78)⟩,⟨Z1213,Z5013,Z1213,Z1213⟩,⟨(R u45 Z1904 45),(R (R (R Z5428 u23 23) u87 87) u124 124),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2960,(R Z6244 u16 16),Z2960,Z2960⟩⟩,⟨⟨Z477,(R (R (R Z4412 u23 23) u87 87) u124 124),Z477,Z477⟩,⟨Z1383,(R (R (R Z5107 u23 23) u78 78) u87 87),Z1383,Z1383⟩,⟨(R u43 Z2212 43),(R (R Z5564 u23 23) u87 87),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u128 (R u120 Z3304 120) 128),(R Z6548 u104 104),(R u128 (R u120 Z3304 120) 128),(R u128 (R u120 Z3304 120) 128)⟩⟩,⟨⟨Z617,(R (R Z4765 u78 78) u124 124),Z617,Z617⟩,⟨Z1510,(R (R Z5205 u84 84) u124 124),Z1510,Z1510⟩,⟨(R u109 Z2327 109),Z5701,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3559,Z6902,Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z158,Z3874,(R Z7324 u16 16),Z158⟩,⟨Z991,(R Z4941 u84 84),Z991,Z991⟩,⟨Z1755,(R Z5353 u84 84),Z1755,Z1755⟩,⟨(R u113 Z2617 113),(R Z6006 u104 104),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z335,Z4250,(R Z7613 u116 116),Z335⟩,⟨Z1283,Z5045,Z1283,Z1283⟩,⟨(R Z1969 u54 54),Z5501,(R Z1969 u54 54),(R Z1969 u54 54)⟩,⟨(R u43 Z3005 43),Z6300,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R Z510 u78 78),Z4512,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1408,(R Z5126 u78 78),Z1408,Z1408⟩,⟨(R u107 Z2234 107),Z5590,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3361,(R Z6732 u16 16),Z3361,Z3361⟩⟩,⟨⟨(R Z693 u16 16),(R Z4798 u84 84),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u30 Z1529 30),(R (R Z5233 u23 23) u87 87),(R u30 Z1529 30),(R u30 Z1529 30)⟩,⟨(R u109 Z2360 109),Z5745,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3613,(R Z6940 u104 104),Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3619,(R Z6959 u88 88),(R u1 Z4 1)⟩,⟨(R Z749 u16 16),(R (R Z4813 u23 23) u87 87),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u30 Z1534 30),Z5242,(R u30 Z1534 30),(R u30 Z1534 30)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z5753,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z164,Z3881,(R (R Z7336 u16 16) u88 88),Z164⟩,⟨Z996,(R (R Z4949 u84 84) u124 124),Z996,Z996⟩,⟨Z1772,(R Z5361 u84 84),Z1772,Z1772⟩,⟨Z2648,Z6036,Z2648,Z2648⟩⟩,⟨⟨(R Z349 u87 87),(R Z4261 u84 84),(R (R Z7667 u88 88) u104 104),(R Z349 u87 87)⟩,⟨Z1292,(R Z5055 u124 124),Z1292,Z1292⟩,⟨(R u118 Z1989 118),(R (R Z5509 u23 23) u87 87),(R u118 Z1989 118),(R u118 Z1989 118)⟩,⟨(R u107 Z3042 107),Z6324,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u43 Z522 43),Z4548,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1413,(R Z5132 u78 78),Z1413,Z1413⟩,⟨(R u107 Z2239 107),Z5598,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3388,(R Z6764 u16 16),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3710,(R Z7057 u16 16),(R u65 Z30 65)⟩,⟨Z812,Z4854,Z812,Z812⟩,⟨Z1582,Z5268,Z1582,Z1582⟩,⟨(R Z2483 u104 104),Z5773,(R Z2483 u104 104),(R Z2483 u104 104)⟩⟩,⟨⟨(R u1 Z206 1),Z4044,(R (R Z7386 u16 16) u104 104),(R u1 Z206 1)⟩,⟨(R Z1065 u23 23),(R (R Z4970 u23 23) u87 87),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R u107 Z1828 107),(R Z5382 u84 84),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u120 (R u118 Z2774 118) 120),(R Z6092 u119 119),(R u120 (R u118 Z2774 118) 120),(R u120 (R u118 Z2774 118) 120)⟩⟩,⟨⟨(R Z375 u16 16),(R Z4306 u84 84),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u30 Z1319 30),(R (R (R (R Z5074 u23 23) u78 78) u84 84) u87 87),(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨Z2058,(R (R Z5527 u23 23) u87 87),Z2058,Z2058⟩,⟨(R u109 Z3134 109),Z6418,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨Z579,Z4628,Z579,Z579⟩,⟨Z1430,(R Z5152 u78 78),Z1430,Z1430⟩,⟨(R u107 Z2272 107),Z5631,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3454,(R Z6794 u88 88),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3767,(R Z7215 u88 88),(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4905 u78 78) u84 84),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1619 u87 87),(R Z5311 u124 124),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u113 Z2515 113),(R Z5829 u124 124),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z261,(R (R Z4128 u78 78) u84 84),(R (R Z7428 u88 88) u104 104),Z261⟩,⟨(R u30 Z1103 30),Z4997,(R u30 Z1103 30),(R u30 Z1103 30)⟩,⟨Z1867,(R Z5410 u84 84),Z1867,Z1867⟩,⟨(R u113 Z2924 113),Z6184,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4380 u23 23) u87 87),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1353,(R Z5091 u78 78),Z1353,Z1353⟩,⟨Z2193,(R (R Z5545 u23 23) u87 87),Z2193,Z2193⟩,⟨(R Z3232 u64 64),(R Z6468 u88 88),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z606,Z4746,Z606,Z606⟩,⟨(R u30 Z1468 30),(R Z5185 u78 78),(R u30 Z1468 30),(R u30 Z1468 30)⟩,⟨(R u109 Z2315 109),Z5665,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3519,Z6856,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3854,(R Z7305 u16 16),(R u1 Z104 1)⟩,⟨Z934,Z4924,Z934,Z934⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5340 u84 84),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2556 113),Z5960,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z300,(R Z4169 u78 78),(R (R Z7507 u88 88) u116 116),Z300⟩,⟨(R (R Z1224 u23 23) u56 56),Z5020,(R (R Z1224 u23 23) u56 56),(R (R Z1224 u23 23) u56 56)⟩,⟨(R u109 Z1930 109),Z5445,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2979,(R Z6254 u16 16),Z2979,Z2979⟩⟩,⟨⟨Z488,(R (R Z4420 u23 23) u87 87),Z488,Z488⟩,⟨Z1389,(R (R (R Z5113 u23 23) u78 78) u87 87),Z1389,Z1389⟩,⟨(R u43 Z2222 43),(R (R (R Z5574 u23 23) u87 87) u124 124),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3317,(R Z6620 u119 119),Z3317,Z3317⟩⟩,⟨⟨(R u45 Z631 45),Z4773,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R Z1517 u94 94),Z5217,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 Z2332 45),Z5709,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3578,(R Z6918 u16 16),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3652,Z6969,(R u1 Z18 1)⟩,⟨Z758,(R (R Z4817 u23 23) u87 87),Z758,Z758⟩,⟨(R u30 Z1538 30),Z5247,(R u30 Z1538 30),(R u30 Z1538 30)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z5758 u124 124),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z180,Z3885,(R Z7343 u16 16),Z180⟩,⟨Z1000,Z4954,Z1000,Z1000⟩,⟨Z1780,(R Z5368 u84 84),Z1780,Z1780⟩,⟨(R u118 (R u113 Z2712 113) 118),Z6044,(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩⟩,⟨⟨Z353,(R Z4268 u84 84),(R (R Z7754 u104 104) u116 116),Z353⟩,⟨Z1301,(R (R (R Z5059 u23 23) u78 78) u87 87),Z1301,Z1301⟩,⟨Z2012,(R (R Z5513 u23 23) u87 87),Z2012,Z2012⟩,⟨Z3067,Z6350,Z3067,Z3067⟩⟩,⟨⟨(R u43 Z532 43),Z4565,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1417,(R Z5137 u78 78),Z1417,Z1417⟩,⟨(R u43 Z2243 43),Z5606,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3399,(R Z6769 u16 16),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z35,Z3719,(R Z7131 u104 104),Z35⟩,⟨Z822,Z4863,Z822,Z822⟩,⟨Z1591,Z5275,Z1591,Z1591⟩,⟨(R u49 Z2495 49),Z5778,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u65 Z221 65),Z4076,(R Z7399 u88 88),(R u65 Z221 65)⟩,⟨Z1077,(R (R (R Z4976 u23 23) u87 87) u124 124),Z1077,Z1077⟩,⟨Z1840,(R Z5388 u84 84),Z1840,Z1840⟩,⟨(R u118 Z2779 118),Z6116,(R u118 Z2779 118),(R u118 Z2779 118)⟩⟩,⟨⟨Z381,Z4368,Z381,Z381⟩,⟨(R u30 Z1325 30),(R (R Z5078 u78 78) u84 84),(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨Z2067,(R (R Z5532 u23 23) u87 87),Z2067,Z2067⟩,⟨(R u109 Z3143 109),(R Z6426 u104 104),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R Z590 u16 16),(R Z4698 u124 124),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1440,(R (R Z5162 u78 78) u124 124),Z1440,Z1440⟩,⟨(R u45 Z2298 45),Z5645,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3465,(R Z6806 u88 88),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3774,Z7238,(R u65 Z67 65)⟩,⟨Z883,(R Z4909 u78 78),Z883,Z883⟩,⟨(R Z1623 u87 87),(R (R (R Z5327 u23 23) u84 84) u87 87),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u113 Z2519 113),(R Z5836 u124 124),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z268,(R (R (R Z4135 u23 23) u78 78) u87 87),Z7434,Z268⟩,⟨(R u30 Z1112 30),Z5002,(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨(R Z1887 u116 116),(R (R Z5418 u23 23) u87 87),(R Z1887 u116 116),(R Z1887 u116 116)⟩,⟨Z2942,Z6208,Z2942,Z2942⟩⟩,⟨⟨Z459,(R (R Z4384 u23 23) u87 87),Z459,Z459⟩,⟨(R Z1358 u94 94),(R (R Z5099 u78 78) u124 124),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2200,(R (R Z5550 u23 23) u87 87),Z2200,Z2200⟩,⟨(R Z3263 u119 119),(R Z6488 u88 88),(R Z3263 u119 119),(R Z3263 u119 119)⟩⟩,⟨⟨Z610,(R Z4753 u78 78),Z610,Z610⟩,⟨Z1477,(R Z5192 u78 78),Z1477,Z1477⟩,⟨(R u109 Z2320 109),Z5670,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3525,(R Z6864 u116 116),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3861,(R Z7310 u16 16),(R u65 Z118 65)⟩,⟨Z982,Z4932,Z982,Z982⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5344 u84 84),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2576 49),Z5980,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z309,(R Z4186 u78 78),(R (R Z7552 u104 104) u116 116),Z309⟩,⟨Z1255,Z5031,Z1255,Z1255⟩,⟨Z1950,Z5458,Z1950,Z1950⟩,⟨Z2992,(R Z6266 u16 16),Z2992,Z2992⟩⟩,⟨⟨Z500,Z4476,Z500,Z500⟩,⟨Z1394,(R Z5117 u78 78),Z1394,Z1394⟩,⟨(R u107 Z2226 107),(R (R Z5579 u23 23) u87 87),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3324,Z6713,Z3324,Z3324⟩⟩,⟨⟨(R u109 Z659 109),(R (R (R Z4785 u23 23) u84 84) u87 87),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u30 Z1522 30),(R (R Z5224 u23 23) u87 87),(R u30 Z1522 30),(R u30 Z1522 30)⟩,⟨(R u45 Z2336 45),Z5715,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3602,(R (R Z6926 u16 16) u104 104),Z3602,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3671,(R (R Z6977 u88 88) u116 116),(R u65 Z22 65)⟩,⟨Z773,(R (R Z4824 u23 23) u87 87),Z773,Z773⟩,⟨(R u30 Z1544 30),(R Z5255 u124 124),(R u30 Z1544 30),(R u30 Z1544 30)⟩,⟨Z2435,Z5762,Z2435,Z2435⟩⟩,⟨⟨Z189,(R Z3986 u84 84),(R (R Z7350 u16 16) u119 119),Z189⟩,⟨Z1004,Z4961,Z1004,Z1004⟩,⟨(R u43 Z1789 43),(R Z5373 u84 84),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2726 113),(R Z6056 u88 88),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z359,(R Z4275 u84 84),(R Z7798 u116 116),Z359⟩,⟨Z1306,(R Z5064 u78 78),Z1306,Z1306⟩,⟨(R (R Z2046 u104 104) u119 119),(R (R (R Z5518 u23 23) u87 87) u124 124),(R (R Z2046 u104 104) u119 119),(R (R Z2046 u104 104) u119 119)⟩,⟨(R Z3077 u64 64),(R Z6380 u104 104),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u107 Z548 107),Z4584,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1421,(R Z5142 u78 78),Z1421,Z1421⟩,⟨(R u43 Z2247 43),Z5610,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3432,(R Z6777 u16 16),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3756,(R Z7177 u16 16),(R u1 Z39 1)⟩,⟨(R Z826 u78 78),Z4878,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1602,(R Z5289 u124 124),Z1602,Z1602⟩,⟨(R u113 Z2507 113),Z5788,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z231 65),Z4100,(R Z7411 u88 88),(R u65 Z231 65)⟩,⟨Z1093,Z4981,Z1093,Z1093⟩,⟨Z1850,(R Z5392 u84 84),Z1850,Z1850⟩,⟨Z2804,Z6140,Z2804,Z2804⟩⟩,⟨⟨(R Z401 u104 104),(R (R Z4372 u23 23) u87 87),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1336,(R (R Z5082 u78 78) u84 84),Z1336,Z1336⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z5536 u23 23) u87 87),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z3153,(R Z6440 u119 119),Z3153,Z3153⟩⟩,⟨⟨Z594,Z4708,Z594,Z594⟩,⟨(R Z1460 u84 84),(R Z5167 u78 78),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u45 Z2307 45),Z5652,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3491,(R Z6819 u88 88),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3818,(R Z7293 u16 16),(R u65 Z71 65)⟩,⟨Z907,(R Z4913 u78 78),Z907,Z907⟩,⟨(R u30 Z1627 30),(R (R (R Z5331 u23 23) u84 84) u87 87),(R u30 Z1627 30),(R u30 Z1627 30)⟩,⟨(R u49 Z2525 49),(R Z5860 u124 124),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z285,(R Z4142 u78 78),(R Z7448 u116 116),Z285⟩,⟨(R u118 Z1140 118),(R Z5009 u124 124),(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u45 Z1892 45),(R (R Z5422 u23 23) u87 87),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2957,(R Z6236 u16 16),Z2957,Z2957⟩⟩,⟨⟨Z471,(R (R Z4400 u23 23) u87 87),Z471,Z471⟩,⟨Z1371,(R (R (R Z5104 u23 23) u78 78) u87 87),Z1371,Z1371⟩,⟨Z2204,(R (R Z5558 u23 23) u87 87),Z2204,Z2204⟩,⟨(R u128 (R u120 Z3298 120) 128),(R Z6524 u119 119),(R u128 (R u120 Z3298 120) 128),(R u128 (R u120 Z3298 120) 128)⟩⟩,⟨⟨Z614,(R Z4757 u78 78),Z614,Z614⟩,⟨Z1506,(R Z5197 u84 84),Z1506,Z1506⟩,⟨(R u109 Z2324 109),Z5685,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3553,(R Z6885 u16 16),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3866,(R (R Z7320 u16 16) u88 88),(R u65 Z130 65)⟩,⟨(R Z986 u84 84),(R (R (R Z4938 u23 23) u84 84) u87 87),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1748,(R Z5350 u84 84),Z1748,Z1748⟩,⟨(R u49 Z2588 49),Z5997,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z330,(R (R Z4200 u23 23) u87 87),(R (R Z7573 u88 88) u116 116),Z330⟩,⟨Z1279,Z5040,Z1279,Z1279⟩,⟨(R Z1966 u54 54),Z5487,(R Z1966 u54 54),(R Z1966 u54 54)⟩,⟨Z2997,(R Z6286 u16 16),Z2997,Z2997⟩⟩,⟨⟨(R Z507 u78 78),Z4494,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1403,(R Z5122 u78 78),Z1403,Z1403⟩,⟨(R u107 Z2230 107),(R (R Z5586 u23 23) u87 87),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3339,Z6721,Z3339,Z3339⟩⟩,⟨⟨(R Z665 u78 78),(R Z4792 u84 84),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u30 Z1526 30),(R (R Z5229 u23 23) u87 87),(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨(R u109 Z2356 109),Z5738,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3609,(R Z6934 u88 88),Z3609,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3680,(R Z7017 u116 116),(R u65 Z26 65)⟩,⟨Z808,Z4839,Z808,Z808⟩,⟨Z1575,Z5263,Z1575,Z1575⟩,⟨(R (R Z2459 u16 16) u64 64),Z5767,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R Z193 u84 84),Z4010,(R (R Z7359 u16 16) u119 119),(R Z193 u84 84)⟩,⟨Z1008,(R (R Z4966 u23 23) u87 87),Z1008,Z1008⟩,⟨(R u107 Z1815 107),(R Z5377 u84 84),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u118 Z2768 118),Z6072,(R u118 Z2768 118),(R u118 Z2768 118)⟩⟩,⟨⟨Z366,(R Z4289 u84 84),Z366,Z366⟩,⟨(R u30 Z1313 30),(R Z5068 u78 78),(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨Z2051,(R (R Z5522 u23 23) u87 87),Z2051,Z2051⟩,⟨(R u45 Z3115 45),(R Z6404 u88 88),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R u107 Z557 107),Z4600,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1426,(R Z5147 u78 78),Z1426,Z1426⟩,⟨(R u43 Z2251 43),Z5615,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3437,Z6783,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3761,(R Z7190 u88 88),(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4896,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1610,(R Z5304 u124 124),Z1610,Z1610⟩,⟨(R u113 Z2511 113),Z5806,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z244,Z4120,(R Z7423 u88 88),Z244⟩,⟨(R u30 Z1097 30),Z4989,(R u30 Z1097 30),(R u30 Z1097 30)⟩,⟨Z1859,(R Z5402 u84 84),Z1859,Z1859⟩,⟨Z2893,(R Z6160 u119 119),Z2893,Z2893⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R (R Z4376 u23 23) u87 87),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1343,(R (R Z5087 u78 78) u84 84),Z1343,Z1343⟩,⟨Z2175,(R (R Z5541 u23 23) u87 87),Z2175,Z2175⟩,⟨(R u128 (R u118 Z3186 118) 128),(R Z6454 u88 88),(R u128 (R u118 Z3186 118) 128),(R u128 (R u118 Z3186 118) 128)⟩⟩,⟨⟨Z602,Z4734,Z602,Z602⟩,⟨(R (R Z1464 u84 84) u124 124),(R Z5177 u78 78),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u45 Z2311 45),Z5661,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3498,(R Z6833 u104 104),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3835,(R Z7297 u16 16),(R u1 Z91 1)⟩,⟨(R Z930 u84 84),(R Z4919 u78 78),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u128 Z1658 128),(R (R (R Z5335 u23 23) u84 84) u87 87),(R u128 Z1658 128),(R u128 Z1658 128)⟩,⟨(R u49 Z2532 49),Z5868,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4156 u78 78),(R (R Z7474 u104 104) u116 116),(R Z295 u78 78)⟩,⟨Z1215,Z5015,Z1215,Z1215⟩,⟨(R u45 Z1905 45),(R (R Z5429 u23 23) u87 87),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨Z2962,(R (R Z6246 u16 16) u88 88),Z2962,Z2962⟩⟩,⟨⟨Z478,(R (R Z4413 u23 23) u87 87),Z478,Z478⟩,⟨Z1384,(R (R (R Z5108 u23 23) u78 78) u87 87),Z1384,Z1384⟩,⟨(R u43 Z2213 43),(R (R Z5565 u23 23) u87 87),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u128 (R u120 Z3305 120) 128),(R Z6552 u116 116),(R u128 (R u120 Z3305 120) 128),(R u128 (R u120 Z3305 120) 128)⟩⟩,⟨⟨Z618,(R Z4766 u78 78),Z618,Z618⟩,⟨(R Z1513 u94 94),(R Z5206 u84 84),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u109 Z2328 109),(R Z5705 u124 124),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3560,Z6904,Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z159,Z3875,(R (R Z7327 u16 16) u116 116),Z159⟩,⟨Z992,(R Z4942 u84 84),Z992,Z992⟩,⟨Z1756,(R Z5355 u84 84),Z1756,Z1756⟩,⟨(R (R Z2626 u116 116) u119 119),(R Z6008 u104 104),(R (R Z2626 u116 116) u119 119),(R (R Z2626 u116 116) u119 119)⟩⟩,⟨⟨Z341,Z4252,(R (R Z7618 u104 104) u116 116),Z341⟩,⟨Z1284,(R Z5048 u124 124),Z1284,Z1284⟩,⟨(R u118 Z1975 118),Z5502,(R u118 Z1975 118),(R u118 Z1975 118)⟩,⟨(R u43 Z3009 43),(R Z6302 u88 88),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R Z511 u78 78),Z4514,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1409,(R Z5127 u78 78),Z1409,Z1409⟩,⟨(R u107 Z2235 107),Z5593,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3372,(R Z6736 u88 88),Z3372,Z3372⟩⟩,⟨⟨Z724,(R (R Z4799 u23 23) u87 87),Z724,Z724⟩,⟨(R u30 Z1530 30),(R (R Z5234 u23 23) u87 87),(R u30 Z1530 30),(R u30 Z1530 30)⟩,⟨(R u109 Z2361 109),Z5746,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3614,(R Z6941 u116 116),Z3614,Z3614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3620,Z6961,(R u1 Z5 1)⟩,⟨Z752,(R (R Z4814 u23 23) u87 87),Z752,Z752⟩,⟨(R u30 Z1535 30),(R Z5244 u124 124),(R u30 Z1535 30),(R u30 Z1535 30)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z5754,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z172,Z3882,(R (R (R Z7337 u16 16) u88 88) u104 104),Z172⟩,⟨Z997,(R Z4950 u84 84),Z997,Z997⟩,⟨Z1775,(R Z5362 u84 84),Z1775,Z1775⟩,⟨(R Z2651 u56 56),(R Z6038 u16 16),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R Z350 u87 87),(R Z4262 u84 84),(R (R Z7668 u88 88) u116 116),(R Z350 u87 87)⟩,⟨Z1293,Z5056,Z1293,Z1293⟩,⟨(R Z1991 u104 104),(R (R Z5510 u23 23) u87 87),(R Z1991 u104 104),(R Z1991 u104 104)⟩,⟨(R u107 Z3044 107),(R Z6328 u104 104),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u43 Z525 43),Z4554,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1414,(R Z5133 u78 78),Z1414,Z1414⟩,⟨(R u107 Z2240 107),Z5599,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3392,(R Z6765 u16 16),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3712,(R (R Z7062 u16 16) u104 104),(R u65 Z31 65)⟩,⟨Z813,Z4859,Z813,Z813⟩,⟨Z1584,Z5269,Z1584,Z1584⟩,⟨(R u49 Z2490 49),Z5774,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u1 Z211 1),(R Z4052 u78 78),(R (R (R Z7389 u16 16) u116 116) u119 119),(R u1 Z211 1)⟩,⟨Z1067,(R (R Z4971 u23 23) u87 87),Z1067,Z1067⟩,⟨(R u107 Z1830 107),(R Z5383 u84 84),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u120 (R u118 Z2775 118) 120),Z6096,(R u120 (R u118 Z2775 118) 120),(R u120 (R u118 Z2775 118) 120)⟩⟩,⟨⟨(R Z377 u16 16),(R (R Z4314 u23 23) u87 87),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u30 Z1320 30),(R (R Z5075 u78 78) u84 84),(R u30 Z1320 30),(R u30 Z1320 30)⟩,⟨Z2060,(R (R (R Z5529 u23 23) u87 87) u124 124),Z2060,Z2060⟩,⟨(R u109 Z3137 109),Z6420,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R Z586 u16 16),Z4648,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1431,(R (R Z5154 u78 78) u124 124),Z1431,Z1431⟩,⟨(R u107 Z2273 107),Z5638,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3460,Z6796,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3769,(R Z7227 u88 88),(R u65 Z64 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4906 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1620 u87 87),Z5312,(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨(R u113 Z2516 113),Z5830,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z262,(R Z4132 u78 78),(R (R Z7429 u88 88) u116 116),Z262⟩,⟨(R u30 Z1106 30),(R Z4999 u124 124),(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨(R (R Z1884 u104 104) u116 116),(R Z5411 u84 84),(R (R Z1884 u104 104) u116 116),(R (R Z1884 u104 104) u116 116)⟩,⟨(R u113 Z2928 113),(R Z6188 u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4381 u23 23) u87 87),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1354 u94 94),(R Z5093 u78 78),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2197,(R (R Z5546 u23 23) u87 87),Z2197,Z2197⟩,⟨(R Z3234 u64 64),(R (R Z6472 u88 88) u104 104),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z607,Z4750,Z607,Z607⟩,⟨(R u30 Z1471 30),(R Z5186 u78 78),(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨(R u109 Z2316 109),Z5666,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3521,(R Z6857 u104 104),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3858,(R Z7307 u16 16),(R u65 Z115 65)⟩,⟨(R Z957 u23 23),Z4925,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5341 u84 84),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2557 113),Z5972,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z302,(R Z4171 u78 78),Z7523,Z302⟩,⟨(R (R Z1225 u23 23) u56 56),Z5023,(R (R Z1225 u23 23) u56 56),(R (R Z1225 u23 23) u56 56)⟩,⟨(R u109 Z1931 109),Z5449,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2982,(R Z6256 u16 16),Z2982,Z2982⟩⟩,⟨⟨Z489,Z4430,Z489,Z489⟩,⟨Z1390,(R (R (R Z5114 u23 23) u78 78) u87 87),Z1390,Z1390⟩,⟨(R u43 Z2223 43),(R (R Z5575 u23 23) u87 87),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3318,Z6648,Z3318,Z3318⟩⟩,⟨⟨(R u45 Z633 45),Z4779,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1518,(R Z5219 u124 124),Z1518,Z1518⟩,⟨(R u45 Z2333 45),Z5711,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3598,(R Z6919 u16 16),Z3598,Z3598⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3653,(R Z6972 u88 88),(R u65 Z19 65)⟩,⟨Z761,(R (R Z4820 u23 23) u87 87),Z761,Z761⟩,⟨(R u30 Z1539 30),Z5248,(R u30 Z1539 30),(R u30 Z1539 30)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z5759,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z182,Z3886,(R Z7345 u16 16),Z182⟩,⟨Z1001,Z4955,Z1001,Z1001⟩,⟨Z1781,(R (R Z5370 u84 84) u124 124),Z1781,Z1781⟩,⟨(R u118 (R u113 Z2713 113) 118),Z6050,(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩⟩,⟨⟨Z354,(R Z4270 u84 84),(R (R Z7756 u104 104) u119 119),Z354⟩,⟨Z1302,(R Z5060 u78 78),Z1302,Z1302⟩,⟨Z2018,(R (R Z5514 u23 23) u87 87),Z2018,Z2018⟩,⟨(R Z3073 u64 64),(R Z6356 u88 88),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u107 Z542 107),Z4566,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1418,(R Z5138 u78 78),Z1418,Z1418⟩,⟨(R u43 Z2244 43),Z5607,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3412,(R Z6771 u16 16),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3722,(R Z7173 u16 16),(R u1 Z36 1)⟩,⟨Z823,(R Z4865 u124 124),Z823,Z823⟩,⟨(R Z1593 u23 23),Z5276,(R Z1593 u23 23),(R Z1593 u23 23)⟩,⟨(R u49 Z2499 49),Z5782,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u65 Z225 65),Z4084,Z7401,(R u65 Z225 65)⟩,⟨(R Z1089 u87 87),(R (R Z4977 u23 23) u87 87),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1843,(R Z5389 u84 84),Z1843,Z1843⟩,⟨(R u118 Z2780 118),Z6118,(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨Z384,(R (R Z4369 u23 23) u87 87),Z384,Z384⟩,⟨(R u30 Z1326 30),(R (R Z5079 u78 78) u84 84),(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z5533 u23 23) u87 87),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u109 Z3147 109),(R Z6428 u104 104),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R Z591 u16 16),Z4701,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1442,(R Z5163 u78 78),Z1442,Z1442⟩,⟨(R u45 Z2299 45),Z5646,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3467,Z6811,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3794,Z7246,(R u65 Z68 65)⟩,⟨Z904,(R Z4910 u78 78),Z904,Z904⟩,⟨(R Z1624 u87 87),(R (R (R Z5328 u23 23) u84 84) u87 87),(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨(R u113 Z2521 113),Z5837,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z272,(R (R (R Z4136 u23 23) u78 78) u87 87),Z7442,Z272⟩,⟨Z1127,Z5003,Z1127,Z1127⟩,⟨(R (R Z1888 u104 104) u116 116),(R (R Z5419 u23 23) u87 87),(R (R Z1888 u104 104) u116 116),(R (R Z1888 u104 104) u116 116)⟩,⟨Z2946,(R Z6216 u116 116),Z2946,Z2946⟩⟩,⟨⟨Z460,(R (R Z4388 u23 23) u87 87),Z460,Z460⟩,⟨(R Z1359 u94 94),(R Z5101 u78 78),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨Z2201,(R (R Z5553 u23 23) u87 87),Z2201,Z2201⟩,⟨(R u128 (R u120 Z3292 120) 128),Z6496,(R u128 (R u120 Z3292 120) 128),(R u128 (R u120 Z3292 120) 128)⟩⟩,⟨⟨Z611,(R (R (R Z4754 u23 23) u78 78) u87 87),Z611,Z611⟩,⟨Z1503,(R (R (R Z5194 u23 23) u84 84) u87 87),Z1503,Z1503⟩,⟨(R u109 Z2321 109),Z5671,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3545,(R (R Z6869 u104 104) u116 116),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3862,(R Z7312 u16 16),(R u65 Z126 65)⟩,⟨(R (R Z983 u84 84) u87 87),(R Z4934 u124 124),(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨Z1731,(R Z5346 u84 84),Z1731,Z1731⟩,⟨(R u49 Z2578 49),(R Z5984 u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z318,(R Z4188 u78 78),(R Z7568 u88 88),Z318⟩,⟨Z1267,(R Z5033 u124 124),Z1267,Z1267⟩,⟨Z1956,Z5459,Z1956,Z1956⟩,⟨(R Z2993 u124 124),(R (R Z6269 u16 16) u104 104),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z501,Z4480,Z501,Z501⟩,⟨Z1395,(R Z5118 u78 78),Z1395,Z1395⟩,⟨(R u107 Z2227 107),(R (R Z5580 u23 23) u87 87),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z3325,(R Z6715 u16 16),Z3325,Z3325⟩⟩,⟨⟨(R u109 Z660 109),(R Z4789 u84 84),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u30 Z1523 30),(R (R Z5225 u23 23) u87 87),(R u30 Z1523 30),(R u30 Z1523 30)⟩,⟨(R u45 Z2337 45),Z5716,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3603,(R (R Z6927 u16 16) u116 116),Z3603,Z3603⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3672,(R Z6980 u88 88),(R u65 Z23 65)⟩,⟨Z774,(R (R Z4825 u23 23) u87 87),Z774,Z774⟩,⟨(R u30 Z1545 30),Z5256,(R u30 Z1545 30),(R u30 Z1545 30)⟩,⟨(R Z2456 u64 64),Z5763,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R Z190 u84 84),(R Z3988 u84 84),(R Z7351 u16 16),(R Z190 u84 84)⟩,⟨Z1005,(R Z4963 u124 124),Z1005,Z1005⟩,⟨(R u43 Z1801 43),(R Z5374 u84 84),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u120 (R u118 Z2762 118) 120),Z6060,(R u120 (R u118 Z2762 118) 120),(R u120 (R u118 Z2762 118) 120)⟩⟩,⟨⟨Z360,(R Z4276 u84 84),(R (R Z7803 u104 104) u116 116),Z360⟩,⟨Z1307,(R Z5065 u78 78),Z1307,Z1307⟩,⟨(R (R Z2047 u104 104) u119 119),(R (R Z5519 u23 23) u87 87),(R (R Z2047 u104 104) u119 119),(R (R Z2047 u104 104) u119 119)⟩,⟨(R Z3078 u64 64),(R Z6384 u116 116),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u107 Z551 107),Z4588,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1422,(R Z5143 u78 78),Z1422,Z1422⟩,⟨(R u43 Z2248 43),Z5611,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3433,Z6779,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3758,(R Z7178 u16 16),(R u1 Z40 1)⟩,⟨(R Z827 u78 78),(R Z4880 u124 124),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1604,Z5290,Z1604,Z1604⟩,⟨(R u113 Z2508 113),Z5797,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4113,Z7413,(R u65 Z232 65)⟩,⟨(R Z1094 u87 87),Z4982,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1853,(R (R Z5394 u84 84) u124 124),Z1853,Z1853⟩,⟨(R (R Z2809 u23 23) u56 56),Z6144,(R (R Z2809 u23 23) u56 56),(R (R Z2809 u23 23) u56 56)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z4373 u23 23) u87 87),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1337,(R (R Z5083 u78 78) u84 84),Z1337,Z1337⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z5537 u23 23) u87 87),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z3158,Z6442,Z3158,Z3158⟩⟩,⟨⟨Z596,(R Z4722 u124 124),Z596,Z596⟩,⟨(R (R Z1461 u84 84) u124 124),(R (R Z5169 u78 78) u124 124),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u45 Z2308 45),Z5653,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3493,(R Z6822 u88 88),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z87,Z3823,(R Z7294 u16 16),Z87⟩,⟨Z908,(R Z4915 u78 78),Z908,Z908⟩,⟨Z1630,(R (R (R Z5332 u23 23) u84 84) u87 87),Z1630,Z1630⟩,⟨(R u49 Z2526 49),Z5862,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z286,(R Z4144 u78 78),Z7451,Z286⟩,⟨(R (R Z1142 u88 88) u94 94),Z5010,(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨(R u45 Z1898 45),(R (R Z5425 u23 23) u87 87),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2958,(R Z6240 u16 16),Z2958,Z2958⟩⟩,⟨⟨Z472,(R (R Z4402 u23 23) u87 87),Z472,Z472⟩,⟨Z1381,(R (R (R Z5105 u23 23) u78 78) u87 87),Z1381,Z1381⟩,⟨Z2205,(R (R Z5560 u23 23) u87 87),Z2205,Z2205⟩,⟨(R u128 (R u120 Z3299 120) 128),Z6540,(R u128 (R u120 Z3299 120) 128),(R u128 (R u120 Z3299 120) 128)⟩⟩,⟨⟨Z615,(R Z4758 u78 78),Z615,Z615⟩,⟨Z1507,(R Z5198 u84 84),Z1507,Z1507⟩,⟨(R u109 Z2325 109),(R Z5699 u124 124),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3555,(R Z6889 u88 88),Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z139,Z3868,(R Z7321 u16 16),Z139⟩,⟨(R Z988 u87 87),(R Z4939 u84 84),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1749,(R Z5351 u84 84),Z1749,Z1749⟩,⟨(R u49 Z2591 49),Z6000,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z331,Z4202,(R Z7576 u88 88),Z331⟩,⟨Z1280,Z5042,Z1280,Z1280⟩,⟨(R Z1967 u54 54),Z5494,(R Z1967 u54 54),(R Z1967 u54 54)⟩,⟨(R Z2998 u124 124),Z6296,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R Z508 u78 78),Z4496,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1404,(R (R Z5124 u78 78) u124 124),Z1404,Z1404⟩,⟨(R u107 Z2232 107),Z5587,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3352,Z6724,Z3352,Z3352⟩⟩,⟨⟨(R u30 Z679 30),(R Z4794 u84 84),(R u30 Z679 30),(R u30 Z679 30)⟩,⟨(R u30 Z1527 30),(R (R Z5230 u23 23) u87 87),(R u30 Z1527 30),(R u30 Z1527 30)⟩,⟨(R u109 Z2357 109),Z5741,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3610,Z6936,Z3610,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3684,(R (R Z7022 u104 104) u116 116),(R u65 Z27 65)⟩,⟨Z809,(R Z4846 u124 124),Z809,Z809⟩,⟨Z1576,(R Z5265 u124 124),Z1576,Z1576⟩,⟨(R (R Z2460 u16 16) u64 64),Z5768,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z194,Z4012,(R Z7360 u16 16),Z194⟩,⟨Z1009,(R (R Z4967 u23 23) u87 87),Z1009,Z1009⟩,⟨(R u107 Z1818 107),(R (R Z5379 u84 84) u124 124),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u120 (R u118 Z2771 118) 120),Z6076,(R u120 (R u118 Z2771 118) 120),(R u120 (R u118 Z2771 118) 120)⟩⟩,⟨⟨Z369,(R Z4291 u84 84),Z369,Z369⟩,⟨(R u30 Z1314 30),(R (R Z5070 u78 78) u124 124),(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨Z2053,(R (R Z5523 u23 23) u87 87),Z2053,Z2053⟩,⟨(R u45 Z3117 45),Z6406,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R u107 Z558 107),Z4616,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1427,(R Z5148 u78 78),Z1427,Z1427⟩,⟨(R u43 Z2252 43),Z5616,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3439,Z6786,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3762,Z7191,(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4897,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1611,Z5305,Z1611,Z1611⟩,⟨(R u113 Z2512 113),Z5810,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z247,(R Z4124 u78 78),(R Z7424 u88 88),Z247⟩,⟨Z1098,Z4990,Z1098,Z1098⟩,⟨Z1861,(R Z5406 u84 84),Z1861,Z1861⟩,⟨(R u49 Z2902 49),(R Z6170 u16 16),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z406,(R (R Z4377 u23 23) u87 87),Z406,Z406⟩,⟨Z1347,(R (R (R Z5088 u23 23) u78 78) u87 87),Z1347,Z1347⟩,⟨Z2176,(R (R Z5542 u23 23) u87 87),Z2176,Z2176⟩,⟨(R u128 (R u118 Z3195 118) 128),(R Z6456 u88 88),(R u128 (R u118 Z3195 118) 128),(R u128 (R u118 Z3195 118) 128)⟩⟩,⟨⟨Z603,Z4736,Z603,Z603⟩,⟨(R (R Z1465 u84 84) u124 124),(R Z5178 u78 78),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u45 Z2312 45),Z5662,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3500,Z6840,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3843,(R Z7299 u16 16),(R u1 Z100 1)⟩,⟨(R Z931 u84 84),(R Z4920 u78 78),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u128 Z1661 128),(R (R (R (R Z5337 u23 23) u84 84) u87 87) u124 124),(R u128 Z1661 128),(R u128 Z1661 128)⟩,⟨(R u118 (R u113 Z2553 113) 118),(R Z5872 u124 124),(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩⟩,⟨⟨(R Z297 u78 78),(R Z4160 u78 78),(R Z7489 u88 88),(R Z297 u78 78)⟩,⟨Z1218,Z5016,Z1218,Z1218⟩,⟨(R u109 Z1918 109),(R (R Z5430 u23 23) u87 87),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2965,(R (R Z6248 u16 16) u88 88),Z2965,Z2965⟩⟩,⟨⟨Z480,(R (R Z4414 u23 23) u87 87),Z480,Z480⟩,⟨Z1385,(R (R (R Z5109 u23 23) u78 78) u87 87),Z1385,Z1385⟩,⟨(R u43 Z2214 43),(R (R Z5566 u23 23) u87 87),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u128 Z3306 128),(R Z6560 u119 119),(R u128 Z3306 128),(R u128 Z3306 128)⟩⟩,⟨⟨(R u45 Z622 45),(R Z4767 u78 78),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R Z1514 u94 94),(R Z5207 u84 84),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨Z2329,(R Z5706 u124 124),Z2329,Z2329⟩,⟨Z3561,(R Z6905 u88 88),Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z160,Z3876,(R (R Z7332 u16 16) u88 88),Z160⟩,⟨Z993,(R Z4943 u84 84),Z993,Z993⟩,⟨Z1768,(R Z5357 u84 84),Z1768,Z1768⟩,⟨Z2636,(R Z6012 u116 116),Z2636,Z2636⟩⟩,⟨⟨Z344,(R (R (R Z4257 u23 23) u84 84) u87 87),(R Z7633 u88 88),Z344⟩,⟨Z1286,Z5049,Z1286,Z1286⟩,⟨(R u118 Z1979 118),(R Z5506 u124 124),(R u118 Z1979 118),(R u118 Z1979 118)⟩,⟨(R u43 Z3018 43),(R Z6304 u88 88),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z512,Z4516,Z512,Z512⟩,⟨Z1410,(R Z5128 u78 78),Z1410,Z1410⟩,⟨(R u107 Z2236 107),(R Z5595 u124 124),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3375,(R Z6742 u104 104),Z3375,Z3375⟩⟩,⟨⟨(R Z746 u16 16),Z4801,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u30 Z1531 30),Z5235,(R u30 Z1531 30),(R u30 Z1531 30)⟩,⟨(R u109 Z2363 109),(R Z5750 u124 124),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3615,Z6944,Z3615,Z3615⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3639,Z6964,(R u1 Z8 1)⟩,⟨Z755,(R (R Z4815 u23 23) u87 87),Z755,Z755⟩,⟨(R u30 Z1536 30),Z5245,(R u30 Z1536 30),(R u30 Z1536 30)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z5755,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z176,Z3883,(R (R (R Z7338 u16 16) u88 88) u116 116),Z176⟩,⟨Z998,(R Z4951 u84 84),Z998,Z998⟩,⟨Z1778,(R Z5363 u84 84),Z1778,Z1778⟩,⟨Z2681,(R Z6040 u16 16),Z2681,Z2681⟩⟩,⟨⟨(R Z351 u87 87),(R Z4263 u84 84),(R (R (R Z7673 u88 88) u104 104) u116 116),(R Z351 u87 87)⟩,⟨Z1296,(R (R Z5057 u78 78) u84 84),Z1296,Z1296⟩,⟨Z1996,(R (R Z5511 u23 23) u87 87),Z1996,Z1996⟩,⟨(R u107 Z3045 107),(R Z6332 u116 116),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u43 Z530 43),Z4556,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1415,(R (R Z5135 u78 78) u124 124),Z1415,Z1415⟩,⟨(R u107 Z2241 107),Z5603,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3395,(R (R Z6767 u16 16) u88 88),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3715,(R Z7070 u88 88),(R u65 Z32 65)⟩,⟨Z820,Z4860,Z820,Z820⟩,⟨Z1585,Z5271,Z1585,Z1585⟩,⟨(R u49 Z2491 49),(R Z5776 u124 124),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4060 u84 84),(R (R Z7390 u16 16) u116 116),(R u1 Z213 1)⟩,⟨(R Z1068 u23 23),(R (R Z4973 u23 23) u87 87),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1833,(R Z5384 u84 84),Z1833,Z1833⟩,⟨(R u120 (R u118 Z2776 118) 120),(R Z6108 u16 16),(R u120 (R u118 Z2776 118) 120),(R u120 (R u118 Z2776 118) 120)⟩⟩,⟨⟨(R Z379 u16 16),Z4320,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1323,(R (R Z5076 u78 78) u84 84),Z1323,Z1323⟩,⟨Z2062,(R (R Z5530 u23 23) u87 87),Z2062,Z2062⟩,⟨(R u109 Z3139 109),Z6422,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R Z587 u16 16),Z4674,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1432,(R Z5155 u78 78),Z1432,Z1432⟩,⟨(R u107 Z2275 107),Z5641,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3462,(R Z6800 u104 104),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3771,(R Z7228 u88 88),(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z4907 u23 23) u78 78) u87 87),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1621,(R (R (R Z5313 u23 23) u84 84) u87 87),Z1621,Z1621⟩,⟨(R u113 Z2517 113),Z5831,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z263,(R (R (R Z4133 u23 23) u78 78) u87 87),(R (R Z7431 u88 88) u119 119),Z263⟩,⟨Z1107,Z5000,Z1107,Z1107⟩,⟨(R Z1885 u104 104),(R (R Z5415 u84 84) u124 124),(R Z1885 u104 104),(R Z1885 u104 104)⟩,⟨(R u113 Z2934 113),Z6196,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4382 u23 23) u87 87),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1355 u94 94),(R Z5096 u78 78),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2198,(R (R (R Z5548 u23 23) u87 87) u124 124),Z2198,Z2198⟩,⟨(R Z3235 u64 64),(R (R Z6476 u88 88) u116 116),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z608,(R Z4751 u78 78),Z608,Z608⟩,⟨(R u30 Z1472 30),(R (R Z5190 u78 78) u124 124),(R u30 Z1472 30),(R u30 Z1472 30)⟩,⟨(R u109 Z2317 109),Z5667,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3522,(R Z6858 u116 116),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3859,(R (R Z7308 u16 16) u88 88),(R u65 Z116 65)⟩,⟨(R Z958 u23 23),Z4926,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5342 u84 84),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2558 113),Z5976,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z304,(R (R Z4178 u78 78) u124 124),(R Z7525 u104 104),Z304⟩,⟨(R Z1227 u56 56),Z5024,(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z1939,Z5452,Z1939,Z1939⟩,⟨Z2989,(R Z6262 u16 16),Z2989,Z2989⟩⟩,⟨⟨Z495,Z4432,Z495,Z495⟩,⟨Z1391,(R Z5115 u78 78),Z1391,Z1391⟩,⟨(R u43 Z2224 43),(R (R Z5576 u23 23) u87 87),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3322,(R (R Z6680 u116 116) u119 119),Z3322,Z3322⟩⟩,⟨⟨(R u45 Z634 45),(R Z4781 u124 124),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u30 Z1520 30),(R (R Z5222 u23 23) u87 87),(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R u45 Z2334 45),Z5712,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3599,(R (R Z6920 u16 16) u88 88),Z3599,Z3599⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3654,(R Z6975 u88 88),(R u65 Z20 65)⟩,⟨Z764,(R (R Z4821 u23 23) u87 87),Z764,Z764⟩,⟨(R u30 Z1540 30),Z5252,(R u30 Z1540 30),(R u30 Z1540 30)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z5760,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z185,Z3976,(R (R Z7347 u16 16) u104 104),Z185⟩,⟨Z1002,Z4957,Z1002,Z1002⟩,⟨Z1782,(R Z5371 u84 84),Z1782,Z1782⟩,⟨(R u118 (R u113 Z2714 113) 118),Z6052,(R u118 (R u113 Z2714 113) 118),(R u118 (R u113 Z2714 113) 118)⟩⟩,⟨⟨Z356,(R Z4273 u84 84),(R Z7761 u116 116),Z356⟩,⟨Z1304,(R Z5061 u78 78),Z1304,Z1304⟩,⟨Z2035,(R (R Z5515 u23 23) u87 87),Z2035,Z2035⟩,⟨(R Z3074 u64 64),Z6372,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u107 Z545 107),Z4567,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1419,(R Z5139 u78 78),Z1419,Z1419⟩,⟨(R u43 Z2245 43),Z5608,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3417,(R (R Z6773 u16 16) u104 104),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3733,(R Z7174 u16 16),(R u1 Z37 1)⟩,⟨(R Z824 u78 78),Z4866,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1599,Z5283,Z1599,Z1599⟩,⟨(R u49 Z2505 49),(R Z5786 u124 124),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z226 65),Z4088,(R Z7405 u104 104),(R u65 Z226 65)⟩,⟨(R Z1090 u87 87),(R (R Z4978 u23 23) u87 87),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1847,(R Z5390 u84 84),Z1847,Z1847⟩,⟨(R u118 Z2785 118),(R Z6124 u88 88),(R u118 Z2785 118),(R u118 Z2785 118)⟩⟩,⟨⟨Z390,(R (R Z4370 u23 23) u87 87),Z390,Z390⟩,⟨Z1327,(R (R Z5080 u78 78) u84 84),Z1327,Z1327⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R Z5534 u23 23) u87 87),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u109 Z3150 109),(R Z6430 u116 116),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z592,Z4704,Z592,Z592⟩,⟨Z1445,(R Z5164 u78 78),Z1445,Z1445⟩,⟨(R u45 Z2300 45),(R Z5650 u124 124),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3488,(R Z6812 u104 104),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3799,Z7255,(R u65 Z69 65)⟩,⟨Z905,(R Z4911 u78 78),Z905,Z905⟩,⟨Z1625,(R (R (R Z5329 u23 23) u84 84) u87 87),Z1625,Z1625⟩,⟨Z2522,(R Z5854 u124 124),Z2522,Z2522⟩⟩,⟨⟨Z276,(R Z4138 u78 78),Z7445,Z276⟩,⟨(R u118 Z1128 118),Z5004,(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨(R (R Z1889 u104 104) u116 116),(R (R Z5420 u23 23) u87 87),(R (R Z1889 u104 104) u116 116),(R (R Z1889 u104 104) u116 116)⟩,⟨Z2947,(R Z6224 u119 119),Z2947,Z2947⟩⟩,⟨⟨Z466,(R (R Z4392 u23 23) u87 87),Z466,Z466⟩,⟨Z1360,(R (R (R Z5102 u23 23) u78 78) u87 87),Z1360,Z1360⟩,⟨Z2202,(R (R Z5554 u23 23) u87 87),Z2202,Z2202⟩,⟨(R u128 Z3293 128),Z6508,(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩,⟨⟨Z612,(R Z4755 u78 78),Z612,Z612⟩,⟨Z1504,(R Z5195 u84 84),Z1504,Z1504⟩,⟨(R u109 Z2322 109),Z5678,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3546,(R (R Z6871 u104 104) u119 119),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3863,(R (R Z7315 u16 16) u116 116),(R u65 Z127 65)⟩,⟨(R (R Z984 u84 84) u87 87),Z4935,(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨Z1742,(R Z5347 u84 84),Z1742,Z1742⟩,⟨(R u49 Z2579 49),Z5988,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z323 u23 23),Z4193,(R Z7571 u88 88),(R Z323 u23 23)⟩,⟨Z1275,Z5034,Z1275,Z1275⟩,⟨(R Z1964 u54 54),(R Z5461 u124 124),(R Z1964 u54 54),(R Z1964 u54 54)⟩,⟨(R Z2994 u124 124),(R (R Z6276 u16 16) u116 116),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z505,Z4484,Z505,Z505⟩,⟨Z1397,(R Z5119 u78 78),Z1397,Z1397⟩,⟨(R u107 Z2228 107),(R (R (R Z5584 u23 23) u87 87) u124 124),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3326,Z6718,Z3326,Z3326⟩⟩,⟨⟨(R u109 Z663 109),(R Z4790 u84 84),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u30 Z1524 30),(R (R Z5226 u23 23) u87 87),(R u30 Z1524 30),(R u30 Z1524 30)⟩,⟨(R u45 Z2338 45),Z5720,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3606,(R Z6930 u16 16),Z3606,Z3606⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3674,Z6999,(R u65 Z24 65)⟩,⟨Z775,Z4826,Z775,Z775⟩,⟨Z1572,Z5257,Z1572,Z1572⟩,⟨(R Z2457 u16 16),(R Z5765 u124 124),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R Z191 u84 84),(R (R Z3996 u23 23) u87 87),(R Z7354 u16 16),(R Z191 u84 84)⟩,⟨Z1006,Z4964,Z1006,Z1006⟩,⟨(R u43 Z1802 43),(R Z5375 u84 84),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u120 (R u118 Z2763 118) 120),Z6064,(R u120 (R u118 Z2763 118) 120),(R u120 (R u118 Z2763 118) 120)⟩⟩,⟨⟨Z363,(R Z4278 u84 84),(R (R Z7824 u116 116) u119 119),Z363⟩,⟨(R u30 Z1308 30),(R Z5066 u78 78),(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨(R Z2048 u119 119),(R (R Z5520 u23 23) u87 87),(R Z2048 u119 119),(R Z2048 u119 119)⟩,⟨Z3105,(R Z6392 u119 119),Z3105,Z3105⟩⟩,⟨⟨(R u107 Z554 107),Z4592,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1423,(R (R Z5145 u78 78) u124 124),Z1423,Z1423⟩,⟨(R u43 Z2249 43),Z5612,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3434,Z6780,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3759,(R (R Z7183 u16 16) u116 116),(R u1 Z41 1)⟩,⟨Z828,Z4881,Z828,Z828⟩,⟨Z1605,Z5291,Z1605,Z1605⟩,⟨(R u113 Z2509 113),(R Z5799 u124 124),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z237 65),Z4115,(R Z7417 u104 104),(R u65 Z237 65)⟩,⟨Z1095,Z4986,Z1095,Z1095⟩,⟨Z1856,(R Z5396 u84 84),Z1856,Z1856⟩,⟨(R (R Z2810 u23 23) u56 56),(R Z6148 u104 104),(R (R Z2810 u23 23) u56 56),(R (R Z2810 u23 23) u56 56)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R (R Z4374 u23 23) u87 87),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1341,(R (R (R Z5085 u78 78) u84 84) u124 124),Z1341,Z1341⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R (R Z5539 u23 23) u87 87) u124 124),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u30 Z3177 30),Z6444,(R u30 Z3177 30),(R u30 Z3177 30)⟩⟩,⟨⟨Z597,Z4732,Z597,Z597⟩,⟨(R Z1462 u124 124),(R Z5170 u78 78),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u45 Z2309 45),Z5658,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3495,(R (R Z6823 u88 88) u104 104),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z88,Z3825,(R (R Z7295 u16 16) u88 88),Z88⟩,⟨Z926,(R Z4916 u78 78),Z926,Z926⟩,⟨(R u30 Z1636 30),(R (R (R Z5333 u23 23) u84 84) u87 87),(R u30 Z1636 30),(R u30 Z1636 30)⟩,⟨(R u49 Z2530 49),(R Z5866 u124 124),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z289,(R Z4148 u78 78),(R Z7468 u104 104),Z289⟩,⟨Z1212,Z5011,Z1212,Z1212⟩,⟨(R u45 Z1899 45),(R (R Z5426 u23 23) u87 87),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2959,(R Z6242 u16 16),Z2959,Z2959⟩⟩,⟨⟨Z475,(R (R Z4404 u23 23) u87 87),Z475,Z475⟩,⟨Z1382,(R (R (R Z5106 u23 23) u78 78) u87 87),Z1382,Z1382⟩,⟨Z2206,(R (R Z5561 u23 23) u87 87),Z2206,Z2206⟩,⟨(R u128 Z3300 128),(R Z6545 u104 104),(R u128 Z3300 128),(R u128 Z3300 128)⟩⟩,⟨⟨Z616,(R Z4763 u78 78),Z616,Z616⟩,⟨Z1509,(R Z5203 u84 84),Z1509,Z1509⟩,⟨(R u109 Z2326 109),Z5700,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3557,(R Z6895 u104 104),Z3557,Z3557⟩⟩⟩,⟨⟨⟨Z141,Z3873,(R Z7322 u16 16),Z141⟩,⟨Z990,(R Z4940 u84 84),Z990,Z990⟩,⟨Z1754,(R Z5352 u84 84),Z1754,Z1754⟩,⟨(R u113 Z2616 113),Z6004,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z333,(R Z4242 u124 124),(R Z7612 u104 104),Z333⟩,⟨Z1281,(R Z5044 u124 124),Z1281,Z1281⟩,⟨(R Z1968 u54 54),(R Z5500 u124 124),(R Z1968 u54 54),(R Z1968 u54 54)⟩,⟨Z2999,Z6298,Z2999,Z2999⟩⟩,⟨⟨Z509,Z4508,Z509,Z509⟩,⟨Z1407,(R Z5125 u78 78),Z1407,Z1407⟩,⟨(R u107 Z2233 107),Z5588,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3357,(R Z6725 u104 104),Z3357,Z3357⟩⟩,⟨⟨(R u30 Z688 30),(R (R Z4796 u84 84) u124 124),(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R u30 Z1528 30),(R (R (R Z5232 u23 23) u87 87) u124 124),(R u30 Z1528 30),(R u30 Z1528 30)⟩,⟨(R u109 Z2358 109),(R Z5744 u124 124),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3612,Z6939,Z3612,Z3612⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3707,(R Z7055 u16 16),(R u65 Z28 65)⟩,⟨Z810,Z4847,Z810,Z810⟩,⟨Z1578,Z5266,Z1578,Z1578⟩,⟨(R u128 Z2477 128),(R Z5771 u124 124),(R u128 Z2477 128),(R u128 Z2477 128)⟩⟩,⟨⟨(R u1 Z195 1),Z4016,(R (R Z7372 u16 16) u116 116),(R u1 Z195 1)⟩,⟨(R Z1063 u23 23),(R (R Z4968 u23 23) u87 87),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨(R u107 Z1819 107),(R Z5380 u84 84),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u120 (R u118 Z2772 118) 120),(R Z6080 u104 104),(R u120 (R u118 Z2772 118) 120),(R u120 (R u118 Z2772 118) 120)⟩⟩,⟨⟨Z372,(R Z4292 u84 84),Z372,Z372⟩,⟨Z1317,(R Z5071 u78 78),Z1317,Z1317⟩,⟨Z2054,(R (R Z5524 u23 23) u87 87),Z2054,Z2054⟩,⟨(R u45 Z3119 45),Z6410,(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨Z559,Z4620,Z559,Z559⟩,⟨Z1428,(R Z5149 u78 78),Z1428,Z1428⟩,⟨(R u107 Z2269 107),Z5620,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3451,(R Z6787 u104 104),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3763,Z7192,(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4902 u124 124),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1614,Z5306,Z1614,Z1614⟩,⟨(R u113 Z2513 113),(R Z5814 u124 124),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z251,(R (R Z4125 u78 78) u84 84),(R Z7426 u88 88),Z251⟩,⟨(R u30 Z1100 30),Z4992,(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨Z1862,(R Z5407 u84 84),Z1862,Z1862⟩,⟨Z2916,Z6176,Z2916,Z2916⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4378 u23 23) u87 87),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1348,(R Z5089 u78 78),Z1348,Z1348⟩,⟨Z2177,(R (R Z5543 u23 23) u87 87),Z2177,Z2177⟩,⟨(R u128 (R u118 Z3198 118) 128),(R Z6464 u88 88),(R u128 (R u118 Z3198 118) 128),(R u128 (R u118 Z3198 118) 128)⟩⟩,⟨⟨Z604,(R (R Z4737 u23 23) u87 87),Z604,Z604⟩,⟨Z1466,(R Z5182 u78 78),Z1466,Z1466⟩,⟨(R u109 Z2313 109),Z5663,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3505,(R Z6842 u104 104),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3847,(R Z7300 u16 16),(R u1 Z101 1)⟩,⟨(R Z932 u84 84),(R Z4921 u84 84),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u128 Z1670 128),(R (R (R Z5338 u23 23) u84 84) u87 87),(R u128 Z1670 128),(R u128 Z1670 128)⟩,⟨(R u118 (R u113 Z2554 113) 118),Z5903,(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩⟩,⟨⟨(R Z298 u78 78),(R Z4166 u78 78),(R Z7502 u88 88),(R Z298 u78 78)⟩,⟨(R Z1222 u23 23),(R Z5018 u124 124),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨(R u109 Z1924 109),(R Z5440 u124 124),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2971,(R Z6250 u16 16),Z2971,Z2971⟩⟩,⟨⟨Z484,(R (R Z4415 u23 23) u87 87),Z484,Z484⟩,⟨Z1387,(R (R (R Z5110 u23 23) u78 78) u87 87),Z1387,Z1387⟩,⟨(R u43 Z2216 43),(R (R Z5570 u23 23) u87 87),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u128 (R u120 Z3310 120) 128),(R Z6608 u104 104),(R u128 (R u120 Z3310 120) 128),(R u128 (R u120 Z3310 120) 128)⟩⟩,⟨⟨(R u45 Z627 45),(R (R Z4770 u23 23) u87 87),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R Z1515 u94 94),(R (R Z5208 u23 23) u87 87),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u45 Z2330 45),Z5707,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3572,Z6915,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z161,Z3878,(R (R Z7333 u16 16) u88 88),Z161⟩,⟨Z994,(R Z4944 u84 84),Z994,Z994⟩,⟨Z1770,(R Z5358 u84 84),Z1770,Z1770⟩,⟨Z2637,(R Z6020 u119 119),Z2637,Z2637⟩⟩,⟨⟨(R Z347 u87 87),(R (R (R Z4259 u23 23) u84 84) u87 87),(R (R Z7646 u88 88) u104 104),(R Z347 u87 87)⟩,⟨Z1287,Z5050,Z1287,Z1287⟩,⟨(R u118 Z1986 118),(R Z5507 u124 124),(R u118 Z1986 118),(R u118 Z1986 118)⟩,⟨(R u107 Z3037 107),Z6312,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u43 Z519 43),Z4536,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1411,(R Z5129 u78 78),Z1411,Z1411⟩,⟨(R u107 Z2237 107),Z5596,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3376,(R Z6758 u104 104),Z3376,Z3376⟩⟩,⟨⟨(R Z747 u16 16),Z4811,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u30 Z1532 30),Z5236,(R u30 Z1532 30),(R u30 Z1532 30)⟩,⟨(R Z2381 u78 78),(R Z5751 u124 124),(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3616,Z6946,Z3616,Z3616⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32426 ok32426)
