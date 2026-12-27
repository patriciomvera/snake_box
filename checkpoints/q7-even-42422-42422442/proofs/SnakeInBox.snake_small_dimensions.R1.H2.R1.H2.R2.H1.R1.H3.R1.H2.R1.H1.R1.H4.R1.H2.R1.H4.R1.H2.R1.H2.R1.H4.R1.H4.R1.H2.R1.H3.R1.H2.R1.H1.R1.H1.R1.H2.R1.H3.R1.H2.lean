import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s14398 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 846764700271607820) (lf 155653) (lf 155653)) (lf 16040468651) (lf 123709622460577) (lf 13087473688)) (node (node (lf 24740957921293) (lf 6936741474914936373286) (lf 24740957921293) (lf 24740957921293)) (lf 68723570810909) (lf 68726792233005) (lf 10200989720)) (node (lf 810731505810817156) (lf 100344827939107644646129676) (lf 8523849825) (lf 98964368425004)) (node (lf 10847144904496058220550) (lf 9003002018649834406036) (lf 3178821) (lf 123159127523406))) (node (node (node (lf 4630585349) (lf 7231970430594467725324) (lf 4630585349) (lf 4630585349)) (lf 1450129) (lf 1925315) (lf 954875284275494988)) (node (node (lf 43432789794823) (lf 8781496949281563050026) (lf 43432789794823) (lf 43432789794823)) (lf 55530505183301) (lf 16040943823) (lf 12080021532)) (node (lf 10330573028832560971784) (lf 61028197556239) (lf 3408145) (lf 123157382692916)) (node (lf 57727649128485) (lf 6510288981) (lf 3539279) (lf 1032316))) (node (node (node (lf 1006706695) (lf 8781496933888400261134) (lf 1006706695) (lf 1006706695)) (lf 33538930286629) (lf 16443613413) (lf 83572547584016)) (node (node (lf 44533509398541) (lf 936852081955274808) (lf 44533509398541) (lf 44533509398541)) (lf 13893165191) (lf 1117027414004498612) (lf 8456077342)) (node (lf 10478164998020038606860) (lf 44535388905489) (lf 3408159) (lf 109959619084346)) (node (lf 1044931881915957412) (lf 14564270233) (lf 3408225) (lf 6936606350433440595976))) (node (node (node (lf 110512261177481) (lf 6936723459416915230756) (lf 110512261177481) (lf 110512261177481)) (lf 846776247694688404) (lf 13282196222757367775272) (lf 112159850332176)) (node (lf 10134659219) (lf 8560262142083443769540) (lf 2056315) (lf 14227767326)) (node (lf 1351843) (lf 696403) (lf 3211569) (lf 123158724870216)) (node (lf 59926403964965) (lf 6241820701) (lf 3449251) (lf 846751500763332616)))) (node (node (node (node (lf 77978150488493595035746308) (lf 6493992581253686394892) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 1958059) (lf 1013431976714698912) (lf 1597468)) (node (node (lf 81000834017446539126980612) (lf 7674692302657953431590) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 1548468) (lf 13429788191944845393964) (lf 113259898847256)) (node (lf 2080579607) (lf 130306155323533) (lf 3187075) (lf 112158642372652)) (node (lf 26940786663461) (lf 680007) (lf 3408201) (lf 1117005965608026190))) (node (node (node (lf 4630683653) (lf 8781496932788888633356) (lf 4630683653) (lf 4630683653)) (lf 98968060313746) (lf 7315726437) (lf 14227767331)) (node (node (lf 9731956871) (lf 846773490995888176) (lf 9731956871) (lf 9731956871)) (lf 117111747322053) (lf 16443662515) (lf 13690830876)) (node (lf 972861642219094152) (lf 100949364644900102929465358) (lf 3195157) (lf 13422362678)) (node (lf 31339370061833) (lf 6510288921) (lf 3424597) (lf 1004399484933111844))) (node (node (node (lf 11208302727) (lf 8560081965106489327636) (lf 11208302727) (lf 11208302727)) (lf 64325255864341) (lf 16443547813) (lf 79173293162512)) (node (node (lf 79724190736521) (lf 1098981670956531768) (lf 79724190736521) (lf 79724190736521)) (lf 57729259970569) (lf 16712130803) (lf 475166)) (node (lf 1288081172555055126) (lf 114912858317001) (lf 3522847) (lf 14227767354)) (node (lf 58827831877675) (lf 680011) (lf 3178857) (lf 7674512142180183867400))) (node (node (node (lf 7379454317793767399558) (lf 6936768495413189017636) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 66524279136281) (lf 1117020816129425576) (lf 116557896908816)) (node (lf 1220629) (lf 5302231115) (lf 16846307562) (lf 1015838)) (node (lf 1351717) (lf 1728707) (lf 3227955) (lf 1117002667073142856)) (node (lf 33538393350181) (lf 15101305045) (lf 3391869) (lf 8560136001704948105224)))) (node (node (node (node (lf 1597573) (lf 6494019602851450667020) (lf 1597573) (lf 1597573)) (lf 1071953479747289230) (lf 876647) (lf 1597470)) (node (node (lf 918813498284261508) (lf 6936768498711723900970) (lf 918813498284261508) (lf 918813498284261508)) (lf 12617908384) (lf 130307833233612) (lf 123155503644696)) (node (lf 10268893319) (lf 8707854109071898132676) (lf 3293443) (lf 15033172012)) (node (lf 31339370061863) (lf 2023641) (lf 3391821) (lf 14228095060))) (node (node (node (lf 11074084997) (lf 6936723447322287325198) (lf 11074084997) (lf 11074084997)) (lf 1482805) (lf 7315693637) (lf 15033720928)) (node (node (lf 9346855575561) (lf 8707709976285125509168) (lf 9346855575561) (lf 9346855575561)) (lf 8412634141899923931268) (lf 68727329300565) (lf 13825064988)) (node (lf 1946378251) (lf 8781650092566125297806) (lf 3424537) (lf 13825065014)) (node (lf 92919941079177) (lf 15101272277) (lf 3424599) (lf 1004399485335765034))) (node (node (node (lf 1122313) (lf 1062939682751217700) (lf 1122313) (lf 1122313)) (lf 134702859460787) (lf 7449927719) (lf 9664036880)) (node (node (lf 114908697043081) (lf 8707800054874742849596) (lf 114908697043081) (lf 114908697043081)) (lf 99135754527527676485877768) (lf 66528440295481) (lf 13422362654)) (node (lf 123705863905425) (lf 114912858284177) (lf 3211559) (lf 136347764326458)) (node (lf 10994736881380117200906) (lf 104576584825608356753915930) (lf 3195245) (lf 7674584199774221926408))) (node (node (node (lf 2885787659) (lf 9002812838871671652388) (lf 2885787659) (lf 2885787659)) (lf 33539064487979) (lf 7315742763) (lf 9664708624)) (node (lf 46732801187861) (lf 1679437) (lf 8389566525) (lf 954855485616783400)) (node (lf 99517145063557) (lf 64327135043605) (lf 3277113) (lf 123158993305676)) (node (lf 59927477755949) (lf 778319) (lf 3359103) (lf 8560226073697495678984)))) (node (node (node (node (lf 1597587) (lf 8560081960708442816524) (lf 1597587) (lf 1597587)) (lf 1369121227708629008) (lf 1925349) (lf 1335350)) (node (node (lf 112159850864772) (lf 7231970447087142141994) (lf 112159850864772) (lf 112159850864772)) (lf 1630403) (lf 69826438324303) (lf 1116976278794076184)) (node (lf 10330428896601853558792) (lf 8707854109071898083468) (lf 3195149) (lf 109963242962996)) (node (lf 57728185999399) (lf 2023623) (lf 3539277) (lf 15033401440))) (node (node (node (lf 13221601413) (lf 846754799298215950) (lf 13221601413) (lf 13221601413)) (lf 64325255864371) (lf 15906709733) (lf 1597564)) (node (node (lf 44531361898505) (lf 846774590507515954) (lf 44531361898505) (lf 44531361898505)) (lf 5302198343) (lf 112434676543674628493180980) (lf 1015836)) (node (lf 33537050976269) (lf 44535523156041) (lf 3473693) (lf 1015862)) (node (lf 97318121808009) (lf 15101272265) (lf 3440987) (lf 846773493344731184))) (node (node (node (lf 110511187370119) (lf 846773497706807344) (lf 110511187370119) (lf 110511187370119)) (lf 103915996881045) (lf 15503777959) (lf 9664118800)) (node (lf 114910844690577) (lf 114912455598217) (lf 136905708437736) (lf 13690830878)) (node (lf 303139) (lf 123709085524113) (lf 3162411) (lf 113263120072776)) (node (lf 26941055131661) (lf 6510321749) (lf 3195253) (lf 7674611221371986198536))) (node (node (node (lf 10403029131) (lf 8560136017098110894116) (lf 10403029131) (lf 10403029131)) (lf 33539064438813) (lf 15906726091) (lf 83571339673624)) (node (lf 117110136283283) (lf 59928551661581) (lf 8523833455) (lf 11275305000)) (node (lf 8412526037914533249156) (lf 102762974726246480931749908) (lf 3178813) (lf 1117004866096398412)) (node (lf 59926403915789) (lf 1827023) (lf 3506559) (lf 720654015100207116))))) (node (node (node (node (node (lf 286725) (lf 882793497290637324) (lf 286725) (lf 286725)) (lf 1450151) (lf 1013431976714764496) (lf 107212585271320)) (node (node (lf 42333143965709) (lf 6936768496512700645414) (lf 42333143965709) (lf 42333143965709)) (lf 68723570745373) (lf 13429788191944845590604) (lf 83571205685272)) (node (lf 954846693886673028) (lf 100344827939109294114897932) (lf 8523817057) (lf 442412)) (node (lf 11342766215) (lf 9002984002601856041108) (lf 3227973) (lf 136353267253326))) (node (node (node (lf 1409392645) (lf 7674692288364302270476) (lf 1409392645) (lf 1409392645)) (lf 11879653521) (lf 1990851) (lf 13691805772)) (node (node (lf 9961376916589078724614) (lf 9002857878166480322602) (lf 9961376916589078724614) (lf 9961376916589078724614)) (lf 42336097181701) (lf 131407344877774) (lf 442396)) (node (lf 88520954912905) (lf 61028197523471) (lf 3457297) (lf 12080611380)) (node (lf 31338833158153) (lf 5973385289) (lf 3244369) (lf 136347898577016))) (node (node (node (lf 2617319431) (lf 1062937482922655764) (lf 2617319431) (lf 2617319431)) (lf 64325524332597) (lf 15906676933) (lf 684626316653428752)) (node (node (lf 44533509398537) (lf 1044938474622779448) (lf 44533509398537) (lf 44533509398537)) (lf 1646665) (lf 1103514964915290292) (lf 12080021534)) (node (lf 85837127663780156267462668) (lf 53331750395921) (lf 3440927) (lf 13690830906)) (node (lf 1044931881915957384) (lf 16711884953) (lf 3440993) (lf 7674476113383164837896))) (node (node (node (lf 110512261243017) (lf 6494019616045590200356) (lf 110512261243017) (lf 110512261243017)) (lf 1098981675319574692) (lf 13282196222757233557544) (lf 918813497277120528)) (node (lf 10403094675) (lf 7969930299079227113608) (lf 8523849851) (lf 116556554731550)) (node (lf 1368227) (lf 942163) (lf 3244337) (lf 136352864600136)) (node (lf 33538124898317) (lf 8389369933) (lf 3187075) (lf 936823494652919816)))) (node (node (node (node (lf 1106053) (lf 6936714439023520940044) (lf 1106053) (lf 1106053)) (lf 1368207) (lf 1013431976446263456) (lf 109964249595934)) (node (node (lf 112709673787531) (lf 8560136018197622521894) (lf 112709673787531) (lf 112709673787531)) (lf 1548465) (lf 13429788191944442740780) (lf 927825094444171288)) (node (lf 3691192343) (lf 121509793800333) (lf 3219847) (lf 13825065004)) (node (lf 31338833174565) (lf 581655) (lf 3424585) (lf 113258154393678))) (node (node (node (lf 4630814725) (lf 9002857861673805905932) (lf 4630814725) (lf 4630814725)) (lf 133052988022946) (lf 7852597349) (lf 14227767363)) (node (node (lf 13892722831) (lf 7231970450385677025328) (lf 13892722831) (lf 13892722831)) (lf 125908377247941) (lf 2007157) (lf 1117004865827602460)) (node (lf 972865490711134344) (lf 100949364644900102929432590) (lf 3277077) (lf 13690830902)) (node (lf 57728186064937) (lf 8120901705) (lf 3473749) (lf 1004406082002976804))) (node (node (node (lf 11208417415) (lf 8707709960891962720276) (lf 11208417415) (lf 11208417415)) (lf 64325524299813) (lf 15369543845) (lf 92368640737296)) (node (node (lf 88520417992845) (lf 7674728343549600366652) (lf 88520417992845) (lf 88520417992845)) (lf 57729796874249) (lf 16712130791) (lf 136347495383070)) (node (lf 1288081172555055118) (lf 123709085573325) (lf 3178789) (lf 15033172026)) (node (lf 10994520700901422022666) (lf 679963) (lf 3228009) (lf 846764700003172360))) (node (node (node (lf 7379454317793767399556) (lf 8707655926492527198244) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 66524279021593) (lf 1049465172316979368) (lf 123154966773776)) (node (lf 46731190509587) (lf 99740291179273090748661770) (lf 8389615733) (lf 1032222)) (node (lf 88253503491431971867082756) (lf 1990867) (lf 3178809) (lf 109959619510344)) (node (lf 26941055082509) (lf 15101305037) (lf 3416479) (lf 8707709954294892953608)))) (node (node (node (node (lf 1597575) (lf 6936741460621285212172) (lf 1597575) (lf 1597575)) (lf 1450033) (lf 942183) (lf 10939760670)) (node (node (lf 918813498284261508) (lf 8707655929791062081578) (lf 918813498284261508) (lf 918813498284261508)) (lf 565315) (lf 15906717900) (lf 136349643374616)) (node (lf 1253401) (lf 8117504253868195217548) (lf 3227913) (lf 16643981356)) (node (lf 26940786663433) (lf 1777815) (lf 3440973) (lf 14228111444))) (node (node (node (lf 13221568645) (lf 6936741461720796839950) (lf 13221568645) (lf 13221568645)) (lf 33538930286643) (lf 7315693605) (lf 15033172035)) (node (node (lf 26939175854093) (lf 8781496952580097933360) (lf 26939175854093) (lf 26939175854093)) (lf 8412670170696942895236) (lf 68727329169461) (lf 14227767324)) (node (lf 3959660571) (lf 8781650092566125265038) (lf 3375389) (lf 14227767350)) (node (lf 128104447402149) (lf 14564368585) (lf 3539287) (lf 1004406082405629994))) (node (node (node (lf 40133852274697) (lf 846768000148668454) (lf 40133852274697) (lf 40133852274697)) (lf 99517816152213) (lf 16040927463) (lf 79173293277200)) (node (node (lf 114909770817677) (lf 8707908141265799938108) (lf 114909770817677) (lf 114909770817677)) (lf 99135754527527676485861384) (lf 8121131065) (lf 1117002666804314142)) (node (lf 15100813465) (lf 123709085573265) (lf 3227943) (lf 8456732730)) (node (lf 128654337392778) (lf 1810635) (lf 3342703) (lf 6936723444023752441864))) (node (node (node (lf 5033271307) (lf 846766893926121508) (lf 5033271307) (lf 5033271307)) (lf 11585104750433446281242) (lf 7449960491) (lf 79173293932560)) (node (lf 83418980840614172431630340) (lf 59928820162629) (lf 8389500989) (lf 11274649640)) (node (lf 810740302977712260) (lf 102762974726248130400632900) (lf 3359035) (lf 136353133035596)) (node (lf 59926672416781) (lf 1040479) (lf 3383707) (lf 8707800026287440527368)))) (node (node (node (node (lf 7158066364012550996100) (lf 8707655913298387664908) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 167129056083984) (lf 1990885) (lf 1597494)) (node (node (lf 1171471) (lf 7674692304856976687146) (lf 1171471) (lf 1171471)) (lf 1663171) (lf 69826438291535) (lf 83571340443672)) (node (lf 10330573011789929414664) (lf 1695823) (lf 3162383) (lf 112162266251316)) (node (lf 57727112241161) (lf 1630359) (lf 3359055) (lf 15033417824))) (node (node (node (lf 11074183301) (lf 7674692289463813898254) (lf 11074183301) (lf 11074183301)) (lf 33538661834789) (lf 16443580645) (lf 1597566)) (node (node (lf 44533509398543) (lf 1098976173398360114) (lf 44533509398543) (lf 44533509398543)) (lf 6912811079) (lf 112434676557187076642734132) (lf 1032220)) (node (lf 10478020865789331144716) (lf 44535523155985) (lf 3490077) (lf 1032246)) (node (lf 128104984289445) (lf 16711950553) (lf 3539291) (lf 1004406082808283184))) (node (node (node (lf 84122371432581) (lf 103364830920760) (lf 84122371432581) (lf 84122371432581)) (lf 134702859460773) (lf 1908841) (lf 79173293391888)) (node (lf 6493974569610265067656) (lf 128106595131529) (lf 136905708437720) (lf 112158642372638)) (node (lf 319523) (lf 1008921229322190992) (lf 3195179) (lf 927851482857455688)) (node (lf 59926672416811) (lf 6510321693) (lf 3228021) (lf 6936768480020026228744))) (node (node (node (lf 11476770955) (lf 8707709969688055742500) (lf 11476770955) (lf 11476770955)) (lf 68723570860077) (lf 15906726059) (lf 10200907800)) (node (lf 99516071190661) (lf 100344237589254090412032012) (lf 8523800687) (lf 11275321384)) (node (lf 1026919682161262724) (lf 134704470204565) (lf 3244349) (lf 112158642765900)) (node (lf 59927477723149) (lf 1843297) (lf 107212047630352) (lf 6936615359831718608908))))) (node (node (node (node (node (lf 90119) (lf 1062937482385784844) (lf 90119) (lf 90119)) (lf 1400999) (lf 8302034753247350751392) (lf 13086474268)) (node (node (lf 42334217707533) (lf 846767993437749286) (lf 42334217707533) (lf 42334217707533)) (lf 11658617006051033448476) (lf 13429788191944845590572) (lf 112160387203096)) (node (lf 954862087049461892) (lf 130305886871693) (lf 8389599329) (lf 13422362668)) (node (lf 1035920284480454790) (lf 9003002017000365523092) (lf 3260741) (lf 13825441870))) (node (node (node (lf 2483134469) (lf 8560136003903971360780) (lf 2483134469) (lf 2483134469)) (lf 92487031319406406334308386) (lf 8929278100447367282850) (lf 112163273277516)) (node (node (lf 9961593089371192508422) (lf 8707800044979138199594) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 97926681079912863791333380) (lf 7852679219) (lf 475164)) (node (lf 720660063086346376) (lf 100949364644900102929465414) (lf 3522833) (lf 12080627764)) (node (lf 57728185999397) (lf 8120901717) (lf 3375445) (lf 950373879711924232))) (node (node (node (lf 2617368583) (lf 6936723450620822208532) (lf 2617368583) (lf 2617368583)) (lf 31339638464533) (lf 15906676901) (lf 9663905808)) (node (node (lf 10035389073414974177288) (lf 1062952873400696888) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 57729796874309) (lf 2023543) (lf 442398)) (node (lf 10478164998020038557708) (lf 53331750363153) (lf 3473695) (lf 112158508154938)) (node (lf 1400875) (lf 761931) (lf 3514795) (lf 6936615357632695353352))) (node (node (node (lf 7379382255801213173892) (lf 6936741473815424745508) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1098981675319459988) (lf 136904835899561) (lf 113259361976336)) (node (lf 12013707411) (lf 8560262142083443769480) (lf 8389615675) (lf 15033171998)) (node (lf 1400995) (lf 679955) (lf 3162419) (lf 13422788680)) (node (lf 59927477723179) (lf 6241755165) (lf 3219847) (lf 7231970428395444469768)))) (node (node (node (node (lf 1138821) (lf 8707601870102859120652) (lf 1138821) (lf 1138821)) (lf 1958055) (lf 843877) (lf 112163272884254)) (node (node (lf 112709673787525) (lf 8707709970787567370278) (lf 112709673787525) (lf 112709673787525)) (lf 1548449) (lf 130307833233612) (lf 927825094578389016)) (node (lf 3691241495) (lf 130305886822541) (lf 3252619) (lf 14227767340)) (node (lf 22542605918217) (lf 103367511432038938879508502) (lf 3195211) (lf 123159530176596))) (node (node (node (lf 9463472261) (lf 8707745985290935238668) (lf 9463472261) (lf 9463472261)) (lf 1089970077883973778) (lf 7047258181) (lf 14228676692)) (node (node (lf 927820697673220230) (lf 7674692308155511570480) (lf 927820697673220230) (lf 927820697673220230)) (lf 8412670172896167502018) (lf 68727329415253) (lf 112158508154908)) (node (lf 972865490711117960) (lf 8781650092566125297862) (lf 3375385) (lf 112158508154934)) (node (lf 57727649128457) (lf 5973286937) (lf 3539285) (lf 846767994981285926))) (node (node (node (lf 13356032135) (lf 765702107344224292) (lf 13356032135) (lf 13356032135)) (lf 103915996995749) (lf 7449944167) (lf 810727101253910544)) (node (node (lf 88520417992841) (lf 8707746011679214305340) (lf 88520417992841) (lf 88520417992841)) (lf 99135754527527676485877828) (lf 2039929) (lf 8321974302)) (node (lf 1288081172555022350) (lf 114912858316945) (lf 3227941) (lf 1015866)) (node (lf 10994736881380184383522) (lf 614427) (lf 3260777) (lf 936836692550746120))) (node (node (node (lf 1138699) (lf 801730897383931940) (lf 1138699) (lf 1138699)) (lf 11511308765289750364200) (lf 1925227) (lf 136349106503696)) (node (lf 29139004497941) (lf 13893214411) (lf 8389615725) (lf 136347764326430)) (node (lf 88255274414894044227608610) (lf 1728659) (lf 3211577) (lf 113263388508236)) (node (lf 59926672416805) (lf 14832804045) (lf 3441021) (lf 8781496930589865377800)))) (node (node (node (node (lf 1204363) (lf 8707628891700623392780) (lf 1204363) (lf 1204363)) (lf 1369121227708629008) (lf 942187) (lf 13087244318)) (node (node (lf 112159850864778) (lf 6936777505910978658346) (lf 112159850864778) (lf 112159850864778)) (lf 614467) (lf 15906668748) (lf 10201563160)) (node (lf 31337759301641) (lf 8707800064226900869260) (lf 3293449) (lf 1015852)) (node (lf 57727649128487) (lf 2023635) (lf 3457357) (lf 1117009264142909524))) (node (node (node (lf 10000375941) (lf 6936768483318561112078) (lf 10000375941) (lf 10000375941)) (lf 31339638579237) (lf 7852564549) (lf 15033983072)) (node (node (lf 44531361898509) (lf 9002857881465015205936) (lf 44531361898509) (lf 44531361898509)) (lf 8412670172895966150788) (lf 112434676557187077582389300) (lf 15033171996)) (node (lf 3959676955) (lf 8781650092016033906830) (lf 3391773) (lf 15033172022)) (node (lf 128104984289447) (lf 16711885013) (lf 3359067) (lf 846773492539424816))) (node (node (node (lf 79790579942186610048679940) (lf 846770199171924010) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 134702322573477) (lf 15638257831) (lf 98965710602256)) (node (node (lf 114909770817673) (lf 8781713131959281877052) (lf 114909770817673) (lf 114909770817673)) (lf 128106595147913) (lf 66528306077753) (lf 109959484866590)) (node (lf 15100813457) (lf 123709085556937) (lf 3309863) (lf 112163608428616)) (node (lf 26941055131685) (lf 9224371956932425629850) (lf 3482023) (lf 7674593206973476683784))) (node (node (node (lf 2885804043) (lf 1098968476816965668) (lf 2885804043) (lf 2885804043)) (lf 11585104750433446215706) (lf 16040960235) (lf 10200776728)) (node (lf 83418980840616371454885892) (lf 44535388872717) (lf 68727329366077) (lf 1116985074618040360)) (node (lf 1026919682362613922) (lf 102762089264516544363790356) (lf 3391803) (lf 13691224140)) (node (lf 33538124849165) (lf 778271) (lf 3408255) (lf 8781587002582412951560)))) (node (node (node (node (lf 1089541) (lf 6936777489418304241676) (lf 1089541) (lf 1089541)) (lf 1369121227708629008) (lf 1876163) (lf 1597498)) (node (node (lf 43432789811215) (lf 8560136020396645777450) (lf 43432789811215) (lf 43432789811215)) (lf 1613893) (lf 1648386740300103782) (lf 245788)) (node (lf 10330573028832560988180) (lf 61028331806791) (lf 3211535) (lf 113261777895476)) (node (lf 31339370061861) (lf 2023575) (lf 3440975) (lf 16644014200))) (node (node (node (lf 13221666949) (lf 8560136005003482988558) (lf 13221666949) (lf 13221666949)) (lf 64325524299827) (lf 15638241477) (lf 13087260796)) (node (node (lf 26939175837705) (lf 8707709977384637136946) (lf 26939175837705) (lf 26939175837705)) (lf 4899528711) (lf 136905641205941) (lf 136347764326428)) (node (lf 10478164980977407000588) (lf 44535523123217) (lf 3522845) (lf 136347764326454)) (node (lf 128104447385737) (lf 15101272217) (lf 3318163) (lf 1062957271447396420))) (node (node (node (lf 92919001391241) (lf 1062952876890751036) (lf 92919001391241) (lf 92919001391241)) (lf 134702859460757) (lf 66527500509225) (lf 109960827043856)) (node (lf 7674638247921714299016) (lf 128107132035209) (lf 136905708339416) (lf 13825064990)) (node (lf 352291) (lf 1008921229322158224) (lf 3244331) (lf 116561655005256)) (node (lf 33538124898341) (lf 6241820749) (lf 3277173) (lf 7674638242969750470664))) (node (node (node (lf 13624254603) (lf 8781496945983028166692) (lf 13624254603) (lf 13624254603)) (lf 68723570860061) (lf 16040943787) (lf 98966247473176)) (node (lf 117110136316053) (lf 100344827885064449117683724) (lf 14093884496544902529118) (lf 98959939239980)) (node (lf 10846928731713944436742) (lf 9003002018649834406084) (lf 3350935) (lf 116562057658446)) (node (lf 1450155) (lf 12986944728738600517712) (lf 918841536031588368) (lf 8707502790911056789516))))) (node (node (node (node (node (lf 155655) (lf 6272631652368769122316) (lf 155655) (lf 155655)) (lf 1400975) (lf 1013431976714764448) (lf 112163272884252)) (node (node (lf 42334217805837) (lf 7231970444888118886438) (lf 42334217805837) (lf 42334217805837)) (lf 11658900734476825231388) (lf 13429720636300764741676) (lf 918817895323631640)) (node (lf 1237015) (lf 130306155323589) (lf 3162371) (lf 13690830892)) (node (lf 1384489) (lf 729111) (lf 3342661) (lf 13825458254))) (node (node (node (lf 2483200005) (lf 8707709956493916209164) (lf 2483200005) (lf 2483200005)) (lf 92487031301390908245950482) (lf 1876069) (lf 13826023502)) (node (node (lf 9731956875) (lf 6936777509209513541680) (lf 9731956875) (lf 9731956875)) (lf 97926681115943859833552900) (lf 16577896691) (lf 13422362652)) (node (lf 972865490711134356) (lf 100948774286038799349235726) (lf 3178773) (lf 475190)) (node (lf 57727112224777) (lf 5973385241) (lf 3391829) (lf 1004396186398179364))) (node (node (node (lf 9597689991) (lf 6936768486617095995412) (lf 9597689991) (lf 9597689991)) (lf 64325255864357) (lf 16443547845) (lf 9663922192)) (node (node (lf 10035389090457605734408) (lf 1071960072789655608) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 44535120437257) (lf 8523800631) (lf 116553870163998)) (node (lf 10551960965571011592206) (lf 12396576851988690042896) (lf 3490079) (lf 112158642372666)) (node (lf 32438613270539) (lf 761883) (lf 3309923) (lf 7674485120582419595272))) (node (node (node (lf 7379454313395251101828) (lf 8707628904894762926116) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 31339772796967) (lf 136904835670185) (lf 927820696531877904)) (node (lf 12013756563) (lf 1663051) (lf 8523833403) (lf 16643981342)) (node (lf 1466531) (lf 1745107) (lf 3195187) (lf 13422805064)) (node (lf 59926403964941) (lf 8389369885) (lf 3375485) (lf 7674692286165279014920)))) (node (node (node (node (lf 1204357) (lf 6936723446222775697420) (lf 1204357) (lf 1204357)) (lf 1958031) (lf 876645) (lf 116561319460894)) (node (node (lf 79174300680324) (lf 8781496947082539794470) (lf 79174300680324) (lf 79174300680324)) (lf 1450145) (lf 15906717924) (lf 116558433779736)) (node (lf 10268893331) (lf 130306960629901) (lf 3285391) (lf 116556554731564)) (node (lf 57727112241189) (lf 1777863) (lf 3375437) (lf 136353669906516))) (node (node (node (lf 10000343173) (lf 6936714440123032567822) (lf 10000343173) (lf 10000343173)) (lf 1089970077883973778) (lf 7852630117) (lf 15033172003)) (node (node (lf 1187857) (lf 8560136023695180660784) (lf 1187857) (lf 1187857)) (lf 7822338331541218279556) (lf 68727597867093) (lf 112158642372636)) (node (lf 2080612379) (lf 8191291231262545068174) (lf 3408153) (lf 112158642372662)) (node (lf 57728185999369) (lf 8120901657) (lf 3359063) (lf 846767995786592294))) (node (node (node (lf 7305658333200028598407) (lf 846766900637040676) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 103915996995733) (lf 7047274535) (lf 918813493921415184)) (node (node (lf 88520417976457) (lf 8781532987974186729532) (lf 88520417976457) (lf 88520417976457)) (lf 99135164195684672269221896) (lf 8121147497) (lf 8456192030)) (node (lf 10805780625) (lf 123709085573321) (lf 3162407) (lf 1032250)) (node (lf 10994736873683535806474) (lf 1007643) (lf 3309929) (lf 6936714436824497684488))) (node (node (node (lf 1006739467) (lf 6936777502612443775012) (lf 1006739467) (lf 1006739467)) (lf 11511308765289616048152) (lf 7449976939) (lf 9664692240)) (node (lf 46731190542357) (lf 13893197963) (lf 8389566573) (lf 8456732702)) (node (lf 88255274414891845003001860) (lf 1744981) (lf 3227961) (lf 116561923440716)) (node (lf 33538393350157) (lf 794719) (lf 3506557) (lf 7674728314962298044424)))) (node (node (node (node (lf 1597579) (lf 6936768482219049484300) (lf 1597579) (lf 1597579)) (lf 167129056116776) (lf 106994141370981130044981282) (lf 112163272884268)) (node (node (lf 112159649513604) (lf 846770192461004842) (lf 112159649513604) (lf 112159649513604)) (lf 1614019) (lf 1957999) (lf 10201579544)) (node (lf 31337759285257) (lf 8707854109071898132620) (lf 3326217) (lf 1032236)) (node (lf 31338833174537) (lf 2023647) (lf 3490125) (lf 136354475212896))) (node (node (node (lf 11074117765) (lf 6936777490517815869454) (lf 11074117765) (lf 11074117765)) (lf 31339638579221) (lf 7852564517) (lf 16644595832)) (node (node (lf 26939175854089) (lf 8707800048277673082928) (lf 26939175854089) (lf 26939175854089)) (lf 1630279) (lf 112434528969722038816768052) (lf 16643981340)) (node (lf 10403070090) (lf 1712209) (lf 3440925) (lf 16643981366)) (node (lf 128104447402121) (lf 14564368537) (lf 3391835) (lf 950362887279837232))) (node (node (node (lf 79791760605864921497911300) (lf 1062942981286101034) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 134702322573461) (lf 16577781927) (lf 810727106085814288)) (node (node (lf 114910844559497) (lf 9003074060844199149628) (lf 114910844559497) (lf 114910844559497)) (lf 128107132035269) (lf 8121032761) (lf 109959619084318)) (node (lf 123156108083344) (lf 123709085556881) (lf 3326247) (lf 918844283602698312)) (node (lf 33538393350187) (lf 1810525) (lf 3178869) (lf 6936741458422261956616))) (node (node (node (lf 9597722763) (lf 7674692301558441803812) (lf 9597722763) (lf 9597722763)) (lf 1548349) (lf 16846266603) (lf 10200793112)) (node (lf 99516071190675) (lf 59928820162573) (lf 114852565098911132447113276) (lf 123156577386536)) (node (lf 1026913085091496068) (lf 102762974726248130400632852) (lf 3506491) (lf 13691240524)) (node (lf 59927477723173) (lf 1843423) (lf 3441023) (lf 9002947931467330224136)))) (node (node (node (node (lf 872488965) (lf 846753699786588172) (lf 872488965) (lf 872488965)) (lf 1450153) (lf 1990891) (lf 954875282128011340)) (node (node (lf 43432789794827) (lf 8707709972986590625834) (lf 43432789794827) (lf 43432789794827)) (lf 46734412161093) (lf 1648378493627318350) (lf 360476)) (node (lf 10330573028832560988168) (lf 61028331806735) (lf 3293455) (lf 116560312827956)) (node (lf 26940786647049) (lf 9076798002143725928598) (lf 3457359) (lf 16644030584))) (node (node (node (lf 13221798021) (lf 8707709957593427836942) (lf 13221798021) (lf 13221798021)) (lf 64324987412517) (lf 15638241445) (lf 7526956208386795044880)) (node (node (lf 44531361882121) (lf 9002857882564526833714) (lf 44531361882121) (lf 44531361882121)) (lf 13893181639) (lf 136905641074869) (lf 360478)) (node (lf 10478164998020038606868) (lf 53331750412305) (lf 3359007) (lf 109959484866618)) (node (lf 792726454291169416) (lf 16711885001) (lf 3375457) (lf 6051162634893771505672))) (node (node (node (lf 110511187435657) (lf 1062957274937262148) (lf 110511187435657) (lf 110511187435657)) (lf 134702322458773) (lf 13282196222757368004648) (lf 900799098767605776)) (node (lf 3422724115) (lf 128107668906121) (lf 136905574121688) (lf 113258154016798)) (node (lf 417827) (lf 1008921229187940496) (lf 3178801) (lf 954873080487510088)) (node (lf 24741897609229) (lf 8389369941) (lf 3252619) (lf 7674647250169005228040))) (node (node (node (lf 1155085) (lf 9002857874867945439268) (lf 1155085) (lf 1155085)) (lf 33538661785629) (lf 15772246187) (lf 810731504132325400)) (node (lf 117110136283269) (lf 100344827939109294114947084) (lf 8523849849) (lf 918833285130780716)) (node (lf 10847144912192706764834) (lf 8117540287063797563540) (lf 3547567) (lf 954876379022393422)) (node (lf 11879669903) (lf 123709890896033) (lf 918841536568459288) (lf 7674512144379207122956))))))
set_option maxRecDepth 524288 in
private def p14398 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1f743f1816101e6070c21f817b0faa099c3ef824d0fce09543fb82a70f92072c00081870abe15e410a80f504d702bc09c808f0f85072e20c81ca81eb000411680f48397240c0e587df001a058407981c3087e05ec12682250002061c21a85590a1215e412987c904aa0dbc3ea87d911f61f1c03b826a886b0dbc03682250faa1f640ae800101e6061c0e7841108e623ec217436f83961f7c036800d044a1f640ae8001045a05842a785510a12142c2bc85d70ab6073c207841508e21fcc222817b04a6093412a87c90fce1fdc278826b06de12e20e5c06d044a1f543ec815d000208b421a85510a16156c2b381cb039e09c420a84710fce1fcc22282590f921f8c06f8267044d10d60368007044a10d2003c2250faa1f640ae800101e6061c11684110826073c2ad855d0a1614343f185510ad2099c003817c886b1f543ec815d01e6061c480817e885f1fd4213c20f0f8d106603682250fb205740008411039e1564284855f0002246407942a784a624043ef42858a0e0022134c28d0f990896134815b000203cc0c389030fba081c3e389170005057e3e18001045a240c3ee87c701ba02cc326402982b6099c1124003808a000c0c0402382b6060402282070f8d000648187dd000211143f981db0fb210640b081f30f8601ec0e9400388a208243fa400180021f9c48187dd03e21fcc0eb890e8003240c3ee816104b21f240af800100060074011802902f61f0c3f782a70fe6076c14287d8854f0c3424a428584b61fdc12687df094a1f8c0798187045a240c3ee807b011e02bc10d855f0a121594113826704d308143ea415f84b21f2448187dd02c20a143f981f303b61f0c3ec803700f605ec0478097015e0bc412687df01be096c3fb84a502be1fcc21787e300f603cc0c3822d12061f740b0826903a611b423e87f50436157c2b085630a12142c28685650ba2172c113848304ce12bc47e87d484d31fcc21780f3030e08b448187dd0436037c252815f0abe1584284850b0aca14a42ec8268850b09643e4822d02c20a143e1803702f6096c12687f70fbe1f8c1b7849505e20c343f784350a1e0a9a1b8c91504350dbe1b783710fde0a5c15ac30d05690a9e149843506e20a9a12cc161007609640bd428592061f740ec890e81e7240c3ee816101e60a140bb80370f86076448987d8850b03cc48287ef052608b448187dd084e111422487f30fee07cc0ed81f10f861f643f38037124201ec12c824d0f921f7c3f1809706e200a4178850f054d03ce3f182850fee03cc21a89050fdd09ae3e187e70fee08b409c80f589e20a1a079c0f30fce0a143fb84f104d603d2242c297056909ae13587c301e61f9c14287f7045a00fc01d87ef0f9204e41b882870af614342ed84d3097509ae01b80f482eb121410b85530ba103d648187dd02c205dc21f87f103561bca079c2850fee240c3ee81610f4a05d412c87c90fc603cc01b8177120a10fc3f787f106e206ac26a86f1120e1bd2079c1750fc609343ef82590f920a143fb822d0f86008c48287ef052610d41b8850f054e0bc407982f90fe6111424840f38f8624143f782850fee10d40ba82590f92008c1498371045a09343ef87e30a1e0a9c06f84a512061f743ec852b0a12149c2af85d701e603d425b808304d60852295c07102ea09643e4824d0fbe037c14287f7094a057c3f1822d0ab215940e7822708e6099c3fa820d0fa9143e06f84a502be16042c285090a1e159429585dd04d3089c25b826901e505d6116864f0fde05d422287f312421f0c18a82f90dfd24860b0803702e505d60b081748aa717942b04285850a11240b0890502ee003401b87c30fde240c3ee816103a611ec10387f3062a154a142c449045a05843ec815d02ea05dc12f825504b600dc3e487df0fce1f0c138828484570584115491f8bc6153a327c161007e112c0bc455385f2193a124c50d0aa508de01b817a845b08b43ef87e30462058411b82390f921fdc01d844902f508b612487c902c208c401d817b083608b248ec559123714242af82169233061c48182170fb9245e10b89158a9e178c2af4913806e1f0c00689030fba05840f985cd0fe509263f182490fee08c447fc16111fd24462f2855a850b04e403881e3050a072c2c18578921f1f6423d848e921b0584126822a92170a5c01f844b0561107e20f848e92130a5c01f844b0565173623d81d28ae315c428785cd08bd241e1da83828b07178c2ac449188f612421e9c8fb0633153c28485c908bd001e0038226862b0c641e983148953177c2c1422f895208ba482c161007e112c0bb4903851e1f32480c2670fc523fe22484a9045e003c0bd422b845208ac007841b02f523f60d9825b0fe21fdc215844d08bd193e3e182130f8e0374059864e8927124c20c849491f70574022818091f317cc29f48f7871a150c2f085b091eb1b9c336809d0f0523ce1fb83bb080d23c61fb834b05da0cba477c07b011d23b614b837b088e0ad21e0c3c10255118e2f585a688c3118c206846091d70f841ba813d11d316a42f0853691cf0ba417d48e587720fdc1a788e107a6100a471c3f9057e0bb41a4832e91c30afc46fc3f7069e0cba1aac3f706aa0fac20148dd823e14fc2f9852c825b151c2e285f8824b04b41c9812491b70fd409788d9821a052203ec07900fa0f52116c0e50459) (q (ReplayFast.packedGroup 6 0x1012072c16701c914c612a88fe82f705840bd417982c205e2156c29705590ace14b82b282ef05840bb417382c205ca0c2c163030910261fb8408880f0fdc203440387ee100a1c2c36707090dfe1b3837e87070d9c1c142af852e0aba158c29705610cbe1fc832e88170fdc20541d382ca074a198c3f906610cb61fc832c86670fe4199433587f20cd21aac3b906a914ae0a383cd064d0c5e17683168a530fe415f839e8a4f1f04407819b1049149624a85408a430f9c099827d027d05b6259816c8a3317bc25bc5c50b2d0ebe1d783e7096d05b61f3828102d914461fa81090291143e33d80ef0e1914362f0858a8a1715fc29e408d811a006a1bac36106e9142604181408273212440c8139115d12e61f284b88a0f0f0c26d416d81e205b2004c0090b7a144226fc05f024913661fa88d88993056429043878afe1492090c5f30b350466090838702310df61b3837c804b0d9c012439387260e7426d411d874e047225dc88d05ee203a25bc36101de12da07cc0ff01f2006a25cc0830279007600e855a896f12bc1bb446987ee11a2252c05f078112562f5857488db0d8414f837288d30ef420344598be616bc1c644378baa167a21ac053023d0476077811c8867020c402442f81da0a0409f442b80a6046a12dc36704b5109e2bf8548880b0fac1ab8404883f1784298441b8996132421244198bbe176a12cc2590a7d0e061b383ed070110561b3838086fb0aa41be422986ce0df2072c0e504510dbe09f830582b214ba113c12f021201340a4406b8212089a034c069001601aa15ac45b09b90a2e02982ce850f03bc0b6c36102d909c61e1812684b317cc2df4257898a1372116c3f7045909462f985f0845f02c409e422d876a0fa4203422b8bd617a2113c3f5026a0522112c2d3042b169c2f5858883fb17842d4416f8b4e17ac297416d86ee05ae2d485e10a6e04fa0afc5c50a8d05662f58534809b04fc015c53f0be614ca014c4bf076a136a013c2b9059d00961f682a906fd001e0b18459000d008e21c8468803b17942b082188007000c00087d112060132001c0030fbe00043e88159003a1f541018205041a082c3ee87d90fea1f1c0ea82570aba177c2a68024803b007401387e6803b008c3ec80030fbe00043e8823b03ba0072013c0030fbe00043e880270052007601187d900021f4400e82250a961f1c2f1820f02be1fd2013c0230fb200043e881d505161f72011c0010fa205940fe82090fba1fd422880230a9e178c2a5802703d607b411587c2804f000c3ef80010fa20096014801d80021f440ac816b02da00740158027004a10cc21b87ef0f921f0c3f987f7061a23b2001c0010fa205643f189030fba0674117821502de152c2f1854f044e1f5411687d9040e000c3e3422d844e1f54117821502de152c2f187e300021f4448187dd033a057c112842e844f08bc10a816f0a96178c2ac80010fa20564102820d041609643ec4215920608b43ee416f842a1f9c3f180010fa2240c3ee819d02de089a10ac7e300021f4448187dd033a090410a409989ae117a04ac095001a0262127c3c30251089e00087d102b205b40b58437044e1fda0b7c0010fa20564128824f0fee1f2421b802702dd09ae20d841e845f1f8c00087d1048a091c3e487f702ce08ba0afc47302bd09663fa87c704af11cc134421580021f440ac8214844b01140ac822503021034208816d04b209a2112c1590a9e15442f185e50a96156c0b6840f04d108560b6821502d610cc3fb82250fe508be0728257045d09a603a81ce82bf11440af425b87d20e0212cc5830a95093604b8237860a0c3c1ea422d82ce00043e881eb03aa07b43e187d904571fcc03d85cc844f00043e8801d0056009c3f787c906f603940824225888200043e8801d0056009c01287ef0f921f0c14b837b056908560ac8437049605b2079c3b3073d01363ee819d0fc500a611a87e2800f01340c24001800e00a4208840f01e606cc3f887e30002061c48187dd02e3085c2b1850d09ae172c22f402981e6001c0d987f1005211340b887f481bf13641c884de805300a413487e6805303cc00381b30fe21f8c000818712061f7401480df04aa1fdc21584d5042e117c0e6c5630397177c2e54171841a001a06fc2250fb21f7c13880f312061f7411287d902ba00040c3891d039900a611287d9000208b411587df04e21bf2003c22512061f543ec815d000203cc0c3822d0fc6070c21f800702e21f7c133817f0aa2142c2ad856701be1f9c1388029082a073206fc2250fb20574000822d02c209643e480df044e105425281cf0fee01c412d82370f8505c600381cb044a240c3ea87d9000203cc0c3822d0fba24343f3822b02e2094c12a87c90fee09343f9847109ea057c284855f0af208541358286849b03cc48181c3087e0934153c475091d09363fa89030fba08940798001030e1f643ea800708e6246c0afc15d0a9e15640c08005039d03d62f28518800f1f5422887f501e6001c01b8171041e057a003c0f501e6240c3ea8411044a1f640ae8001030e1f7400381cf000a245c0be400792061f8c07a816101e6070c21f817b0faa08943ec815d030e08b42ac855b0a12142c2b5855104da05f400280070fbe095426987f681eb089420887d508a21fd43ec815d000203d42848559039e01d421340f59206) (ReplayFast.packedGroup 6 0x166646582f91045096e1d8825a8aeb0ee415f834f05c50e1e1c3859885170d041454035876200d41814423853e1c321eac34f08050c9617481210a7a0e2419243c58846108414d83d482f3101429f403b807605e2181c3b104b615d42f442b185b2156415842fd85fa0f1418145b1821216f21fcc4e509c61d3a1fac3f50b6103ce1fc82bf01e51ea6240808505fd006e30c861b0035185604d83348b0b0cc419a82bf06bd099620a83b304c90c9e174809d028e1614193461389021d32093c391024d121617282e3087a1212033c047005a019a166c36107ba14d210ac215059916c609a85b08be3184c30a801a8bc3120435f459f87ba1782284c3e50a1108961d1822483ab07542f842eb87b6167a14ac29505d50dee223837a8b230fac2c8409780f6025a2f4c3b10f510cce12f85e881530ccc19882c101510d9e0a9855a81e70d9c07947b3914a22dc0eb88d089d30ec41f4822887ab13a41ea41b9837205da2e5c5cb0b4905a60b481df03ee1f0a3d8c1bb0fe51eae099828686ff0ed41bf45c5877e17123d4c3e906fd0dee1bd82b2850f0e9c14347a78f521eac3d981e90f4d1eae0eb87aa8f531eec3d481dd0f611e7e3cb879d0a021e7a3d5c1d50f551bfe01b86fe8fe710fc01b81768fe310fc0de803102ed1f760db87dc80e3076403847ef85ba019a3f1c45503091f7e024804704211f7622a87d9809206120aec47102b90966288825907511f56059821c8fa302c402080548f9b04b427e4621808618823e4c0450c41128e22983f908ea128a310c4510301187e28187988bbf114402289170301151e06781be84330f0c26e407180e211cc10c85df02b9121e2068411090d145e02b85470a2d08ae27283e7025e13642a08159092a08ac0a0827503ce13da0b3c3bd02a2059a16dc6210c3e006a049c02d0192024a019c2db087a00cc1594579874615e23e3c81710d207e445843c7806610f416d82b0812f00dc04b41df83be0f1c40981e110150f1e0f383c683bf209c43d81df113d1f0e3e181e303ea219a3e1c81503ba20323d2c18f032a21a237fc44502ed174e26b881e8b230d2c20143c783f22192082c5d30a81005600a8104828b0f940438142827704ec1e38144807300e4049403f807600fc1bf4437850605021e4c545086e150c1fa809d057210141e4832685df16442a040a985de006a012c3b3004900d601a803906fd029e05380a90035178e01b85e28dfb170c1d445cf8a2a173a326c3eb0c991bd63b384ff0ec91bce33884ff0cdd1bc61dc83590815193e09785108c9b0d5c204432b8656051a2bcc3dd053e15e22c5c2b90b1517ae2f5864f0c9a22440fa88108c9f07540f581e9102519360ee81df102d17ae2f588691012078c43145eb8bd6201c0f788648be707540f681e9113d17c60ee81e1116117ae0ec81d7101517a601d85e5889205ea2c5c0530b15178e222817a8bc30a7c1ba45df922215822eec13307ce09f40a044f18e1a13c433d45d382b20502278c22f09e21a7a2bbc10900d6150c269841f023913c60aa86510d7e1c540b780ef07c213c4113453b8a7615da117c7170ba61c420b7c109025e0e9c07783e102de0ddc2d285ad11f2142c11781468bb7056409f45d98ba214ca2ebc037011d0cae2c2832a8bab0a6c1ea45d38a021c522e8c8f90b29173601b817a8b9723e403545c788ea10922e2c46709b916f604e81468b770a7c078842e8b7304bc0a4457986e615e418145b787ba239c2bc83728b6b0a7c40145b38a7a163a2d8c4e50a7916be29988f90242165e2cb8146855b111c15645a980ee023a2d3c2bf0659167e097813e8b3b0ba429e4127873a049a1fec25907f904ae02e812a8b370e74095459787160c9a2cac13509b1156e1d8855a8b23056409e458d87d623ca2c0c0830b01089614f83dd044a0dd22c5c109013a046c169c41f0a55024e03b8092859f0ae404e82cf0a5505be0b78376859f1434168411f875a12ac1c2829d05a6047c167458788ce11941584585886e15122c0c3e502b2153409e83cd05f515fe1e68300805f00bc0324215842a0dca295c5430b3a14aa08fc38b09aa047a2bec033055d15ee1dd84028af3153c2d54575888e0ac22b9c2ed065915be1dd840a8ad30f341934265870a242c13240098012105a0b7c16f0235159e1f483b10805112e01f844b02f50c96174832487530f6c1d440ff8452105407f82b08acb0e6426e455d887a0ab2170c2bf05c1156e1f484068ab300bc019837e8a570fc4295422787ea089a143c3e1050d10be1b088ea84d30f9c21741cf82b609a20a5c3f5029505f60ad817c8303056c0c0417f82b605fa0aec15d039d07460ae81d0854b0a4c152432787e20c9a1bbc36106ed0dce1b0837286f30d841bc414787ea051a0a6c3f5029913f61f984fc86570fc4195432587e20c92194c3f1065114ee2e2853a8a27177c28945538bbe15ba175c5e505d515462f285d08a9f17542ca45238baa148a202c5e1080914d62f585348a9b17ac2c8453d8be614f22a5c5f30ae515262be85d28a8f15f42c3451f8b7a147a28ac5bd0a290a162f182848a37178c28d44178b8e105a1e8c5bb07a114fe2dc83d08a7b16d41e845358b6e0f421c6c5b3071910162d8838c85d71634175414987ea05221d4c3a907fb0fbc1fe437d87660fb41be416787ee))) (q (ReplayFast.packedGroup 6 0x1c9a028c3e11149009e01386a3045a1a0432c8727026601fc02881190e620d5405a872900a6046c20086c5021216f41e482cf0a0a131422d84d109ba1cda08dc6a30266000c11686810ab61ccc14382790e0504661a580b58006196411686810d46159c399816f0d8901fe3518727026608b434086590e5601fc29988f90a221b1203fc6a30106172a028c22d0d020eb41aa8728806b020c1f483b10a1214dc20f811b01d20c0c01a87c0805f12fc1c040278d8a00bc35140038d4608b4340865909561b14084812f016a000c0298729004e1cd41ed83a90b7e170447c81590a9a16f40a38731013602c447182e5027a0504395873301d20ecc1c1829d0e7213d417e40278cb208b4340800300a61ca402880b50d8a12ac2cb86a3025e08b43408083004e1ccc07783a7085e0b9414e85330aea048439840278d46020c1f2812f045a1a0408484e904b60a7407485810972150429c8027028e153c398809b05f60b9c4704003816a1a8c362812f045a1a0408484ab0cb201fc39980030e560f94041811909d2096c14e80e90b0212e42a085890a5e14e401381470236153c398809b075a0bec08f872905ce237a08cc6a3016a1b14017c12f045a1a0412c87348007196436280b500fe1ccc1168681021212ac351837d0e520eb4001811b01d2096c08c87350a1a1bf2001c6590d8a02d403f873309560df4351812f045a1a04084852d083e23e42e185bd028e0ea4398809b0e6a23c41a5825b058200bc001407f8d4604bc116868102120f8407783a7023614b4297841f11f2056423185c30b7a0b9425c837507521cc403f872b053a1cd417683eb06960c4a05ac6a30d8a04bc1168681021212ac32c84d50aee1ccc07783a7023614b429788f902b2051c05a82e48aef196425583370476159c39a44d58d4604bc11686810212014c05f80b90e52051c2a0815905ca1ccc11d837d0e6a1cac2d0825a85cb0f84077813c8517119c172423b868a0d0c2bb4119895608b4340837d07da0e04394873700a6046208fc22d0d020adc15f8729075a0a2a013c5390a9e14dc286822d0d021a8c08f872b06fa1ca41d68053067a009a08fc3e501061fd208cc11f01d2046408d84d5047515de395837d0e51105607c84148a3316ec1a2872882a305441cf450789fe1cea116c73b0e7208b427f8736845b15dc32c873b0a321cd439c84e30d460f9c0a983bd0b660fcc116873308d2102c1b083eb0e56020c2838729069e1cc417483d10a162154093c125024e0b7410c45078aee196435185190e6a11a41f5872b0106054c1de840b066e08b43998739044a12ac40c8578844b037c283845b044915de28c873502ce1cac3518703010e146439a81670e561cec39c84e30d460f9c0a983bd0b660fcc1b3840b0de21ccc19b83530e520d842bb87308b97177439c45bb86860cfc471872a8b671a8c2d7c12f0d89168607484b88a33146439d459f825e020c19d85ae8b2f0d543954577853e0ba42d988e6886f020421b452983e61faa28cc5010e710b961df82e48077112401d40e584a603920e7c91f0b0623ec20881ce86330c640c04505825e0274424410f87da0aa418840f7821e03dc1384225824e0e4407480510449095e1e4845b04ad075628285f303aa2242282c86910f6076c432424b832e1f2a0d1c1a3032e2182123c889031621da11fc24b10d908f611e8232847308fc11c824710dd08fe439823f11710cae15c833d013a0caa26fc4810e190e1614183848783120441342738a3213da088c4e504fa04cc1394059822201641e0430387d2156418144c38872037a159c43d05650a9617982c705490e7e1de840a868f0c7c1a3404b800e0614025839e83bf21640c488528127077c3e181fb03ca201a01cc03901260b8a21ac3ad086913062d284b088d3054c2344121824223e4097859681c7038c09b438b8a0a1ae2168c14f09bd0aae28284ff0f35097e09a810d028d00ee12f803a848316b4285813a83d307a4155423b875a0e2c08a82d0846b0e9c1f085770b962292119c23310e222fc12088ba846708cc43f8235119108ce119823b10e907d6261837f098107ae022818083d314a40fa81e903d6209a0fac529103607d43e3452983ee07e40f68816855714a4155880903f61f1a155c1f1055514a6435880d03de21ea1a4c0ed044d0b861a482e081e714a4079836b098515a604a84328acb03bc11344b18746167a033c0c900cd08ae141822a87930cf41e444ad874616ea24dc38f0ac90ca604e85a106510aae0f9880a82f71794155817a882f1c94280872287331e1c280878487030ed41c0414d895a12c420b414b824223e404e814d02960e2c2b4409f82120532004c09f093600221a6c3690ba90cc646b88a303b622d2055c0ab069a0bb4198433f867e1cc2027c399009d169e17683490b4d165e174809d0b2d166e13f8144825b04b40a343918722166a452c0ef06ed2156074813c8aaf09e41c241e183c221521bdc03d06f515262a4855690cf064c31044438886110411445a18b42109c0a343738b4a0dca431c10d08b1212608488dd028d14962928274870b0f94043814085570aac1c2481989021c0a3fbc081028116be04e82e90b5e050230ac29f074a0f741b9448591f2043409a83f5028e0b9c30a4351857e0d4424243d587720f523fac33b11cd) (q (ReplayFast.packedGroup 6 0x786097810903c20b920ebc3f105d204cc273853c81cf078c07381ef03b2075a0f7c0e7113e07bc40a40e783e207cc0ed8812807f00c43f885e501bd005601f8228801f003c073824c801b003400a4357826a14942ca434d88921732197c6f7065e1be202dc14f00b60492170c2e111b50cbe28086fa825b0cb41978497013604b427e4349877616421a3c8e909610d163b0829f0f190c5e1f6831685c70efc171401d83b602dc00e8074820f041c0954343887a10ec11440e1808a0382088c5210a76044219fc5eb024107560ea812083371f6c0cd88ae85b30b642be41eb832a07aa0bfc19104ce11440bf41eb889e07aa194c45306510cee35080ef0e3d0ca61b583690872171a11ec309092507ee05c82f30651079e22887c903cb152424f41d783ae209a0f1c1e303ce20440f2881683cf07ec0f3889083c7206c44981e3116108e61d1846c846703a42584101820208e41194101847a0402194c2a5058e12a42d18346864f20a443e81f911a90c9625786148633007c3e8402587c6009210ac3dd042907d61d681f480bb053c02e401b874e006a152c431054901d60ed807480a30e9c028400989320022189c3f1064905ee1f6817a85c300ac28442db8996115410c409187b60242166c12f086d0abe01685a884c307a4090407580ea0572012c33b0049090e08684050a86236a11fc3a506c20fc415c82ae83eb0cf42c5416982aa1bc20b3c4c70f9a236a09bc0850ff90046008861c80330fb41bf40118022006431b411f82aa193200cc63909fe18ea008c0110c6a006431d410384c207d2049c12102d2024a080c233020208fc11c41018466090c11c409187fa16e200cc5010c71004600c86270022005c009815308d20fac080860d0c0e059c2fe8091015a027418987f88203006431383f105d20404170860902660b342a086110b2a000a080c3670c59006616d81010c1e189c16d81370c020ba417880110202006408183f707e2005c1b083dd0632055430280910bf604cc077833b010612e43ff853307fe14f4270811e863304dc1ee83610c4e0b6c30082e907e2004400c8017002615bc30285f1026603bc272827d07a214fc28581fd0a1212c42fd83590c1504de16d81370c190c4e040861685b7189c16d810106320b84189860286331394300831385d204d41f8806b0a820b3431642db8c4e04dc18981350022006400b80130bfe189408485bd0202181c2a082db04fa0f9c07785da862700442108019002e107400981370bfe1894189855b0206181c24682db04fa03bc11684ef108504de1f583f706d2006400b813707890c4e0aa85fc82cf059c31142e189ce139431e4101852e004400c85e9020213a207cc4bf076e0b82079c0f301f10c1613c87f6850304241404303810e020433142cf87e20ba429e82ce85f712ac11242ed8f9e064c43042eb883e0afa170c0fd07050b4e07e802e859f163c17f4265812a200a11dc0530756042416784d704750486090871709fe1c52090c71302421afa117c4ab0b6d048609082650e2e0fcc11783bb0cf61c1c08483eb06aa164420187050e160cdc1ab83ad05721944029809d059e14ac22d84dd098a0f2420283cb0b79099611782a90e0d048638b83f3045e048434f812f07ca1944023815504ca0fa42b786f1066e0d4c38a84e30e1a1c143858361053e0e8c11282e90a7a12ac1b942658d3e0f9438b83f3045e011c0aa83e90ade1bc41a9871509c61c3428787050e160d84174853d0981048634f8121022608bc13283370ace13c42b742658242042409782650a8216e2132c08302260bc411781590a9a142425c82e504ee03a4076826509e60bf414e85e90a1d0996117870f0e020fa425f826485830f9409783f305d20cec19385bd06520e242a084f90a69048616082d3045e0d3c385871502421a7a169c22f0ace15bc0a984f085831c1405782f1012a1a7c04182f1045e19ec0a98367007a108c40142bf875a10aa157c4590b4a185211dc09d067a0ae408482d3086904861f182e906760484041859f0b1e08ea01ec03d0afa0492154c3eb08d10a1e1a98150807f00fc2f24281875a014c167410587ca020c097810509b108561d1829f06720ae410a4259815e15a211dc4f305fd08b60978286829304bc175802b029107761ef81dc83c30c1408e412b829e04aa080c4bf020107761d183768373068c3e9403d807a0aba09ec3e705020d2208fc017003204dc1a6411b87c2159208cc3e50b3d010602082c900ae173c230410f889e06641e9407d80fa023a07cc84d10a2079442740f381e607dc0f040f390ae077442e40e1889e0c6206dc031037102d633080870c8901fe029833d01890176111805d01b5009617487a8803703bc1ba40038e72006c00187370a0e1ce2001c07f07d61cac351822d0d02009439980ef06c21ce41f38003016a1cec1f984e30de215bc394835309621cc42d282e90b5e14f205ac155000501fe39c807f0a0e1cda03fc003008f0eec0aa8406804b000c012802782aa156a012c73900371cd4280873a8007186430d8659004e0cdc00185670e6a14641a28343067e08ec394872b05da0afc2d382a9076600941f6810f05c20b8c189844108ea114c2ac804700ee109400d80f9094e0384079400380061a8c11686810e660f8407783a706ee16b428587390a42) (ReplayFast.packedGroup 6 0x1034208817482bb043c10b85630abe09242c1819b039e20fc41e815d089e00140c0419b913a07ac419419987561f6a05cc0b91159065e1d980810769062e10f8032821f22c444188af115220d44488429021d00ce019832e81e7045c1134033806603cc441818b032b222c0d58884831703cc0c58033110622140ce87f110c103ce01980f304da06460ca8191118503ce0c587f101e5062e019818b031d064e0cd819503261fa20c7c88303521f4a0c5c033031306240c983a883131f6c0cb88a881e700cc079837d10d103ce0c581891151036617682af10d1015e021805681af0a3c0d14033876a0cbc01980f30242036406b83b30102203c40f8199031620943f8880a81b304841da832f006603cc0c6808107660364429824b10b50636407881f032e1f02019c32f01e600cc482831501270bcc1c540338126080409083b5031a0c541938093048e00cc0ff831703f20c7c1cc8780831b0dcc1c582f3010e063c0c641a3909e214c0c5885a8067069401981a2831f0f1c0c7418d837212ec1c7818d10f60bdc405438f8fd60bdc3e040f384420cbc07988ef005a01ec2eb81a281e703cc0b9c03702e60aaa079c0f3024101a626e83bf00d10e2e3b887750a021dda165c5010d210b1e20b8720848f091c46041b985961f9a0d1c1a3037222120d1c2c7031a068c43942c78f9e062c3f040f3851e03ca145c49b05150b1616282c685eb099c44a41a5834a0bd4461818b10f10b2e43b818d1111043e26b810e858f0b2c3f242c5858a0b1c3f4418f9016063c41242f5834a06640c7887285e70bcc46882f5104d07e641f87fb03f220ba1b9c373111906964458861034a221217ac2f511990dce40781f910c10bce2cc82f705e620821abc6ab0d5e13fc35642af831a1f6a058c0b1102d09b64578165833222a205cc0b9106905860318156818705840b281d4808f011c24b86b90d76000c352869d07f2131c3e685948003030c00041a1834206240ca8878834321840d0888a82e71fcc0b98177097a037a061c0c3017a208a05dc3730fce02ec3e24257830e08c412a826f04da229c08b82670fb606c4441424388a20aba023c35704860ed41f5835506920aa402383bb0d4e1ac433a86450d3a02741d681090502095c04f424386ae1adc1c586b506aa0aa4353867504861ac414881550c8a08ec34e424384860e3c2c843b38ce219bc280866a86af0ecc07381c500061aec34e86a509ce0d5a02bc01f00ad0f2e35b83c58d720ee627f86ba8183030435d43b58d761ad4060c5010d7100063e080c1000102ce1da87c101661f121dbc5290f810ed605b80bd0ff50ece04a86b90522055435a85010d750eae3eb81db0fd5093e46388c5110a20e4460846f049d06b60d6819311150ea60c887e0835306a444242ab8f3e0aac30f87a0874b0e943f481a911850e960d681ab0fc10e263d980011076007444d43838fc220e4462801d112d0e0644e87e911a6007441e437f91de07521bec19110e5067e0cf87cf035a21e20cfc1a1033e1fa2176c2ed033e06243e9437791a202ec41f4375889a11444454171889a05c21b9c0c3016e20ea1b5c0cb0521079622881e50c410da648b886683db218444181ed11190d9601680d10fdd0a6e0108517053507be433854903dd05fe48f817e81b7111406d4363810a1aa21a8c1cb08c10d3e1dc834e868f1a7c35484810d710cf63cc833d0e210d0e2408776867b12043b8432b8d2a120434241e983d217ac2218490862712042bc42d381d203bc1c0800884fb03bc13e42cd8fb622b416388aa81631f6c0588834855f06042a4849c8193032403b85d7037d0a961f083e50edd05ae077816a83df114424f40a983de02a20fdc02103f5032606482ae80370f8400d429b80420a9201ac2f100690966178825885030cf4140429987ce0b32127c31f03cd004614c829b002103e625f839301f103fe07f834301bd03f61da84bf082903e625f82d301fa03e412783c701bd05ae1f0816a85ff0fc42ce42a3825e04cc36542a1864213f213ec083068e04ea121c34b0ae505ae0b584b081f7131c1f98242809b04bc084804d0b7900ae01588da80130024359405f80be0d42050c49304b1016e07d805a80130cac3b78369001219a437087490f2209f4170800280130dcc0a7879306d20cac37087910a021e34378875d0e921e44280878d07f2053c1b5856f007a0cdc1a980030efa1dbc17487910c5618a41f284930e1a137c04382ff0b1e23e418983f504be0d8c1b287bd01420a8c150800886e70dcc359434f869e102a062c5450a4603121b9c79106561dbc1b487490d1e1b84035854102b20e140904369825e04cc363435b8b0a0d6a1acc1330aad0cae19582a904990cae34783590dc60cac126864d0cd20d641f58409069616341aa83690ebd0d66195824d0b1a0d621b5c3590f210da61b4877e825b04d4273812c86d308ec3ca432b849a0554334879106aa0d641a486e10e921a3c3ae87930efa04241d6806b079213ec09a832a86b31e3c27f8792849b09343c6433581da0afa182c1330609004619a8010865b0204090424d849a1e4a046c08b01190936280879084770cf411d4239819e0a42020c021008107360e6821a84531f5c4508867110107c63e0882910ce203a0f7c29905360cb400840e781ce04820f1c3dd0471)))) (q (q (ReplayFast.packedGroup 6 0x5c3d38237001e038c0818056802f0aac0b185e3036603f406f824d0956005a00cc1210002001402e82ab092608142f581b30362037c06e83b509560ccc18380170032002201dc20d000100e6187807c800300141558041054e000201bc89d03b22092000c001000a11ec1558041091d007e10c85c500c900060028039000200c406d821100760a44021801f0556037c01f84bf0666048406684cd006e05844844043819a16a201dc039000a000406d801f05561bfc19780df0076019c1da403784aa061c0218037110622bc45488ab108e113c216857104ad00de0ec806f1102228444b80371129010e40b8829101e207c036881d006f05fc2e4401f80721fc4000c001003e01dc0e1832e803f088410f8001003e048419781970a4d007e01c8005043e1bfa000c089055601cc0008211076a02bc002803906d6061c0238121092601d444188b30fb622a400f86210086000c2aa82670a2a229c02a853101ca0b4c423400181120aac0398467030e001401c8121006e00041ae831b00c60eca01bc445091e11dc249803706120ecc04785a900f202ec03d4073811201cc197400180020eca044c03904421ec40dd832f031a065c09040778326220c0c9807680f71eec3db823680ef06b43e940758436158c12481f103b208a2039c189031d01be03681d91142226444e889706ea10b404c406d9052208441283750ba6068a033c06703220652033c88302ca04e2031c06300ce076405e87d680cf20a440788130f8211cc0f740639106224445987db08e60792000c0010fb6205c05f88ac808f205c0cd880e807300e4023833f00c6151c1484063808e0cfc01c80c90421011e10f8038808b11e41ad40418882130a01cc32f01ae0cfc020804701ae0cfc02080450fbe0d9401c4047819e077c427403984221f7c03b8067015a0b7c16a85a7007101160d088830f4a22ba020c0d905da220a00bc017008208b4165869680831bac28086e4802f1ba41168694800b01041558045000a018c0d881b3008e005c073829101a60a2c06580df015e0d340c384cd097e048448480290702086c1c48563058a0d42031c045002e05cc0734061847200ca023c017000a011c10280e680af040413182c6808f00140238017040a07540d981b10522055c15580df04320f0c1ce83330251011e00b80050522055c02382ab065e0b6c3ec804f874a22bc45481af0fb5011e3f98045802e0754020c205000900ce0cf88690fb6069c45740298fb620d445488ab115e135c0204021817602e43ed40178406001601981870316005c446888305561334002888b038200a4073880f040e07cc41880210fa900a644584290382070c14888851106061c027400583160aac0198291002e22340618005008e00a403b80cb0bad00a60de87d3006e119414881871062011403d81a5012e17340e980d3005211f4444888703f6223a023c0330316005c00282ab052222142668883030e21840df81ed019e085c0ab85630226048c2a9826f048a2112010c4290ac615840e5855108c2117c1618021090d00164468883101e07cc13087ad0f5e011c0c381bd0fa6221405e821d0ac6158428980f50aa2001425d82f90042222416b8886800b007c0448063000a04c403983e709da01541e881170a1604fa027c0cf034a220402281db041e05c44474045910622040ed8831123a01d2010c2f105f2242c44340178316005c1308033055601140de80df00420a4406a80610062013c18a890906f612fc0bd404f9216024a022c18b002e039c103803303160084057801701ce011c0c3820900ae066c0ce821b009e158c2af80450bbe01bc12485130a361fb446a88c702ea0c6405183e701e5015e05780e70f721ed445887db1152205c41a8057041222ca02bc06f00861f24237855503ce090c28a851f064613ec02b831901460eb408a88f70c9d018e244840f0915013e3e28369108100860c58033002e09840738047030e00840de820701c20cb41d940218316005c07382070766007605980b0802f062c0198291003a033c064818b0066007401081bd05560a44067800301be11240d280c3030e057408785d70a62055c00b806304320ecc20d821109420d741bb81db05ea225a010c01d005a062c14880cf06fd00760d480330556062c0e181bf087e00dc14884cd008e030c0c38021015e022c06980cb0b9a08c4014801d03a611f423f824f06220fb4004804f0436158c001855304ce09bc08d80ef0dd20444364404f83021f6a014c467052e0c2c159802901fa0e74027402180660aac0c581bf034a06a417881c308ce10fc01b8291099a011c0c381210bae03242e6819900da08c41d98157022603e400482b3004202dc41f81db10650086021815b116222a444888ab086209bc2388293004215ac2b68285123e160c2a880eb02fa07442418267022106a601982ab031606fc01b81c30b0e025c21f8291030e025405780d30196007609085cd033200740c0c043035100760908199008608c410d83830ac609242a98419030205f4206841304ce007429882530662134c25a826f09de045c42541a9916222b445582cd0535069603d85d6803b20dc45e801d1129068e216845e833b0dc40ce419b86e2066a0cec19b076e07cc43388d483371f04433882881c3209441387fb0ba610a407041758302) (q (ReplayFast.packedGroup 6 0x12400686d080930f94024404b801a00443aa4047800a156c004801d0242009617d802c8043156c0028011007a099200ec011001a00743548021000a156c004829f002200f4249834710bd008600686a6803b00740aa8644803b012c14680af008d003600e800d0042009402784e3000a156c004836100220a941a7856f02d20eec13b86470cc21994320812f024e0bfc02a80e90a6616942f38655028612cc028c4f705f20de2027c00d009d0096006801d02d2054c3204021801a05a4322400d801a0084041828d00a2138c1f3801d04ee0124002855b00120d3c2b783e7077609dc36e867700aa1b0c25981210bc209cc0124021800a0a342b78337069e003402883e7003a004413b86d90d0a1db4097812701d2008409f4051801a004413b8051069e015c3ba4051803a054c34a400d803a012c02880050ab60d3c2b78169077619d434e86b100b2049c04e8055001a02b40b48011092602541a3813702410156093825d01be136c16e839080a300740a98674803b014400e828d0ab600241d3805502d2191c02e812f02da1952028c01d009f05a4337401d80aa0a342ad8009069e01441f283f304ee020c00e80490dba0ba4027401d851a156c004834f00a201541f28169002209dc04a8493003a048202ec1690c8e01540028277008a046c004404f84ee0d84077813b0a66013c36440578f0a0464374405582d2014414680478022124c04a8347008e0482028c05107aa0fa402a4051809605a4002801100a201542b38045066e1b64330876d0e3604bc0a5853304d10156004804b002209dc08d86d880a300443ba404f89ca013a019c4b30065013e099853c803b02041b080ef086604ec309801d0a65012e00886a8808f20140428644808b12fc0228046809304bc0a0853311f2236c0014047897e0eec00883e901fd01162b384e905ae037a01ec2ad0aba037a01dc38705f900ce090802d810e0c4a002c033007600441e58005004e0a94004815502d200b42498045008e0a7c090808709021a4c0a88337007a0bf4416859301a207f41198124808f05a43b1404586c21e8c34c87690ea20484143829f0266139c04380430f1100ce01d80110796001401382a5001205a401682770066048201fc087090215fc0a24033810e03bc01f829f006612c41e681330b561d442a78481060100fe08d86d2807700440168772800b00b4002866c805b004401f8169004e002401d802d077a0a1c00b87a1095e1ddc3b38215099e117411f81070df500b601d8697079600fc0138009008a09dc008803b0eee0a94023832503fa17b42578121090200b4019404782d21d9a022c03b00220f2c01f8027001205a43bd876b0d3609dc3a98121026600ca01dc3cb007e009c004836100220a940b484ff00760a1c01c87650f0a0a7c3a681210266139c020c087008500ee1e5803f007613fc013800902d209dc09080410d29010e19c82ff0b1e239a020c041006604bc09986cc80831cfc11a86d4807f00143794033853e03bc00d88e9028900760eb878480330b9c0964005803200440198005007e054c020801c800b00140088772808302bc04a812109261204219403f8066002400282770d26046c3734033800a1ada00ec0050d7a00443bc82770ea204cc37682e10e7900160198005003a054c0088121007e1204050403f803a13fc01bc0110eed00ce1dc801d800a1ae400880af012a002400e808302a609dc019803d0b6a1d92019c153069e1e1408c8012803b004401c877a800b007413b83c5001200cc04180ef027614dc0fe805109a600140094033806e00443b780af04ee00ec3bd868700660c0c090403b802200e627f8774806f00441ab403381de09041d740118552047c0084031803a1a4a009c0130dcd00b61e784f680530ad4140401187d600441dd828d080d007e3378655027a191a008c3eb00220d2c14684088023004400f8692804719dc14c853302961a22010c14b0a65007e008801d8d2a13fc34b4019851a156a008c0110f0600441e583550cda1e7415183e70242020421b876311ea132403f40118022005e3c284ff0f0d004637980110476004e37584ff0dd100461aa86f4801f120436c400b89ce09d2002c109025e0f84077836f02390006000820b001e0aac000800500920044009800b030a115c10c8068800b004400980050032005c00e401980260044005804f0c95005e37f8033065d00460098001002e001402081b10306002c0b1820d040a004419f802d003e0e541cb841b08ee00e42494017800a002c1d98021047a0072009c00f0002002c3ee801300420eca009c001000a10e400b80130fba002c1d9801d0612011424640138fc6004c22a8023087211ac1df816308ea0ca4251841b0095005e0008205000206d40d9833f055600040db81b50016001423383b300420c241af400b8016003e101800080170014007800b0dfe0004155832f09260c24186806108aa10e423587dd000e0b8a005c2210076003c0578001000a081419f8445067e04840bb8905001600c43f1804f002d003e111800e802f00a401b80170032135c0e6842d08c2117c164844d0fd9005e00b88208033231c40f8071112d005e46780711131003e01d8011024200040c18163000a0064155849304d60c3c186808b011a0104148836d091e08140a783b508ee) (ReplayFast.packedGroup 6 0xd414c8722806b042420b87210a6614dc47c841f028e16f415f809b0e3a239438c402b8d42048409780330cfa009c32a80810e3e0cec1f0802a804f1a8409084170e42009c0aa81690e3e0cec3268719074e1c6c14f8087085d00ce09781210e4a105c390815308d20e7c1b382a90e46124c1eb83370e3e1c6c24084e306c2021c12c82cf0caa0a1c38e402982120d5435383ad04760f2435b84c5077600a2016c2f1010a12042498095104d00562258014805704bc177864e804b1bcc3364007800a0a42000c007000100860848334803f000413f81208017007c1fd81210032002a00fc74f0a021d3200ec081050604ea00dc2b105b1006600382888023001401a400d850609e43a6400b84f20002003c00500321e64003800500321e6a003c0050556001400c801d0d221d2c37281350d6a1c44317863309c60fcc13b83c301f21e340018361098e0434006866b029e016c07b802100561d841d180070bea17dc2fc8495003610140af800b05720aec15e825f038e0724052851d0a3e0a540a68010800f00143b087110e961b94001800d0cd6131c3c6836107860f9c318863509c60fcc27e8497014e001c2c780250f0202ac00f402b829e0b44252825d072500960868361026a0e8c15c840502f2150c190825e800f088424b8003026a138c1f9800504ee23e42a5853d04be002c19081c50f020844242839b0256001a010c711001a19ac263878d06c20f9c09a863109c60fcc2f385ef11f2094429e84b704be13f404d849706421e04055805f003f02a419e8771066e021c1a282fc803b001435a83e70e961b9409a871104ee046c327822709fe00242a080e90f2e056401783850ee1006600282ab003a1e8400f80f900120f641d08361003a0fbc35c874d0dd2000c09984e7098e1364086816701f61504048831d056e14d419b80190f09007e00e812104ee1ae43d0874d0d2a0f6c374850300d61e741138541003e0b4c0ac83590ee9007600e85010e9d007600e8501000a09dc09083b500061bac0868595001a05242a0822b076603a40ac84ab06b20e4c3bb82d30d2e053c138401f895612fc3d58008803b0014155401b86c20f7c29a401189020f8c27b400d8bb20a62002c01f000a0a342ad800906c2004400d82a50ade0cdc006827700420d4c00e829f004a04bc025802b024200b404384ab09d60894021868c80570a7c1d1878b02421a6c0438046804b1bbc36786c10dbe139409980408043001400f828d0ab600242b783370036003413b802b0066012c01086730ca60094321402180360a342ad8009003e00ac14f82c301060082019c6490dde1b0413e802d05f619e2015c01100360a342ad82a5001a1b6c33187470e120c1429985d10e5d007e002828d0ab600241b0801100360a942b78337001a048400f816906a61d5c3b586d70e821d6c0438481025e1394167401f851a0484002855b00120d84008801b054a15bc19b800d0606007400f86490ce6197c32d812f09020d3c27282cf0ccd007e1468121003a006c008800d092609641a187a0803b003401b401b8d760036002801d007a006c00f856f0ab60cdc004803f025e003402284e300560d4c090829f06c20f94043802d008612cc38e402b803a006c022803d000a007c2ad8009001a15bc19b802b00661952022c277003a00f4002801f0ab6002401f800d009604bc2b78337003600ac02283530242021c14f83a3009e1a52023c22f0449011632b80f1096216b4285859b0241003600e803f025e001400f855b00120d842b78277003600f41f2802b001a19741a9804709c61c643ac80f109660112023c00d0ec9011617f85330b4a179c0288142807f001400f855b001215bc19b801d003600f400686d10dd200cc361401f8056054c0aa8641003a006c0aa802b003d006e01e802b003a00340028277008a00241b0828d0ade0cdc00d812f007e012c023835300920484271829f06c20f94043802d008612ac112868880930a7c1d1836107ca04840438049009f089425585b70f09012634580490d05011e13b801d007a00140228009003600340158361051a00fc025856f066e19bc0238640809704bc0b5404989ce010a01fc12f0ade0cdc1f28121010e19741a9876509c61204167875880370014146856f066e0114004800d007a007413b86d100361ba4090802d05f619da00dc29f07ca03bc00d85ab0b5a153c28586e9007e1afa01ec02b003a0fcc00280110096013c01e866102aa009c2b7800906a60d841d187750e361db407884b30572077400180490b4900f600e804f025e012c01583f3000a004413b804500120a941b083a300aa15bc3ba84e30cc20d4c3a18003007a1db202ac15302aa046c31f4049898e218a01ec4c7021a0ae41c6840502f2109c2fb82a104bd00ae00e800504ee01240158083068200f409785090a6e14e40fe854f00aa0a342ad800904fa078c17d829f095a078c17e84ef0cfd015600e802b007a09dc09785090a72153c0248341010602bc006800500220114004829f04fa008417e8153065613c201ec0490056007404180af001a0a342ad8009053e0014008803d0926025441685e10dd100ae00e804f051a156c00882a5015e124c04a802b024202043a18003100a13bc115402b8e8a0484182802b0e59013e00886d88093007413b804b0106))) (q (ReplayFast.packedGroup 4 0x2540908015001a054c00d400d801a048200dc0051001005e00380130242006400286850c821a54141802c80270aa400d803100360d5400c8121003a0204009812f0212005c00480ef02de078417284d3003d005e1aa83b10ace164419b80170ec61e0c0298036802f005c11d86f4803f14dc17587628027006c009401d8036001c012401b855200640038121003a1904323801b0cde0f9c1418226803b0fac2bd833706920d541548019003a1a5400c82a906aa0d241f5857b066e007400d87650dd207d43c2401d82420f9c141802300360074368804d0eb10076090801b003a14dc20f82bf0216000a00dc0ed0036004200cc0070c8a0f2c00f834905521ac433a80190d39007e09080070d72001432286a9005a09ec35240198052027404f40018002004435a8019003d00063cc81210e9609ec000401b81d203bc0178008800f08840aa8006801f003c3744015816a02041b140118d861c9420b87210d4204bc019867d0212009c32a802b07d2004438c83d506aa1c74160871a802300ac20b8721006a03a412d85e9088e0a743508567066e0ec41f48015024204bc019867d004e19540408109000a0b0c1d68053006e1c742c8871b012a006c00881e90f7e084c0fb803b018d00de04e80c50b6100d63508121025e00cc33e80270caa) (q (ReplayFast.packedGroup 2 0x2c000c001000e004c04a80190036005c00e8005024200540068493104e003c097810900060a6424084ef068614cc29b8039105608b447c841f0ee600242de83e9097e1db41ea801100421d52001c775020a000a006c00d003100760038121003a0a0c337401d812a048400a80050cc2124c1e0866e8037) (ReplayFast.packedGroup 0 0xc06080008007)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14398 : (runProg 6 (evenMask 217) (s14398,get4 s14398 0) p14398).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2002 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3159 := (m.upC 61 0 [60, 63, 57] (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6365 := (m.poolC false [18, 29] [40] 0 0 (by decide))
  have Z6367 := (m.poolC false [18, 29] [46] 0 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6637 := (m.poolC false [33, 53] [40] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  intro h16 h56 h64 h78 h86 h87 h92 h95 h96 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u31 := (R u95 Z1572 95)
  have u93 := (R u96 (R u95 (R u87 Z1600 87) 95) 96)
  have u91 := (R u96 (R u95 (R u87 Z1603 87) 95) 96)
  have u79 := (R u96 (R u95 (R u87 Z1606 87) 95) 96)
  have u127 := (R u96 (R u95 (R u87 Z1607 87) 95) 96)
  have u32 := (R u96 Z1625 96)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s14398 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z6923 u16 16),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u87 Z1178 87),Z2479,(R (R Z4108 u56 56) u120 120)⟩,⟨⟨Z261,Z7492,Z261,Z261⟩,Z1538,Z2754,(R (R (R Z4998 u56 56) u91 91) u120 120)⟩,⟨(R Z506 u78 78),Z1968,(R u64 Z3267 64),(R (R Z5441 u86 86) u126 126)⟩,⟨(R Z959 u23 23),Z2204,Z3632,(R (R Z5843 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z7002,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u96 (R u87 Z1235 87) 96),(R u113 Z2516 113),Z4628⟩,⟨⟨Z318,Z7602,Z318,Z318⟩,Z1743,(R u87 Z2829 87),(R (R (R Z5123 u56 56) u78 78) u120 120)⟩,⟨(R Z591 u16 16),Z2012,Z3393,(R (R Z5643 u56 56) u120 120)⟩,⟨Z1002,(R u43 Z2243 43),Z3688,(R (R (R (R Z5871 u56 56) u120 120) u126 126) u127 127)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z7142,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1318,(R u113 Z2553 113),(R (R Z4747 u56 56) u120 120)⟩,⟨⟨Z369,(R Z7735 u92 92),Z369,Z369⟩,(R u107 Z1828 107),(R Z2994 u126 126),(R (R (R Z5221 u79 79) u86 86) u127 127)⟩,⟨(R Z695 u16 16),Z2062,Z3462,(R (R Z5724 u93 93) u127 127)⟩,⟨(R Z1037 u92 92),(R u107 Z2277 107),Z3759,Z6722⟩⟩,⟨⟨⟨Z186,Z7402,Z186,Z186⟩,(R Z1354 u92 92),(R Z2653 u56 56),(R (R Z4879 u56 56) u120 120)⟩,⟨(R u65 Z434 65),Z1884,Z3105,(R (R (R Z5299 u56 56) u79 79) u120 120)⟩,⟨(R u113 (R u65 Z866 65) 113),(R u45 (R u43 Z2103 43) 45),Z3546,(R (R Z5807 u56 56) u120 120)⟩,⟨Z1102,(R u45 Z2336 45),Z3861,(R Z6839 u92 92)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z6934,(R u1 Z18 1),(R u1 Z18 1)⟩,(R u95 (R u87 Z1189 87) 95),(R Z2485 u128 128),(R (R (R Z4176 u56 56) u78 78) u120 120)⟩,⟨⟨Z270,Z7533,Z270,Z270⟩,(R (R (R (R Z1570 u78 78) u86 86) u93 93) u126 126),(R Z2758 u56 56),(R (R Z5038 u56 56) u120 120)⟩,⟨(R u43 Z519 43),Z1985,Z3318,(R (R Z5487 u86 86) u127 127)⟩,⟨Z990,(R u43 Z2216 43),Z3653,(R Z5850 u126 126)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z7006,(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R Z1301 u91 91) u93 93),(R u49 Z2523 49),(R (R Z4677 u56 56) u120 120)⟩,⟨⟨(R u87 Z332 87),(R Z7643 u92 92),(R u87 Z332 87),(R u87 Z332 87)⟩,Z1768,(R u113 Z2928 113),(R (R (R Z5168 u56 56) u78 78) u120 120)⟩,⟨(R Z615 u92 92),Z2020,Z3413,(R (R (R Z5676 u56 56) u91 91) u120 120)⟩,⟨Z1006,(R u43 Z2249 43),Z3710,Z6304⟩⟩,⟨⟨⟨(R u65 Z117 65),Z7233,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1323,(R u113 Z2557 113),(R (R Z4783 u79 79) u127 127)⟩,⟨⟨Z380,(R Z7739 u92 92),Z380,Z380⟩,Z1853,(R u107 Z3028 107),(R (R (R (R Z5264 u56 56) u79 79) u93 93) u120 120)⟩,⟨(R (R Z747 u16 16) u31 31),Z2076,Z3467,(R (R (R Z5739 u56 56) u93 93) u120 120)⟩,⟨Z1051,(R u45 Z2306 45),Z3793,Z6758⟩⟩,⟨⟨⟨Z192,Z7425,Z192,Z192⟩,Z1423,(R Z2676 u120 120),(R (R Z4890 u56 56) u120 120)⟩,⟨Z459,(R u45 Z1892 45),(R (R (R Z3153 u93 93) u126 126) u127 127),(R (R (R (R Z5308 u56 56) u79 79) u120 120) u126 126)⟩,⟨Z883,(R u109 (R u107 Z2139 107) 109),Z3557,(R Z5814 u126 126)⟩,⟨Z1106,(R u109 Z2356 109),Z3874,Z6851⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6959,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u87 Z1197 87),(R u49 Z2495 49),(R (R (R Z4240 u56 56) u79 79) u120 120)⟩,⟨⟨(R Z295 u78 78),Z7569,(R Z295 u78 78),(R Z295 u78 78)⟩,(R (R u96 (R Z1677 u92 92) 96) u128 128),(R (R Z2783 u86 86) u120 120),(R (R Z5047 u56 56) u120 120)⟩,⟨(R u107 Z547 107),Z1990,Z3325,(R (R (R Z5499 u56 56) u86 86) u120 120)⟩,⟨Z994,(R u107 Z2229 107),Z3672,(R (R (R Z5858 u56 56) u120 120) u126 126)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z7086,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1307,(R u49 Z2528 49),(R (R Z4694 u56 56) u120 120)⟩,⟨⟨Z354,Z7656,Z354,Z354⟩,Z1780,Z2963,(R (R (R Z5174 u56 56) u78 78) u120 120)⟩,⟨(R u45 Z627 45),Z2046,Z3434,(R (R (R Z5689 u56 56) u91 91) u120 120)⟩,⟨Z1018,(R u107 Z2269 107),Z3719,Z6404⟩⟩,⟨⟨⟨Z141,(R Z7303 u16 16),Z141,Z141⟩,Z1340,(R u49 Z2588 49),(R (R (R Z4809 u56 56) u86 86) u120 120)⟩,⟨⟨Z392,Z7783,Z392,Z392⟩,Z1862,Z3061,(R (R (R Z5281 u56 56) u79 79) u120 120)⟩,⟨Z821,Z2082,Z3500,(R (R Z5750 u93 93) u126 126)⟩,⟨(R Z1068 u23 23),(R u45 Z2312 45),Z3811,Z6787⟩⟩,⟨⟨⟨(R u1 Z200 1),Z7442,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1471,(R u49 Z2688 49),(R (R (R Z4900 u56 56) u120 120) u127 127)⟩,⟨Z478,Z1943,(R u64 Z3171 64),(R Z5321 u86 86)⟩,⟨Z923,Z2175,Z3585,(R (R Z5828 u56 56) u120 120)⟩,⟨Z1110,(R u45 (R u43 Z2393 43) 45),Z3880,Z6869⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z6977,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z1224 u23 23) u56 56),(R u113 Z2507 113),(R (R (R Z4498 u56 56) u91 91) u120 120)⟩,⟨⟨(R (R Z299 u78 78) u86 86),Z7598,(R (R Z299 u78 78) u86 86),(R (R Z299 u78 78) u86 86)⟩,(R u113 (R u65 Z1720 65) 113),Z2801,(R Z5054 u126 126)⟩,⟨(R Z586 u16 16),Z1995,Z3373,(R (R Z5621 u56 56) u120 120)⟩,⟨Z998,(R u107 Z2238 107),Z3679,(R (R (R Z5864 u56 56) u120 120) u126 126)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z7128 u92 92),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1311,(R u113 Z2549 113),(R (R (R Z4716 u56 56) u120 120) u126 126)⟩,⟨⟨Z360,(R Z7688 u92 92),Z360,Z360⟩,(R u43 Z1789 43),Z2971,(R (R (R (R Z5188 u56 56) u78 78) u120 120) u126 126)⟩,⟨Z688,Z2050,Z3455,(R (R (R (R Z5703 u56 56) u91 91) u120 120) u126 126)⟩,⟨Z1027,(R u107 Z2273 107),Z3737,Z6459⟩⟩,⟨⟨⟨Z176,(R Z7334 u16 16),Z176,Z176⟩,Z1350,(R u113 Z2617 113),(R (R (R Z4845 u56 56) u91 91) u120 120)⟩,⟨Z399,Z1876,(R (R Z3100 u92 92) u128 128),(R (R (R Z5288 u56 56) u79 79) u120 120)⟩,⟨(R u49 (R u1 Z840 1) 49),Z2093,Z3517,(R (R Z5798 u56 56) u120 120)⟩,⟨Z1098,(R u45 Z2330 45),Z3843,Z6812⟩⟩,⟨⟨⟨(R u65 Z225 65),Z7456,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1527,(R u113 Z2713 113),(R (R Z4936 u79 79) u127 127)⟩,⟨Z495,Z1962,(R u64 Z3213 64),(R (R (R Z5413 u56 56) u120 120) u126 126)⟩,⟨Z933,Z2180,Z3598,(R Z5835 u126 126)⟩,⟨Z1114,(R u109 (R u107 Z2419 107) 109),Z3885,(R Z6885 u16 16)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z6925 u16 16),(R u1 Z6 1),(R u1 Z6 1)⟩,(R u95 (R u87 Z1179 87) 95),(R Z2482 u128 128),(R Z4116 u126 126)⟩,⟨⟨Z262,Z7503,Z262,Z262⟩,Z1539,(R Z2755 u56 56),(R (R Z5010 u93 93) u126 126)⟩,⟨(R Z507 u78 78),Z1969,(R u64 Z3270 64),(R (R (R (R Z5450 u56 56) u86 86) u91 91) u120 120)⟩,⟨(R u87 Z968 87),Z2205,Z3635,(R (R Z5847 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z7003,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u96 Z1244 96),(R u113 Z2518 113),(R (R Z4636 u56 56) u120 120)⟩,⟨⟨(R Z321 u23 23),Z7603,(R Z321 u23 23),(R Z321 u23 23)⟩,Z1744,(R (R Z2834 u120 120) u127 127),(R (R (R (R Z5134 u56 56) u78 78) u91 91) u120 120)⟩,⟨Z602,Z2015,Z3395,(R (R (R Z5648 u56 56) u120 120) u126 126)⟩,⟨Z1003,(R u43 Z2244 43),Z3691,(R (R Z5872 u126 126) u127 127)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z7184 u16 16),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1320,(R u113 Z2554 113),(R Z4750 u127 127)⟩,⟨⟨Z372,(R Z7736 u92 92),Z372,Z372⟩,Z1837,(R Z2997 u126 126),(R (R (R Z5243 u56 56) u79 79) u120 120)⟩,⟨Z696,Z2064,Z3463,(R (R (R Z5728 u56 56) u93 93) u120 120)⟩,⟨(R Z1040 u92 92),(R u107 Z2278 107),Z3760,Z6725⟩⟩,⟨⟨⟨Z187,Z7411,Z187,Z187⟩,(R Z1355 u92 92),(R Z2654 u56 56),(R Z4882 u127 127)⟩,⟨(R u65 Z437 65),Z1885,(R u45 Z3108 45),(R (R Z5301 u79 79) u126 126)⟩,⟨(R u113 (R u65 Z872 65) 113),(R u45 (R u43 Z2114 43) 45),Z3547,(R (R Z5811 u56 56) u120 120)⟩,⟨Z1103,(R u45 Z2337 45),Z3866,(R Z6842 u92 92)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z6937,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u95 (R u87 Z1191 87) 95),(R Z2486 u128 128),(R Z4220 u79 79)⟩,⟨⟨Z277,Z7534,Z277,Z277⟩,(R u96 (R u95 Z1653 95) 96),(R Z2760 u56 56),(R Z5040 u126 126)⟩,⟨(R u43 Z522 43),Z1987,Z3320,(R (R (R Z5490 u56 56) u86 86) u120 120)⟩,⟨Z991,(R u43 Z2223 43),Z3654,(R (R Z5852 u126 126) u127 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z7007,(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R Z1302 u91 91) u93 93),(R u49 Z2524 49),(R (R Z4679 u56 56) u120 120)⟩,⟨⟨(R u87 Z336 87),Z7653,(R u87 Z336 87),(R u87 Z336 87)⟩,Z1774,Z2946,(R Z5169 u78 78)⟩,⟨(R Z616 u92 92),Z2021,Z3417,(R (R (R Z5683 u56 56) u91 91) u120 120)⟩,⟨Z1007,(R u43 Z2250 43),Z3712,Z6316⟩⟩,⟨⟨⟨(R u65 Z128 65),Z7261,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1325,(R u113 Z2558 113),(R (R Z4795 u56 56) u120 120)⟩,⟨⟨Z381,Z7776,Z381,Z381⟩,Z1856,(R u107 Z3033 107),(R (R Z5265 u79 79) u93 93)⟩,⟨(R (R Z748 u16 16) u31 31),Z2077,Z3488,(R (R (R Z5743 u56 56) u93 93) u120 120)⟩,⟨(R Z1063 u23 23),(R u45 Z2308 45),Z3795,(R Z6770 u16 16)⟩⟩,⟨⟨⟨Z193,Z7430,Z193,Z193⟩,Z1433,(R Z2677 u120 120),(R (R Z4894 u56 56) u120 120)⟩,⟨Z466,Z1913,(R u64 Z3159 64),(R (R (R (R Z5309 u56 56) u79 79) u120 120) u127 127)⟩,⟨Z904,(R u109 (R u107 Z2140 107) 109),Z3581,(R (R Z5816 u126 126) u127 127)⟩,⟨Z1107,(R u109 Z2357 109),Z3875,Z6852⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z6962,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1201,(R u49 Z2496 49),(R (R Z4246 u79 79) u126 126)⟩,⟨⟨(R Z296 u86 86),Z7574,(R Z296 u86 86),(R Z296 u86 86)⟩,(R u49 (R u1 Z1688 1) 49),(R (R (R Z2784 u86 86) u120 120) u126 126),(R (R Z5051 u56 56) u120 120)⟩,⟨Z565,Z1991,Z3353,(R (R (R Z5503 u56 56) u86 86) u120 120)⟩,⟨Z995,(R u107 Z2230 107),Z3674,(R (R (R Z5859 u56 56) u120 120) u127 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z7098,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1308,(R u49 Z2529 49),(R (R Z4695 u56 56) u120 120)⟩,⟨⟨Z356,Z7657,Z356,Z356⟩,Z1781,Z2965,(R (R (R Z5179 u56 56) u78 78) u120 120)⟩,⟨(R u45 Z628 45),Z2047,Z3451,(R (R (R Z5694 u56 56) u91 91) u120 120)⟩,⟨Z1019,(R u107 Z2270 107),Z3724,Z6416⟩⟩,⟨⟨⟨Z159,(R Z7311 u16 16),Z159,Z159⟩,Z1341,(R u113 Z2602 113),(R (R Z4812 u86 86) u127 127)⟩,⟨⟨Z394,Z7787,Z394,Z394⟩,Z1863,(R u64 Z3065 64),(R Z5282 u79 79)⟩,⟨(R u96 Z822 96),Z2084,Z3501,(R (R (R Z5752 u93 93) u126 126) u127 127)⟩,⟨(R (R Z1093 u86 86) u93 93),(R u109 Z2315 109),Z3825,Z6797⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z7444 u92 92),(R u1 Z201 1),(R u1 Z201 1)⟩,(R Z1489 u31 31),(R u49 Z2694 49),(R (R Z4903 u126 126) u127 127)⟩,⟨Z483,Z1955,(R u64 Z3173 64),(R (R (R Z5323 u56 56) u86 86) u120 120)⟩,⟨(R Z930 u86 86),Z2176,Z3589,(R (R Z5832 u56 56) u120 120)⟩,⟨Z1111,(R u45 (R u43 Z2394 43) 45),Z3881,Z6870⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z6978,(R u65 Z34 65),(R u65 Z34 65)⟩,(R (R (R Z1226 u23 23) u32 32) u56 56),(R u113 Z2508 113),(R (R (R Z4500 u56 56) u91 91) u120 120)⟩,⟨⟨Z300,Z7599,Z300,Z300⟩,(R u113 (R u65 Z1723 65) 113),Z2804,(R (R Z5056 u126 126) u127 127)⟩,⟨(R Z587 u16 16),Z1996,Z3382,(R (R Z5628 u56 56) u120 120)⟩,⟨Z999,(R u107 Z2239 107),Z3680,(R (R (R Z5865 u56 56) u120 120) u127 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z7139,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1312,(R u113 Z2550 113),(R (R (R Z4720 u56 56) u120 120) u127 127)⟩,⟨⟨Z363,(R Z7695 u92 92),Z363,Z363⟩,(R u43 Z1792 43),Z2972,(R (R (R (R Z5189 u56 56) u78 78) u120 120) u127 127)⟩,⟨(R Z692 u16 16),Z2053,Z3456,(R (R (R (R Z5704 u56 56) u91 91) u120 120) u127 127)⟩,⟨Z1028,(R u107 Z2274 107),Z3741,Z6460⟩⟩,⟨⟨⟨Z178,(R (R Z7353 u16 16) u92 92),Z178,Z178⟩,Z1351,Z2628,(R (R Z4858 u93 93) u127 127)⟩,⟨Z400,Z1879,(R (R Z3101 u92 92) u128 128),(R (R Z5291 u79 79) u127 127)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z2099 u120 120),Z3519,(R Z5801 u127 127)⟩,⟨Z1099,(R u45 Z2333 45),Z3845,Z6820⟩⟩,⟨⟨⟨(R u65 Z226 65),Z7457,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1528,(R u113 Z2714 113),(R (R (R Z4962 u56 56) u86 86) u120 120)⟩,⟨Z499,Z1965,(R u64 Z3216 64),(R (R (R Z5414 u56 56) u120 120) u127 127)⟩,⟨(R Z934 u86 86),Z2201,Z3601,(R (R Z5837 u126 126) u127 127)⟩,⟨Z1115,Z2435,(R Z3984 u79 79),Z6892⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z6928 u16 16),(R u1 Z8 1),(R u1 Z8 1)⟩,(R u95 (R u87 Z1185 87) 95),Z2483,(R (R Z4124 u78 78) u79 79)⟩,⟨⟨Z263,(R Z7522 u92 92),Z263,Z263⟩,(R Z1540 u32 32),(R Z2756 u56 56),(R (R Z5032 u56 56) u120 120)⟩,⟨(R Z510 u78 78),Z1979,(R u64 Z3276 64),(R (R (R Z5477 u56 56) u86 86) u120 120)⟩,⟨(R Z986 u91 91),Z2206,Z3637,(R (R (R Z5848 u56 56) u120 120) u126 126)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z7004,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1276,(R u113 Z2521 113),(R Z4644 u126 126)⟩,⟨⟨(R Z323 u23 23),Z7619,(R Z323 u23 23),(R Z323 u23 23)⟩,Z1754,(R u49 Z2902 49),(R (R (R (R Z5144 u56 56) u78 78) u93 93) u120 120)⟩,⟨(R Z612 u92 92),Z2017,Z3399,(R (R (R Z5649 u56 56) u120 120) u127 127)⟩,⟨Z1004,(R u43 Z2245 43),Z3707,Z6006⟩⟩,⟨⟨⟨(R u1 Z100 1),Z7206,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1321,(R u113 Z2555 113),(R (R (R Z4764 u56 56) u78 78) u120 120)⟩,⟨⟨(R Z375 u16 16),(R Z7737 u92 92),(R Z375 u16 16),(R Z375 u16 16)⟩,Z1849,Z2999,(R (R (R (R Z5254 u56 56) u79 79) u91 91) u120 120)⟩,⟨(R Z697 u16 16),Z2067,Z3464,(R (R Z5730 u93 93) u126 126)⟩,⟨Z1042,(R u45 Z2299 45),Z3763,Z6739⟩⟩,⟨⟨⟨Z189,Z7414,Z189,Z189⟩,(R Z1359 u92 92),Z2669,(R (R Z4885 u56 56) u120 120)⟩,⟨(R u65 Z440 65),Z1888,(R u45 Z3115 45),(R (R (R Z5303 u56 56) u79 79) u120 120)⟩,⟨(R u113 (R u65 Z875 65) 113),(R u45 (R u43 Z2115 43) 45),Z3553,(R (R (R Z5812 u56 56) u120 120) u126 126)⟩,⟨Z1104,(R u45 Z2338 45),Z3868,Z6849⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z6942,(R u65 Z20 65),(R u65 Z20 65)⟩,(R u95 (R u87 Z1192 87) 95),(R u49 Z2490 49),(R Z4224 u79 79)⟩,⟨⟨Z286,Z7535,Z286,Z286⟩,(R u96 (R u95 Z1654 95) 96),(R (R Z2781 u120 120) u126 126),(R Z5041 u127 127)⟩,⟨(R u43 Z531 43),Z1988,Z3322,(R (R (R Z5495 u56 56) u86 86) u120 120)⟩,⟨Z992,(R u43 Z2225 43),Z3663,(R (R Z5853 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z7018,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1304 u91 91),(R u49 Z2525 49),(R (R Z4680 u56 56) u120 120)⟩,⟨⟨(R Z348 u79 79),Z7654,(R Z348 u79 79),(R Z348 u79 79)⟩,Z1778,Z2952,(R (R Z5170 u78 78) u126 126)⟩,⟨(R Z617 u92 92),Z2043,Z3432,(R (R Z5685 u91 91) u126 126)⟩,⟨Z1008,(R u43 Z2251 43),Z3715,Z6365⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z7294 u16 16),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1338,(R u49 Z2576 49),(R Z4800 u86 86)⟩,⟨⟨Z384,Z7778,Z384,Z384⟩,Z1858,Z3052,(R (R (R Z5266 u79 79) u93 93) u126 126)⟩,⟨(R (R Z749 u16 16) u31 31),Z2079,Z3491,(R (R (R (R Z5748 u56 56) u93 93) u120 120) u126 126)⟩,⟨(R Z1064 u23 23),(R u45 Z2310 45),Z3797,(R Z6773 u16 16)⟩⟩,⟨⟨⟨Z194,(R Z7434 u92 92),Z194,Z194⟩,(R Z1435 u32 32),Z2681,(R (R Z4898 u56 56) u120 120)⟩,⟨Z471,(R u109 Z1918 109),(R u64 Z3160 64),(R (R Z5310 u79 79) u126 126)⟩,⟨Z905,(R u109 (R u107 Z2141 107) 109),Z3582,(R (R Z5819 u56 56) u120 120)⟩,⟨Z1108,(R u109 Z2360 109),Z3876,Z6853⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z6967,(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R Z1222 u23 23) u32 32),(R u49 Z2499 49),(R (R Z4248 u79 79) u126 126)⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z7579,(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,(R u49 (R u1 Z1697 1) 49),(R (R (R Z2786 u86 86) u120 120) u126 126),(R (R (R Z5052 u56 56) u120 120) u126 126)⟩,⟨Z573,Z1992,Z3357,(R (R (R (R Z5504 u56 56) u86 86) u120 120) u126 126)⟩,⟨Z996,(R u107 Z2233 107),Z3675,(R Z5860 u126 126)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z7109,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1309,(R u49 Z2530 49),(R (R Z4696 u56 56) u120 120)⟩,⟨⟨Z357,Z7658,Z357,Z357⟩,Z1782,Z2968,(R (R (R Z5183 u56 56) u78 78) u120 120)⟩,⟨(R u45 Z634 45),Z2048,Z3452,(R (R (R Z5698 u56 56) u91 91) u120 120)⟩,⟨Z1022,(R u107 Z2271 107),Z3733,Z6457⟩⟩,⟨⟨⟨Z162,(R Z7323 u16 16),Z162,Z162⟩,Z1342,(R u113 Z2605 113),(R (R Z4834 u56 56) u120 120)⟩,⟨⟨Z397,Z7791,Z397,Z397⟩,Z1873,Z3067,(R (R Z5283 u79 79) u126 126)⟩,⟨(R u96 Z823 96),Z2086,Z3505,(R (R Z5792 u56 56) u120 120)⟩,⟨Z1096,(R u109 Z2328 109),Z3830,Z6800⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z7451 u92 92),(R u1 Z206 1),(R u1 Z206 1)⟩,(R Z1490 u31 31),(R u113 Z2708 113),(R (R (R Z4917 u56 56) u78 78) u120 120)⟩,⟨Z484,Z1956,Z3176,(R Z5324 u86 86)⟩,⟨(R Z931 u86 86),Z2177,Z3591,(R (R (R Z5833 u56 56) u120 120) u126 126)⟩,⟨Z1112,(R u45 (R u43 Z2395 43) 45),Z3882,Z6871⟩⟩⟩,⟨⟨⟨⟨Z35,Z6983,Z35,Z35⟩,(R (R Z1227 u32 32) u56 56),(R u113 Z2509 113),(R (R (R Z4540 u56 56) u93 93) u120 120)⟩,⟨⟨Z309,Z7600,Z309,Z309⟩,Z1731,(R (R Z2809 u23 23) u56 56),(R (R (R (R Z5069 u56 56) u78 78) u79 79) u120 120)⟩,⟨(R Z588 u16 16),Z2002,Z3384,(R (R Z5634 u56 56) u120 120)⟩,⟨Z1000,(R u107 Z2240 107),Z3683,(R (R (R Z5869 u56 56) u120 120) u126 126)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z7140,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1314,(R u113 Z2551 113),(R (R Z4732 u126 126) u127 127)⟩,⟨⟨Z365,Z7701,Z365,Z365⟩,(R u43 Z1793 43),Z2987,(R (R Z5190 u78 78) u126 126)⟩,⟨(R Z693 u16 16),Z2056,Z3458,(R (R Z5705 u91 91) u126 126)⟩,⟨Z1031,(R u107 Z2275 107),Z3756,Z6637⟩⟩,⟨⟨⟨Z184,(R Z7366 u16 16),Z184,Z184⟩,Z1352,Z2648,(R (R Z4872 u56 56) u120 120)⟩,⟨Z402,Z1882,(R (R Z3103 u92 92) u128 128),(R (R (R Z5294 u56 56) u79 79) u120 120)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z2100 u120 120),Z3521,(R (R Z5803 u56 56) u120 120)⟩,⟨Z1100,(R u45 Z2334 45),Z3847,Z6823⟩⟩,⟨⟨⟨(R u65 Z227 65),Z7458,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1529,(R u113 Z2720 113),(R (R Z4987 u56 56) u120 120)⟩,⟨Z501,Z1966,(R Z3237 u31 31),(R (R Z5432 u86 86) u93 93)⟩,⟨(R Z957 u23 23),Z2202,Z3613,(R (R Z5839 u56 56) u120 120)⟩,⟨(R u95 (R u87 Z1176 87) 95),(R Z2457 u16 16),Z4020,Z6897⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z6933,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u95 (R u87 Z1188 87) 95),(R Z2484 u128 128),(R Z4160 u78 78)⟩,⟨⟨Z267,Z7532,Z267,Z267⟩,(R Z1545 u32 32),(R Z2757 u56 56),(R Z5035 u127 127)⟩,⟨Z512,Z1981,Z3317,(R (R (R Z5484 u56 56) u86 86) u120 120)⟩,⟨Z989,(R u43 Z2214 43),Z3641,(R (R (R Z5849 u56 56) u120 120) u127 127)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z7005,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1278,Z2522,(R (R Z4660 u56 56) u120 120)⟩,⟨⟨(R u87 Z329 87),Z7634,(R u87 Z329 87),(R u87 Z329 87)⟩,Z1756,(R u113 Z2921 113),(R (R (R Z5161 u56 56) u78 78) u120 120)⟩,⟨(R Z614 u92 92),Z2018,Z3412,(R (R (R (R Z5659 u56 56) u91 91) u93 93) u120 120)⟩,⟨Z1005,(R u43 Z2246 43),Z3708,Z6300⟩⟩,⟨⟨⟨(R u65 Z115 65),Z7229,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1322,(R u113 Z2556 113),(R (R (R Z4780 u56 56) u79 79) u120 120)⟩,⟨⟨(R Z379 u16 16),(R Z7738 u92 92),(R Z379 u16 16),(R Z379 u16 16)⟩,Z1850,(R u43 Z3018 43),(R (R Z5262 u79 79) u93 93)⟩,⟨(R Z746 u16 16),(R Z2072 u56 56),Z3465,(R (R Z5731 u93 93) u127 127)⟩,⟨Z1050,(R u45 Z2301 45),Z3773,Z6742⟩⟩,⟨⟨⟨Z190,Z7419,Z190,Z190⟩,Z1362,Z2674,(R Z4888 u127 127)⟩,⟨(R u65 Z449 65),Z1890,(R u45 Z3121 45),(R (R (R Z5307 u56 56) u79 79) u120 120)⟩,⟨(R u113 (R u65 Z876 65) 113),(R u109 (R u107 Z2129 107) 109),Z3555,(R (R (R Z5813 u56 56) u120 120) u127 127)⟩,⟨Z1105,(R u45 Z2339 45),Z3873,Z6850⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6950,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u95 (R u87 Z1194 87) 95),(R u49 Z2491 49),(R Z4232 u79 79)⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z7536,(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,(R u96 (R u95 Z1659 95) 96),(R (R (R Z2782 u86 86) u120 120) u126 126),(R (R Z5043 u56 56) u120 120)⟩,⟨(R u107 Z542 107),Z1989,Z3324,(R (R Z5497 u86 86) u126 126)⟩,⟨Z993,(R u107 Z2228 107),Z3671,(R (R Z5857 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z7073,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1305 u93 93),(R u49 Z2527 49),(R (R Z4693 u56 56) u120 120)⟩,⟨⟨Z353,Z7655,Z353,Z353⟩,Z1779,Z2958,(R (R Z5171 u78 78) u127 127)⟩,⟨(R u45 Z622 45),Z2044,Z3433,(R (R Z5686 u91 91) u127 127)⟩,⟨Z1009,(R u43 Z2252 43),Z3716,Z6367⟩⟩,⟨⟨⟨Z139,(R Z7298 u16 16),Z139,Z139⟩,Z1339,(R u49 Z2579 49),(R Z4805 u86 86)⟩,⟨⟨Z390,Z7779,Z390,Z390⟩,Z1859,(R u64 Z3057 64),(R (R (R Z5267 u79 79) u93 93) u127 127)⟩,⟨(R u96 Z820 96),Z2080,Z3498,(R (R (R (R Z5749 u56 56) u93 93) u120 120) u127 127)⟩,⟨(R Z1065 u23 23),(R u45 Z2311 45),Z3799,Z6784⟩⟩,⟨⟨⟨(R u1 Z195 1),Z7435,(R u1 Z195 1),(R u1 Z195 1)⟩,(R Z1439 u32 32),(R u49 Z2682 49),(R (R (R Z4899 u56 56) u120 120) u126 126)⟩,⟨Z472,(R u109 Z1931 109),(R u64 Z3169 64),(R (R (R Z5312 u79 79) u126 126) u127 127)⟩,⟨Z907,Z2155,Z3583,(R (R Z5824 u56 56) u120 120)⟩,⟨Z1109,(R u45 (R u43 Z2383 43) 45),Z3878,Z6863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z6973,(R u65 Z30 65),(R u65 Z30 65)⟩,(R (R (R Z1223 u23 23) u32 32) u56 56),(R u49 Z2505 49),(R Z4340 u86 86)⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R Z7588 u92 92),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,(R u113 (R u65 Z1714 65) 113),Z2787,(R (R (R Z5053 u56 56) u120 120) u127 127)⟩,⟨Z579,Z1993,Z3359,(R (R (R (R Z5505 u56 56) u86 86) u120 120) u127 127)⟩,⟨Z997,(R u107 Z2236 107),Z3677,(R (R Z5863 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z7119,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1310,(R u49 Z2531 49),(R (R Z4712 u56 56) u120 120)⟩,⟨⟨Z359,Z7674,Z359,Z359⟩,Z1784,Z2970,(R (R (R Z5187 u56 56) u78 78) u120 120)⟩,⟨(R (R (R Z665 u78 78) u79 79) u93 93),Z2049,Z3454,(R (R (R Z5702 u56 56) u91 91) u120 120)⟩,⟨Z1025,(R u107 Z2272 107),Z3735,Z6458⟩⟩,⟨⟨⟨Z164,(R Z7328 u16 16),Z164,Z164⟩,Z1343,(R u113 Z2616 113),(R Z4836 u126 126)⟩,⟨⟨Z398,Z7792,Z398,Z398⟩,Z1875,(R u64 Z3070 64),(R (R Z5284 u79 79) u127 127)⟩,⟨(R (R Z825 u78 78) u79 79),Z2090,Z3506,(R Z5795 u127 127)⟩,⟨Z1097,Z2329,Z3842,Z6809⟩⟩,⟨⟨⟨(R u65 Z221 65),Z7455,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1519,(R u113 Z2712 113),(R (R (R Z4933 u56 56) u79 79) u120 120)⟩,⟨Z488,Z1959,Z3183,(R (R Z5408 u56 56) u120 120)⟩,⟨(R Z932 u86 86),Z2178,Z3595,(R (R (R Z5834 u56 56) u120 120) u127 127)⟩,⟨Z1113,(R u109 (R u107 Z2409 107) 109),Z3883,Z6872⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z6992 u92 92),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u96 (R u87 Z1232 87) 96),(R u113 Z2515 113),Z4626⟩,⟨⟨Z315,Z7601,Z315,Z315⟩,Z1742,(R (R Z2810 u23 23) u56 56),(R (R (R (R Z5098 u56 56) u78 78) u86 86) u120 120)⟩,⟨(R Z590 u16 16),Z2006,Z3388,(R (R Z5639 u56 56) u120 120)⟩,⟨Z1001,(R u107 Z2241 107),Z3684,(R (R (R Z5870 u56 56) u120 120) u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z7141,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1316,(R u113 Z2552 113),Z4743⟩,⟨⟨Z366,Z7703,Z366,Z366⟩,(R u107 Z1815 107),Z2988,(R (R (R (R Z5218 u56 56) u79 79) u86 86) u120 120)⟩,⟨(R Z694 u16 16),Z2058,Z3460,(R (R Z5723 u93 93) u126 126)⟩,⟨(R Z1036 u92 92),(R u107 Z2276 107),Z3758,Z6716⟩⟩,⟨⟨⟨Z185,(R Z7379 u16 16),Z185,Z185⟩,Z1353,(R Z2650 u56 56),(R Z4875 u127 127)⟩,⟨(R u1 Z414 1),Z1883,(R (R Z3104 u92 92) u128 128),(R (R Z5297 u79 79) u127 127)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z2101 u120 120),Z3545,(R Z5805 u126 126)⟩,⟨Z1101,(R u45 Z2335 45),Z3854,Z6833⟩⟩,⟨⟨⟨Z247,Z7459,Z247,Z247⟩,Z1536,(R u113 Z2726 113),(R Z4989 u126 126)⟩,⟨Z505,Z1967,(R u64 Z3265 64),(R Z5435 u86 86)⟩,⟨(R Z958 u23 23),Z2203,Z3620,(R Z5841 u126 126)⟩,⟨(R u87 Z1177 87),Z2476,Z4092,Z6911⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14398 ok14398)
