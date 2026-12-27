import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s36767 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473695) (lf 9002947931467330224136) (lf 57349)) (node (lf 88859811120682653817520134) (lf 1008913531129298998) (lf 1071946878650089508) (lf 88859811120682653817520134)) (node (lf 12953567420) (lf 9150359766565317345310) (lf 12953567420) (lf 12953567420)) (node (lf 1925283) (lf 136353267253326) (lf 1925283) (lf 1925283))) (node (node (lf 9740205152083657170948) (lf 3457357) (lf 1044912086343680012) (lf 9740205152083657170948)) (node (lf 59927477723179) (lf 86871619387416) (lf 846774590507466800) (lf 59927477723179)) (node (lf 8560262142083443753096) (lf 864783491727212584) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 9150634525732254580904) (lf 8265096213702441074752) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 114359947870344) (lf 107212584484888) (lf 801728704534691860) (lf 114359947870344)) (node (lf 133603213631667) (lf 7822347312344609701912) (lf 9003074085033454960744) (lf 133603213631667)) (node (lf 1728659) (lf 7822239236948668891180) (lf 1728659) (lf 1728659)) (node (lf 16443662515) (lf 950352989795991572) (lf 16443662515) (lf 16443662515))) (node (node (lf 12550627467) (lf 878307491728326696) (lf 93469226237994) (lf 12550627467)) (node (lf 9224218816401005428890) (lf 16643981340) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 679963) (lf 1008911876090232878) (lf 679963) (lf 679963)) (node (lf 16443613373) (lf 6272532570977943535624) (lf 16443613373) (lf 16443613373)))) (node (node (node (lf 1335435) (lf 3244331) (lf 8781316788803793485836) (lf 1335435)) (node (lf 57727649128487) (lf 107215269232704) (lf 846767993437683750) (lf 57727649128487)) (node (lf 46734412128261) (lf 116558836432926) (lf 46734412128261) (lf 46734412128261)) (node (lf 16443580645) (lf 9150422830154240180278) (lf 16443580645) (lf 16443580645))) (node (node (lf 5033271307) (lf 3539287) (lf 8781713105571002810380) (lf 5033271307)) (node (lf 130304812884139) (lf 6862963498122637312024) (lf 1062952873400696880) (lf 130304812884139)) (node (lf 59928551661581) (lf 16107503656) (lf 59928551661581) (lf 59928551661581)) (node (lf 16846250155) (lf 1117024662405972040) (lf 16846250155) (lf 16846250155))) (node (node (lf 954846693886673028) (lf 1116999920173121560) (lf 7010510426915794632724) (lf 954846693886673028)) (node (lf 93696104730989123407855638) (lf 86864505847836) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 729111) (lf 8265042159511796252716) (lf 729111) (lf 729111)) (node (lf 8523817079) (lf 950352991003951142) (lf 8523817079) (lf 8523817079))) (node (node (lf 105014166282391) (lf 1008913530458210348) (lf 134151156957232) (lf 105014166282391)) (node (lf 35738356244535) (lf 927847081589604380) (lf 35738356244535) (lf 35738356244535)) (node (lf 2056395) (lf 1144030862041055278) (lf 2056395) (lf 2056395)) (node (lf 1148555360443547838) (lf 87970057420808) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 9463472261) (lf 3326265) (lf 8560027917512914272268) (lf 9463472261)) (node (lf 128104447402121) (lf 123158389325900) (lf 7231979452087373643814) (lf 128104447402121)) (node (lf 15503843527) (lf 1080966175753977886) (lf 15503843527) (lf 15503843527)) (node (lf 16577798375) (lf 8265042167208377647162) (lf 16577798375) (lf 16577798375))) (node (node (lf 9887652997285959254020) (lf 3228009) (lf 738668407435853838) (lf 9887652997285959254020)) (node (lf 61026184060967) (lf 102264782405656) (lf 8707709977384637136946) (lf 61026184060967)) (node (lf 100949364644900102929432590) (lf 9371846801737359360040) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1080994218402152620) (lf 1080987070099095636) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 10671546503) (lf 116559171977244) (lf 1062930883168043028) (lf 10671546503)) (node (lf 35737953558553) (lf 1144006672784883740) (lf 35737953558553) (lf 35737953558553)) (node (lf 1826967) (lf 9150539918246993887276) (lf 1826967) (lf 1826967)) (node (lf 8121147509) (lf 1062965521945559082) (lf 8121147509) (lf 8121147509))) (node (node (lf 15100813465) (lf 16107724846) (lf 6272640672762163413028) (lf 15100813465)) (node (lf 34638307647519) (lf 16106749980) (lf 34638307647519) (lf 34638307647519)) (node (lf 1040479) (lf 139650191573046) (lf 1040479) (lf 1040479)) (node (lf 3293443) (lf 765686706665242632) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4765048839) (lf 3547567) (lf 8707628891700623392780) (lf 4765048839)) (node (lf 102815948431499) (lf 1144050655733727352) (lf 855777391849963562) (lf 102815948431499)) (node (lf 99135754527527676485877768) (lf 8265069173412979130398) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 132506789404873) (lf 1117024661466447930) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 113810124955787) (lf 3342709) (lf 1071934784022118414) (lf 113810124955787)) (node (lf 35737416622125) (lf 7600896311467144855576) (lf 8560172059089269456956) (lf 35737416622125)) (node (lf 53331750412361) (lf 131952938434604) (lf 53331750412361) (lf 53331750412361)) (node (lf 1080995317913796814) (lf 1004396184787566604) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 972865490711134356) (lf 107212987531294) (lf 8707718968091217477652) (lf 972865490711134356)) (node (lf 34638576115755) (lf 109955994992668) (lf 34638576115755) (lf 34638576115755)) (node (lf 15101272277) (lf 1966126) (lf 15101272277) (lf 15101272277)) (node (lf 8523833451) (lf 134155384815664) (lf 8523833451) (lf 8523833451))) (node (node (lf 10773348921001831055364) (lf 14228676692) (lf 801730896981262372) (lf 10773348921001831055364)) (node (lf 1144019871287689374) (lf 139654083887132) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 942181) (lf 136352327729216) (lf 942181) (lf 942181)) (node (lf 3244303) (lf 846751500763332616) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 155659) (lf 3195173) (lf 639588116121894924) (lf 155659)) (node (lf 819747502366670982) (lf 864793393975787578) (lf 7674692301558441803812) (lf 819747502366670982)) (node (lf 12953551008) (lf 837756396002197534) (lf 12953551008) (lf 12953551008)) (node (lf 1876069) (lf 136353669906516) (lf 1876069) (lf 1876069))) (node (node (lf 10268778629) (lf 3457359) (lf 7231970430594467725324) (lf 10268778629)) (node (lf 59926672416805) (lf 9150296712871999160344) (lf 103358120001584) (lf 59926672416805)) (node (lf 5302214667) (lf 954855485616799784) (lf 5302214667) (lf 5302214667)) (node (lf 7449976939) (lf 1080987068756918336) (lf 7449976939) (lf 7449976939))) (node (node (lf 3422773267) (lf 878296495538143256) (lf 882793497827508244) (lf 3422773267)) (node (lf 1089973376620322978) (lf 9371873814539030609944) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 102762089264516544363790356) (lf 9371765739143089799212) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2007157) (lf 10738098232) (lf 2007157) (lf 2007157))) (node (node (lf 10478164980977407000588) (lf 131954482937896) (lf 1044928582776586282) (lf 10478164980977407000588)) (node (lf 35738222026781) (lf 100060658843676) (lf 35738222026781) (lf 35738222026781)) (node (lf 104576584825608356753915930) (lf 954873077803057198) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 137455329968316) (lf 7010402333927667777544) (lf 137455329968316) (lf 137455329968316)))) (node (node (node (lf 7158066364012550996100) (lf 3211569) (lf 87970325921804) (lf 7158066364012550996100)) (node (lf 31339370061861) (lf 1116998271643877440) (lf 1062940778772693030) (lf 31339370061861)) (node (lf 125908377215173) (lf 139648580960286) (lf 125908377215173) (lf 125908377215173)) (node (lf 15906676933) (lf 1144014369366573110) (lf 15906676933) (lf 15906676933))) (node (node (lf 11476770955) (lf 3318163) (lf 6936642382528994508814) (lf 11476770955)) (node (lf 130303739076749) (lf 7822194189957278826520) (lf 1044939574134423600) (lf 130303739076749)) (node (lf 100344827939109294114947084) (lf 8264979106917989695528) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1639370194860933196) (lf 1117009263874179148) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 116558434312324) (lf 94568939094044) (lf 765693303735009300) (lf 116558434312324)) (node (lf 105015642841239) (lf 86866519113756) (lf 105015642841239) (lf 105015642841239)) (node (lf 974871) (lf 927836086473424940) (lf 974871) (lf 974871)) (node (lf 8523800631) (lf 1004407181648838694) (lf 8523800631) (lf 8523800631))) (node (node (lf 8191075032088930599054) (lf 1335342) (lf 104464342564920) (lf 8191075032088930599054)) (node (lf 35738356211759) (lf 1116998268757737500) (lf 35738356211759) (lf 35738356211759)) (node (lf 1810525) (lf 136355548954670) (lf 1810525) (lf 1810525)) (node (lf 8523817057) (lf 6272631650169745866760) (lf 8523817057) (lf 8523817057)))) (node (node (node (lf 10000375941) (lf 3506491) (lf 6272640659568023879692) (lf 10000375941)) (node (lf 1044928033423917192) (lf 139651063988300) (lf 93462246850602) (lf 1044928033423917192)) (node (lf 44535120453701) (lf 9150449838557864919070) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040911015) (lf 131953878204474) (lf 16040911015) (lf 16040911015))) (node (node (lf 11610988683) (lf 3178861) (lf 747675606690611214) (lf 11610988683)) (node (lf 34637770743847) (lf 113259898847256) (lf 882808885621522488) (lf 34637770743847)) (node (lf 131405666967751) (lf 8265096200508301541416) (lf 131405666967751) (lf 131405666967751)) (node (lf 13503584176538450182190) (lf 9372062998708729348180) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 1253401) (lf 136352529055772) (lf 846758097833099284) (lf 1253401)) (node (lf 66524279136281) (lf 837764092583575580) (lf 66524279136281) (lf 66524279136281)) (node (lf 9076798002143725928598) (lf 9371954890327439704108) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 66528306077753) (lf 14160429104) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 303139) (lf 139651063988270) (lf 7674593222366639472676) (lf 303139)) (node (lf 106115691405495) (lf 1008919572671741980) (lf 106115691405495) (lf 106115691405495)) (node (lf 2089183) (lf 113262180548666) (lf 2089183) (lf 2089183)) (node (lf 3522823) (lf 7674611221371986198536) (lf 3522823) (lf 3522823)))) (node (node (node (lf 11208351879) (lf 3260741) (lf 76969572433932) (lf 11208351879)) (node (lf 1053936882281627786) (lf 83565970948120) (lf 8560136020396645777450) (lf 1053936882281627786)) (node (lf 128107132035269) (lf 8265096195010743402526) (lf 128107132035269) (lf 128107132035269)) (node (lf 136905372803301) (lf 8265042170506912530496) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 14026924173) (lf 3449251) (lf 936826793187803150) (lf 14026924173)) (node (lf 11215908654132681343016) (lf 9371783742546483036184) (lf 8707800054874742849596) (lf 11215908654132681343016)) (node (lf 132506252353743) (lf 105564659515436) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507192107241) (lf 122604942196748) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1269787) (lf 131954482855966) (lf 846766900637040676) (lf 1269787)) (node (lf 105016045559987) (lf 16106504220) (lf 105016045559987) (lf 105016045559987)) (node (lf 15101272265) (lf 864791188308672558) (lf 15101272265) (lf 15101272265)) (node (lf 2056435) (lf 122608297689144) (lf 2056435) (lf 2056435))) (node (node (lf 774711505958748292) (lf 15033983072) (lf 936838887815643172) (lf 774711505958748292)) (node (lf 35738356260921) (lf 1080956280149180446) (lf 35738356260921) (lf 35738356260921)) (node (lf 942187) (lf 16107765832) (lf 942187) (lf 942187)) (node (lf 3375385) (lf 7674692286165279014920) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1204357) (lf 3326245) (lf 720657313635139596) (lf 1204357)) (node (lf 1035927981061849222) (lf 954870335869190202) (lf 9002857874867945439268) (lf 1035927981061849222)) (node (lf 1614019) (lf 131951998910494) (lf 1614019) (lf 1614019)) (node (lf 7047258149) (lf 139653010145376) (lf 7047258149) (lf 7047258149))) (node (node (lf 11342651529) (lf 3424597) (lf 8781496932788888633356) (lf 11342651529)) (node (lf 33538124849165) (lf 7379454317788934766616) (lf 127550328602672) (lf 33538124849165)) (node (lf 44535388921925) (lf 1144006672784932904) (lf 44535388921925) (lf 44535388921925)) (node (lf 7181262891) (lf 1008916274136842312) (lf 7181262891) (lf 7181262891))) (node (node (lf 12013723795) (lf 878301993096364056) (lf 6272631656766815633428) (lf 12013723795)) (node (lf 1499191) (lf 1080987066072563736) (lf 1499191) (lf 1499191)) (node (lf 134704470204565) (lf 7822257251347178405932) (lf 134704470204565) (lf 134704470204565)) (node (lf 16712114419) (lf 1004396186398179364) (lf 16712114419) (lf 16712114419))) (node (node (lf 1302559) (lf 13087637548) (lf 10737877040) (lf 1302559)) (node (lf 1423172670715281452) (lf 1116992771199516700) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 2056413) (lf 16106749998) (lf 2056413) (lf 2056413)) (node (lf 2089087) (lf 666607514862911496) (lf 2089087) (lf 2089087)))) (node (node (node (lf 2483101701) (lf 3162419) (lf 6125057699778824273932) (lf 2483101701)) (node (lf 57728185999397) (lf 927851487487967304) (lf 936839987327336486) (lf 57728185999397)) (node (lf 8412670170696942895236) (lf 819741998700740638) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15369543845) (lf 9371900852629469298742) (lf 15369543845) (lf 15369543845))) (node (node (lf 13624270987) (lf 3473761) (lf 765699907113009166) (lf 13624270987)) (node (lf 1062952877763674252) (lf 9371720692151699734552) (lf 1044942872669356080) (lf 1062952877763674252)) (node (lf 61028331806795) (lf 7822284270745919422504) (lf 61028331806795) (lf 61028331806795)) (node (lf 1639370194458083372) (lf 136355548954700) (lf 1639370194458083372) (lf 1639370194458083372))) (node (node (lf 3691192343) (lf 1597468) (lf 7010528441314304147476) (lf 3691192343)) (node (lf 135802505322663) (lf 1144001175226662940) (lf 135802505322663) (lf 135802505322663)) (node (lf 1777863) (lf 1116987273641558060) (lf 1777863) (lf 1777863)) (node (lf 16712130791) (lf 116009885696042) (lf 16712130791) (lf 16712130791))) (node (node (lf 8191210140077751713934) (lf 107215269134382) (lf 855787294031331388) (lf 8191210140077751713934)) (node (lf 69823350956079) (lf 954873077803057180) (lf 69823350956079) (lf 69823350956079)) (node (lf 6241820749) (lf 105565330604086) (lf 6241820749) (lf 6241820749)) (node (lf 211114689232960) (lf 7010501413119470108680) (lf 211114689232960) (lf 211114689232960)))) (node (node (node (lf 13221666949) (lf 3277117) (lf 8781397853597086302220) (lf 13221666949)) (node (lf 32438747504683) (lf 1117009268907638868) (lf 936842186350526506) (lf 32438747504683)) (node (lf 57729259986953) (lf 9150485867354883948574) (lf 57729259986953) (lf 57729259986953)) (node (lf 1908841) (lf 9150512904345811009594) (lf 1908841) (lf 1908841))) (node (node (lf 43433863667727) (lf 3342701) (lf 8781397854696597929998) (lf 43433863667727)) (node (lf 61027123585067) (lf 136349643374616) (lf 1071960072789655608) (lf 61027123585067)) (node (lf 8781650092566125297862) (lf 9371954888128416448552) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 140203907735787) (lf 1004392885984198664) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10330573011789929414664) (lf 107212987285534) (lf 1062930883168108564) (lf 10330573011789929414664)) (node (lf 66524279021593) (lf 954857684640038940) (lf 66524279021593) (lf 66524279021593)) (node (lf 8120901717) (lf 12214255662) (lf 8120901717) (lf 8120901717)) (node (lf 136905641238745) (lf 103360468844592) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1351843) (lf 13087752250) (lf 765702100364902436) (lf 1351843)) (node (lf 140200686117047) (lf 1008922871206674460) (lf 140200686117047) (lf 140200686117047)) (node (lf 123709622460577) (lf 136351925076026) (lf 123709622460577) (lf 123709622460577)) (node (lf 3293449) (lf 855758700152225800) (lf 3293449) (lf 3293449)))) (node (node (node (lf 7305658333200028598407) (lf 3375433) (lf 936825693676109836) (lf 7305658333200028598407)) (node (lf 26941055131685) (lf 83567984214040) (lf 8560145027595900534826) (lf 26941055131685)) (node (lf 128107668971721) (lf 9150593953745941037086) (lf 128107668971721) (lf 128107668971721)) (node (lf 128108474212521) (lf 1008911876090331200) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 10805682313) (lf 3359103) (lf 8560136005003482988558) (lf 10805682313)) (node (lf 1369129474381414440) (lf 7822320290746845429784) (lf 8781695117560772362300) (lf 1369129474381414440)) (node (lf 15101206729) (lf 116559775957036) (lf 15101206729) (lf 15101206729)) (node (lf 132507124990184) (lf 1004407179904008204) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 3959660571) (lf 1116999920575774750) (lf 765703206855852070) (lf 3959660571)) (node (lf 103916399583387) (lf 12482723868) (lf 103916399583387) (lf 103916399583387)) (node (lf 14564270233) (lf 864793387331960878) (lf 14564270233) (lf 14564270233)) (node (lf 17114816747) (lf 5460866824533992112136) (lf 17114816747) (lf 17114816747))) (node (node (lf 1026915284114751620) (lf 16644595832) (lf 1098968476816900132) (lf 1026915284114751620)) (node (lf 4362592313) (lf 6715389548831227346974) (lf 4362592313) (lf 4362592313)) (node (lf 1990885) (lf 14227767372) (lf 1990885) (lf 1990885)) (node (lf 3375389) (lf 9002857859474782650376) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1204359) (lf 3309863) (lf 666609713886167052) (lf 1204359)) (node (lf 22542605918217) (lf 1116999922454822970) (lf 9003056033251550101540) (lf 22542605918217)) (node (lf 46734412161093) (lf 105563719991326) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852564549) (lf 7084387493895012302902) (lf 7852564549) (lf 7852564549))) (node (node (lf 7379454317793297612932) (lf 3408215) (lf 9002866868873060663308) (lf 7379454317793297612932)) (node (lf 103915460059301) (lf 9150341748868272947224) (lf 855787287454646320) (lf 103915460059301)) (node (lf 59928551710733) (lf 109962437656616) (lf 59928551710733) (lf 59928551710733)) (node (lf 15906726059) (lf 8265096218100487585864) (lf 15906726059) (lf 15906726059))) (node (node (lf 10182981046450943836164) (lf 107212584878104) (lf 747678905225494548) (lf 10182981046450943836164)) (node (lf 34638441930791) (lf 1144046256949018648) (lf 34638441930791) (lf 34638441930791)) (node (lf 9002984002601856041108) (lf 9371783753541599313964) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 136905641205973) (lf 1004406082002976804) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10551960982613777367054) (lf 94568939356204) (lf 114359947362352) (lf 10551960982613777367054)) (node (lf 12685107373) (lf 1116994970222805020) (lf 12685107373) (lf 12685107373)) (node (lf 1826971) (lf 131955220398126) (lf 1826971) (lf 1826971)) (node (lf 115457101795695841518534718) (lf 7010429355525432049672) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 4630618117) (lf 3424567) (lf 738667308461096972) (lf 4630618117)) (node (lf 57727649128457) (lf 1117002671837872200) (lf 8560136018197622521894) (lf 57727649128457)) (node (lf 98531217785703672605851654) (lf 9371765731446508404766) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7449927751) (lf 8265006138411358617658) (lf 7449927751) (lf 7449927751))) (node (node (lf 1155085) (lf 3162467) (lf 855771899660582926) (lf 1155085)) (node (lf 26941189349391) (lf 1008889885857529880) (lf 1098992666072973360) (lf 26941189349391)) (node (lf 61028197523471) (lf 9371810772940340330536) (lf 61028197523471) (lf 61028197523471)) (node (lf 16175177957) (lf 9371900865823608832078) (lf 16175177957) (lf 16175177957))) (node (node (lf 10268893319) (lf 107215269134364) (lf 846758097833033748) (lf 10268893319)) (node (lf 1107986125593821334) (lf 954855485616750620) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 2023635) (lf 9150512896649229615148) (lf 2023635) (lf 2023635)) (node (lf 17114783975) (lf 1004407181917274154) (lf 17114783975) (lf 17114783975))) (node (node (lf 12953329823) (lf 13086851118) (lf 1071960076145508412) (lf 12953329823)) (node (lf 69823216705591) (lf 1144024264971190300) (lf 69823216705591) (lf 69823216705591)) (node (lf 1843421) (lf 116560447045686) (lf 1843421) (lf 1843421)) (node (lf 3219847) (lf 6936723444023752441864) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2617319431) (lf 3408193) (lf 7010528436916257636364) (lf 2617319431)) (node (lf 90068884532267570048622626) (lf 1117015865977405536) (lf 1098971775351783466) (lf 90068884532267570048622626)) (node (lf 57729259970569) (lf 131951999156254) (lf 57729259970569) (lf 57729259970569)) (node (lf 108807751456828358694338600) (lf 9371900854828492554298) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 13892706443) (lf 3178869) (lf 8781415869095107444750) (lf 13892706443)) (node (lf 61027123585039) (lf 9150404799263056248856) (lf 1071971067906097208) (lf 61027123585039)) (node (lf 8781650092016033906830) (lf 11543101484) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 140203907735759) (lf 950373879711924232) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 88520954912905) (lf 878301993499017246) (lf 8707709960891962720276) (lf 88520954912905)) (node (lf 11511308769138242289688) (lf 1144008871808172060) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 6510288921) (lf 622638) (lf 6510288921) (lf 6510288921)) (node (lf 1121531563521933528) (lf 127558314950704) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1351717) (lf 1335372) (lf 7674611236765148987428) (lf 1351717)) (node (lf 140200551866527) (lf 131956428505116) (lf 140200551866527) (lf 140200551866527)) (node (lf 1013431976714698912) (lf 113262583201856) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3260685) (lf 1071931485487235080) (lf 3260685) (lf 3260685)))) (node (node (node (lf 9740061028098481635332) (lf 3539273) (lf 1098955282677366796) (lf 9740061028098481635332)) (node (lf 33538124898341) (lf 131951596109848) (lf 8707746001783609655338) (lf 33538124898341)) (node (lf 7969930299079227113608) (lf 9372062969021915398174) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 136904835670185) (lf 7822347334334842257472) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 87970460827784) (lf 3506559) (lf 8781713106670514438158) (lf 87970460827784)) (node (lf 11289920815357227327522) (lf 1008889885857775640) (lf 9003074061943710777406) (lf 11289920815357227327522)) (node (lf 696403) (lf 139649520484396) (lf 696403) (lf 696403)) (node (lf 132506990739664) (lf 78070896001038) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 10671579283) (lf 11275624488) (lf 855775199403425830) (lf 10671579283)) (node (lf 7010609527555859234970) (lf 13825064988) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1007709) (lf 900825483422728238) (lf 1007709) (lf 1007709)) (node (lf 16846332141) (lf 6936606350433440595976) (lf 16846332141) (lf 16846332141))) (node (node (lf 56628540137479) (lf 878307492667850806) (lf 855774093315080228) (lf 56628540137479)) (node (lf 4362575921) (lf 7600833264370896437278) (lf 4362575921) (lf 4362575921)) (node (lf 1892547) (lf 17046683724) (lf 1892547) (lf 1892547)) (node (lf 3522845) (lf 7674728314962298044424) (lf 3522845) (lf 3522845)))))) (node (node (node (node (node (lf 90117) (lf 3490079) (lf 5460875833932270125068) (lf 90117)) (node (lf 100616656707719) (lf 1116992774085738550) (lf 1098968476816965668) (lf 100616656707719)) (node (lf 106115624304800) (lf 9371720695450234617886) (lf 106115624304800) (lf 106115624304800)) (node (lf 1990851) (lf 139651802185806) (lf 1990851) (lf 1990851))) (node (node (lf 10268778631) (lf 3359055) (lf 1062926485121597452) (lf 10268778631)) (node (lf 59926403964941) (lf 6715326495137909162008) (lf 855781789896425520) (lf 59926403964941)) (node (lf 1663051) (lf 900812289283047464) (lf 1663051) (lf 1663051)) (node (lf 9150666052579047833768) (lf 1080980471687053376) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 114359947853960) (lf 878288798956634136) (lf 87970862792724) (lf 114359947853960)) (node (lf 133602945163411) (lf 8265069170114444247064) (lf 133602945163411) (lf 133602945163411)) (node (lf 1744981) (lf 8264961094718503436332) (lf 1744981) (lf 1744981)) (node (lf 16577880243) (lf 122606553661476) (lf 16577880243) (lf 16577880243))) (node (node (lf 837756402512576650) (lf 900827139132686376) (lf 846770199171924010) (lf 837756402512576650)) (node (lf 9224227823600260169882) (lf 17046683676) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1007691) (lf 131954280759342) (lf 1007691) (lf 1007691)) (node (lf 16443482301) (lf 639585917098639368) (lf 16443482301) (lf 16443482301)))) (node (node (node (lf 1597579) (lf 3309867) (lf 738678309214519308) (lf 1597579)) (node (lf 31338833174537) (lf 954870336271843392) (lf 855775192826642470) (lf 31338833174537)) (node (lf 97926681079912863791333380) (lf 123155906297886) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638241477) (lf 9371783759039157452854) (lf 15638241477) (lf 15638241477))) (node (node (lf 2885804043) (lf 3359067) (lf 666610813397794830) (lf 2885804043)) (node (lf 130303739125901) (lf 7379472332187444281368) (lf 1071960072789655600) (lf 130303739125901)) (node (lf 100344827939109294114947140) (lf 136350717116456) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15772246187) (lf 1144046260170244168) (lf 15772246187) (lf 15772246187))) (node (node (lf 116558434312338) (lf 1144021517937393688) (lf 7231871355800711905300) (lf 116558434312338)) (node (lf 93696104703966975552176150) (lf 10603446300) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 680007) (lf 1080973873275011116) (lf 680007) (lf 680007)) (node (lf 8121147447) (lf 116009617195046) (lf 8121147447) (lf 8121147447))) (node (node (lf 105014166282383) (lf 1116987276527599660) (lf 846774597218435122) (lf 105014166282383)) (node (lf 35738356244527) (lf 954868679756480540) (lf 35738356244527) (lf 35738356244527)) (node (lf 1663131) (lf 131956428505134) (lf 1663131) (lf 1663131)) (node (lf 1148555359906676926) (lf 846764700003172360) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 10000343173) (lf 3359035) (lf 8707601870102859120652) (lf 10000343173)) (node (lf 128104447385737) (lf 16107462732) (lf 8781505954281794551846) (lf 128104447385737)) (node (lf 13893165191) (lf 9150422816960100646942) (lf 13893165191) (lf 13893165191)) (node (lf 15638257863) (lf 1080973874214535226) (lf 15638257863) (lf 15638257863))) (node (node (lf 9887797112474035109892) (lf 3260777) (lf 6936714440123032567822) (lf 9887797112474035109892)) (node (lf 34637904994319) (lf 105563317338136) (lf 8781496953679609561138) (lf 34637904994319)) (node (lf 100949364644899552838074382) (lf 1008898681950797864) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1957999) (lf 9150593983432754987092) (lf 1957999) (lf 1957999))) (node (node (lf 12282224791) (lf 116561319460892) (lf 1071938082557001748) (lf 12282224791)) (node (lf 66524816023607) (lf 94561087356956) (lf 66524816023607) (lf 66524816023607)) (node (lf 2023623) (lf 9371900847131911159852) (lf 2023623) (lf 2023623)) (node (lf 8121147449) (lf 1071972721200316458) (lf 8121147449) (lf 8121147449))) (node (node (lf 123708011454617) (lf 136350381572142) (lf 747687701318516772) (lf 123708011454617)) (node (lf 69823216672815) (lf 136347495530524) (lf 69823216672815) (lf 69823216672815)) (node (lf 778271) (lf 105565599039546) (lf 778271) (lf 778271)) (node (lf 3326211) (lf 765686707202113544) (lf 3326211) (lf 3326211)))) (node (node (node (lf 79187223900077411688054791) (lf 3178821) (lf 8781415867995595816972) (lf 79187223900077411688054791)) (node (lf 129205167038635) (lf 1144050657881211000) (lf 1062942977796014122) (lf 129205167038635)) (node (lf 99135754527527676485861384) (lf 1080977170870419486) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 132506789404841) (lf 1144046259230720058) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 927828394254614662) (lf 3252619) (lf 6936777490517815869454) (lf 927828394254614662)) (node (lf 35737416622121) (lf 8264979098121896673304) (lf 8707746011679214305340) (lf 35737416622121)) (node (lf 53331750395977) (lf 1116987273641312300) (lf 53331750395977) (lf 53331750395977)) (node (lf 1144046262788374734) (lf 116007872364556) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 972861642219094152) (lf 954870333990141982) (lf 8707800032884510294036) (lf 972861642219094152)) (node (lf 94905178124558541550665754) (lf 5100650524) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14564368585) (lf 16643981358) (lf 14564368585) (lf 14564368585)) (node (lf 8523833403) (lf 116011093688376) (lf 8523833403) (lf 8523833403))) (node (node (lf 95119098552453) (lf 15033172003) (lf 90163711967268) (lf 95119098552453)) (node (lf 1144019871287656606) (lf 1144050653250650140) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 876647) (lf 139650862661696) (lf 876647) (lf 876647)) (node (lf 3293455) (lf 936823494652919816) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227941) (lf 639588116658765836) (lf 77978150488493595035746308)) (node (lf 1035927981128999074) (lf 878307492936286266) (lf 8560136017098110894116) (lf 1035927981128999074)) (node (lf 1597507) (lf 864777994169073694) (lf 1597507) (lf 1597507)) (node (lf 7315726437) (lf 139652204838996) (lf 7315726437) (lf 7315726437))) (node (node (lf 11342520453) (lf 3539279) (lf 7674692288364302270476) (lf 11342520453)) (node (lf 33538393350157) (lf 9371657641756916432920) (lf 104457765847088) (lf 33538393350157)) (node (lf 15772278987) (lf 1008898681950552104) (lf 15772278987) (lf 15772278987)) (node (lf 7315742763) (lf 1117024661869101120) (lf 7315742763) (lf 7315742763))) (node (node (lf 10134659219) (lf 107212584632344) (lf 1044923084413141012) (lf 10134659219)) (node (lf 1089971177395601554) (lf 8265096191712208519192) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 102762974726248130400632852) (lf 7379535393577343860780) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1675405039932162148) (lf 129757338665068) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 10478164998020038606868) (lf 1116985077504344104) (lf 1062942981286101034) (lf 10478164998020038606868)) (node (lf 33539064438813) (lf 927841584031383580) (lf 33539064438813) (lf 33539064438813)) (node (lf 1827037) (lf 1008916274136809518) (lf 1827037) (lf 1827037)) (node (lf 137455329837244) (lf 7674485120582419595272) (lf 137455329837244) (lf 137455329837244)))) (node (node (node (lf 1089541) (lf 3244337) (lf 846764700271607820) (lf 1089541)) (node (lf 26940786647049) (lf 1116999922857476160) (lf 1071947978161651750) (lf 26940786647049)) (node (lf 1026937276696404162) (lf 6863008537417445982238) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 15906676901) (lf 9150512902146787754038) (lf 15906676901) (lf 15906676901))) (node (node (lf 13624254603) (lf 3375457) (lf 7010429358823966933006) (lf 13624254603)) (node (lf 846771849111306380) (lf 8264916047727113371672) (lf 1062953972912341040) (lf 846771849111306380)) (node (lf 100344827939109294114897932) (lf 7379562412976084877352) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1639370194860933164) (lf 1144030862041055308) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 1237015) (lf 107213926793244) (lf 6567806583544469602324) (lf 1237015)) (node (lf 135802505322675) (lf 954849988058529820) (lf 135802505322675) (lf 135802505322675)) (node (lf 103367511432038938879508502) (lf 954857684640301100) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 7986798647) (lf 116009885630506) (lf 7986798647) (lf 7986798647))) (node (node (lf 8191210140627843104918) (lf 1597486) (lf 114359947362360) (lf 8191210140627843104918)) (node (lf 35738356211743) (lf 1144019866924613660) (lf 35738356211743) (lf 35738356211743)) (node (lf 6510321749) (lf 139654083887150) (lf 6510321749) (lf 6510321749)) (node (lf 8523817025) (lf 738665108900970504) (lf 8523817025) (lf 8523817025)))) (node (node (node (lf 11074117765) (lf 3178813) (lf 747674507178983436) (lf 11074117765)) (node (lf 127554691580040) (lf 1117005968225271886) (lf 846770192460939306) (lf 127554691580040)) (node (lf 57729259987013) (lf 7822320294045380313118) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577781927) (lf 1116994970222952506) (lf 16577781927) (lf 16577781927))) (node (node (lf 11610988677) (lf 3195245) (lf 747675607227482126) (lf 11610988677)) (node (lf 25841409253391) (lf 116558433779736) (lf 936852081955274808) (lf 25841409253391)) (node (lf 131405666967695) (lf 1080980470076440616) (lf 131405666967695) (lf 131405666967695)) (node (lf 13503516619794991923246) (lf 1117024664016584800) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 31337759301641) (lf 139651063988252) (lf 855765297222058004) (lf 31337759301641)) (node (lf 35737953443865) (lf 900814488306286620) (lf 35737953443865) (lf 35737953443865)) (node (lf 1777753) (lf 1117024660526923820) (lf 1777753) (lf 1777753)) (node (lf 8121032761) (lf 14965735472) (lf 8121032761) (lf 8121032761))) (node (node (lf 319523) (lf 12215148598) (lf 8560036937906308562980) (lf 319523)) (node (lf 106115691405471) (lf 131955220398108) (lf 106115691405471) (lf 106115691405471)) (node (lf 1826975) (lf 116560715481146) (lf 1826975) (lf 1826975)) (node (lf 3178761) (lf 8781415865796572561416) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13355835527) (lf 3293509) (lf 846753699786522636) (lf 13355835527)) (node (lf 8633913990596238000266) (lf 10200776728) (lf 8707709972986590625834) (lf 8633913990596238000266)) (node (lf 114912455598217) (lf 9150539910550412492830) (lf 114912455598217) (lf 114912455598217)) (node (lf 132506789388489) (lf 1080973874617188416) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 10805698697) (lf 3187075) (lf 7010609502809062080526) (lf 10805698697)) (node (lf 1369121227842879528) (lf 864774696439644184) (lf 8781587031169715273788) (lf 1369121227842879528)) (node (lf 15101206735) (lf 109962706092076) (lf 15101206735) (lf 15101206735)) (node (lf 132507192107217) (lf 950362884863918092) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 2080612379) (lf 1116979577059827742) (lf 882795697656070180) (lf 2080612379)) (node (lf 105016045559979) (lf 136347495284764) (lf 105016045559979) (lf 105016045559979)) (node (lf 16711950553) (lf 954863182198259758) (lf 16711950553) (lf 16711950553)) (node (lf 2056427) (lf 127558314950712) (lf 2056427) (lf 2056427))) (node (node (lf 1026915284316102818) (lf 1966243) (lf 1044925280483147812) (lf 1026915284316102818)) (node (lf 35738356260913) (lf 9371702681051725103134) (lf 35738356260913) (lf 35738356260913)) (node (lf 106994141370981130044981282) (lf 136352864600136) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3408153) (lf 8560136001704948105224) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1335429) (lf 3162407) (lf 6051198665889813790732) (lf 1335429)) (node (lf 1384489) (lf 1008913531397734458) (lf 8560145024297365651492) (lf 1384489)) (node (lf 1630403) (lf 1116979577059917854) (lf 1630403) (lf 1630403)) (node (lf 7852630117) (lf 16644964472) (lf 7852630117) (lf 7852630117))) (node (node (lf 13490135177) (lf 3473749) (lf 9002857861673805905932) (lf 13490135177)) (node (lf 59927477723173) (lf 756688305382555672) (lf 129749620293680) (lf 59927477723173)) (node (lf 44535388921869) (lf 100066832859176) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040960235) (lf 131954817728584) (lf 16040960235) (lf 16040960235))) (node (node (lf 7748434236364146507923) (lf 878304192119652376) (lf 738671705970737172) (lf 7748434236364146507923)) (node (lf 34638441930803) (lf 9150593950447406153752) (lf 34638441930803) (lf 34638441930803)) (node (lf 9003002018649834406084) (lf 8264979109117012951084) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16443662549) (lf 122606552743972) (lf 16443662549) (lf 16443662549))) (node (node (lf 10551960965571011592206) (lf 819749701120606252) (lf 103364830920752) (lf 10551960965571011592206)) (node (lf 1423172670715166748) (lf 1144014369366392860) (lf 1423172670715166748) (lf 1423172670715166748)) (node (lf 1810587) (lf 139646433067054) (lf 1810587) (lf 1810587)) (node (lf 8523800687) (lf 6567707497755597504520) (lf 8523800687) (lf 8523800687)))) (node (node (node (lf 4630585349) (lf 3195187) (lf 6272631652368769122316) (lf 4630585349)) (node (lf 57727112224777) (lf 954873085252239432) (lf 1044926379994841126) (lf 57727112224777)) (node (lf 1026937276495052932) (lf 7822239229252087496734) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1892455) (lf 9150593966940080570422) (lf 1892455) (lf 1892455))) (node (node (lf 11476885643) (lf 3490145) (lf 87970460073998) (lf 11476885643)) (node (lf 1062952877763625100) (lf 10200924184) (lf 1062957271447273520) (lf 1062952877763625100)) (node (lf 44535523139599) (lf 8265006128515753967656) (lf 44535523139599) (lf 44535523139599)) (node (lf 16175177963) (lf 139654083887180) (lf 16175177963) (lf 16175177963))) (node (node (lf 3691241495) (lf 100066497314844) (lf 8707628896098669903892) (lf 3691241495)) (node (lf 855784546461073558) (lf 11274616860) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 2023641) (lf 1144008871808434220) (lf 2023641) (lf 2023641)) (node (lf 16712130743) (lf 950362886877184042) (lf 16712130743) (lf 16712130743))) (node (node (lf 10805829785) (lf 109962102112302) (lf 882808891795603516) (lf 10805829785)) (node (lf 69823350956063) (lf 1008916274136809500) (lf 69823350956063) (lf 69823350956063)) (node (lf 6241820701) (lf 109963377180726) (lf 6241820701) (lf 6241820701)) (node (lf 211114689036352) (lf 8560027915313891016712) (lf 211114689036352) (lf 211114689036352)))) (node (node (node (lf 13221798021) (lf 3309885) (lf 765688905688498188) (lf 13221798021)) (node (lf 58827831894059) (lf 1144030866671910996) (lf 1044928579018031146) (lf 58827831894059)) (node (lf 57729796874309) (lf 9371846796239801221150) (lf 57729796874309) (lf 57729796874309)) (node (lf 66527500509225) (lf 9371873833230728282170) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 9961448981879698046982) (lf 3285391) (lf 765690005200125966) (lf 9961448981879698046982)) (node (lf 61026049810447) (lf 139648178307096) (lf 882809985133166648) (lf 61026049810447)) (node (lf 8191291231262545068174) (lf 1117024660258488360) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507192090831) (lf 950352988990685192) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 10330573028832560988180) (lf 10940039198) (lf 7231970434992514236436) (lf 10330573028832560988180)) (node (lf 11511056563710617518104) (lf 1008900880973791260) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 5973385241) (lf 12482723886) (lf 5973385241) (lf 5973385241)) (node (lf 1121531563521933528) (lf 122608163455024) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1368227) (lf 12886237248) (lf 6936741473815424745508) (lf 1368227)) (node (lf 140200686117023) (lf 131955623100444) (lf 140200686117023) (lf 140200686117023)) (node (lf 1013431976714764496) (lf 139650460008506) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3326217) (lf 936823494652854280) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1122313) (lf 3408201) (lf 1044912086343614476) (lf 1122313)) (node (lf 33538393350187) (lf 927825091356753944) (lf 8707718980185845383210) (lf 33538393350187)) (node (lf 128107132035209) (lf 9371954882630858309662) (lf 128107132035209) (lf 128107132035209)) (node (lf 136905372803273) (lf 131954280857664) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 14026907785) (lf 3383707) (lf 8707709957593427836942) (lf 14026907785)) (node (lf 1466419) (lf 8265042148516679974936) (lf 9003056046445689634876) (lf 1466419)) (node (lf 16174948553) (lf 123156845821996) (lf 16174948553) (lf 16174948553)) (node (lf 1085498367919587536) (lf 122606285078542) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 2080595987) (lf 1144003926154002462) (lf 91270202916902) (lf 2080595987)) (node (lf 105015911276715) (lf 12885426204) (lf 105015911276715) (lf 105015911276715)) (node (lf 16711884953) (lf 1008908577555300398) (lf 16711884953) (lf 16711884953)) (node (lf 17114816699) (lf 6124949611188743929864) (lf 17114816699) (lf 17114816699))) (node (node (lf 1368103) (lf 17046986878) (lf 6936777502612443775012) (lf 1368103)) (node (lf 4362592305) (lf 6862963501421172195358) (lf 4362592305) (lf 4362592305)) (node (lf 1876163) (lf 15033172044) (lf 1876163) (lf 1876163)) (node (lf 3391773) (lf 7674701293364533772296) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1335431) (lf 3326247) (lf 6936642381429482881036) (lf 1335431)) (node (lf 57727112241189) (lf 1144021520219095098) (lf 765703199339659302) (lf 57727112241189)) (node (lf 55531042054213) (lf 109961766567966) (lf 55531042054213) (lf 55531042054213)) (node (lf 7852564517) (lf 7379535399074901999670) (lf 7852564517) (lf 7852564517))) (node (node (lf 1138699) (lf 3424599) (lf 7674728317161321299980) (lf 1138699)) (node (lf 95119232770189) (lf 774702701878804504) (lf 882808885621522480) (lf 95119232770189)) (node (lf 59928820162629) (lf 11274911784) (lf 59928820162629) (lf 59928820162629)) (node (lf 16846282987) (lf 9371900862525073948744) (lf 16846282987) (lf 16846282987))) (node (node (lf 117108257235091) (lf 954870333587488792) (lf 6567788569145960087572) (lf 117108257235091)) (node (lf 31339772698647) (lf 9372062965723380514840) (lf 31339772698647) (lf 31339772698647)) (node (lf 9003002017000365523092) (lf 900814488574951468) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16443547861) (lf 950363985986175012) (lf 16443547861) (lf 16443547861))) (node (node (lf 86441664369572064459407374) (lf 954857689941966892) (lf 127554087092272) (lf 86441664369572064459407374)) (node (lf 12953559213) (lf 1144016568389681180) (lf 12953559213) (lf 12953559213)) (node (lf 1728715) (lf 1008922871206674478) (lf 1728715) (lf 1728715)) (node (lf 140204578824383) (lf 7674512142180183867400) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 2483200005) (lf 3506487) (lf 6936714439023520940044) (lf 2483200005)) (node (lf 57728185999369) (lf 1144024269602144328) (lf 8707709970787567370278) (lf 57728185999369)) (node (lf 13893181639) (lf 7084387480700872769566) (lf 13893181639) (lf 13893181639)) (node (lf 7449927719) (lf 1080969476167958586) (lf 7449927719) (lf 7449927719))) (node (node (lf 42333143932939) (lf 3309923) (lf 936836692953399310) (lf 42333143932939)) (node (lf 61026184060971) (lf 131951596257304) (lf 1099005860212703280) (lf 61026184060971)) (node (lf 100949364644900102929465414) (lf 7600959370658021179432) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132507057823917) (lf 1080987069696442446) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 12282175639) (lf 109964249595932) (lf 855765297221992468) (lf 12282175639)) (node (lf 1107989974220062870) (lf 1008898681950502940) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1728663) (lf 9371873825534146887724) (lf 1728663) (lf 1728663)) (node (lf 17114783927) (lf 950367284923760682) (lf 17114783927) (lf 17114783927))) (node (node (lf 15100813471) (lf 123156241842222) (lf 1071961175657136190) (lf 15100813471)) (node (lf 34638576082975) (lf 113254932774940) (lf 34638576082975) (lf 34638576082975)) (node (lf 1810645) (lf 123157516910646) (lf 1810645) (lf 1810645)) (node (lf 3227907) (lf 7010510420318724866056) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4764803079) (lf 3440961) (lf 7231889365801174908940) (lf 4764803079)) (node (lf 90068884478223274941366282) (lf 1144037463741677664) (lf 6936777505910978658346) (lf 90068884478223274941366282)) (node (lf 57729796874249) (lf 1116979577060163614) (lf 57729796874249) (lf 57729796874249)) (node (lf 13282196222757367775272) (lf 1080987068354265146) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 10671480967) (lf 3195253) (lf 78069084061710) (lf 10671480967)) (node (lf 91277957943850287122169870) (lf 9371765728147973521432) (lf 1071986461069115448) (lf 91277957943850287122169870)) (node (lf 1712209) (lf 837764092583591980) (lf 1712209) (lf 1712209)) (node (lf 140203773485263) (lf 1004417075240370184) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 119307817394325) (lf 878304192522305566) (lf 8781496937186935144468) (lf 119307817394325)) (node (lf 1531963) (lf 376860) (lf 1531963) (lf 1531963)) (node (lf 8120901705) (lf 13825065006) (lf 8120901705) (lf 8120901705)) (node (lf 136905708339416) (lf 130856044576816) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 10773096719422698307588) (lf 1597516) (lf 8560054952304818077732) (lf 10773096719422698307588)) (node (lf 140200551833759) (lf 1117015860944044060) (lf 140200551833759) (lf 140200551833759)) (node (lf 1013431976446263456) (lf 116561118134336) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3293453) (lf 6936777487219280986120) (lf 3293453) (lf 3293453)))) (node (node (node (lf 9740205152082650513412) (lf 3375437) (lf 7010564465713276665868) (lf 9740205152082650513412)) (node (lf 24741897609229) (lf 1116976278524887064) (lf 9003056036550084984874) (lf 24741897609229)) (node (lf 8560226109437932765320) (lf 94569274638376) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 9150666052579048063176) (lf 1080977173152120896) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 936836692953890952) (lf 3211649) (lf 738678309751390228) (lf 936836692953890952)) (node (lf 11289920813158002606098) (lf 131951596503064) (lf 9003083069142965534782) (lf 11289920813158002606098)) (node (lf 1745107) (lf 6863008545114027376684) (lf 1745107) (lf 1745107)) (node (lf 1990771) (lf 122605076348942) (lf 1990771) (lf 1990771))) (node (node (lf 10671579275) (lf 13087604776) (lf 936839992696242214) (lf 10671579275)) (node (lf 9224227824150620029098) (lf 14227767324) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 761883) (lf 105558217064494) (lf 761883) (lf 761883)) (node (lf 16846332093) (lf 7010393326728413020168) (lf 16846332093) (lf 16846332093))) (node (node (lf 88858040197222780681601030) (lf 900827140072210486) (lf 936838887815708708) (lf 88858040197222780681601030)) (node (lf 4362543153) (lf 7822194193255813709854) (lf 4362543153) (lf 4362543153)) (node (lf 1892515) (lf 116562057658446) (lf 1892515) (lf 1892515)) (node (lf 3359007) (lf 8560226073697495678984) (lf 3359007) (lf 3359007)))))) (node (node (node (node (node (lf 90119) (lf 3522847) (lf 6124958620587021942796) (lf 90119)) (node (lf 127005875314855) (lf 1116999922186387510) (lf 7010609514903689986084) (lf 127005875314855)) (node (lf 106115624304800) (lf 10603577374) (lf 106115624304800) (lf 106115624304800)) (node (lf 1990819) (lf 123159530176596) (lf 1990819) (lf 1990819))) (node (node (lf 11342520455) (lf 3408207) (lf 1071933684510556172) (lf 11342520455)) (node (lf 33538393350181) (lf 7822131139562495524888) (lf 882803388063301680) (lf 33538393350181)) (node (lf 5302231115) (lf 92364077383720) (lf 5302231115) (lf 5302231115)) (node (lf 9150666052578913616040) (lf 9150539929242110165056) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 1204243) (lf 878294296514854936) (lf 846764700808478740) (lf 1204243)) (node (lf 133603213598867) (lf 1080977170467766296) (lf 133603213598867) (lf 133603213598867)) (node (lf 64327135043605) (lf 1080963977670213676) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846315699) (lf 116009886548010) (lf 16846315699) (lf 16846315699))) (node (node (lf 33537050976269) (lf 1008898686447255592) (lf 855777398426681386) (lf 33537050976269)) (node (lf 1548349) (lf 837769590141796380) (lf 1548349) (lf 1548349)) (node (lf 614427) (lf 1116998268757737518) (lf 614427) (lf 614427)) (node (lf 15906611389) (lf 639585917635510280) (lf 15906611389) (lf 15906611389)))) (node (node (node (lf 1335443) (lf 3457327) (lf 765699906978791436) (lf 1335443)) (node (lf 57728185999399) (lf 1008913531800387648) (lf 936839987327270950) (lf 57728185999399)) (node (lf 97926681115941660810297348) (lf 16107421726) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638241445) (lf 864791189114060854) (lf 15638241445) (lf 15638241445))) (node (node (lf 9597722763) (lf 3391835) (lf 6567707501054132387854) (lf 9597722763)) (node (lf 103915460010125) (lf 774702703892070424) (lf 1098981670956531760) (lf 103915460010125)) (node (lf 100344237589254090412032012) (lf 139649252048936) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9224444023324234301610) (lf 131955220398156) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 954846693886673028) (lf 107212987154460) (lf 8707610881700160389140) (lf 954846693886673028)) (node (lf 93696104730989123407757334) (lf 819741997224149020) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 679959) (lf 9150485875051465343020) (lf 679959) (lf 679959)) (node (lf 7986896951) (lf 122606686961702) (lf 7986896951) (lf 7986896951))) (node (node (lf 105014032031895) (lf 1116999921515298860) (lf 1071954578587369522) (lf 105014032031895)) (node (lf 35738356244511) (lf 1008911876090232860) (lf 35738356244511) (lf 35738356244511)) (node (lf 2056347) (lf 1117015860944044078) (lf 2056347) (lf 2056347)) (node (lf 1148553160883421374) (lf 936836692550746120) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 11074084997) (lf 3391803) (lf 8781388846397831544844) (lf 11074084997)) (node (lf 92919873962120) (lf 16107724876) (lf 7674728331454972461094) (lf 92919873962120)) (node (lf 8486430125394151096454) (lf 9371783745845017919518) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638257831) (lf 9371846811632964010042) (lf 15638257831) (lf 15638257831))) (node (node (lf 9887797121270128132100) (lf 3309929) (lf 7010501416418004992014) (lf 9887797121270128132100)) (node (lf 61027123601455) (lf 109961363914776) (lf 8707718984583891894322) (lf 61027123601455)) (node (lf 131405666967755) (lf 131952670244904) (lf 131405666967755) (lf 131405666967755)) (node (lf 69826438324303) (lf 9371954912317672259668) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 12282159239) (lf 123158389325852) (lf 6936777493816350752788) (lf 12282159239)) (node (lf 31339772715033) (lf 11543085084) (lf 31339772715033) (lf 31339772715033)) (node (lf 1630359) (lf 1080987067414741036) (lf 1630359) (lf 1630359)) (node (lf 8121131113) (lf 1098994318964588586) (lf 8121131113) (lf 8121131113))) (node (node (lf 15101075617) (lf 136352529055790) (lf 747687701855387684) (lf 15101075617)) (node (lf 69823216672799) (lf 139646433067036) (lf 69823216672799) (lf 69823216672799)) (node (lf 1843423) (lf 109963645616186) (lf 1843423) (lf 1843423)) (node (lf 3350935) (lf 6936741458422261956616) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9597689991) (lf 3195205) (lf 9002776796880513089548) (lf 9597689991)) (node (lf 837764100167843978) (lf 711652306021744664) (lf 7231970447087142141994) (lf 837764100167843978)) (node (lf 128106595147973) (lf 9150512888952648220702) (lf 128106595147973) (lf 128106595147973)) (node (lf 136904835915945) (lf 9372062984415078187066) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 9597722761) (lf 3375481) (lf 8781451897892126474254) (lf 9597722761)) (node (lf 35737416605737) (lf 1080966175351324696) (lf 8781532987974186729532) (lf 35737416605737)) (node (lf 132505178595529) (lf 100067101294636) (lf 132505178595529) (lf 132505178595529)) (node (lf 1144046262788341966) (lf 122604942131212) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 972865490711134344) (lf 1008895937332641822) (lf 765702107344224292) (lf 972865490711134344)) (node (lf 94905178124558541550600218) (lf 113254932529180) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16711885013) (lf 17046683694) (lf 16711885013) (lf 16711885013)) (node (lf 8255332411) (lf 104459175182392) (lf 8255332411) (lf 8255332411))) (node (node (lf 125905692598437) (lf 15033720928) (lf 846766893926055972) (lf 125905692598437)) (node (lf 1144019321196298398) (lf 92369580261406) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 942183) (lf 116561655005256) (lf 942183) (lf 942183)) (node (lf 3326223) (lf 1044909887320424456) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 1106053) (lf 3260709) (lf 6936615359831718608908) (lf 1106053)) (node (lf 1035920284480454790) (lf 900827140340645946) (lf 8707709969688055742500) (lf 1035920284480454790)) (node (lf 565315) (lf 954849988058660894) (lf 565315) (lf 565315)) (node (lf 7852597349) (lf 16107962464) (lf 7852597349) (lf 7852597349))) (node (node (lf 13490004101) (lf 3375445) (lf 8560136003903971360780) (lf 13490004101)) (node (lf 59927477755949) (lf 92369177608216) (lf 107756703383600) (lf 59927477755949)) (node (lf 13893197963) (lf 131952669999144) (lf 13893197963) (lf 13893197963)) (node (lf 7449960523) (lf 1144046259633373248) (lf 7449960523) (lf 7449960523))) (node (node (lf 10403094675) (lf 10939990040) (lf 1062937482922655764) (lf 10403094675)) (node (lf 1089973376418857106) (lf 9150539907251877609496) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 134705007239381) (lf 837764093791649836) (lf 134705007239381) (lf 134705007239381)) (node (lf 13724918087124272316500) (lf 1004393987374891044) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 10478164998020038606860) (lf 1144006675268616232) (lf 1071950180540858410) (lf 10478164998020038606860)) (node (lf 35738221912093) (lf 954863182198259740) (lf 35738221912093) (lf 35738221912093)) (node (lf 1810643) (lf 131954817695790) (lf 1810643) (lf 1810643)) (node (lf 137454792966332) (lf 6124985639985762959368) (lf 137454792966332) (lf 137454792966332)))) (node (node (node (lf 872488965) (lf 3260721) (lf 882793497290637324) (lf 872488965)) (node (lf 57727649128485) (lf 1144021520621748288) (lf 846767993437749286) (lf 57727649128485)) (node (lf 954873085387358340) (lf 7084369466302363254814) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16443547845) (lf 8265096208204882935862) (lf 16443547845) (lf 16443547845))) (node (node (lf 10403045515) (lf 3408225) (lf 8781316789903305113614) (lf 10403045515)) (node (lf 1062952877763674276) (lf 1080958478769815576) (lf 1098982770468175920) (lf 1062952877763674276)) (node (lf 1695823) (lf 864783492532666408) (lf 1695823) (lf 1695823)) (node (lf 13429720636300764741676) (lf 131956428505164) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1677910035) (lf 13086605340) (lf 765693304271880212) (lf 1677910035)) (node (lf 100617327796375) (lf 1008893184392282140) (lf 100617327796375) (lf 100617327796375)) (node (lf 1777875) (lf 1008900880974053420) (lf 1777875) (lf 1777875)) (node (lf 16712130803) (lf 122606955397162) (lf 16712130803) (lf 16712130803))) (node (node (lf 8191210140627843104910) (lf 107214866432046) (lf 129753110380600) (lf 8191210140627843104910)) (node (lf 69823350956087) (lf 109956263641116) (lf 69823350956087) (lf 69823350956087)) (node (lf 6510321741) (lf 1144050653250650158) (lf 6510321741) (lf 6510321741)) (node (lf 8523620417) (lf 738665109437841416) (lf 8523620417) (lf 8523620417)))) (node (node (node (lf 13221601413) (lf 3195197) (lf 6936723446222775697420) (lf 13221601413)) (node (lf 127554691563656) (lf 1008922877850550356) (lf 855777391849898026) (lf 127554691563656)) (node (lf 40136939708425) (lf 8265042151815214858270) (lf 40136939708425) (lf 40136939708425)) (node (lf 15503777959) (lf 1144016568389828666) (lf 15503777959) (lf 15503777959))) (node (node (lf 94567463469188) (lf 3244397) (lf 6936723447322287325198) (lf 94567463469188)) (node (lf 61026049810471) (lf 123155503644696) (lf 1044938474622779448) (lf 61026049810471)) (node (lf 131405532717199) (lf 1080987067146305576) (lf 131405532717199) (lf 131405532717199)) (node (lf 13503584176538449985582) (lf 1144046261780856928) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 31337759285257) (lf 774708756708950046) (lf 882786895388934164) (lf 31337759285257)) (node (lf 66524816023593) (lf 94563100622876) (lf 66524816023593) (lf 66524816023593)) (node (lf 6510288981) (lf 1144046258291195948) (lf 6510288981) (lf 6510288981)) (node (lf 113643491687329514818043960) (lf 103359663538224) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 352291) (lf 13087719478) (lf 8707610890496253411364) (lf 352291)) (node (lf 140200686117051) (lf 1117005965339246620) (lf 140200686117051) (lf 140200686117051)) (node (lf 1843297) (lf 123157785346106) (lf 1843297) (lf 1843297)) (node (lf 3211529) (lf 74770549178376) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11208417415) (lf 3342661) (lf 855760899175481356) (lf 11208417415)) (node (lf 1053944578863022218) (lf 819738698689249304) (lf 8781496949281563050026) (lf 1053944578863022218)) (node (lf 128107668906181) (lf 9371900839435329765406) (lf 128107668906181) (lf 128107668906181)) (node (lf 132506789388457) (lf 9150485886046581620800) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 14026924169) (lf 3219847) (lf 7231970431693979353102) (lf 14026924169)) (node (lf 1369129474381430828) (lf 1080969473886257176) (lf 9002947960054632546364) (lf 1369129474381430828)) (node (lf 16174948559) (lf 11543347244) (lf 16174948559) (lf 16174948559)) (node (lf 132507192074449) (lf 1004406080392364044) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1946378259) (lf 1116982328389730334) (lf 1062939682751217700) (lf 1946378259)) (node (lf 105016045559963) (lf 139646432821276) (lf 105016045559963) (lf 105016045559963)) (node (lf 15101272217) (lf 1008906378532012078) (lf 15101272217) (lf 15101272217)) (node (lf 2056379) (lf 130849266360376) (lf 2056379) (lf 2056379))) (node (node (lf 8412490009117514285188) (lf 1966275) (lf 1062939679261065252) (lf 8412490009117514285188)) (node (lf 4362592317) (lf 774706000413687838) (lf 4362592317) (lf 4362592317)) (node (lf 1892581) (lf 139651399532616) (lf 1892581) (lf 1892581)) (node (lf 3424537) (lf 8707709954294892953608) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1597573) (lf 3211559) (lf 6124985642184786214924) (lf 1597573)) (node (lf 26940786663461) (lf 131954483085370) (lf 8707718976887310499876) (lf 26940786663461)) (node (lf 1663171) (lf 100066161770526) (lf 1663171) (lf 1663171)) (node (lf 7315693637) (lf 17047617662) (lf 7315693637) (lf 7315693637))) (node (node (lf 13490266249) (lf 3539285) (lf 8560145011103226118156) (lf 13490266249)) (node (lf 59926403915789) (lf 7600815246673852039192) (lf 130849266139184) (lf 59926403915789)) (node (lf 59928551710789) (lf 102265856147496) (lf 59928551710789) (lf 59928551710789)) (node (lf 16846266603) (lf 1144024264971223112) (lf 16846266603) (lf 16846266603))) (node (node (lf 1220629) (lf 878307490654584856) (lf 6936714443421567451156) (lf 1220629)) (node (lf 31339772796967) (lf 9371954879332323426328) (lf 31339772796967) (lf 31339772796967)) (node (lf 8117540287063797563540) (lf 1080966176693501996) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16712114405) (lf 122606552809508) (lf 16712114405) (lf 16712114405))) (node (node (lf 10551960982613777399830) (lf 878301994438541356) (lf 104464342564912) (lf 10551960982613777399830)) (node (lf 106115557187757) (lf 102259682131996) (lf 106115557187757) (lf 106115557187757)) (node (lf 1827019) (lf 954876376337989678) (lf 1827019) (lf 1827019)) (node (lf 8523800639) (lf 666607515399782408) (lf 8523800639) (lf 8523800639)))) (node (node (node (lf 1409392645) (lf 3227955) (lf 738667307924226060) (lf 1409392645)) (node (lf 31339370061833) (lf 1008916280780783688) (lf 7231970444888118886438) (lf 31339370061833)) (node (lf 1630279) (lf 8264961087021922041886) (lf 1630279) (lf 1630279)) (node (lf 7449944167) (lf 9371954895824997842998) (lf 7449944167) (lf 7449944167))) (node (node (lf 13624500363) (lf 3514795) (lf 87970460139534) (lf 13624500363)) (node (lf 26941189349415) (lf 819738698689396760) (lf 1071964470836232240) (lf 26941189349415)) (node (lf 61028331806735) (lf 1080969474959999016) (lf 61028331806735) (lf 61028331806735)) (node (lf 132507057873069) (lf 8265096221399022469198) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 10268893331) (lf 107214597963804) (lf 801722100888240148) (lf 10268893331)) (node (lf 1107989974220161190) (lf 864783491727163420) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1777815) (lf 7822347323339725979692) (lf 1777815) (lf 1777815)) (node (lf 17114783987) (lf 1004406082405629994) (lf 17114783987) (lf 17114783987))) (node (node (lf 106113677910169) (lf 109964249595950) (lf 1044938478381236284) (lf 106113677910169)) (node (lf 34638576148527) (lf 131954817695772) (lf 34638576148527) (lf 34638576148527)) (node (lf 6241755165) (lf 12214435894) (lf 6241755165) (lf 6241755165)) (node (lf 211114286383168) (lf 747672308155727880) (lf 211114286383168) (lf 211114286383168)))) (node (node (node (lf 1105927) (lf 3350935) (lf 765688906225369100) (lf 1105927)) (node (lf 58827831861259) (lf 131956429054048) (lf 1062942977795948586) (lf 58827831861259)) (node (lf 44535120437257) (lf 954849988058906654) (lf 44535120437257) (lf 44535120437257)) (node (lf 13282196222757368004648) (lf 8265096210403906191418) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 9961593105863866925062) (lf 3342703) (lf 765690005736996878) (lf 9961593105863866925062)) (node (lf 61027123585063) (lf 7600878297068635340824) (lf 1062953972912341048) (lf 61027123585063)) (node (lf 8781650092566125297806) (lf 1144046258022760488) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 140203907735783) (lf 122604673695752) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10330573028832560988168) (lf 13087522846) (lf 7674692292762348781588) (lf 10330573028832560988168)) (node (lf 11511308769138242404392) (lf 131952938418204) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 6510288969) (lf 12885426222) (lf 6510288969) (lf 6510288969)) (node (lf 136905708437736) (lf 116011227922480) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 1400995) (lf 13087801408) (lf 7010528450110397169700) (lf 1400995)) (node (lf 105015911309471) (lf 1117009263874179100) (lf 105015911309471) (lf 105015911309471)) (node (lf 8302034753247350751392) (lf 109964048269376) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3195149) (lf 1044909887320358920) (lf 3195149) (lf 3195149)))) (node (node (node (lf 40133852209157) (lf 3424585) (lf 1062926485121531916) (lf 40133852209157)) (node (lf 26941055131661) (lf 954846689523630104) (lf 8781505956480817807402) (lf 26941055131661)) (node (lf 128107668906121) (lf 1117024659587399710) (lf 128107668906121) (lf 128107668906121)) (node (lf 136905372803241) (lf 1116998268757835840) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 14027071629) (lf 3408255) (lf 8781496933888400261134) (lf 14027071629)) (node (lf 32439284424723) (lf 1080973871932833816) (lf 8781713131959281877052) (lf 32439284424723)) (node (lf 16175079633) (lf 16107536428) (lf 16175079633) (lf 16175079633)) (node (lf 132507124990160) (lf 765690007548936206) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 2080595979) (lf 1144021518340046878) (lf 91270202982438) (lf 2080595979)) (node (lf 105015911211163) (lf 13422362652) (lf 105015911211163) (lf 105015911211163)) (node (lf 9150593986187708924056) (lf 131953878057006) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 16846315707) (lf 6272523563778688778248) (lf 16846315707) (lf 16846315707))) (node (node (lf 30239724216359) (lf 17047249022) (lf 7010564478907416199204) (lf 30239724216359)) (node (lf 35738222010417) (lf 7379472335485979164702) (lf 35738222010417) (lf 35738222010417)) (node (lf 1925351) (lf 1966156) (lf 1925351) (lf 1925351)) (node (lf 3440925) (lf 8707718961494147710984) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1597575) (lf 3162411) (lf 7010429357724455305228) (lf 1597575)) (node (lf 31339370061863) (lf 900827140743299136) (lf 6936741474914936373286) (lf 31339370061863)) (node (lf 46734143692805) (lf 10603823134) (lf 46734143692805) (lf 46734143692805)) (node (lf 6778560549) (lf 7600896327959819272246) (lf 6778560549) (lf 6778560549))) (node (node (lf 1006739467) (lf 3473751) (lf 8560172032700990390284) (lf 1006739467)) (node (lf 130303739125925) (lf 94568200896536) (lf 936852081955274800) (lf 130303739125925)) (node (lf 44535388872717) (lf 116559507521576) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040943819) (lf 1080987069293789256) (lf 16040943819) (lf 16040943819))) (node (node (lf 117108257235077) (lf 1008913529116033048) (lf 747678905762365460) (lf 117108257235077)) (node (lf 34638307680295) (lf 756691601501437980) (lf 34638307680295) (lf 34638307680295)) (node (lf 729159) (lf 7600959372857044434988) (lf 729159) (lf 729159)) (node (lf 1117027414004498644) (lf 1004407181514620964) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 88521357615247) (lf 954870334929666092) (lf 129753110380592) (lf 88521357615247)) (node (lf 105565801365676) (lf 900825483422728220) (lf 105565801365676) (lf 105565801365676)) (node (lf 2056403) (lf 131955623100462) (lf 2056403) (lf 2056403)) (node (lf 140204310388927) (lf 8781316786604770230280) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 4630683653) (lf 3211577) (lf 7010501415318493364236) (lf 4630683653)) (node (lf 92919941079177) (lf 113262784528460) (lf 8781496947082539794470) (lf 92919941079177)) (node (lf 15503794375) (lf 7822257243650597011486) (lf 15503794375) (lf 15503794375)) (node (lf 6912794663) (lf 9150449853951027707962) (lf 6912794663) (lf 6912794663))) (node (node (lf 42334217674757) (lf 3178857) (lf 1071944681774759950) (lf 42334217674757)) (node (lf 34637904994343) (lf 1143997876691910680) (lf 1071986461069115440) (lf 34637904994343)) (node (lf 100948774286038799349235726) (lf 8265042157312772997160) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16175177901) (lf 1117024662808625230) (lf 16175177901) (lf 16175177901))) (node (node (lf 10671546515) (lf 13086851100) (lf 882786895388868628) (lf 10671546515)) (node (lf 9076653868811560468630) (lf 131952669949980) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827015) (lf 8265096202707324796972) (lf 1827015) (lf 1827015)) (node (lf 9372063017957968363702) (lf 950373881993625642) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 123708011454623) (lf 123158389325870) (lf 1071971071261786192) (lf 123708011454623)) (node (lf 69823216705583) (lf 116553870311452) (lf 69823216705583) (lf 69823216705583)) (node (lf 794719) (lf 16107618358) (lf 794719) (lf 794719)) (node (lf 3252619) (lf 7674593206973476683784) (lf 3252619) (lf 3252619)))) (node (node (node (lf 2617368583) (lf 3506497) (lf 7674611223571009454092) (lf 2617368583)) (node (lf 90068884532266470469812234) (lf 136355549569144) (lf 7010564482205951082538) (lf 90068884532266470469812234)) (node (lf 99135754527527676485877828) (lf 1144001175227039774) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 13282196222757233557544) (lf 9150593969139103825978) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 13892706439) (lf 3228021) (lf 846754799298150414) (lf 13892706439)) (node (lf 91277957943849737030778894) (lf 7379535382582227583000) (lf 8781505966376422457404) (lf 91277957943849737030778894)) (node (lf 44535523156041) (lf 954857684640055340) (lf 44535523156041) (lf 44535523156041)) (node (lf 140203773452495) (lf 1004392886252634124) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 720660063086346376) (lf 878307491057238046) (lf 7231979442191768993812) (lf 720660063086346376)) (node (lf 34638710399019) (lf 100059182383132) (lf 34638710399019) (lf 34638710399019)) (node (lf 5973286937) (lf 14227767342) (lf 5973286937) (lf 5973286937)) (node (lf 136905574121688) (lf 130856849883184) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 10773348923201055662114) (lf 13826023502) (lf 8707628904894762926116) (lf 10773348923201055662114)) (node (lf 864796144299327646) (lf 1144037459110920220) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 843877) (lf 123158187999296) (lf 843877) (lf 843877)) (node (lf 3326221) (lf 7010564463514253410312) (lf 3326221) (lf 3326221)))) (node (node (node (lf 79791760605869319544422404) (lf 3391821) (lf 846753699786588172) (lf 79791760605869319544422404)) (node (lf 59926403964965) (lf 1143997876691763224) (lf 9003083058147849257002) (lf 59926403964965)) (node (lf 8560262138234951729288) (lf 1080958479843557416) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 9150666052579048063144) (lf 9150512907644345892928) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 114358739894408) (lf 3277185) (lf 765699907515662356) (lf 114358739894408)) (node (lf 11289920815357025861650) (lf 1116976278525280280) (lf 8707800059272789360708) (lf 11289920815357025861650)) (node (lf 1728707) (lf 7379517379178834346028) (lf 1728707) (lf 1728707)) (node (lf 7852679219) (lf 1004407180038225934) (lf 7852679219) (lf 7852679219))) (node (node (lf 12550660251) (lf 878301994170105896) (lf 1071947981517602854) (lf 12550660251)) (node (lf 9224227824150620029082) (lf 15033171996) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 680011) (lf 927847081589604398) (lf 680011) (lf 680011)) (node (lf 16846266557) (lf 7674476113383164837896) (lf 16846266557) (lf 16846266557))) (node (node (lf 88859811120685952419553314) (lf 107214598144054) (lf 1044925280483213348) (lf 88859811120685952419553314)) (node (lf 11806208975238779568176) (lf 8264916051025648255006) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1990891) (lf 123159127523406) (lf 1990891) (lf 1990891)) (node (lf 3408159) (lf 8707800026287440527368) (lf 3408159) (lf 3408159)))))) (node (node (node (node (node (lf 155655) (lf 3178789) (lf 6272532573176966791180) (lf 155655)) (node (lf 127004935774343) (lf 1144014371850010678) (lf 7231970443788607258660) (lf 127004935774343)) (node (lf 12953567392) (lf 819741997224280094) (lf 12953567392) (lf 12953567392)) (node (lf 8929278100447367282850) (lf 16107864148) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 110512261111943) (lf 3440975) (lf 1098955282677432332) (lf 110512261111943)) (node (lf 26941055082509) (lf 8264852997332330070040) (lf 1098976173398310960) (lf 26941055082509)) (node (lf 7181295691) (lf 927833887449923624) (lf 7181295691) (lf 7181295691)) (node (lf 1925227) (lf 9371900858127027437632) (lf 1925227) (lf 1925227))) (node (node (lf 3422724115) (lf 774708756306296856) (lf 855771900063236116) (lf 3422724115)) (node (lf 837769598262853778) (lf 9150512885654113337368) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 102762974726248130400632900) (lf 9150404810258172526636) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 9224480056519836713138) (lf 14966587440) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10478020865789331144716) (lf 1008913530189774888) (lf 882798996190953514) (lf 10478020865789331144716)) (node (lf 35738222026797) (lf 900819985864507420) (lf 35738222026797) (lf 35738222026797)) (node (lf 1007643) (lf 1144019866924613678) (lf 1007643) (lf 1007643)) (node (lf 137455329968348) (lf 6936615357632695353352) (lf 137455329968348) (lf 137455329968348)))) (node (node (node (lf 1597587) (lf 3178801) (lf 87970325856268) (lf 1597587)) (node (lf 57727112241161) (lf 131954483134528) (lf 1044926379994775590) (lf 57727112241161)) (node (lf 97926681115943859833552900) (lf 136350046027806) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443613413) (lf 9371846809433940754486) (lf 16443613413) (lf 16443613413))) (node (node (lf 10403029131) (lf 3440987) (lf 666610813934665742) (lf 10403029131)) (node (lf 130304812884133) (lf 7600833261072361553944) (lf 882809985133166640) (lf 130304812884133)) (node (lf 100344827885064449117683724) (lf 8264961092519480180776) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1941613) (lf 1008922871206674508) (lf 1941613) (lf 1941613))) (node (node (lf 116558232961156) (lf 107213658325020) (lf 8781397857995132813332) (lf 116558232961156)) (node (lf 105015642841255) (lf 900806791724777500) (lf 105015642841255) (lf 105015642841255)) (node (lf 581655) (lf 9371846803936382615596) (lf 581655) (lf 581655)) (node (lf 8523800679) (lf 122606687027238) (lf 8523800679) (lf 8523800679))) (node (node (lf 105014032031887) (lf 1144008874291871788) (lf 103364830920760) (lf 105014032031887)) (node (lf 69823350956091) (lf 131954280759324) (lf 69823350956091) (lf 69823350956091)) (node (lf 9224371956932425629850) (lf 1144037459110920238) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9408965512754617893054) (lf 6125057697579801018376) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 13221568645) (lf 3440955) (lf 9002749775282748817420) (lf 13221568645)) (node (lf 127554691580068) (lf 136352529055820) (lf 8781713119864653971494) (lf 127554691580068)) (node (lf 1646665) (lf 864777994974527518) (lf 1646665) (lf 1646665)) (node (lf 16040911047) (lf 1008908577555447866) (lf 16040911047) (lf 16040911047))) (node (node (lf 9887797121271134789636) (lf 3342697) (lf 8707601871202370748430) (lf 9887797121271134789636)) (node (lf 61026184060943) (lf 10201169944) (lf 855787287454646328) (lf 61026184060943)) (node (lf 114912858300559) (lf 1144006672785178664) (lf 114912858300559) (lf 114912858300559)) (node (lf 69826438094895) (lf 1144046260975550548) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 6715326495144419672198) (lf 16107724828) (lf 7010564470111323176980) (lf 6715326495144419672198)) (node (lf 66524279136297) (lf 819749693805658140) (lf 66524279136297) (lf 66524279136297)) (node (lf 2023575) (lf 9150593961442522431532) (lf 2023575) (lf 2023575)) (node (lf 8121131065) (lf 116010422517808) (lf 8121131065) (lf 8121131065))) (node (node (lf 1008911880453079192) (lf 139648916504622) (lf 6936723459416915230756) (lf 1008911880453079192)) (node (lf 69823216607263) (lf 954876376337989660) (lf 69823216607263) (lf 69823216607263)) (node (lf 1827023) (lf 12482871354) (lf 1827023) (lf 1827023)) (node (lf 3547567) (lf 7010528434717234380808) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11208302727) (lf 3227973) (lf 801717702841729036) (lf 11208302727)) (node (lf 1053944578930204834) (lf 774702701744455704) (lf 7674692304856976687146) (lf 1053944578930204834)) (node (lf 128106595147913) (lf 9371873817837565493278) (lf 128106595147913) (lf 128106595147913)) (node (lf 128108608430249) (lf 7822320312737077985344) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 10805698701) (lf 3424633) (lf 846754799298215950) (lf 10805698701)) (node (lf 11215908654132681343016) (lf 9150422813661565763608) (lf 8560226102284798001212) (lf 11215908654132681343016)) (node (lf 14027448521) (lf 102266124582956) (lf 14027448521) (lf 14027448521)) (node (lf 1144045712696983758) (lf 116007872430092) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 972865490711117960) (lf 1008913529518686238) (lf 90170691289124) (lf 972865490711117960)) (node (lf 94905178124557991190806554) (lf 123151745138716) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 14564368537) (lf 837769590141796398) (lf 14564368537) (lf 14564368537)) (node (lf 2089211) (lf 116011227922488) (lf 2089211) (lf 2089211))) (node (node (lf 125905424130181) (lf 15033172035) (lf 855774093315014692) (lf 125905424130181)) (node (lf 1581121) (lf 8264898036627138740254) (lf 1581121) (lf 1581121)) (node (lf 843843) (lf 123158724870216) (lf 843843) (lf 843843)) (node (lf 3178773) (lf 7231970428395444469768) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1138821) (lf 3309861) (lf 8781289767206029213708) (lf 1138821)) (node (lf 8486322021408760414342) (lf 107214866579514) (lf 8781496945983028166692) (lf 8486322021408760414342)) (node (lf 581699) (lf 1008893184392413214) (lf 581699) (lf 581699)) (node (lf 7047258181) (lf 136354475212896) (lf 7047258181) (lf 7047258181))) (node (node (lf 92919001325701) (lf 3391829) (lf 8707709956493916209164) (lf 92919001325701)) (node (lf 59926672416781) (lf 7084306412609045069848) (lf 114354578456624) (lf 59926672416781)) (node (lf 1053955576127045770) (lf 1116985074618056744) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7449960491) (lf 9372062987713613070400) (lf 7449960491) (lf 7449960491))) (node (node (lf 12013707411) (lf 13087473688) (lf 1098966279941685268) (lf 12013707411)) (node (lf 8929061901273685835922) (lf 9371900836136794882072) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 134704738771093) (lf 7600896322462261133356) (lf 134704738771093) (lf 134704738771093)) (node (lf 1675405039932047444) (lf 950352990869733412) (lf 1675405039932047444) (lf 1675405039932047444))) (node (node (lf 10478164998020038557708) (lf 11544059948) (lf 1098971778305130538) (lf 10478164998020038557708)) (node (lf 11658630518499585654812) (lf 1008906378532012060) (lf 11658630518499585654812) (lf 11658630518499585654812)) (node (lf 1810635) (lf 123151745384494) (lf 1810635) (lf 1810635)) (node (lf 134156258083004) (lf 6272559592575707807752) (lf 134156258083004) (lf 134156258083004)))) (node (node (node (lf 1409359877) (lf 3309873) (lf 1062937482385784844) (lf 1409359877)) (node (lf 31338833158153) (lf 109964249628744) (lf 855775192826708006) (lf 31338833158153)) (node (lf 1026930679425286276) (lf 7379517371482252951582) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16443547813) (lf 9150539923744552026166) (lf 16443547813) (lf 16443547813))) (node (node (lf 11476787339) (lf 3440993) (lf 747685508603494414) (lf 11476787339)) (node (lf 1062944631225090188) (lf 9150359763266782461976) (lf 936856480001851440) (lf 1062944631225090188)) (node (lf 44535523139655) (lf 7600923341861002149928) (lf 44535523139655) (lf 44535523139655)) (node (lf 1639370194860736556) (lf 1117015860944044108) (lf 1639370194860736556) (lf 1639370194860736556))) (node (node (lf 2080579607) (lf 1335324) (lf 6936741465019331723284) (lf 2080579607)) (node (lf 105015642742935) (lf 1116979577059786780) (lf 105015642742935) (lf 105015642742935)) (node (lf 1827033) (lf 131952938680364) (lf 1827033) (lf 1827033)) (node (lf 17114800375) (lf 950357389318963242) (lf 17114800375) (lf 17114800375))) (node (node (lf 8191210140627843072142) (lf 105564055535662) (lf 130852622024760) (lf 8191210140627843072142)) (node (lf 35738356146207) (lf 927851479636181020) (lf 35738356146207) (lf 35738356146207)) (node (lf 6510321693) (lf 102266795671606) (lf 6510321693) (lf 6510321693)) (node (lf 8120967233) (lf 6936714436824497684488) (lf 8120967233) (lf 8120967233)))) (node (node (node (lf 11074183301) (lf 3244349) (lf 8707610877302113878028) (lf 11074183301)) (node (lf 1400875) (lf 131955624009812) (lf 882798990016774186) (lf 1400875)) (node (lf 44535120453641) (lf 1080973872335487006) (lf 44535120453641) (lf 44535120453641)) (node (lf 9076870068535266164902) (lf 1080977172749467706) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1171471) (lf 3260781) (lf 8707610878401625505806) (lf 1171471)) (node (lf 34637770743823) (lf 16107372568) (lf 1062952873400696888) (lf 34637770743823)) (node (lf 131405532684431) (lf 9150593959243499175976) (lf 131405532684431) (lf 131405532684431)) (node (lf 13503584176538181550126) (lf 1144050660901109880) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 10330428896601853558792) (lf 878296495940796446) (lf 936830091722686484) (lf 10330428896601853558792)) (node (lf 66524816023577) (lf 927836086473162780) (lf 66524816023577) (lf 66524816023577)) (node (lf 5973385289) (lf 9372062976718496792620) (lf 5973385289) (lf 5973385289)) (node (lf 136905775554793) (lf 116011093688368) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 417827) (lf 12483584058) (lf 765702099828031524) (lf 417827)) (node (lf 106115691372703) (lf 1144027563506122780) (lf 106115691372703) (lf 106115691372703)) (node (lf 12986944728738600517712) (lf 16107651130) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3227913) (lf 846751500763267080) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13356032135) (lf 3342663) (lf 882782497342357516) (lf 13356032135)) (node (lf 1417261) (lf 900803493189877784) (lf 9002857878166480322602) (lf 1417261)) (node (lf 128106595131529) (lf 1080987066475216926) (lf 128106595131529) (lf 128106595131529)) (node (lf 136904835899561) (lf 9371846814931498893376) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 14027071631) (lf 3416479) (lf 7674692289463813898254) (lf 14027071631)) (node (lf 1369129474381430824) (lf 9150449835259330035736) (lf 8707908141265799938108) (lf 1369129474381430824)) (node (lf 132506252353737) (lf 113261241024556) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507057856721) (lf 950363984375562252) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1946378251) (lf 1116979577060089886) (lf 1098968479770247204) (lf 1946378251)) (node (lf 103916399648939) (lf 12214255644) (lf 103916399648939) (lf 103916399648939)) (node (lf 16711885001) (lf 1116992771199516718) (lf 16711885001) (lf 16711885001)) (node (lf 17114816755) (lf 1071979319612260414) (lf 17114816755) (lf 17114816755))) (node (node (lf 1026913085091496068) (lf 16644333688) (lf 1071946878650023972) (lf 1026913085091496068)) (node (lf 35738356228145) (lf 94568603549726) (lf 35738356228145) (lf 35738356228145)) (node (lf 1925349) (lf 13825065036) (lf 1925349) (lf 1925349)) (node (lf 3522841) (lf 8781496930589865377800) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 1138823) (lf 3227943) (lf 6272559594774731063308) (lf 1138823)) (node (lf 31338833174565) (lf 1116994973108994106) (lf 7674728330355460833316) (lf 31338833174565)) (node (lf 1613893) (lf 102265185058846) (lf 1613893) (lf 1613893)) (node (lf 7315693605) (lf 139654620758136) (lf 7315693605) (lf 7315693605))) (node (node (lf 110512261243017) (lf 3359063) (lf 8707718963693170966540) (lf 110512261243017)) (node (lf 59927477723149) (lf 1080956279746527256) (lf 134148203675696) (lf 59927477723149)) (node (lf 42336231399437) (lf 105564391079976) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906726091) (lf 1080977173688991816) (lf 15906726091) (lf 15906726091))) (node (node (lf 46731190542357) (lf 900827138058944536) (lf 6272640663966070390804) (lf 46731190542357)) (node (lf 65424767508531) (lf 1117024659184746520) (lf 65424767508531) (lf 65424767508531)) (node (lf 9003002018649834406036) (lf 9150422824656682041388) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16712114389) (lf 950362886474530852) (lf 16712114389) (lf 16712114389))) (node (node (lf 10551960982613777399822) (lf 900827139401121836) (lf 107762877497392) (lf 10551960982613777399822)) (node (lf 12953559227) (lf 1008908577555300380) (lf 12953559227) (lf 12953559227)) (node (lf 2056415) (lf 1008919572671741998) (lf 2056415) (lf 2056415)) (node (lf 8523735103) (lf 6936642379230459625480) (lf 8523735103) (lf 8523735103)))) (node (node (node (lf 2483134469) (lf 3359031) (lf 6567779557548658819084) (lf 2483134469)) (node (lf 57728186064937) (lf 131954818703432) (lf 7674692302657953431590) (lf 57728186064937)) (node (lf 5302198343) (lf 9150404802561591132190) (lf 5302198343) (lf 5302198343)) (node (lf 7047274535) (lf 9372062982216054931510) (lf 7047274535) (lf 7047274535))) (node (node (lf 7453250302387237781643) (lf 3539297) (lf 846764700405825550) (lf 7453250302387237781643)) (node (lf 34637904994347) (lf 954846689523777560) (lf 1044949469739221040) (lf 34637904994347)) (node (lf 61028197556239) (lf 9150449844055423057960) (lf 61028197556239) (lf 61028197556239)) (node (lf 15906726061) (lf 9150539936938691559502) (lf 15906726061) (lf 15906726061))) (node (node (lf 10671562903) (lf 107214866432028) (lf 81367618945044) (lf 10671562903)) (node (lf 1107989974220161174) (lf 92364077334556) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1728711) (lf 8265069181109560524844) (lf 1728711) (lf 1728711)) (node (lf 16577880247) (lf 950363986388828202) (lf 16577880247) (lf 16577880247))) (node (node (lf 123705863954585) (lf 10939367470) (lf 1062952876890751036) (lf 123705863954585)) (node (lf 34638576148511) (lf 1117002666804314140) (lf 34638576148511) (lf 34638576148511)) (node (lf 15101305045) (lf 113261912113206) (lf 15101305045) (lf 15101305045)) (node (lf 3187075) (lf 747672308692598792) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1006706695) (lf 3375425) (lf 6936741460621285212172) (lf 1006706695)) (node (lf 90067113590792198824411146) (lf 131956429316192) (lf 1071950177184907306) (lf 90067113590792198824411146)) (node (lf 48933166948361) (lf 1008893184392658974) (lf 48933166948361) (lf 48933166948361)) (node (lf 13282128667113555558440) (lf 9150539925943575281722) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 10671480971) (lf 3482023) (lf 6936741461720796839950) (lf 10671480971)) (node (lf 61026049777679) (lf 8264961083723387158552) (lf 1044949469739221048) (lf 61026049777679)) (node (lf 8781650092566125265038) (lf 9372062974519473537064) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507192058063) (lf 122604673761288) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10330573028832560971784) (lf 819744752982736926) (lf 8560136008302017871892) (lf 10330573028832560971784)) (node (lf 11511308765289750265880) (lf 1116987273641295900) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 8120967257) (lf 13422362670) (lf 8120967257) (lf 8120967257)) (node (lf 136905708437720) (lf 122608297689136) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1466531) (lf 13423370312) (lf 7231889378995314442276) (lf 1466531)) (node (lf 140200551866551) (lf 1144030862041055260) (lf 140200551866551) (lf 140200551866551)) (node (lf 1013431976714764448) (lf 12885524544) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3244301) (lf 1062924286098276360) (lf 3244301) (lf 3244301)))) (node (node (node (lf 40134926082057) (lf 3457353) (lf 1071933684510490636) (lf 40134926082057)) (node (lf 59926672416811) (lf 1008889885857382424) (lf 9002866885365735079978) (lf 59926672416811)) (node (lf 8560262142083443769540) (lf 1144046257351671838) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 132506789159081) (lf 1144019866924712000) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 14027071625) (lf 3473791) (lf 8781505941087655018510) (lf 14027071625)) (node (lf 11289668611578869858322) (lf 9150485864056349065240) (lf 9003083068043453907004) (lf 11289668611578869858322)) (node (lf 1080987069898670280) (lf 136350985551916) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 132507124957392) (lf 950352989393338382) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 3959676955) (lf 92369915854888) (lf 846768000148668454) (lf 3959676955)) (node (lf 138001528610987) (lf 622620) (lf 138001528610987) (lf 138001528610987)) (node (lf 761931) (lf 1116994970222805038) (lf 761931) (lf 761931)) (node (lf 16846250171) (lf 630578717843881992) (lf 16846250171) (lf 16846250171))) (node (node (lf 56628540203047) (lf 878304194132918326) (lf 846766893926121508) (lf 56628540203047)) (node (lf 4362575929) (lf 774706002426953758) (lf 4362575929) (lf 4362575929)) (node (lf 1990887) (lf 16643981388) (lf 1990887) (lf 1990887)) (node (lf 3490077) (lf 8781505937789120135176) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1204363) (lf 3195179) (lf 8707529812508821061644) (lf 1204363)) (node (lf 26940786663433) (lf 105564055633984) (lf 91263223595046) (lf 26940786663433)) (node (lf 55531042086981) (lf 113260301500446) (lf 55531042086981) (lf 55531042086981)) (node (lf 15906709733) (lf 8264979114614571089974) (lf 15906709733) (lf 15906709733))) (node (node (lf 2885787659) (lf 3490135) (lf 9003056020057410568204) (lf 2885787659)) (node (lf 103915460059277) (lf 6715389545532692463640) (lf 1044938474622779440) (lf 103915460059277)) (node (lf 59928820162573) (lf 123156577386536) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040943787) (lf 9371954905720602493000) (lf 16040943787) (lf 16040943787))) (node (node (lf 83572884127876) (lf 131954482806808) (lf 6936723450620822208532) (lf 83572884127876)) (node (lf 65424633258023) (lf 774706000279355420) (lf 65424633258023) (lf 65424633258023)) (node (lf 974937) (lf 7822320301741961707564) (lf 974937) (lf 974937)) (node (lf 2023543) (lf 1044957720103157796) (lf 2023543) (lf 2023543))) (node (node (lf 105014166282395) (lf 1008900885470511148) (lf 130852622024752) (lf 105014166282395)) (node (lf 1564735) (lf 105558217064476) (lf 1564735) (lf 1564735)) (node (lf 1728667) (lf 1117009263874179118) (lf 1728667) (lf 1728667)) (node (lf 1148555360443678942) (lf 765699906710355976) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 4630814725) (lf 3277113) (lf 7674584201973245181964) (lf 4630814725)) (node (lf 128104447402149) (lf 116561319460940) (lf 9002857875967457067046) (lf 128104447402149)) (node (lf 13490512007) (lf 8264979101420431556638) (lf 13490512007) (lf 13490512007)) (node (lf 16040927463) (lf 9371810782835944980538) (lf 16040927463) (lf 16040927463))) (node (node (lf 42334217805837) (lf 3211625) (lf 6272631653468280750094) (lf 42334217805837)) (node (lf 26941189316623) (lf 100065759117336) (lf 1099009158747635760) (lf 26941189316623)) (node (lf 100949364644900102929465358) (lf 1080973873006575656) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15906676909) (lf 9372062995410194464846) (lf 15906676909) (lf 15906676909))) (node (node (lf 12282159251) (lf 113254932439068) (lf 1044916484390125588) (lf 12282159251)) (node (lf 35737953558569) (lf 1116985074618007580) (lf 35737953558569) (lf 35737953558569)) (node (lf 2023647) (lf 1080980470344876076) (lf 2023647) (lf 2023647)) (node (lf 2039929) (lf 1044951123436044330) (lf 2039929) (lf 2039929))) (node (node (lf 12953329817) (lf 16107462702) (lf 1099005863165591656) (lf 12953329817)) (node (lf 69823216705567) (lf 123151745384476) (lf 69823216705567) (lf 69823216705567)) (node (lf 778319) (lf 136351656640566) (lf 778319) (lf 778319)) (node (lf 3285391) (lf 8560036922513145774088) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4764852231) (lf 3522881) (lf 8560054939110678544396) (lf 4764852231)) (node (lf 90068884532267569981440010) (lf 139654084452478) (lf 846770192461004842) (lf 90068884532267569981440010)) (node (lf 99135164195684672269221896) (lf 7822347315643144585246) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 136905372803303) (lf 9371954898024021098554) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 13892837519) (lf 3277173) (lf 1062927584633159694) (lf 13892837519)) (node (lf 26941189365801) (lf 837753098675372056) (lf 7674728343549600366652) (lf 26941189365801)) (node (lf 53331750412365) (lf 1008900880973807660) (lf 53331750412365) (lf 53331750412365)) (node (lf 1144046262788374758) (lf 950352989259120652) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 7969714099905612644488) (lf 900827138461597726) (lf 8560145015501272629268) (lf 7969714099905612644488)) (node (lf 33539064487979) (lf 105557411610652) (lf 33539064487979) (lf 33539064487979)) (node (lf 8120901657) (lf 15033172014) (lf 8120901657) (lf 8120901657)) (node (lf 2056315) (lf 134154579509296) (lf 2056315) (lf 2056315))) (node (node (lf 88255274378863047984037892) (lf 14228414548) (lf 8781415881189735350308) (lf 88255274378863047984037892)) (node (lf 1144019871287689398) (lf 136355548954652) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 876645) (lf 16107700288) (lf 876645) (lf 876645)) (node (lf 3162383) (lf 7674647250169005228040) (lf 3162383) (lf 3162383)))) (node (node (node (lf 9740205152083657170950) (lf 3440973) (lf 855760899175546892) (lf 9740205152083657170950)) (node (lf 33538124898317) (lf 6346391613663047041048) (lf 97860293378096) (lf 33538124898317)) (node (lf 8560262142083443769480) (lf 11274666024) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 8855486620552901755048) (lf 9371873836529263165504) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 114359947870348) (lf 3342721) (lf 87970862727188) (lf 114359947870348)) (node (lf 92487031319406406267060242) (lf 1143997876692156440) (lf 9003074071839315427408) (lf 92487031319406406267060242)) (node (lf 1990867) (lf 819749695282135084) (lf 1990867) (lf 1990867)) (node (lf 16577896691) (lf 1071979316391034894) (lf 16577896691) (lf 16577896691))) (node (node (lf 12550627475) (lf 864783498371137576) (lf 93469226172458) (lf 12550627475)) (node (lf 9224227824150619963546) (lf 1966108) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1007699) (lf 954868679756480558) (lf 1007699) (lf 1007699)) (node (lf 16443613405) (lf 6124958618387998687240) (lf 16443613405) (lf 16443613405))) (node (node (lf 88859811084653856798556166) (lf 954870335600754742) (lf 1062939679261130788) (lf 88859811084653856798556166)) (node (lf 106115691421857) (lf 1080958479172468766) (lf 106115691421857) (lf 106115691421857)) (node (lf 1925315) (lf 16107814990) (lf 1925315) (lf 1925315)) (node (lf 3440927) (lf 8781587002582412951560) (lf 3440927) (lf 3440927)))))))
set_option maxRecDepth 524288 in
private def p36767 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1edc3df8831119e4db42f085e90d554dd67f181eb03ca0a7414c8fe903e6092c9ae869f0c7e3f4c1fa81d11356355430393751fbe0c546a883c90e6e0cd29bac37306023fcc18c8d50a6db072c18a82f8a6bb3f4c7ff82c10dea3582287c00f0152143a427c8e3109d4c1e08c8fd303a24d7466c50018de633d246dd3831ff104667e981190c563ff413b8fc90bde09bc0e8828f26e904661378fd303a204647f4828b04e60a347be8fc91ffa02a49c8411984de3f4c1b78f9b023200ac01a8f7d11b63ff413b8c7d1f9104661378fd326da09bc08c8f7d11b7012c76c8edb019a1e143be93088fcf236c47688be871f4df4177411984de0dbc7cd81190f0240021b7c1d1260d04661378fd304ea3f240e8869903e23f4c13a8fc904de0744007805306de09ac7fc8fdf06b6103430c8505039e1bf408382fd10621edc3f38863023202fc21341eb83a20e3c13781eb071e09bc7e9862b26db3ff414782771efa3f240258c7d815203323e3c8eb10611e3e3e387ee871f0e3c7f147898f1216443c7438f871e400463e861913323fe29acc185072531f69b6862b03a207bc63e8f7d1fa64d647f483f5071e4004029804f1ff23e6c0c285050726213c3de88dd0e8e1c3a9b6c99926d94ee60378548a6db3f4c9ac8fe907ea0e3c8008ffd26da31f47be81d11ff24ee47cd804f03dd21a643488df91a6237a9dcc4a10072103430981850a0a0e4c2138867109d31f60e8804b18fa0aa49b681eea7174e2c1c84433882210ca9dbc6ab05d24e969d688caa6db3f4c3128ffb046e1be46504c7d9fa607440f686250c563fec11b86f918f94d661c7900113323fe430c936d0c563ff49da8f7d094233b414c8fc9274a4d629dac1d100960a940f453598d16073404f84a126b14db61c7900113323fe430c840d03a207ac0f78299054a0a9c015804f1f924e947be8ffd1f36073404f868b0942141412d8427103a23ac431438f83a218bc1c7936d1fd20a640f553b3894235629d8c06904194ebe3ea93ad91da20a29d5c2090416005c2fa826ca6db0e3c9d4829b0c5e0a740e881ef1efa3ff4029804f1ff23e6c250936ca75318bc9d3c1d103d50e3e31781d103d618bc0e8838f274e3f241c78ffd0d164e940e682a513323df47fc809f094218549acd35904b54e9e158804b03dd0e3e7e4862f03a20a9c7f4838f06b60d7c7ef936b002207ba9d2cfc91fa64cb415c93a500d23e2a1c7c2a91efa0a9c7f48fc9039a18bc7e981d103de00340278f9b274a0fe41c753a59f923f4c0e8932d057608343248ffea6bf07449af535783a24d5a9d1c10f26d523463e288d0a74323ac409499983a2014c31881ee902f1ef440b450f83a207c43188ff90c563ff47be84a1133203f2035c50f0a22152423d841300d6133c32384448d2b1a5434b85a6a73f0fd4174539784de4e5c7e9539d9f923f4c99682b7064e3fca9cdc2e926fb204c475882686df012c7be800f1fa60744145828f1fd23ff41b7937ca7330744317870103e20044185539784ae09647be868b05523ff212bc09f04ea095a9cac8ed103d4e4e006800f041a17d413453918d3209a217bc10705ed4e3e0e8800f03e14e36317938583a24e121c7c185013e09fc1c7825727174de4425538983a207c29c3cf7d270b012c0f853838822014c318842ea7031044029863108614dfe20880530c6210ca9bec69904d54dee0e8862503d54de6475881ca6ef1a6436053759efa02a41345373802e09a23edc8a90fb54dc62dd8516a6df1f5c433c8e310cd4db60c28b76a6d71c04186536983a2014c31881eca6cf1d2c7f15365919a4d8e471880aa6c31a8c05a826aa6bf18bc380830d002207c24ccc0af133207c42f78268a6bb0afc1608f8b1ffe02bc9adc69f04d14d66356881d11d623229abc307061200442f881f0a6ab128473a5353839a017416581fea6a323cc3fd534f8c521e1a9a6c52b0ffe23a444d4ff78e021c727e5c0590c6e07fa7e3cfc71f963f441688fd89f970aec15b8ff69f8f3f047e582c51f8d3e2612582450c4a19ea7c0d34d1f023f1c15c8f889f030b0c15b8f80a69b3f447c182cf1f814d2e30386d70d814d26297852d015a02c42d35347815e1a6413653458c921a4c37345d18b8a17443cf85a109a121de46b8876a65b3ef47e982b51f911a162e2856909e21752341c6850bda1a0a7d9c221042a3eca236c5c72659119623684650a914d0e34f86e0a6830e043bbc7770eea181a240c17b005111ee240853108f54cfe20885110c5a10ca99ec69d0d36169a99dc57102c54ce62b88164a66f22b432ec8ef111d196e32e85dd0cb502de0bd80b6a66b16cc28481892667224447487f4a66316bc0c485cf0fe623bc45644a5890a1292997c48d09b14cb621d84d6a6571dcc3d153299f6a3f341128fd48dcb1a7c13646e38dca17d437153278b86157c097834f03320554992c7fb11e61fa21bdc57302c9059e40188b511f105760b3853502b90dc61b880b304d50de61bd85a506f14c8e34586aaa64304f40bc81b0a63f188433d531da63a2e5c1c38b52a63b0e241c68d12a637170c0b5930ea6331adc35f8606a62f05f40d553158a8614cc989c09708f94c464f889ef0c0d4c3e1d5930aa61b2b446f083411b7d4c2e0998194a613029c05585a6a60f013c0f85305821e0c2a981c1c903bd) (ReplayFast.packedGroup 6 0x118c447c88f11de21ca9b3c57326cd22464748890a73f142c0a9939d911e23bc3f553978ee61cbc2e483cd0f414e2e44788ef0ff94e1e2b59000a6eb142c9b9c89111d21fd40c55367836a04dc0b0535b8c7e1e7a9a0c72f0b92197c30387710da21e7a99fc13b02c14cb638887150c0d200e45a8802a60f23bc3f950018b72175a7ffc7fb11e6215a7fec16b26363fee0c58ff38ff623cc3f84fe38aca1d5a7efc5590b9d077e01f81de9fa70d3c2af81549f9302a49ad4fbd8c9a192c2a44fa58d3e1b7a7cdc7731f171cec3d0417f83a619340bf4f7d8c0217d4033820c91c3012406648db8c3e19f2467c6210cf9230e30f86c09017202c47188cd0d550a7e0ea80a9053e09aa460c69901520a8c135486ba75a202212ac64504a9214632486de909f02cc2d341f983ae07e2425c84f101520ce2b785489063192434f93730421208634c8266903f075c9d145d18a6214cc2e8481d91a62142409c10f060f075c18347c58c7e1b7a3dfc0a30596096a186c1d706191ee60d183dc8f6f16dc28b475d8ade19e43ac45e9815e09a2213c40d0942109a1cad30901990de6454886a86bb4e8440342f98c82181a12ec40d0a0a109212cc1d70bea17f41088019061d07e600b801f042217dc18741f18d121aaa0f5c6e90cfd05fe037820e8233014499f406b9fa607ac109811900d63f240e68fe303e205fc12c8fe907ea07e47f9835d0a1e4e5a0fccfd303d63f8c12c8fe907ea05fc08c82130a1e05fc0f881f900d63f240e681d1072a4e5c7ef835b064e0c1c18480190bee084212cc17f03d607c40358fc9039a04641098fd3054e0a947fe8f7d0d16027c12d8253903a1edc41382ea82ff07c40f581f9047e3fec7f1806b1f920464109837906224e747ef825902fe0d7c1298fe9054e0a947fe8f7d0c1609741aa883d107e1ee43df88cb11861ab432d84a1088e236a12ec1eb03f208fc9b38ffa82ff09640358379273a3f7c7e4831103e2073408c817f0bd21a2c17c8ffd10620a9c3db884b1fd105fe12c806b03e23f240e6811902fe0a9c1548fe91efa027c9c5825c82ff07ac0fc823f02fe1be46e7417f84b207ac0fc837904060814035939d1f923f4c15c8f8b056e3fcc0f881e303ca07441e489d50eba0a94052817f26811d760358fc91fa607ac12c81cd0232084c7be809f04ba20743db882705e109667e983fb1fc507c60fc8fe300d63f2408c8fd303a20964345868f1ffa3ffc315864903e200341088cd904a60adc6738ff307920fec67447558f8a2382379c7550a661d7212ccfd304b23fcc0358fc9056e1bca287c81d0f6e209c174425984b23fa47f18fd307f604642878ce88fab19543dec82b0f77238c460437983f201ac7e48fd303a21eea0bfc17f005109667e981f91fc60fd41c2806b1f9204640e88ce904b23f7c1af8ce706f20f243dd8cd884b33f4c7f183f500d63f240e681190f7a3fcc15b835d04b11ef60fc806b1f9204647e981d119b20c9c3ddc2bb05723ffc7c5864904ab01a410841f980d64cb47de8fc9039a07ac1098fe3049618940fc82551fbe0c540fe88150f72207c419839500d63f240e6811903a20dbc7cd810705f617a412d809f270d0e560358fc9039a4e5c983835f013e3fa41528f7c84ab233c0f581f91fc601ac9968fbd1f9207341098255062207f4800881284ab01ac9968fc9039a0e549cb87bb04aa4eea3ddc1d103d601ac9968fc9039a0e549cb835b060e043c7cd8fe30232084c7e9825b0d163ff415382a91fd23df401a83f5030a0b9c9d780c08bcf23b43ea4395a6ea3f8a0fccfe300d64cb47de8fc9039a3f4c2f185e7119e4e7c188831503f23f7c9dd881d10421edc3de88270f763e941fa8fe9054a0e547be8105021e027c00580351f354eee0358fc9039a04640e8939704b60d6c04f83091efa1c0415282a90f113e960f5806b265a04647d2539f83d6233c7de8fe300d64cb47e481cd0232084c7e993bb000a027c0fd8f7d10260a943db8fe9104e4e7a9ddc5e31fc601ac9968fc9039a046412d9375903a40063db882700d64cb4800535d8c4a4e2212cd38b04b1212e4258390a60f01ac7e481cd02324e5c12d835f0d163fa41538ffc872b3ef47e981d1060e0e541b48ff31fc60fbc18c8db0a0033f4c1fd811903d63e9610982e91fa53b6e1e886de9db317f436f48cf80d64cb4379c11919b1178634986c08a1f0ffc7d24299858a0ba2035c06b023207ac0e893071f7a08fc14c82690d321a7c800429980d60464287406b853601ac05780fc80d70a6c07e8fd3053a07ac2f08fbd047e3fec14d935d1fc60a647f483f503c607940e88ed91db601a40358fff0de635846ef82c51fe6233c2fa86a304220f3c19880e309a214c43ad874b1c25233e0e885e11f7a01a40f58fd31fc60a647f483f5053a08fc76d8ed903ca078c14d935d00d61bcc6ef8fff1ac20b147f988cf04da181c1bb83cb0c9a038c268936d8b1e1e32467c5f70bfa08441e4826c80d701a4324869f0dca084403586070602233a9aecf7d1ffa10447fc84a113b5233e3018775005205fc1be406b80d2192410886e50d3e0dcc1bb837507920cbc19883d513aa038c30380290206133c38381130a9201ac0ad81288bc33f4c7f182991fd20fd414e8ffd023207449ae86e506b64dd415e8ff306e63f7c1c8884b10a2)) (q (ReplayFast.packedGroup 6 0x400269ccc7b07ae33a469c8cf2a933170c36c8cdf1a6e0b8c9f5c0d127d5525e26e8d2ca92b31ec1eb8ce91a7233a4a49d30b291317142dc9488a91f345c3d58d18a617515c6a34d39a8aa22ce3b387fb8ff61ebc69247fb8f5e523c0b883891a721cec2de8d07074222cc600930b0ff623cc455947f292922cea49885d116a22cc9c894949a7317242de87a10f3e0e7c36c9495115622cc47988b50ff62174a498f8b0f5e30046718d3901a2065aa4ac5550b5e16f43d785cf09c234e2a49c7af19c6341ca48c33f28b520d64718834a91f1ebc68b548d8e661d6aa0bc5c50376505aa3fc5c90db251de3cf87a30e760f729f7c5cb0876139c9f74f8b8b960f6c7c5543d83ea48c29c8c5cb0db2037c3cf85432825338644188708a2713e428443d787ae16e4670856b291633d2214c51308521b02670d3911a964e441eb85b919d251dc670947f0ad250f2a3fc5c50ba613c46a5943d8d0631eca43943c99c3338463d539198f633a4a3b939107ae16e42e2941f291614cca3f948d075e3362a46c76d19ee2a7467c8ceb19b21e7c03b86d9264e0344677548b8b8a522627a85d2a90f0d341a58aaea8ff51fc67454858b66520e08b939ea8ff1eac67b53878b8a07049c3547ba60e2162a3bc3d7288f15b42dc85c50382175aa1ecd230ca64a429f5d3eb07f9506e1c2818a8a2f10dc23043d7a72205ac3b68c7b07ae33a4a3b943d15560d2c09794470ff623cc3f487f12836152c2a98d3d09f61c5c69685b50a2d511e0b585c32636065468183b328de3522a0dd41b02a634f408a93718aca4dc2a1ed477287a156454e543d99d251fc1eb8ce928f61eb4a1e8cf928fa1594678543da72233a4a3b87ad02d60f5c63d947b0b861db4a419447073e51f42b7943d067e4c3c09987fb11e61fa4a0d8a9ca87b170c67e8a9f00ee0d2c097943d02a9520e0b585c3156234241a5812f022e4f749875477a8ee33ca9bac5b326e952062b98756a8ef0f5ca3b8ce8a8ff51bca3054778ae651ec3d6876d131e264467a8cf90b921cbca23879f268251dc3a9547d8e5e1d5aa3dc98f13221eb467a93d119f151de37483690f11147e4ce899b27a10f5e63d939102d633a428f8d47069a170c3d58d490b920f5c66f8d03075e07d49878723026620e63ff94090649147ea3b851f1a951f0600588a90f81147ea3b85af272233a40b585c30eda31eca3c8d4f0b920f5c683833f261e0eac09987fb0ffe23cc47488ab1072338c0fa83250e3e147c3cf85cf1a621b6426f8d38a8f31eb467454778f5e33a2a3ac12f02a551ce37487888a2f16ec3c58517070a04540c554718b860f14985546f8b920f5aa36c5c307824c2a9ffc43b27fd51ae2b880930206040405280cd009a012423c94638a8a057a9c8d46327222fbaa34c34b15394e469c894678b8a06ec9c3488391e6220a9c8cce918f64e441a68cf6a72333a40dd85b90b8a505c63d8ce12321055e0ea9390829f055c290814ea8cb0f0ca2054238b7217140db9422a8c7518c5f753418e5e4f443a993f72681518e3b68ce928b233cca31944728c1518e1ec94618f5a33e2a2fc13103ea516c192883710ad15e62c38579031551763cb9294a6e313ec9b8545b85c60ea41fe545999d233dc3d78cf2a8af1eac6a454558f5e514e3d68d4ea8a314d42a38756a89f1cc432f8752a89b15243a986730889512e90d90c905a648aaa24c0a920d1511e2e4872f0f414dc638b937099c30b8c67054458aa6506aa21d23b093e4132994d22704764ca2a20c1f5064950fe272846c904b235c412543da64a0652a1dc117031550e62e5814302fa06c2a1bc5450a860cdaa1ac7090f1150ce08d8028866b1c4c30343338666151c19a54318e764f4a1bec5910b260df27cdc5cb1f3550be2e29422a85b024c99c542b8b8a505aa14c089010600a2a13c5c90ece1cec1e887a0908b23bc422542589f21064283483791e620daa11c56d0bad225e47988970a55508639a87390c0d507e2e284ef0ad2174a42fc86110bd507647b888991ae2222a0dc11702a550662e29000a82f13d42ec53178b960f6498b541589fe169aa09c4ed09ad50463998756a81f19a4a068606a8030e5ca00540d8d661dac3c3540b8b960f2c98b47b789f61eda402c861100950264748838a80f22bc3f6c8e90fd9501639894038e5a181aa00c76d0f15237647188dca7ff1b6426853fd8b920f4c0d585a50f414f262de81770b9e22ac479812f07764f229e5d3cb0ff54fee3b8876f0c0d4fe6024811f003e03329fbc4ff0ede1c1a9fac5bd09c6173a9f9c2d325454fc62e4877307b21e9a9f7c0df09a54fb627d8516a7d721744018196a7d346a41fa9194a7cf13ec28953e5916a22ca461c6930dd2230a9f1c1710712062a9f0c18b27bf4c1c3f54ffb82d604bc7fd8194a7bb4c940a953db825e4eb29ecc7670b721e2a9a0c669268107ae31f861f03d54f4639785c90e221c543b393d0a7af045c9bac4f926e94f5639793d38b921d9c3d053d18f3e4f3e36886d50c0d4f362b98160a79723cc45553c98ff606529e3c5cb079e050c0d5533f8ae64cfa9e2c17b01ae06a29cfc55309f24e7a9e1c8b3116a21729e0c733277f15bc339875a91e323cc47853bd8ce61be27cdc3d502864c5a1ebc3d71f354eee2e29386a75f10ec23f53ad8b860e940bb8194a747) (q (ReplayFast.packedGroup 6 0x1a4c9a548eba72251fa474c5c31ff5239e2d993d691c713e499a48d78b7a4cc246ac72928c9234e2ac93c8919713949ff48c78b8e504a0efc61d03bd22ee0ea93aa83e3182c0f8482183aa20823dfc1cb0f7d109e30a84269063075441848b9843e3eca17bc1cf05ed22d61138fca84af073412b486183aa4e4a0cbc5c3032d07ee0e581fa85ff073c17f42fb839e0bea17ec1cf05f907fe0e581fe83fb072c0fe425b839a096a12fc1cd04bd108e2068422884b103421241dd8392077225ec5bf0979142e27c850a8a0f13e4283419b8b86066a0c9c5c3032506662e181988f3317043cc44c38b7e130a260c5bf098112ee2df84ba897f16fc25f41e1839207820edc1c903b5018e43080628f9322d43e447f7916a1fda3e7c8e30f9d21964768864909b23b4426480991da2022454c8ed1195220646b888090df23a4437489d91d2239a44dc8ef113521f6477887c90ab23cc44e484391e6210a21cc8550871229e42a88fe914b215446a48a390aa231a436c85510d91f8e45487e28fa322a43e848a191a623f241fc8d3107d17ae47585ea8fbf23ac3ef45eb917217aa44fc8bb0bd516264538588913b228c2c4489b914a1622295c89d0a552266450852a90df226c29547c9913e14aa3e1c8990a5510e6437843880c71f24031400b8f86002aa47c6370403072c1005487826606562e18194a8ef15642e7c5bd0b9d51ce1b982670bfa099400f830ca8d304dc0d5530f8b864c3a985c5c92615517e2b9948ca8b715c4a4d5455838a50aa800c5c9200109560e982548bd307542f453b183a64ec27e4c1d51f914d1e0ea93469fef18bc7fb536b83ae4daa995c5c926554cbe2e3932e8dcb075437241ef83a207ba215c411085510c620884308e0f13fc383437183aa0dc2089c501022507b60e881ec83d307440f4420f83a6083a108c1d3042109960ea82648bb317142ec45d78b8a175a2eac5c50ba9174e2e285d2841b074c106420b83a6082a104c1d30411146e27d851a8a2b13ec28a451989f61462247c415091d10b6208842c885f104421744d38b8e134a2edc5c50bb51116209844484db0754136426783aa099a135c1d504d509a60ea826889ab171c26a44d18b8e134226bc5c709ad13662e384d88f4f17243d3479f8b921e7a3d1c5c90f450c3e0eb830e8617075c185430983ae0c22982c1d72609514e09d837a835f172c0d741a98b9606a20d5c5cb035506b62e581ac8f4317243d047a58b921e92a1cc3d528714fde39a93f691830754460536183aa4d82990c5cb2641503e3ab86f3289e1cb4a0741b18b9606c2a0bc39f12114fae21d84e708fd4f1600c8124a73f04c47efc5590b7a0554a038fdea6b715bc993c6730ea54c760988324a6171ce49ad4d478e361c4c9e74d378ece3e2a696c6b32841349632086809a3321143fe4d1382c2059408d94289a1f172c9e24d0b868a04c49cf4ce38e5e1d6a670c7090de53376447845c81af035c06d802897fb04dc98b499da7c2053a4cdc1b71f3524262e1812f0329241e2d9811727c522ce55681171a7d1fee270851687af0f5c67a47f3822a05823f7c76b0ed2181a1ebcce918f61fcc459857328d21fcc459854b0ae61594674856b18f60f5c2b7899d0b5e1fec3b385330a5e1e7c36886d50fde05c41c48909120e266a43ac8e910e9142627c811727c64ccc284499b873a2a82483c709265a266c9eb8906954351cc379499d9a42344c69e8aab132f01dc1a594768ff71fec1a587ad15611fee3fd87ad292922ce3f988b30ece1cbc2e4879f0eae1c4438a898f13224f3a484c909133a524c4cb4a9b8d72516a459cce928c2522467947fb8f5a34623f9cce907ae31ec3f9852f0a661fec3b387a1073e22cc2b485710ac6521ca0b94870b5e1ebc5578d171a82338c1c4811705c64f8ca3d83fc916731ec1eb8ce90fe61fec3b385330a5e1e7c36c87a1073e152c4598ce1290e2ff42b087ef02e20e2469c8a9b19ba01dca3b8aa11a81337668f8d1d17ea16cc08b85bf1ff52a86a3b8bfb19ba34d4068932695372a6c5538a7f05c616fc9f547ef8db22a846858d111a1e01dc08b84371a1a053c26e84190fde117c430887897fb521c692931d1a8e05c4a2f94991f162ff2670c7670a6614bc3cf86d90d86152c2b685671a42351c69e8d370ca616fc21b8d2d09ba121420c84bb19c211723fdc7fb0ad2514a3fcc8610ff1349668b87af1a251fee3fd9455291e4c2c2b09487292a1eac5578d2529263502a4acab11a4e350ca49c07728ef16cc08b814f27be4f8a3fdc56d28a51fce67483d718f61fcca4387fb28ae52543b3949d282f344c98e8d4702e251dc7c5945e8ff731ec67487f3290e0f5c3fd9417116652246908d1317fa2aac2ae8077025e055499293aca82f5154a4947fb98f633a43f9948707ae505c3b38f8b0ff6527c1c48d391a8e517e5558cdf1a060e8c391945ea93f34e4689541799d251549858d398b72505a3f9cce907ae31ec69c94950fe65274a2b8d13263a05c4a3b834d1a8d51dea2b8d1317fa0e943b385c9293251daa4ec7af19ed516e35986068fe7508c67983d719d234e4a4a87671f1631ec2d787af1a2e341c6718389067e516c42c88ef0fe64f8c08a949b826e06cc049815ea92b514ca2bc5b9283d514ea2b94531a8d515e3d794569a7352542e48d390382) (ReplayFast.packedGroup 6 0x16ac285558b8a9a154c2a78af2ab132c342ac8ec2ab0f55b43f7558590fa12a2abed4031c2555b63109588909707744258392aaab18ac1549388a82f037c0d454039c1a1ea470a53f58262054a9cac4190a2535ae1e283c71ad53bce39087231c69352600782689a7b04bc61b4d3189d21762693c2a302ad34360688ef29a0b4e544144129825233c267fc74310dd33f61cb958a99b7137c4694beda60e0632094cce9038a04a24a7c12f29d61ffc3a387ed288904a60948a9c929b15bc9ad944f280523ee9e59568825334f45a28ce911f633d44a68cf31a7a253a091c1290022048a4a7c94f0f5233da4a7c94f025e06e45f7494f83721ccc9df81170b66253c384850b282e19745fa88ad0b9e138c5fb494f929e0e141cb8bef19ce0efc474494f8de619d463d8733277e10041e48ceb00ee05443f487ed26a222bc9fa8bf729d634324a6ccf319d206e4674894f2aaa045c2d98ce90f52341c600816b2a9625343fe85cf260e19740c48cdb0a25253e0dc9555129e1c24a0b8bee929f045c37986510cea19cc63d894f068a33f403b8cff09c64e8a4a7c1170b6651143f487eb0cba144c4a78cfd083233fa4a7c83726a2552c46a8bec91f72d1469e8ce911f6253ca138cf8929f33cc0dc955517de33942d9894d0b9e05ac08b894f1a0a0e7c289938b032934160b581170b66253c1cf81950ffa1ffc98387ed031253bc66dc49d1a61253e2008385072e23a41e083b719b525360b588ab2b1a4d44ab648fb99d22d1469e8d05022e1cfc6a49585284e1ccc9df8d270372253409794170f621c2447d86f30bce19d44a795989a9326844cf957d1a91561667495872b0a33e2ac3cce9168a34f4682873f022e55544a694170f621c2447d86f30bce19d43398c7b129e0544a228077068a33f24a7c16b0b661fa43f587ed26a24c1c32e88af0326062428985cf013a00e424e80c4929b300c4a6894f2af9341608b85b31a8a3534a138d052b0e352ca7787eb0fda4c1c32e88af0a26173c697849d031206e40b58bfeab0f5614ac38bff0e12505aacccc7b00ee0542acbc56f0ce611da670cce126e956563228210a82f05ac08b85b30a16239c446838526a2505c2005593a64a53e2ac8c8550fe152e62a794b8ab1f1c24a3e558d915e1fb44569307022e16cc1c28397031605c468b94ef19f5562e1e48400ab13187c3c45587a7aa0ffc37987890c3e1e243b3872f0bc21e7aac2c3d327a9560e34f8268ab035374260557f9a5a1bd2abec76727a21cbc9ea879f07fe2a82abcd579156155ee33b824aaaf31ea45575577815209a2abacb570f522d62ab9c047086555c620a85a6aadf03440c9556d832a55ae1cf84009a3b348c36c8d1caad316ac2e755678db21342ab2c41925bd19c633386710c0d558e21c800aaac34d44a75555f99ee1ea467c555d8c4e556e3498606aab319e43ad555788d24b2aa75c17729d55556098812f03722fc269ed5551552156469e55558aa61534555555390da2042aa8c6dd0db6181aaa7d3ed27ce1e1c08e954d8c5210baaa1c79f0f421b0c1cf95430981552e0b59470aa9305ac0ca5547888a1522a5bc507296e12aaaa2c5b1094a52dc2835543911620140cb5541a9fa064aa9fd351032d54f6316842aaa7722ac2e755398d7210baa9bc43b09a154d668788eeaa6705ac0c555318db21e7a696c6b91a5954be2428854aa5b0134216552b8a8e0582a94c04d2a4f18b421853c9886e4f22a92c5730cea1d6aa91c0dd005154860348210aa3f4f2c2e7551da61619faa8dc09102b954663b395178e5e1e7aa8ac09102c9544e3538786aa230c04383550f8cde181aa86c41925f9542e33b84f308f6093402886310865542604b933aaa0f151c0b248b1911222c2a82c13702c95406a80850aaa07144ca80c65d29ff22b42e754fd8a4e12f2a7dc4df279153e61db8177290d53de3968308a9eb16e434254f38eda1e32a78d407273d53be0988349288953b61ed81aaa74710642d893a30a2553ae1df8908a9d3013421754e78a8e06aaa72c6750de55266a4c850aa9c719e4337842ea927524c0a754e187b2537e3b987a0a9bb222440054dba66a11f243bd39d029d1186295887708c1536645488bea9af13e423f847b086a105c3e1865d0a0d53560be81b0a9a7007c08f446388c6223e4478506a9a350843cf54cfa67a133424754cd8876134aa65d44f29931fbc3c554c782620d240aa54c5886e12f2479c0a5019905160a288f2a98715ac2e954c1825e05ac0c954bf8efa169aa5ec0950ade19e49f554bba83a12eaa5cc4190a26128ca5bc881112533762d8841919ba144aa5ac561283152ce41682e6a96304f401454af835205f41ef54ad8c5a10baa55c56b0bb552a6981886b05e1529e09e811288bf223c22f54a58c920842a51c7670f453fee2da8117288a10647fd489f8f82227aa50c73b0f41527e2b485d2a937188c2175499a73a0542a4ac5b70ac2174aa49c7470a1551fe34f826aa8cb014c3189388a8271b649ffc7670f3d4f5e6a3879ea793121425d53ab8ece23aa9cfc5af28ed4e4e38b934b8aca1bcc9f393ed0cde4cc299ac5430eb54cc6028842e9ff74e742894fcb8fde1e7a7d9c6230855344e47686f691ff10ec23b48fd868a4e7a479c13f005121ee25184bb110621ea477c5671a2510a627d842891db)))) (q (q (ReplayFast.packedGroup 6 0x4104905908d050e4a7a820d63f20e60a14820563f85220a2c8f5563d843608848f256398dd2236ab19c023002a0332b08c1830b4d540631581eca8ff132c37052c593fe2844a7c8962a4ff1534a80525d8e9641f28fac1b5035523ee2a688faa0f7070ca0c4313aada19f2167c40127a614e43b387a327aa17241c2839b072e101cb1e82cf24fe58fc83d8b81062633dc6e88171037e2b440e281b91c1e309c2d794f911d21ff408b93071c1206342dd963904ea0a1cb1d91d497db2fb43fe507b859e0e6c9ea8cf72c7e0b3cb1e8407284e0e5cb08839b27a61d9c3d193d520f606e4b19507b8a721d9c2e491f520f64974054947ea3eb09c413b91f52a424b1283dd07b24ba0a3cb1d8785258958fe20381b9059e58f4a1383972c224f54b1f9633250558fe20381bf27aa0b3c61382cf27aa58f493f8ad1068a328c2038313284e2e040b594870ffa4c1c18a9223070a1d9c0e28e0f0b5e54cc0a68fd1010a585a93fc2cf284e0e5cb08839b0ece1e8c9ea8cf724fe58c4b1f8dd0a4ff101c0dc927eac8b045c704564186c2374293fd3d30ece1e8c1cd839724fe0b3cb1e93d52c6758cc613527fac8a498493f962f8d3e0a7a167c407037e0b3a93fd07f050e0a3c8fc952125a9064ea8f8192a4e30a3c939431d876e0ed460242cfac7a0e5c1cd93d30e6a1d9c3d19427059e0d1c1a48a8d1582243448796312c5a2b3c9e7866d2c5e0ed43a59270859f0b3c203839707364f4c3b387a307ce49fcb20831d056e354a18ecac116e2273c29c87670b925934b2486930f0a0c74b1d964aac9b2b045b88ce7051258c48e896392c97048c6e5811722595926b189262aa431a4c3159521271149fe1678407072e0e6c9e983e724fe5906b2081d103aa263cb23d1f904e24982b20c7350a661d9c3d1964124c259140948991269e4f3cad0564584e209dc13a91f92c874b54aaa907eac8314e43b387a30b921a7c14f963b063a41fc3c28129051e4b5293fd63d080e0edc1da90678372301218ec5330ece16ec9a79066859f58f4a1383972c220e6c3b387a3059e0c74b18963e863b509c9e9839b072e58f416785390ece1e8c2e4962f063a49343a3963b0f064ab218ec3b52c590b3e167834915810b3eb0887670f4649fc945831d243e063c86d82cf2c624922167c2cf1aa54d3e2dd871b269e4f9ab1fd27f25160d849245625a60e061a833d06700465892a7fd30729fd58f6a138dbd284e0e5c6d78b6f073633944e589cd080e0e149e987350ece1e8c36c8d2d279e36dc6a896312c4636e42d9963d03723052b1ec25102e20eec0688197249a49cc3fe828f17d958ee9b0869f06e2169ab1cc5bb0a660744b0c93890bde17cc83356379abe09446e650678b761d9ca10871b20ce1e1ab1ac227238558ce1db83c11aed58c634f8266ac57007c09356258a665484b159421003a5892b17d62d2c5e0d2467282511b5d58be54e8251158158b66a883491565419e299960f27ce18a4b155037ac5a40dc1389066ac5b09ec13a91e0ac5700940139420ac5318ac9d356278092049aa90c013002a50820c7c6492a41061e0c3857b031d589608f802908221452b11c5bb0d721c6c3c35621897e587e2bb85ceac3b15f4437561b8df2132c3785619809e014c28a561784221ce432487a6a7af351c9eb86f4ac2b13849cf56138f1a4f5c3c543238396073c1915585ab0a22b20a9c55f02a5583e9f3960f27d9584618487050e061e82b07c051023d58362c8859306fd582e41382eeac1315140a084d32c0f1234014560589ae13542a285a30361580e0b88b7cac03158c23f55ff84d21a7c34c86f4abfb0ae4163918cabf70afc8be54bb8d8e10dc24294bb0f31035eaee80d6abf31fbc3c653d78ece34b49eb55d9abb20c92afbd2ef08b24b8a240c61f0491035e06b95dd035e06b40a08480abeb50843d255f381160214014555580965552a78d4f1288957c627286d90ded57be32b95ed91462042af5c1b90796101243fc419086e16ac43f55e98cee1bdaaf3c5350a8a11f2af2c44301ba134aaf1c28923a957862fe871cab6b0254ada55df9a320d8aaeec179027a06aaaa9d5530845529e0bc94a6abb715342d787fd26a24c1c32e88ab0312144c24e85ceabb30b043cc55d78c2252a2aeac65700f6574e3e888c4aba305e42d355cf890a12faae6c6bd0f19572ea1087a0ab9304c40978c149a7b04c469e54b1828252c29eec1170aa605ac9ee55c789d61762ae2c5510ab62bc2ae1c131025e2c92ae0c7230e422e4aa73d4e70bae14cc29a93fca9cf164c2c883d329ce55161e987a090ff1294aa2887f10eb21d4adfc74508b911862df843708c1520e2d98131290556f60b58908ab771af43c455b98bfa1b02ac0c0d12b02066aa5bc5b1083252da9eec13327ba521aadbd3630fad56d633b84f308f556ce35e82b2ab630edc61455abab5656ccad8924b0522414aad9c271050e0a1482b55b184f209ec83555abab56479481a827f239d56aead590330516474aad7c27105120a1493555ad84f209f495055ab84ea09cc81d55a98bee1c72ad3d2a520f209fc92c53c5801a4f12ad2c04f2b4718bc9c455a19ac2373c1288cf4ab33155cacc4e598f523962acfc6bd05592ba63d48ae8ab3b04bc9ee8908ab3704cc0988a88ab3315442af8b0a8c87190c3208548ab1b) (ReplayFast.packedGroup 6 0x4e562d893949dab074c76a55ef845a57bab39c2212ce502c62c780b0a747153c9d14cdd8a9e3372b88c55f2e2149fe2d5927eab5b09c4ad65589ab325622a63c55f298d54ce2d795328873103c21c53e98b924fa2288c62d0a2158e631f9638a3eb04dc8fa566980da59a2b28c0a92ca157162af95c4ae3702bc13257198ad651f2a76c14329d9232e2e488ca83bf07240ef44278072109ab8bc88d26a22422382c7030bfa17dc37087050f4d540e2a685ab2a055c5609b9714ad7f1584b5f507b8ada41eaa73c1bd29cd530e2dc94c2ac0f135c26a84432c0d5c560da940aae271ce439a93fb279e1e8a25dc4e1086e12eaa67c5a7016302c4a67487b890a21eab88c72306921d32b87c17d03515c360d9813702ca343ca14570b890a59aa9f4c4fd082615cc397854887d74fa41f483eb23215c26967907d09424b22b83c7a913e95c1604a84f6ae07136427b57018bf217cc3408fa70cf95bfe048867eadfb15842db93e6adeb10542ff84130bf213acb7a56fb8822104c2fc85f30ad213c423b8479012a19f2b7cc72f1eb15bde2a7855b14a15bd636f84d0ade71b7c26c56f18b4a1e32b77c7a912455b4e2ba85489f4f13ccb6c48b99f4e5b4c45c91cb04563efab76c411082615c423e5339abce4ce2b75c67504955ba61cd8408aac3558444656e786ea169ab72d6e324c60a2492456e384e209f494956e1acae0ab2989c5710822104c33b9312ad9f1cecb6756df8eda169ab6ed29b21da0ae493256db882227c4b3289e0947b136cacb8a31947a137c2718a30947b28f42708a2eab0b16b426f84852b0a55a2b6cc4110826024c2b88478adaf13b4ab34a63adae1ebc3d68a62adaf28ac3d48a2cadab41a4841827720a9559e20a84132acd5b4e7d38fd523d6086491355978822104cacb56d18ae613f420987332d9f04ec2a456cd826e4f32b65c3d3059d23ee47d8194ad931044b3256c78ade5562b62c57328f949161b4830ca42f288420c8a2282a70d3c0a9448d81b212342694ff9a55e491410f82151ff25a9c90b48ff89ca23fab61c6c32d83194437856bf8b6e1452288c5110861543e332950e91cf154c47356bd8c7e1a6c30355838ada400278cc0af2b053c4e1e283bf19f53c467898f191e6a0a147884f1984e63c62789cf531e2609e47964e3f809a38f631484329c7338fc71c87a91c795aee2e385cb2d73003400780e2ad6f36acb5acda30f5236a2747ce8f0d8e39f2b57c26504ce003cb574d278152349ab59c1d703aa0e02b38c05d2ce122d60e588b4ad6317d41344f1984e23c62a80c04b2a015abe2f781ecad5b01342194f0b9ed60782783c0a904c93c0e7818f0b05123c1ab55c64504153b76b558ee51dda0a1476e56abad563c4c1458f18ad570a1c1488f528eab1d544084ccf8f5a333ab54c177121121fe2ad887ead4f189412196a5808a07b278fc2411e3d59de40787d100f13dae3e8880e9e4f17d43604f2584ea59da5d5c7a917892e965d28ba90f522eaa78fc64500ce083a78ac68b04b5361e5f08bd90f522f7a429cd811b0e1ea46c247db8c92082a1c9c39301821f6c4294f0d80d2082276bc0eb08113b563228f6a9da33c7c7688ed71e96085c1178ed49da33c7c1098f131e2a087411a8f0d2d3e3b4276bc213042a08a41158f272d3e3b5a76ac2131e3e3c94b4f8ed4ad47019c10656a180ce0822682cd0505d95a7e033969d8c8a08322cbc5970b1657327b7c05700f53d7607b86f69dff015c03c4c8f991632443d48c8e9dfb0d74b4b4efb9dfe3bf41628efa9dfb3bf47ab4eff9dfe3dbc1618f5cad2b186c37e870a9ed7083400e860696832cec3d68b409e530164b4a4efb85b20b5477d8f6b1e493bf616382c11dfa3dac794569b80b20802b4cc5c70b921b8aaf7c6110c6a57bc0ee569780ba0b5cb4ac63b03fd4bee34782bb01464beab49c0f104995a462ee85e3276d5a3e34f86490dcd5a362e385c90d3e18fc373568b81e20912b44c0af0dc95a1e45595698a9a55a2b42c8a3103559d605182b925f759d4173527d8c924ec293bc03703b53dae2e385cb015e01a40714f1f9e3e3dac7a5822d1e293d662b9875a9e3f3c7c7ac82311e253c7e11482371e3d0b4693b92ad24b20b4495f5277a4fa4bec15d9276a4fb0adc162927cad0715bc2b98098818700e4211936f01855a060189302acff01bc03484d2acef027cb3b547f8d261924375947eacfb00dc981567ba70610bc023824cacf311ac9c156778d1e0aec17596759a0a096ab39c05d0c6e59c615f82eb26fa07fab37c5dd0bc61ab2b36c07b10da1f4ab35c43709c212f2b34c5470f3e1e84324832f0421599e380830a9d4b3a5c74984e11d493a5e26f84e31d2d59962b285bb0e2e4f9ab31c6d708821342237c46f0c46011c21854b78a9e52dab30c10d015a00a2b2fc0692c2d597628e85270b9e4f2c0ca565b8ace022408e815eacb341ac8f282952541595e133826d01520acab2ac0470c4611bc21756538d3218ac14e86c0aca30a6c02580ccac9f0d1c0fa9232ac9b280448e894529062932b25c5bb086559260098021019958d6314862d0f1121fe271887e9f6b114c7494fa79f6a08b411082391f4d3ed6b1a823304363ed2b1ad6351f5558fe8f8829120f1476e8ed9269241609c494f51dbac7e09cc14291daac7f47ac13c9252a083)) (q (ReplayFast.packedGroup 6 0xc1c18480190bee0842c20c5bb0e2e5002a55c4f5295560fe3979524b07b1a8c134583b822e5672c1cc1bf12b160de08b88e8b01f05dc1d28196aea704ec3999724ac4319cca2f451d90025884444851d098117560dd85d48163168c058558d8a9a5632ba2c54d301d544639b9510ac13155cba253958a9e4e5212cc6a32ea507e6193837303f20964136544da89e5132aa7c5bb2a9d52ee26e94ba827b04f4b0444638a9e118a7fdc5531ff552662a99498a66b159438b94109a9f14c499a4d179a2e53ac6a7583587560ebc6b758338c923e92c18c7732a2d60be3348758b05b034425f582b8ce61bcac14c437304f1ca4a388581112d609632486e0b0470ac421f82aab0430a3c81d581f86d20ceac0ec50109fe0c2ac0dc3af07663592bd6d7ad0e1560661a288d49cf739ec7355817aa1e093247ec07711f9605633486f2b02704bc0cc4e79a79239e2bc3d7871585213642687ccae5f139cb9746618cd6198270cc3bb1c3119863308606aae313f4ab858118be6180c38e4153825e054ac07c5ab0a0d550644193510b0e160caa0561f90ca22faa0ac80126a22224455961f097915ee2e396630eed12fe3cf87a10d860e7cb1081970af616142e788b1097d1dde30387772829603639d83d10f4951de44188ab28ed602e3289710ac4320049a8888911565882c04c0f50df1601e3c6878b0d721c72c02c441118d600e1e0816b290d60061cc8ce882cf059c0cd57ff8b764fb43c58115070a54cabfec7672c46351cbfdd3f7279d541e2999506aff30e2c67457f7822e142abe5c0b92f955fd60098025023d5fce0c7824aafe31d9cb119712afdf21bc45757eda7da146c2b19382ae275c4c3d04e7b89c239eabf5c6c32f095fa62718d78afcf2b0c1a88c96997332cc3d48cb8afcb00c430b81e0afc7013c09357e188322902befd30b2fbb5df498f8786afb70d0c1a78ad68a23014428857d9852a46726b3c3ab1acd5f5e12582450cda4e22beac8a5103552b628a94ad27d95f4e02781e8afa3138447d57cf869a0d3c5464fd380ee3f4aa89c7092a250c061808606af9b083419c433d83ae074c19e57cb81f2040c06784db09795f2635e839ca85716e4a1557c7a00214cc9e943ef843e3ca21f4c3e907de464a9d6d35127595f161f591b0af8758d421957c1809e5d02bdfc38d2f55510609983c1288120e609983c128da07d441c57bd80920482ae7c4df01a2573abddc3d1080d5ee6048810286e31a641b857b78d4e5b54141828f24915ed668c8364af67019401457b1a8f60632bd7c03103c15eb62f588d8af5716d405f818c9acf0ebc6b357a9a612123abcdc4192f364f22570c5d10db213a42c7859109a2150c3cf4add95c2137456e53c989ba4f22bd3c34f2b395e9608a9374aa7f54fc42b57a389e61be2bd0c12b03295e7e1a1834f157d5e6ebb7979aaf3b1064bcdc5510b62141a653c34d0686329abccc62908555e5e3b3979587ba1e824a0c43b09ce2502a84c13b2a115e4e2749494af23205c3eb578f8d46123abc6d2df0942422abc5c5ed0dc11ede2b087b6af1313a469d5787869236c22e8c6d909d234c42e885d2af0b1cec3cf578391361ff2bc0c20506715dfe04a977d8c3e19eabbdc48512655de66d182e319995dde64582e118f55dc6bb880289adb0ebc1d58d6caeeb139c23657738ece5732bb8c1450406021406e8071888601c2bb7c88911255db636c973c9ae70ebc1d28d72aed7012cba057698c92092a39ec5f90c061cf4b9457678be617e433d5765848a095412656f38bf2104c2ff84152de55d8e3298de688d711ac234937f04995d86216842b2706011c311824caebf1bac3cf575dac6a10aa341d30b062511ce239868286cf025412541cd839a073c1b3575b809e5d0abacc28721055d5e104820b00da3ef2baac5610f6e52b4b5f5753816a09b2adcc5f12b715d4634c826a895707440ea82aa894f129c2bb84aaae9f09341228645263d526e234949a887f18ac0f74087887e021c23e56ad89d6123aa50c3d129410cae31696ac86530cac1948548ae9b0f1c6b6574b8e761e92ba4c52f0b4d5d1e31386290a355d162a8855b1d31542e04a950aae8718ac9c4552381b2548aba0c62f03dd5cfeb9f83bf078e35cab9fce5f0776369ab9ec4ed09a9534636c94d0ae771d9c3c655f1855a1dacb2b54d1919657c42d0848b0cd65342b9cc3cd26555cde1dd96a8ae6b0f4420046b58d6a181ab99c6d90ece1e7c696878cae630e7c167572f88761232af0c5ef2bc15376328847aa64b09441b244298ac610a297fcacf069236f297ed4dd0979458e97f91630a0a4bf27e9c3a5025e5aa49928fd2ae5b198c33693faae5747b4ad69254ae53104c27e8548a5674acc26f8baea60303240658028a56713742718bc8a4f74aec980827724f541e683c8505203149e6959828f04ea49e2959d2b30506493ab93c5ef0bea1a02a95c5332a553dc680a8f71043e4062b92c1d703a60ce2b91c53909fe0c3419c527184ea49c2b90d29b254a141489c571f8a0a4a9ab80d29b253a126c95054638a62518ab76c0932e025bb24a0c47f08f2188c219493389f216c444d488f9282250c014445d926a24cc0144081911e117203fc07f000202024acc13b2a29255e4ab89590051533627394cc8bab13ac2ea85310a6a134cb8ec5a30351) (q (ReplayFast.packedGroup 6 0x58ac70c69d091d637e2b7875ab1bb0ef436387630f3161262b7847e8013183cc2440058012001418a82fb0bca0802c41c63b0d1e0b34c4147bfa7424de49a985e30f7d636e0ff96850ca9636635e97c4b1af0f649ea58d589c655a2c69c80111121ffc2e1843701a2587426158d1ab560aac67458cfaa56541c08a8073274521de1a5811700ee21dac66d3610d32213c13558cb87560e947104d6783ae07541c14c2b983610646104c0989fe0c32603cd67181230ac1d18c0698130e841d48c088187116406156cf8b925b3a6b3c3a51acd5ea6bd485a69ae335c48b357af8506473a6b8d17f04f6409a6b4c61b2f5d302e6b88c0b076e35a2c64c13b026e0f72c63c5b90ba5631627c89070ff22262a17c5b9285d630ea3798552c621e7ac55d3c90aaa16b4c5548338cfe19f43998832ab5b630cad795ad2495630e8f2920d04ee474ac60c5650b76628a979c74b25e562fe1178223238d1a0e3b38682a5e71d1c9795305821e4c141e4830caa6f1b4ca9b58bd9eb21884b6253ad8a424eb43f84bfd83662ff2c5dc1b70bb562e6017860d08b21414212961f0cb15d7e2dc975eb16f1ccc19b58b5879a0b3ac59d33f28a6010c09358b18e4620e2ac0c4372b01346668c9324904b20940d758af824e058ac56c39b08014c960b8838b264962ae45885ceb1531ff4400889b1112148c261457f8b8610dc068857f29755d7ebaf94c2a83b170c443888b10de2014a0e54df87b2537c3d185470a72533ca6a58a780de0832bafc7670e5e5d7c9e88786b14b0ea41fe8fff30f9628e3c586f30eae19043f757c58eda0e643c643eb8c3e1bca1f4d7c507d60fa48d357f985d220ac40b9696ae8f0e24bfc47a58e5e1e929f6d7470a364fb42b194e8b1430ad415d82b922ea46bc93e90b490d31864434589f8c4610c2765c49b08aa108a2edc56d0bb521a6282825d10d21c3a386c50504ba21a43864e8d9d1a3b2ac4ece171bc61ebc70850af83ea42ba77ecefd03c1626e6b28d6331331ea46af54afa95e0f8aafdd899233e57ec85e5899b1320b1c16b9172b13342cc16090aeb12f0a74b5358958f522df29fed3fd1945624e8c9821522ed624694d9207042a48d2c47d88f007600fc8a9588fa22a00f4903588d8dfa0beac45c61b007607827b5c0331ed601ea411c0d50fc6208ac44c61103c1621e18a969ab10b085c0f0588383fe001412d47a782861e9cc40c5a5036161fe1d988e8a7eb0d049fa587d81a204cc0cc4fcb8db250847e5546b837e61a4a35549f89e2527ac3dc1c1285d5dbe9ca976f0979618606f84ed30c161e609b81652e1a03b4c3bc179035159760e1942e90ef21dc9ca45d589d6175297ec0d1075e065cb2e92fcb0eb04e40d980db035161ce3b394cf0f3d3b3624584d89d973a2c76587ad1d9d3a367668e8d0f523a22766c7ab0f5e3b32086c10d030561c62d585ad0b5e2ef2c37c1d103a6091249ac937126a0edc4924f6b9ed6077ac36c6e10f3d61ae057826c832705ac2ab85af032553fe2ab85af29fe54cac34c1bf2dd1619e6698cd5999a1ea466a577783761a1266fc24d048e019c10842e5aeee0b8c1728cdeafaf0f640be94df2656151c78c81b0ad374e843e3969b0bca0beab30c43f056207a2b01c7210e4637029fecca50f52327a779c1b5026e1cbc9fe48258ae6131e0b2816100ca010cb3042dd808a0b6e31281ee811f023c0f3c1b5080d023e1e99403073e023c0679867036a5c5426386c305b637041e98d65036a0b740fa8ca508120e6c0f342dd87a606d4b8a8409073661a465281e781223bcc12281e72fad0b6e39087a91b9a357c3b1879911ea23dc422882505b6580cc3582dcac070ad420483852c060d9216dc2db30d70944b748cf2898f023cc3384c6b0d335946e98cf904a20b7cb8d921a898f0f4ca0181b52e2a102426387a91b8235941cd8cf930d232941a381f505be487ac34d8690d723bcac34c6f10cda3bcea8d809106de0912263c38507a60e7c6e68d5f1de638443b1839b16fa33cc0b8825106ca211447a87990d8e037c6fe408f80d2619c0c781b5026e172cc348f0d080e10240d3821104aa17d437b86f1098e05840b28fbd011e52fe28084fb024d131e0da81370b9614b42638d0f091e52fa263c4c7297f1e14a5f586980d2619c0da81370422192c9fe9402b0cf06d4c32c3cf080d618e3808308b0c304dc68781a9020205e4a14565f82ee04cc1db819a866b16ecb1183350f0d585e016807aa2df183c45a842310ca2052842d16f21095586b0b965f028206c24a7c5530b66253cab097f6b0bf1a8413558158e621cb4303932d3029617636c9518818300d40c280c0b0b71284c2cc09d0189608602e82bf03fd59668f191fd044247128b7d16f2cb20a14143908eacb345bc83a82912cb145be1498295051241aa842d08522de40d414b9658a2df0a34c105085a3da410c145920ca017402c1639084a2d745bc87d850522d5551e7de9546af3f0f9cbcf930cb0af1ca419258558d42099aa97c5bf0b5a54bac29c5bb0ece1e1ac28c10d023d5106391834728811e9e39d87a68bab037c2ea81bb0b1e164c269984f8a8a06a2a0ec581033515fe2c3857f269a066a293c199032e149c29485850b0e130ca0e8798b09b1dcc3cf584b805a182c250984988b2108ac23c3730dc9611614e9742b087) (ReplayFast.packedGroup 6 0x1cbc9df89a316861c2438a8711073a5d7468d8d1d1eb224a493f8117153924a6495892927a1347633a86ed18f60f5c76a8ff9169610645a64b43a7aa0e7c39793bf0fe61b64679851f0de652045508d1b0cea34a466c838518f60b8c1a591a0934751bc1f389a3307e15cc63d957907ae2d0a4d1d8d713461c243f986d90a3e33cc54e8cfb24fe28f44c793d099f7045c5a249a38e5e4efc3f986d919e60f9c37994811a3619d437681c719b231ec17191988fe733cca8c949c8a3f147c4d18cf119ea516466c8cf3168a62d4b6585bb0ece17246838cf7131e467416783ff070a17242dd96cb0ece62d468385af284e1c4c38d93cf27ae4ffc26d85330a8e347467d8bf111a653fc3f98a9e9a3b155cb658bef134b16bc0b5951f28d9268e28f8cf319e2347467487af134626946a587670b761e2cbf898531a5a1e7cbfe83690739347667a8b450ece33cc68e856728d6553a68ec2cf073e5b2ca138bef02d634744849487153d3476b658bef0b5e1d9c3fe9351260e22acbff85330a96158c3cf95311a36173a28fccf30e5e5464361851f1fc65204a3e8aa90ade347c69f94131a56346c68e8d348a3f147c38b8d3eb2470d04c90487590ea221ac90c131323f241c9efd3df2889603e4458805301d00260198008b23b06fca8a5919a5160ad49175915803a009c0a39728b17360dc5aa5887a46608b490f57bb837e101a859c1bf2f753ffe1fe8fff26352d4e91090dd0596492a5a1c72f28265464494892b16a62d1c5a193d103ea0b8c5a6875326b64acc37692249a530f9c1eb8a669a3b16b48594d1b9a3634742718d28b0770704a55568582d6154cc1d5635a8ee2d12a65d6650e2e16ecb1a94caa8d713cca35557984161f6c39c93fe9a0f008c01381832ae1340e6838d02955755e4555561f8e124f62b09d62927521e22a9fd53f07f9571e0e295c6a92f16ccc1b5477822e33c29e1cd4b0f563532683cd070f5234226a2cd4b1a8a1ea46a6535382d6567299cc4f5292946861fe93c32ad146762dd87672c25466e2e886d90b22545a690c4df273d147e38b851e9a37346c27094969a37348426f8d1aa32f16b42e750b3a8ee4f227dac56b29113e8634a878699af1384ab4486d8a66522a434c05708b201ecae9865a904712747da46139b06368c3d787ad1b5254646d544258f9e01e2017d919005e1094309481b8f5a2b4a1cac04d07291f4e3a5865a8cb3188ca74425f81460b4c25a882304bd1096212802f04ee1f4c8cb4425805e09dcc8c9167084a00bc13b919b005e0a0c3538cd704de4d72309c27722cd1096212845308b200bc1418277204e21b47d0442590d200bc1418277323210948b393b5204d10960179919084a00ac01982130c2a0a0c13b826f22ce3e84ad1823d216646848b991910e9218dcb429352884b00bc1418277323209bc30985e50c6e459c8139173009608f4ad191911f4210948d0461384261854017828304ee6464137881b22ce409c859804b1f42568c8c891a10e9262e432c861321fd206e109881b005e4d4c8ce88c50fa2084c01782773232459c8b9823d1ede3e828cec2130c2a195a40dc615322a206a859d02701ca42ca436c0f3233121a601782770502464a3f3c03d10d110963a4861504761c2c3f3865a805f4604436802f32324594137842503d24e9c02780450c4a43f47cf9339231208ec8c3c14d15191096c8c916510da461c30a802f088e084c353826f233a335c02595a3231e4e1431291890e92196c45f886504ba43f421280951f3d097601e825c90db64648b287d384de5192318c107310d184e45f8865084900bec8c91650d4e09bc8ce8cd7009607a4137991922ca1a9c8ce8cd70096568c8c78613323a3e7c109802f06de18943189189230e11642128379118a587c32d4425806611642128503024e007c470402fb2324594c8e8f9f21fa00bc9c19186805f084c137991922ca1a9c8ce8cd7005e21b43e99181029a01fc22c918926bb18949c2402f805e09bcc8c91650d4e467466b804b2b46463c309825d08b24d748c4591db2324594353826f008a5a9c8c4860b233a45fc66b95a3231e6474109823d22e2460431b87490caa22f49d0982101ca42c2c8ec26f323701140f45919851209f48bf5917a33a335ac8ac8a30cad644e31b98dab223011caa65685ad0a1962b0fc74923014096b0f902504e2408ab0fc28704ea45929b4d61f0cb546768ce828f050645fa8ced18b04ea467266bd027205e09dc812437b81220dea28cd3690a31333e6678cd6a9b715bca6d55598ade1cccaac58fdb1fa4e52c87c39b2b9953b6a7685a51f1564361d5834127b95f2e2d98117074a0e2447444a5886e1214be584a4b217024407c53418ae64d02c84c2e31abd641e3d687ab1c1d64163d48de0aedf1214bb75903871a0b841fe4513822e144ac80c5bb26e21c5cb32878700a25532c7fc7170aca51f2c7ec88d11064f22c7dc5b32fed502e0de940b0a6a63da0c4c5b3022e0622c7cc67930911d76397875cb1ef06f4a0c55918b8216cc27c8171120e1d8cac858f58b76169a08ec56d0b72174c38b966526e20474a4d86f2b1e705f409b81b3035563c609b81b32e1d63be0e085dab19f1bcca408651319d63b62b9970cb1d716342a455838382560ac74c2512305639e996947cb1cb0a3c7f658e38122))))) (q (q (q (ReplayFast.packedGroup 6 0x10dc28f85b90ba2136c5a88b551a5e16d40e294b5116634fc9ca845f111a224c0398883110212925a8c62d0f562d3e49481490a3e16e427a85d0925318b42bb851f12522ac43d58ce916962ab2494d4470a3d175e316851f0bae52d44948b4d8aee33e2494c7ab038a33a22ebc9290c5a15dc28f856d169a10646a187ab0b72175a5a6c51f0c5a15dc5a681c30a2e33a25a6d42f0a3d24a631685770a3e24a46a18d3f0f5633a45a5c5b928a924a620c8929025234bca15851e925318b42bb85178f5637e20a7c1170b66156c49485170e961d140a7939d2fed24a643988790cba1e3ca49445f8b66157422f85128c5b18b44948cf6963f06eca554aaf8e2e59943798469269524a6a33851e8c5b33dc494862d17fd175e674851f0bae597409449298c5a24a4672851f07ce16e49c3949f16aa2ab455283d7272634fa316cfb50a3d13be2b5941f09de19cc9df85b70de6150c3164929925233a2552c5b3022e0eccc3f83f72d092a8e1d7968494ff0f6cba54887912e2234bce45778f22339428f85b90aee33a4a73907b284e0b3c1cf81c528aa52d444392ff1a95222e349978b0bc1221e5aa8bff1b7a34fc9ee8aac910b5864ad147418ece4c2c2dc94190d0a14cc9ff86ed2fb9174628f9495025217622bbc79119ca2abc2bb851f16aa515c5a5855b0b7217445a78d3930f64ce4a458b1f14ce2d44299812f27fe4f4c361839f19b203440cc98d3169a1d04bcd457799ea147c69c879119ca2abc445851f28ae16e4c3d9339291614cc9e9839f0aee2fd45518d1f069e5a122bbc51f0b72522c29993ff267213d4a2b87670aee0e141fb878d2eba4a3c374928d08a64a422bbc51f0b7261eca45853319b24f4c1cf93ff0d864ce42e88885110e15da445c51f0b720fcc1fc987b293e33d42e89339291615dc442888b0a664ffc3618cd9110f03445fd8a7f022e63f45fb45778a3e16e4a4f987b0ba24ce4a4595c50a664ffc3618885111615dc21b858502d605c42618bfb14fe2fcc443811728de1fb49fa8bf091172fd455194971a3d22165538bf9292e34d22bbc885086e15da442c88511164c1c402819717f629fc2d9943a8aef130c9e48577154a1fc49a8819717ed2a960c58d2b022e2a92557c51f0b72352c5ab8d1118022abca454d119a72147a557c51f0a6615842b693d31a822abc1cf8d09ad0a0fdca4b4ce599ca2d12316c477309218b4ab94d03acd233ee9dc95468103153c20c84dd086e0202672c9290a3e15ac1eb8ce519c619d467a4ce58a3e530c27a8d4c932b0d04a41499382d6239a4c8c0132fea5d52494c51f07ce4eec83d8a9d0251147e28f8cf919f62644a28892919e61eb467481bf285a147c4c98cf119d633b427198ce9323263c4c8899519f624a4996857317de33d24caccf30a3e2654a308ce8932b265434b869d091617d44948cfb0ae633cc0df8ce5026e63b4c3c95dd079e6474a16820b18f64ea408c86f51d4933964ca858f0ed61a5c3c68397125206fc34e85f519f61c442b9851f19ea101c3788d110e9e19d49828ce507c934060b595331fe60652672c13b1a1126563b58cfb0e2233cc494851f132a1eb467481bf1a021e0c1cb84071a0634449828ce507c934460df933f07c9342667083389a07172cc7685012ba134064948cf30f5a268c6744cfb8a3e557c6794ce5827615cc399945f2902514cc1c83390c421c447be8ed4903f04ec19c83c9103d338609d96a302c92fbe398865f0eb5046608c928f246208548fd4119823247a410e91c88233085c1149224812f151c98a809702324cea5a4c6f92aba1bda5a1c13130312aae7e68fb7042a3eb2494ccf3125233a428f946092530f9c49481290a3e264c6794a9d8b7613ecb32871726e21bcc7f184110c460144bfa853f0e621cb4c2886070fde3e824c9c98f1322557c54f8cf4925333cc54e855908120e5c1c2892919ea2aac4c9834519ce263c4c88b4518f62a7c0b8867528ee33846784993932633d2555c51f2abd264e4c78991168a2a7c0919477220524a66728cf312522fbc1f383cf132604a420349938a3e264a554c1b9080d264e99a955e925333cc4948993132b147c67c4993932a1ea467b83e7266a04a455489931a2205dca7587fd260e10241c28b510b5e51dc0c5499587ce147c2818129132626546a28d15155a2aac1c28cf90b560efcc5c4aab88060e7c4c98d1502ee04bcb5488fb0ffa19745558709282215bc69184e31a5d2aae2d5854d2fee2d524cac3e70a0604a44c9851f132a2aac20483e70a0604a42d583852aea048c67d816b0316440c47387f10e8e4d4468b499587ce140c0948993278226541c28123153a33ec5a4958d0e122d0a5a4c88d112a4d443fc953316b253ac5a44b43a2061bcc32886690cea31ec9d390fb19da33ac11784e3274526561f38503025210224c9c3970792100a494c3e70a3e340c4c989951b7a2a7c0948d0112520e5c2044a9f8b76159438b940e92532a7c6848f1307ce140c2d58129168e60dc3f9c3850811147e679851f0fe633a4b6582cf073e24a45a18385168a2fbc2d5983715392d0e3f9851f0a0624a4094840919d124a63f98ce9284e33943f98ce919e6147c67a892919b1268e0df840892535b2c5f78b450a9a269467684e328d633aa3f9ccf519e652743f986d90da233cc1f3851f0a06) (ReplayFast.packedGroup 6 0x21540e6836506c6121c24485eb05ea0c5c18f889f104e487c8e28063057209c417648f992fa27a2258c729086e16fc23087c910de23e42c484b10f31207e2b98733267e338440f94109a5f15cca9285473239345e69789450b66345a69dc4112cca28ca69ac1bf02ba5b34049895e9a5f16bc2d5888e9a571d9c39785ff0bf261b268fc17702e22492672cd1f144a1044b328a2309f224e40b88d2111062884a978ce52791348651284e12d0e288a68fca1d1f4e289a4bec905298625f427a8a2699cb1d7c3b186c32a2e28b24bec1c5277524164be890f270e348468f890512fa277448e8d2b1a5e339452d4d2f9a2e1d8c24281770b7e16c449987fd261e295c500873328be3e9ca408651146a1c240404d2b920a2902690c90512fa34ac69089e89a57247458f891e86f706cc1bd4d21836e4eea68fc90512fa259c481983b12d12786b328962920b24144f0835b1a3e15cc1f384fd08261eb44ba872f2d9e5e5a68fc90513c20e940bb87ad1a2a347c6728d1a9a3f23ec09593e913e934564ee84db09c228f4b6c8a3699cb104c27e85732d9e1cbc1f3835b2f2d27864be89051206277420889e12cca1eb448d89230a9a1cbc3b3982d1215278651e891e920b1eb44fa897d13ba10444f0891f1202599451e8d372a320e2448d89110d86242cab488ab116e220c42f891929224f2448295b5122d278609b93e892fb347c69085cb12fa04ac29081311a2a27845008bf919ca15bc5268a350b665f8428449e19a3e34844be81311a2a04ac3d689e1120e4c1c4569569147a297c69b8dbc93c3172c68d872f2e52159469b89fe92fb25f4b6489e099af1044b328a4e92fb277468f8d210aa625f41888bf90ade34541c4817111ce241c08b85b3323e1c243fa93070a120d2c3f688ad0de60544695867514ae335c51b4d2b930e260c22a95689a2b25143d68d15129525f66948931071205c4473991f0e120d041a594e512f934860a4856b17f233bc58f8d21149e34a64a38cf71b7934862b58bf9026236f268fcd1f06b6348469485c50b72341c3b38d1b2f96252a694cd291a2e5f2c4a24d29882259949ed9351115634a44478a4f147a4e7a694c177074a04bcbe588fb147a251a691c4df232d34864ee8d1f082225d43b396650b92258c1ad89251a0e241c2dc930712ce25844568d209a3f1eb468f89671f6a25a268fc1491a3e15ac6778d23154a52245274d23a912251a68fc7ad128a2a9468b4d1d89e6565a68dc4112cca294a68bc4112cca2932447c411002a009c011801d2cca223a68ac015004e008c00e845d07b64f52688c0771fc933de1a0991e99eb1c24b8c4cef88220054013811f2d7d300e3b68c0299cb1594399972899b351bca7099149807172c0be95709803539c5ffc7671a0d2fee12182dc880706e42014bf98e662fde2e581432e512fd62dd85148ff715543fd4bf3817203cc0728bed15a6020c04980911bda2fc48cc90bb1aca034416382bf1c0646f48bd86d704192fc62718df897db05ac2d7840708120e7c1c28bed12112d6634486170d564d94b404b5796ae0a1c13d924c96af41b4138905896ab1a642f44b51a072415413e90828d9f164cb78437d8eda0df2366c6cd0bc61b3a5a7d5870f190df61be878c969b4a443a392ba8d771aec3a28747252247f414390808d771aec5a6874b24060a1c8434b4da4320a1c84f46bba5761d2c94b46b58d761ad2164d91905920adc90f4ab1a0d240e4138905493535b244d449298d7a50d2449c92907a6224c6d38d391b55224e4948d5f037253d4a5a85d50b82224c1e793bb31ee34e42dc854b0bb2136c6de8da91b3236746c68d9102621ca427c843708321f0c44b865d10e256fcbce48939252224c55c8d39157524a64498ab3037224a420449a98aca532a494c929112606e41e583d3070a2d6c2ac8aad153a354c6ae8171022e4dd438489a91ac12ab66b289b78f52358a4d4d4e5153a048c6ae8c7f022e0d148814929879e3542449c9a90a0604dc0dc83cf112626dc1bd8573279a24a40b280892d4226fcc3c8c7f02320b6c553d7410de526fe0138126936f358c4db907b1abd26de1e987a91ac9224e1e989c71126009400989a90a0604dc0dc89b3824e4f324d4cd5d037204dc68783cf07a6172c2b389b3135223ba4d9c4112cca1cf2494c929037204dca1689b31aae13846ad49b389b604dc0dc942d0baa037c0d485a302f2134c29884132e1a26cc4dd84e3136d24a649485d51abd24a609b81b9285a24a46c58d9709ba363a494c4db317522ce7d7821f238d224e4e187a9137634e44df47058e0a0c2a440c2452b2a09321bdc13706f5100e1e58397080518b633a86f88baf0f64be345d18e2e1e2a2bbc7672fbd147e10b9290894b63ec28986192f59117e1ae968082a7147c3168b4d0f5633a45a5851f0b72054ca4f8d2282a718b42bb84a50f562d6428f862d0e7e15dc25293c302a61eac69d97931a86117c1a785d518062a8c66c44a58a3e16e422f81490ba2054c677851f09d233d222fc1530c5a15dc28f85b9094a2ac422f87ab0ba11296316873f0aee147c2b6965d0ba633a43d597892785117e28f8aa709d22ab20a9c57708be35342bb845f16b224a42eb862d0ab6147c27a94951a8616cc08b8513112a1e3c5a781531a72300a22fc62d0f5633a449481490bae)) (q (ReplayFast.packedGroup 6 0xd6c3afcd390ebd217e2da885e90e316d4b7b892114a2217e20c8508903f1af40a945178a2e291a3fdc7a70e4a24ec27a98ef292a245c51997cb1a72257a3d3c72500c627743d387fb0f5e27a225ec4dd090a10dc45588b71106217c9e484bd058e0ff23fdc35b0bfe008c2fc801d14b228e43fd855509c225244e2826d042216bc2e788ab1106291cb85881f27911e9e392806313ba1e9c4ee87250f5e28d44b384371482121426e887101a226f2438c96713ba603c25e47a794b225c451c817709c2291c24285ad25fa2712392c7a71302018c51580150bf217cc00e8725144a511c48a835110e2287434080990ca63442438d4572df51c960318a6300c61e9c4ee8a27145621c44ae8725143a10dc2ab87671442348c4559351110653e4a7d97eb13f11c96438898114565bb427989150e4a0d4451084df235521c64c08a2b0bf200744388a1d2dda13cc48a83511a6e28844fc820f1362137ca1e48718be617e42238681130228ac329801d1a6e27e4107964f13611e9e0318a2b13ba10443d38915288e28942ab8a272b6a28742708a63144216b4a9d8a210ece1044ada8a1d086e0d6c44194fb2e161b0cbc285ff004617e400e89b104da084440fc2d7058e0b4c90d47a78822289cada8a1d00c627743d3881f136227e451383b514560d240988723086e24e4510848509ba34e4512939f115620dc441832529f60b5c25e481f9a7228943fdcd3714c51e9e513806313ba257420895b5143a10dc515855f0b7e1e9c4fc87fb144a298c270873b0ece60b44d847fb825e157c27a94951272288c27c811713625cdc1dd87ff19fe4d4a3d3c95d025e05dc21b855f029216fc208872306920edca7c959d0f4e1ffc08a872510de289427c96bf14451e9e1a48723025e10dc2af85bf29f21ffc784886e8ebf16e45ff472bad7e5694b7e47258b9a071a2c8c3db0f4d15061ad84c18b9216e43b394231a0d121e2089495242e426a187c3db1f16050cc4042f5b05a26e2031c48713ea0bd4031897d06b6277400a8027004600742a0830f1202251426089430b22117409896cb1a3e249449a88fa8b23509c17a430f80c60bd42a09427061d150600a8027023e1502187c17113ba25f403182f51a2e005401381210b220c3c48d96cb12221cbc2e49915120615bc09983b72fa2245a187c97d00c60bd468b89dd002a009c090859106b60c3c08b96cb0e5e1724c8a92c50ade4d4451988ab2c290c3e03182f5002a009c090835b0c060c3c39291010e56102c8a2472b85ea06e42ff801500c6009c0908487120a1cfc1ad8023003a0e2c3d89135114220b4176826d01c644ac15c90a48e4b25f403182f51a2e005401381210b220d6c2ff80230e5609b44d589cd076a04c43928d0112aa0f4c0dc91068e4b0d7c392472b8bf200741084591923a293408b835b0b2228042ff80230bf200741368211137a0ed4392835f11d25b2c4b34725a22e0c548964591804e180c18785ff004617e400e826d042226f489a912b056a446a2a0c72f0b9210442b285150b221e84aa283d132291306270893b1a3a251a244ca4f1a3a28ca243c06312fa24142088487144a245449c8a27147a3474b328489143912c64558d228913288c08b92172a05121e24484870962224c4a844b195522552244c489090e53ac9a888ab12fa345c4de85590b9e28f44e04489890e018c48544878f2217e42ff86e706b6008c13689dd0d8e0ef400e848701c612c424484c121ee43641ff90f521c20d7c15a90e5064e4342260c0d112a912c62ff802304da17e400e821107ca43dc92182cb24e9122636385ff06b6008c13690bd2bfa467a243c6c7077a06e424383cf2375121e0dc86c706b6180c01385f9003a0c3c10889cd235e469418a917c88c35994093440b87fe0b3a18fcb5723ce475413a903c85eb24144ea40638ae625f448289dd0046007467281bf1a2e23e403181cd2f760bd46de96d117f225a44e080e31a190bd61cf81bf002a009c01185f9003a3e9c40f89fb08ba155427082f5025604dc4ab8317aa3e552217ac1bf082200549e69665137d07362b998391a5e36f2031c9dd120a25f467281bf080e23e44ee890512fa339403181cd1f4e27d449889d71de615542708955134a26aa0e6cd2b14bd018e03181cd1a763e9c66b41cd93ba24144be8ce51a2e23e44988063039a0c440df85f9003a335c20483851a5e083c39489dd0aaa10dc27082f5062e547caa543178822278217ac7630f220e7c1ad89dd0bfe008c2fc889304da1b9c36398dd11ea23dc422888906ca130406782b90596512a0e6c171111d018e03181711261018e47c839f12fa27744828ce51a2e018c3b181cd00e6140c00a8027024e153427c81bf13ba4f34a95812b1eb20bd432884b11a69073628181bf002a009c0e642f59a2a23ea031c50312fa27744828ce5037e00540138063039b049c0ae406393ba24144be8ce5062223e468b81bf004617e400e80910126083c031898314763bcc4af80e3136a034485740638a0607340df8651073e00540138063025626ca0e6c1bf002a009c7ac81272a55018e2708437062217e400e8091041e01cc2a684f9037e0d6c20580150ff61184438887310f21c7c32e94810e121024ac68463070a5d0408a803d08364f34b66854100c61d7c3c18d0680c7210c39587250b7e) (q (ReplayFast.packedGroup 6 0x506c9ec49358f56286a244c8b113d212244aa49318a8e53822b4c34f068624420dbc9550b960bd439f8137036e15a4498856d13361cf2498c56912aa06dcb8a88b105ea22dc512456992aa2ff40dbc9551162018c509856d036e40040318a1b05ea15a43d58a0a8ad3172c2b681b70e7e15a42c9965c916322c44aa492d8e4604c444b49278b76300a458c2f50e7e018c4ee841108261ebc4938a0b14c605f43b68c0307b253843d18a210b7614cc2a386c309be4c5c0d880eb116203bc23c492785ea1ea403184032d96286a490c1c529e9247e2a985b30ffa197467a97f685eb27c417a89199f6a27b248bc5c5082a13f42dc96de921705ac0cb490382a61e962dc98d8891316e460142f593d227c417a84890f4a240cc6b89f49207018c4ee8a1b1206283468e8a149207137cc5586c32a311e964ee89f105ea122403187a5142a347450684b10d8e26b23d2c9f105ea12244ee89030f5a1b1c3d249038f5a277420185cd0822289cb328d1d143a4f244418d208f4b100c4d8448980c6283c24498d7149112260318a0f13ba17fc2fc87910f5a288437389b90d8e06e41e58f9b237626e41e189fc85eb0bd452289f105ea34ac4ee896914be137c28e89c085eb27c403189dd1a3a28c424482f50f4a256cc1889750d8e25423d2c9dd00c627c468e8a3109121e944819831121628b428e89b0921760c43d689f4920734745078a0d0aaa348c45588832e1603444d647a59a3a240c9cb87a5301a28344d6839f13ee10dc2aa80d1282a61f2481cd1d122e15544818d231156220cb8580d11355240e48f8a4885eb3474481890b12321554c5582f5123f14744dc49199a3a60c448bca3b0a3a26d2485cd1d1215122668e8a3100c6277436189030912242e4b098ab12bd122668e8489145e155451889dd0bfe17e417a87910dcd0bd6524872f0ee60bd2244cd1d1462277420896651216220c4558d232ad21554244490b8d8634749e495cf136922c650e8a23279222c4ab44903941e2834258c5552792220c258452780c6274228ec0d10d8e0f1c28e852691ef151ca924873873e55222bec11727e9117627a85da833704bc0b5956e823f15f444b406380c6047c4f8414f838a52d208fc11f13ba066c22e814e90bf16bca1d45238b9221ca22ec5570f52251c52f96cb284e25a44e08dbd134a137c522414f8336047c03189dd08ba41ec48f894706b6104400a802719de16e42918121149e297c4a78969037a176434284db2ece28dc08b9109221611640a745238b721714600445d94ae066e08f885f0a46117448e835b13ba290447b8a5b0336259c48183bd1379240e0dc835b123a23dc52d87210ec612144a281710b7e005401389030242293408b8933220e23d4c6e8892920721e451a94bb1379066e22e852306b6047c42f891d11ee296c3b189450b6a27742428171025e0efc0cd48f7928a1724b6582cf284e1d9c4b3839f1402341c1a485bb2d0a293222ec85f023e0d6c4ee855708ba240cb8385c92d960b3ca138767073e341c2dd88f72d521ffc9a887ed1156348c4fe94ef147d23deb65855712c223dca038d22920705c42ab89191a4622ac9a896ef2d96509c481890b28da244247bc015004e008c00e96cb284e258ca77895690e75b2c5ff445d88ba16b449e445d93ba047c42f8015004e008c00e88730e461c8422e4873925a24042088873127656d449388f72d961d7a482c4df127923de4808351002a009c011801d1a3e24943d4883908bb252ca13845c90e713843d4894b2d962494469892c90bf047c4ee885f10e61d7c7d3893b0aae00540138023003a42cc22e87232d9600540138023003a11741ad8925126a23dc47cc0d1125923de09984370b7e597ca0e87ff2c3a59aa439c9dd023e217c4399706911f1ea451d4873a16621cc1e997ba90e73e9c4e689550b5e155ca7c935113ae22ac27085ce90bf148c4f4475f8f52252a392c7a9149115a62b483d323e915a69e388728a472d2c08f419b832227742df85ff0046007413680e3137a03440cd87fd1002226c44485231dea3be415d84c28a8307d416f921a8a2f49b492b828523bd04ae9339251050a476208fc88f0a2e1c9408f87af0ebe04ac2a094571f4e24722a0c541029215a442f9457149915a61a7991f0262515c50045418ae215a42b187af0ebe2804bed891d32422932095c5410f5e1d7ca2b88f70e76172448e812b0ac62934be58d3712cd04ae2af834f02e21044b948bf70256259cc8f83a52f4e293408a8bf491ef515c45bc7ab14b51d7ea2b89448a8313f420985712d9e1eac3d7945714b514560d984c1826e50b208fc88f0a2e1c94031811f0ff6251c27e84130ad2130428a891f2d9e1d7a28ad7cb0f5625a452f873b17ed13066de87ab14be150448f81311a51047e52785170e4a223c03180150ac610442dd8515004e047c3d58a5f06b613043fd488f80c617fc30185f90be64c4243cc56310bf104400a80270b76047c28a47a7afc2293228bc5170f4d1fee52e87af14ad145e03185170e4a1fec1ad8a3714ba13044a3855b123e33bc527885f14891fee03185170ff61c92439c1370e791fee52e875f8f56297a28bc72500c61e9c3fd851706b621c42e2875e90e325243d5894a8a2f21cc27a98ef292a5bdc28b887110f21eac49148798f56217c52948738b8a) (ReplayFast.packedGroup 6 0x13ec28097bc942b14b4ba44a13843200c40a696773109284631d96972faa1b2a507c273211d28365068a0f20a60a048354a0f852e0a0c9254a0da0ea495413f92a094175edcb6a827524c52806bdb929293fb27f4143828f04ea47724fec9fd208609c483049fd84ee0a2481949fb8bda17bc36f49f7a6325f124fac54f284927862298dea8d6b1ce439a86b487c30f74bc283e093bb077c45892e286ef0ddcb7342f98e6e0be24ebd07920dd273655889cd23c609d48e849cd850e09ec92449c9a04a35c24e2d5512a3107c6305863503e2536432b49c1980e302a4dfc03322dd23e601f88f8937b00b477f4523b16a148a040c5b1010126e60df990a8a27154c28949b58e76630a4d9c6151d95259e2808966911f09dc44749b1845e35a24d6c55331f52686245953684bb186412e499b8b7234c24c3d6f300c50dc6b7a80628163166c05842a185420dc2154c2a92a01260e05a978e930302d4c1e497daace018a4bad6d700c525c6031944c88d711acbb049698b9a4aca4b3c53b2e4525862d894b892b75f3cbf349518b7257322edc72f059e0f446a889a327fe0ffcc5e96f906221e6c6b08675277e1bb4a9887db18fe355c2ed8d5b1abe138408c93a7054a2fec081493784825a8a398c7310c8a3d6216ac2652c62099c00b82d5126b17d410843178b5e0c5a0cbcb83072e374c0b8839b070a0e7c4a88e11032e385c49b857312b6382c2a689351b82504499f895f8e125e9249ac5af1ba605c41c294f90ffa4c1c49a818c92b74cd49b88dc1022a255e0998d00926f2e0c5698a9d126d254683d94b515a624dea4b8e0a832f16bc2ab85cd073e374c0b89403126a06343f8930726a222b40cb85cf019e136c07f8bf3020124d649a8cf882f7500c1cb8dd30736054c49b8137011e06a40d7817b11260994128802f216245fc8c0918b2bfa1d1c3a587810dd246fa49bc3971ba60e6c0a9873f15a661946e08349155a09448c0826504ce208400780a90bde46b48c89389110d24d605f8df892472b4c08b8b82923b382c3d48e048eeb1dd4a884913a10a244a48bd12904f64062489c2b302a50a661f98298920b053403e4519a752146247cc61d2aa6077a45bc04d1c7e5804aa648b18c2e4c0a447c2b901463c52443c289051e408a43cc21f043a2aaa3f9c28f20711c3630c870c844b08943f99329046e08d47df47f3844a3edc90f82392465089611287f3043e08847f247f3844a3f341139290844b087411282231fa9147e3f9851f2cb2087411291ea8fe71fccc4382290462489a3f9d1c5238608dc8e5451f842a086c28f475f8c2e5a02392c39b2e361c941cd81ad02f60992392c39b11265c6cb1895fa8bff17fc92382c7219d17fe16082bf21f117ce2f982c1057e403a2f9d051058e40122adc55b05120a54825907705ae40222adc55b24524af416b90de8ab70a1c82782c1214115462a885690ab6054a2b4d1c323de0b5c860455b851e40c416090448aa347b48e682bf218d0f2e174937d03f90b561e582d522fa45e4162917285ab0b5415e82c123750b568ca82d5233d0f2e1e595fb0aa2156cb8d87f30736149a2adc55b22fa0aec8b8455b85820ad48c64551a2e6467c166917f2bf65ba4b8d4527a2ee464c16091b8890f4c5c2a393f088bb070422e42f58ae606d4a8241b781a20ebc0cb41938aa213e42df8437110d018e293806305ea27742b48487032624e44a298b5036e252c482851c8327156c243856913da149c3b6806305ea27742ff85f90be60e5cc5a81931482296c4d086bd321e1e242dd8709149a1b9c4de86f50d8e13ccbcd8a348327149c4ee82f500c615a424385f3316a064c26f8724832716bc2ab98b502d6173c45581b701a214740c9954114921494a9741b7b16a06da2f9ca251442155c24284df1a4622ac44185f301a226c22f9d4fd0325156e243856913da149c03182f513ba156c49c98b50ebe25122adc55b14822884c5a87248ab709bcb19816b082200542f980bf0ab63e9cada84f310f256640f6888f09be348c81f88ad260e5eac1429070911f0054013812104de58cc5128a4d123a0e5c3d3c1172036406414290128ab7156c26f84dd1469156e05f826f2c6605ac20889d5316a156c2dd9609111e22c452687a711c640b408b81bf123922c605f887f0f52294a447c88f1469156e1cb80bf0b6a12143b6878d0d4e12a443e88ad0ab628d42ab8d228ab7156c69189e8890f15a44f6852713ba16e4a2b87a502a658cca2a84f51272288450e80bf09ba121a2b4c9dd05ea018c29389ed116222dc2dc945709ea61eca4a85690f5637e451d892314a604bc1a78ffa8ad322c44f684f5318e14cc2dc987b13ba0bd40318527116e1db448b946f27a615a41b683752b9a054cb19838d251241f413a925e916f1db448b816928ae24f449d843709ba13d4c6385330f56252c47c954291630bd445887af116d22c64f6852700c60bd4a3787af128a28044de8d6d02d61c8c987834310721ff49a889870cba215cc8189a107321af4bb987890b7629043848a4d2c9a5e749898a34891314cc9ff41b78f522722031c06312aa22c42448a13036e282c0de942b142906de0db8063091222c450982f512aa24d449b891329ce282c1a785cb082a13f42dc8cef0ece3e2c50885a713ee16cc08b816929de520c3f58709260e)))) (q (q (ReplayFast.packedGroup 6 0x3cc43ac87491c11029627d803b26fe3c3a03ecf3100763c3c27d937f1da601f479f803b1e1e0d5c780814d0a5a14ec0b1853703ae3cea03eced300763c3c1ab8f01029a14b429d81631e5608d40528edf024a08fc76f807d00763c3c9bd8999054e3cec7a084a1152504967908059005a3cac11a807d029a01e43e581250c623cba092c4ff0a0214e429d830d303e0c2a052c03b1e1e189403e804b054a4e2203ec03b1e1e13ec28097e31e66140427f859d0b3e01f41c0830b06220dfc1e483271e42029476f8f2b1e620fd4780818516e502967958f3107ea087401d8f0f03a255547a0828d014a2fec5178f3f1dee18dc15f83ca814b00ec787804b1e563cc41fa84fb0a023b4c05281251e02053456140a589f6140429d852d315d01f627f8501061a029403e8edf00763c3c29c853b06720d4c7698045047a598203ecf2f1e6600ec78785390a76012c0e48f31067201f411f82da80fb3cac1fa807c814b0fbc76f803b1e1e5554052407d9da63cac01d8f0f2aaa3d04146859d0b1a3cfc03e842d1baa37a4c878cea885b13ec29b852d26fe11f20e4cf2b1e6600ec78795551e820a3402581d117f628bc79f8ef71e620fd411b81c9047a3c8431b82bf062a0f2a0e4cf2b1e7e08dc01d8f0f2e8207221f7c4ff0a020c34797803b1e1e02e41a98ed3008a598411e8f211e620c5479987c10f723c021a9c0731e6600ec787853b0a5a3cc41a9835789f61404bf143539e02058c17bc185029a29aa15ec63730410a46308821b0c6e195a12ac2c107dd077631f825480fb13ec03e41db88b226fa0ecc7a9173501265bf81171c0d00ee798800583b2001479081d300763ccc79583f5050a08a4024864503b62034404883f10520b9c0ee8ef7058e3d0c15e825589fe13f430f955a83bb19147998f2b07ea13ec12a93b1062209041a98ed3029205347808f0514360aac09441db9e5608a401d8f33050a076c0ee82910c2e3d02024cf2b00763ccc14281d900920af6156815280930124782429189f600fc01b8f3b1c7e3b7a100c0471c7901260248ed31e5600ec799828503b203c4155815280933cfc795822900763ccc14281d909f601cc1268c7b00920aac22c8e3f1e7502962ce858d0f1901f622384592a5a3cea024c0310452076c40787d1000a3c84af78f6f1e8649f477b403b800a3c8427d85390a5a012478080a51da600ec795822904023cfc03e8f450eb21d247048117170101f67828f2b03b2029476987811e820a24078878100f9080627d8241193a045c599403b814a3b4c0248f010076001479084ff09f63cac1148201048211bc78f8c9d1e760c4430e850503c23d144068621107e0bdc38e420180923cac1148f0100763cfcc44880d107e3cac79f874b07f60d620e4cf3f0a7214b47a287590e92328a052c0491e0213ec29d852d00e608bc0a68163151a2b2c0528f45311614144078f3b0fa201fc2239760814b0124780814d045e00ec0028f210f023d04bf2880f06f21f440e48edf014a3bfc77b40a59e82074c27e850100d20294014804d1e7626cc0748f3c83af11f422c8ac483931e047a081d901720a5403ec2af02a5012627d8501000e049c028807d0f0201247a2407d9e763b7c0ec8f41052a12841578cec809313ec09181490a02049c0218ed3045e014479d861d000e3b7c01b81e1101a20fc46f874706ae5a541888a30800f0124a5f4005842e13ec15e880f0fa2001430e86170c36184479d8f411e8a3cfc71f846f1dbe3b4c01b805900f601e4223814d0a223c02002c217057a203c3e8807d1e7600fc0028edf000e0c5479781d7040228bc7698059039108060028edf040203c47824201857a01f479d803f1dee01740028edf101e1f44769821709f6140450980791e020524bde4007800a3b7c15e807d1e7600fc40787d1100e1f1c9d08217000e3b4c02c81fb04023bdc15f8f2a84033b4c79d81c981d201ec22a8f3c800f3cac0e481fd03f61794003805d05f63bdc79781d7145d072615f80e51ded001610b8201057a201c9d087c7101e01f479d803f085a072400282910f823c040c283f710951f0602194be8f7306145b740059e66001478242f78e7e0d5a002c40d07fe0564780890503e614e429d83391e5e0c54002810705ee1f041ad805d0f723bda482c4ff0a0249120acc4fb0a02010c0ac442d857a01f479d803f101e1f4410b84fb1da6016450980791e020524091407d80fa3b7c01b8217085a011c0288ed31e020164509442d9022228c40787d109f6241479f86370cae111c216490589f611bcc4f8ed3088e016403d407d9022228c40787d1042e13ec0268a2b1e7e11bcc4f8ed3088e00c402c807d120a052450d8f00945713ec02686370cae195422387492a4e3d1215ec2bd042e13ec5194201842e13ec1008815101228ac519c61d0c2e186c79d8f411e8a38fc76f927705221e047994a2b8402205440482bdb10a00ac018803b1da63c045158f0484033cdc18c821709f60af43e388071466523c1008f3f0bba621401f80311e7611bc7694a33842e13ec0008059310a6224769861d1e7e11bc79d4a31b03a3cba15ecf370632085c51882bd03f928c679b8319042e17945188f2f05f6001c0fd82bd857a3caa518c5390a7607cc19d981c945f010427e8501014a5eca515c4fb0a0205660ac81209437) (q (ReplayFast.packedGroup 6 0xee46a183610541001e3c280070fe50a869f68e3f0f2e0a846729639169a44fc95d832d2561339695f9143256a1d1c196c5051c110a8671f86f3054250446728db9250e44d42829284854315bc0f58fd92456019c020968283af34ac3be87810f0a0ffc1cb839b1a5e34d41df81d7139a08a410b822f04620a846a1836104f640dc8258f7720e63b8c30f8f1f0c8a1e5c19690772c721ba469f4d43a4363f04929803b0f2e187c78f864524ae58e437494511a7f5044298883285433b9413d8f2c83af4d841508a151a7e350410b81d7319a172c29f8f610eae34ea0ebcf230a22075c3cb8f5a9a833d2c7a498cc9a7f08a41438ee91dce633269ac31f1a6a08a4143907e9a6b3d547ab98cc9a5f1d8c1ff8385166605c40dc8be5077e0c7c127836510921fdcbd58c9a9a570e5c1cd8d35077e18846958d2f045234fc5a587972c624af269fc29504fa414c3cb963120ed34ae1cb8d350c420ef46958c7f045e03c47eb827d0f2e3f04b178fd89a771d1c6134d3587fe0e6c6838d35180606fc07893f91a760a241148ff5230e458269dcfd1227608bc8c34d3596420a549554c03980641b2698c7a9184d34be0dc8be49a5708a463f4d1fa55609f492646219a3e1884690c2892eb1291e007962a8fe71df41cd8a468613478c8ff83090fe534563be8d149a3f1884949829520d134561cb839b319a291c4e64ced8f0a1df4c664813803e1c0e00880cc8cfb197c9964621adca58bc68a4309a3c648048ff82772c5e47420b3c13f19ea0e5cc31881306121c0c67293710ad62dbc5b88a6b16f62df409881670cf90c261cb813f07360c249ab8cf507fe2dbc5a28b7117020ee431096472515338622c8b7496430a1c14792148cfb06e4591442d82ee5ed4a7c413f873610b467a813f07722d143b1838503722c8c0bb94f90ffa21141b2825116b512bea728b7e82cf15342d584f907721ca43b185c102ee53e447d87fd0ffe136c44d886f090610d4257816716f118861a48a6b20f6625209fc13f16dd10b61cb8b70827f0e5c5b883ff085a33b43c0877b0f060ccc67a839707360e143b18ce1275234445908d070c4219f46958f57255609f414a8b81249a41b4c5b9361015204fc0a196108cfb4ea421691e71e3a485413b8d2126c2169c0b483651092200c5c098b72f42347a310c73f0f521d2c33e8621242519f669592a90c431884322867d0d02507c5be4d2b84522cca590c3bf1a3e2c845c04d1fb16e050c5914d15a8ba1e5c900828925b534461cd815299c30ccc6888b81164234540a987a90e96338468f92ab249a4aa413e823f23cd33866708cd50b8a2d9a68fcd1f271a34a6690921504e249ca690c2772bc5347e93889fd047e425268bc00f2612568c4fe4cd5a6c2099c13295e101663352590c3bd164206f43d48b669a2b4a2c96a8153051e09dc83f8f0724c13446c5b87330a6a1d6c686c67516fd341e94592d5051247e2590c3bd077e2c82676c3ff19da2e0467a87a9038a2df267fc23f26f533d62058b8299db5144c5b4ceb8832138ca814ce5a82253dc3ab470389fa1c0a184c309060e17f400f826a99c34d84132971b04ce58c405995e11df6335627d85a6985b5b8c9244c0ba26644a41449110981344dc8a882772259301e8878781221925865678df51bfe37a47038049090a2582601d097051240f2600cc0122da09c4143918b053e40ba600c02f053e221a5ffc72f31bd1226244941897f304bc2ac831681c303849974bf7af822fec3794bf58bee3b625f9ccd3059e33525cdc1bf01120572412c1b5026e2094a344b5789ce1b820b3c4d109a61b0c06781670f311c0e18498630e06520251fd3d1147d2d2e4fe91ed24aa09ec83a4ab1939a58a45004a5d99f60ce2529d7b107f929465c083891ba1293ec658c370742310a0c0c2691302099c0c085a6949b62d41334a49939a054a4e0cc07138229241da83c11875292670c8c2c85072d44141829523a1291e98488e094830f5c5a24a3f8ade1cbc9934a3daa1e1bca3dbd6fd26621eda51dd333272928e630a803908450c6618c8315250528d63a58868946717b479346239d3a106476044658e221c1a218c62308ca152433d8565086128ae5158da294631e243c6874f145f1d44c754a2b9b061ebc6d4436f8ade11e2153c62b054e0dba129c2770572094c4474a1bb01a36f2509d5892b3215342a98b12876f0d2419b8dba863b0c741db8c14937f1dbc3b893cf2be90ede1db83bb1aa124165f7860691bf003ca69483f8aca20fc38c875290975984c68453ba5864a0415d82c70a7520fe311862127cd203631587588f97017431b82bf31b51f06a14815e8f731d6c7ac856b038d1d661558749ab56054a240c62b090118c615695ad02a5167684281528a77438cc35925a8a6f3f3c113929e8a23140460444fd8ae65042237ca97167a332ca4b8be8885b14e429d833687eb0ea41d68daa814b0b0405243ef858e0baa092c2c102490f2e30a83578d12128435643539e2e08a47b141d78a7214ec0eb41fd802e1b920ebc831066e0dacb1841c9848e147c63d404789f614dc2968e3d2f32011c23f41598346071a092c21d062a029631d81fc80fb00ec787807d17f600ec78784ff09f614e429680a51e8a18bc3ad871c814b029479d807d1e0a056478085050e123cfc27d85390a5a) (ReplayFast.packedGroup 6 0x37040e287a91b7500ee003840b07fe0e5c1cd8385007604fc03b8dd30f5207146e64077870a0e5c205800707360ffc01d813f00ee2d6c6b2989928ca41ec0de8ab3180a253c3958d5c80ef0e141cb840b000e01dc1cd83ff007604fca32825d037e07140dc829519ea38545698e11185256d45fc8bf11bd90a56c4a876302e24c9442487f72f561ea46f9425d88160ef4310413f9ac6385c5c08dd1077a09443b1817106ca212440181bf03722b44b9b8c26807704fc67f833326be00ea09fc7330de61d6c9af8535316d01de1cd800728ca102c1ff8397070a4ea49bd97d3274e58a40f493b52d5e1bcc2f88011008a0c3409f825d02e20b4403b85350276050caf38519052a385c5688e09184e0efca4b4077ac524ed41688171286e07a402293a926f61bccbe99465070a0cdc299851902c611f414a8ca315a238246f5811700ee3e647c783611f250a5614a8c9d06a22b2a168ca0b15610a561688a8d158a194c93d82950a0a49e484e42d1822e239c14ac747181109769d385f103d2004418680452d5e58a4be98c951ba2097419b85330a32058c6e58ac1022e0d44604425d992a07a402297d326f651941c285350276050caf385191582305c6e28dcb06a205ac03b85b3022e2672118c32d1b9900ee39994510675001e1cd8153052a00ec1e1823104ba001c20583ff072e0e6c1f38f071a521e041688d6129ca0714c4d42d19a52084c07880e7049a3e0429c82d10e8e0d5441e88091362475415c90c4852b00ec1e182310172102c1cb83850622059c14a8dd3037205c461494f90ffa4c1c0c685af038a384214ac31102ce00ec1e1823104ba0ffc1c28379052a06fc0e281b901e23ec418f8e0f184e2b44acd814d1a010c7e1a487a915990a5601d83c3046202e41c2831102ce0a543b1817104e20d9442487f7030e04540c685b30b525eac1ff839707363c1c694878127da37c2118c231050e0c7a1bcc2950ec60f0c01d800707fe0e5c1cd83851e0e34a43c094e52b4206e42168c24863f0f0c1ff839707360c7c7778c031de233b214ac31102ce0f0c12e8397070a0a546e881bf03722b0454e8c17292e372a14ac349158241ec3d48dcc80770f0c1cb83ff04ba00ec3c082950a221e1400382131eae479c18f87f327da38fc1bc45398d261ba43e245118a5a14e42888f5f1e8e3cac7aa87570e8e59021bcd2ad22764a9c30d8747311614143aa870e856f11543f3429580760e5c1cd882080770ffc01d92ab056e09f42058397073658c4b8d8955257a0b6486f403b856e09f44bd83ff052a41b4205839706f241dc3cb8dd3037200ec614497b856e09f41ff91e712f633d43cb837923dd25ee15b903507fe479c13e840b017e0de48f787971bf10de61cb839b2c6109f65a5827d052a5eba13ed03504fa414a184c3791aa60ee46a842b787fe0adc18483c388160e5c4aa840b072e0f0c6e98621877606e461443c3877a0f1c1624379877a0f0c6d743099a3e479a162c1b9182d0ade1cb839b1e0d09761cb839b02a60adc8f182c5056e478c7a58f490736054c0038213072e1e143c0877d1a2a4a5cc669137139a622c07a93ed101e4a3c71f8379251a097422a80f11f990b1694996e5052a512413242b78c420e6c0a9839712f60b1415b82c3169a0c247838916969b20844e680e721a918861cd815307fe3da46838f670f0a188248bd6e5122d2c866e98dc1037256c24bdc40b072e2552184cd21061125566a98d65077e419a48bd1d104ee47fa310c3ff072e0e6c8fc8d07251609c43be98cd24c106d63b18177077e577ca754007836a001c1cb8c94836b06fc1cb83ff000e25ec4aa81b516e20e6c6738ac1122e3d2c9458f490c421e143c0877d1a823454558913727da045c6e5491795822dc4673834506a208bc6d78dd1266a048c6e5811722763e443cb91432c6203c448b4955800e0e5c5b8897b070a06fc0e281b91582373460b816b12aa372c54e832d8f5237420dacb7123ce478c0da8ac1068a0d446d78dd1266a048c1968dca836b06d460b83c71aa525ee003840b072e374a4aac559025e045c42f87f50fda054411a94748c87190c34041d781ea1bd2003c1bf000d00ee1dd8d64800f001c2058ad3000e102c67a839b19f206e46148171070a37e4bd587f126a25cdc6b2400787fe001c0eb91e7077e00ea29fd32d290100ee0df81b915022c8c01d8c2102460cb608b911283af0e140eb8b3312f625e40df81c503722a3464f8be50f520efc6518ca1292e2a7c64e41d787360ffc003815303ae0efc8fc82351f6203c4118c3ff1e3a3c6c1cb839b207a0c7c6768b2083af0e1401d81b90ec617045918c2102e206fc0e284f90b662a04611885f0fe21fd49838855112222b428995690922307201dc1b912aa30944a98a9f038a309c3d48c22800f0e6c0a9876307fe34ac3c2878103ae001c0dc8be5077e00ec1388f55255a3d5c3f993ed2276327471f971e80772ccc0b88397118202e43c0878507fe0e141b2803b1e7221243f987f727da06342d98c9c800f34ac1cb81d71182001c1148271045603c47e140079a56075c3c0878507fe08c494b8f4b2516001c1df913727da38fc9468505054306e461042318f020ffc10b822f04620a8429785cb0a7e3d5c7b08757077e34ea150c7810f0a0ffc1cb8007054203c47e842a19182))) (q (ReplayFast.packedGroup 6 0x9d46ae811527da40a2162c94f0f52357ca5a8d5c8463023c00381a504ba358a0d2c39707362084003839707360502047c04302ce001c1cb839b04a2023c0d282f504620b1412e878502810bd6003808f02ce09440a483970736546454e9631024645fc01790fd05be462c08b80490f02539464e42c582ce09440478007008606943b385c9072e0e6c118825d104233543c3425d805e46048c587470f02463a118ce0f184e2fb405f8df6834b1d9c2e48149000e0e5c1cd85b9296a4eeca0c85d90912048c29687412c7646248c090fd0e965912047c007072e0e6c047817b904205061848f0701c30384443916d050e40ba070d1672fb2409a047c167008605041288007230a03848bf82df02f65cdc047819682f7010c0038c2917ca50ac611802f23161ea43c094e5184d05061dd83bd185103860b38043073e309470a9737011f1d8c68c4043800e0e5c1cd8043011e16e4c7b85610d0a176429a84db046250ac2ea802f12c1023e0b382c502e20e14b65808f034a224c1cf80e11c2e1d8c99288490fee5eac6fb40e182ce0b1400396cb0086023c0d28141112609441e7839f072e0e6cb01817b0ec60bd499287a904ba21141a488f52492637411882652c6237f42a280e085eb580c3b1932504ba211c42281310692502447a95d8858b001cb65808f17062e04c4a942b16fd06960038406828329ac5698ab315a21d8c1de93250e42211447a87a931ba2b34567899b1591023e0038397073606940478725080e0f3c118830911760504440408f834a010c54e8123000e101c449816704a2001c0178f9f230245fc8c590fd046a1e040a6808e8543037cb9e41a5800e0e5c1cd81a50e4a019c20383cf126a099a0f3cd5d16b6045c55941a582ce001c2e583970736101c196889304a201f40f39451034a1e0c3bd87812ae245fc2e58d1713fa0104a5886011801079e003839b065a079c0208d0f0199079e00389c8811f2b3ca728a8c8087059c0038397073604dc04781e711260944118936705ea010c09b82a1024e61dc17a81e711260f3c150832d06f65a841628dbd0a823282162c2f500ca4d9c0218127004e0094a5f8573026e172c5f784c130c2039422285490e5a2a6c13ec9fd04f90a86b3287172caa1bca047c13720f65b2c0b3800702f60a8444981af011e358a150c2a130ca0972150c3bd054105eeb6580071c2205ec70b42a18ec61ca415089ef170227c499288451c2623d4c6e98611c010a863b187a928062df44f289e9264a211447a98dd30c237f212ecdbb1b821ea46df423184ca5c6c05981a882cf0e5c1cd800702ce305c1188dcd2d96374c4e889cf04ba2b0409b87a91ba220949b382f511260f3c196804305aa27246e78a9f024e05e407281a884bb0e5c6e38397000e059c60b82311b9a15640a496cb1ba62dc41c280bf0f52374454e8dcb0246045c675818720223714983856f1b9e22b427993bd0ce6348c71f88ff1b9108c6a158dce82cf0e5c5b8816b070a08c40b387fd260e5eac6e34231872e0e140038b71046202fc6e342319b5e509c6e982311b9609746e685b928aa373a12ec16b0b66063498388ad1b5e1ea46e88dcf27823714c6a8dc68463509c6e994b5266a08c20b3c16b2a96521cb988dd2800f06fc01d839706aa001c1dc83c50589001e1868355066e048c1cd83e7025200ec1888167000e0ffc1cb838504ba452c18f81171b961d8c21682a084bb0c3419b812300760c440b3839b072e001c9ab83ff0692097418c814d022e38241968fbb062a3f72196c0452d4e568c3794319a28e0c54890425d80760c341a4834507360ffc003839706220cdc09183e70252059ca328cff063205348ae915f0066183c22c865b117e231443287d108463dbc05f90ab04ba5c6c89843198736001c1968cff00760c341a483ff072e0c449ab833702460c641f3812902ce3e6408b8e090de61e049c6830924e23dea18cd28b22760c640a69223065a3f42186c35507360f9c19b81290076001ca3283ff072e0e14560876307720de41db831f062a0c3491192a719fe0cb49548fd10e96116456894db15890c3601d837907fe001c1cd83e7066e04a41aa839715820ee41c2876315960edc18f8315024651941b08275061a09743a3850515a2490467f86f2876f10b40dc8a8086c300ec1888167066e0d541cb8ac1077205c43b1839b07ce04a400383ff070a1e049c683610fe2210c1b2827504ee425a1b0cac102e20d821bcc03b0622059c19b8355072e2b041dc81710ec60e6c1f38129070a0d8c42487f706c35eac5634355866e00ec1888167072e102c1c28ad31c162c840dc949718510cde01d831102ce0e6c003946508160ffc1cb96650e5601dc2a585670ac60cdc70b8e1115a637b46e98723069216f409881b9164230a47b292d329f22fe43ff844910dd0cde1cd800700760e5c20583ff070a01dc2b385350a665194395966504620c449ab81530ec60ee419b8acd1c1e0edc18f842d0372308a19bc7a9027d01de2dd946500ed0cce2dd851a865b011411e81e8863f4a2c13b82752c850c369568275255a426413b955525f10c26133826505a317bc9c742959416280212ed13b203a09dcaaa916080ef22149f3403b8736001ca32840b072e0e140a9803b02ce370403b8dbf2cca36e418481bf03722afca4b8c1480ef) (q (ReplayFast.packedGroup 6 0x96410987890c5e1b3c2cb826f03a206e40e2942707ce01f426d80ef09e613b49c18063027e1bc411f86630cea259c3f785a70b76048caf08ff704da026c13e82f11056209c41488170bce22a418e80a5006a030406281e70bfe14ec25081071fce5a6c91a40a5866e029419482bf21590cde89291230796449a194c0a503f601647ce431d824617cc0f39003202a5a5c810430d806a0304b8480c484fb048c13e830921b6487c89b9289252a0b5c0c28b5a8613048c1849119214644f48a0914305ae4eca184c03503ce0adc0a68fcf05ef06141c942b795022b4c564851d159909f683490091eee40648259077029a0b5c5568acc827f1a7c37697690dcd01f607e96890de901de0e8825d03720714188803b284e0f9ca3296132b6a33f4184830d0d725554ba1975b001e004400a804503060c7407e827d2d760cb403e812909f616ec03b8333299e14cc29a935f0dee33fc19c407d83a20f9c188803b2c2633f4184830d0d725d0c00a832d2d760114bad955508025194a13807d0b1a163c2dd877f2cc6539454d85750e6e1c1c1948327099e0adcad382f7027e09fc83489d70e8e382209fd2890e8e04fa17bd24b24923f0489482f720a50ade19b82b705160d5215bd05520ba41947ba9017056e416a19bc27504e641f480d909321163de484482b78e8e0ada196c5a12cc61fba03ec30928ca0c7c03e827504e641f480d908b1ef20cb4844407d80fa533c37b8cff06aa0a2c82a906320923dd419b901686ab49b47e2925f225e487419bc14d05822aca18fc337063e492c9248fc105ee44a219bd06920e23ddc80c906f065b053422a8ac4863f09fc9448fcf22724a6c94e814d093a2b1a18ec6b30d720c4412e803b08020f9c27686ef091e092c1988327040a2a6c3f784ff0e0e1dfc38985a702520c6618c8f531dca09fc796431986323cd41458ee0863309d41398eec861b584c0e88789271a568c9af862f002a0c0c09485bb00ee1e3429985352f021fba181ca0d06060c3413a8a0e861b0c0c935828b20c10c0e146828f04ee415a16fc39b05a3010c0a942c5857e48720bdc17b1705050609197f50281097612e8043081109f6b5c93892e86189413e86f10df203b41258203040a038c16886e684fb58a49bd93a70de2586c2f685ef0dcd0976b748152846313ecc7a41e984fa054a0e6c6050e6e00a41818706832b1e043be8194834b3c1c132971b01fe03e400b800f09e602620cbc4ed09a5004e0098025024d06563838a9a82cf245c11841418fde0cd2047c57317de4cb4c0a94808087059c0ae8171011e05043b18043070a065454081970fe2210cbdd839f264a30120cbd7ab1839065600381972856059c0ae817102821d8c1c283bf032a06943f897ab1be5069642181e8832b059c0ae8171011e05041c285af032a5eac0c681a5158d06562d783bf02e21d8c2e087f1260e4d4442188f1115a065448593250a42149429480cf0b9e21543cc84db090612cc0e641a58282059c0ae87a9077e065c0b88763000e0e5c1cd80bf13b2276c6fb81a5153e37c20d2c0bf0172097407f97b92e36069212ec54d09f216bc2e084db09da173c47d8def115614a49a888f110aa1e6425b890a839b1b0c26a8d5a832f059c0ae808f0282010c003839b159e41ec0cb87fd260e21140e641e9a64a357a0e6c1710ec60e147068c250b5e0efca99818d06ca045405c824f2a3606960f489c8832f0e140038167008605040ae808f159e41ec0b88e0d184a0efca7c87a91b7a065470985210e664cd499f948112be381a0aec1a50282059c0218b23077e05dc3b18007072e0e145ad825106ca2124422880311ea0574188917f077e05dc16f8b7f166650ac5be890914d607340bdc7a9170105765ad8b23077e1d8c3c883e516de1ca4b2f8799058e49320a0c167000e0e5c1cd8197284e05045ad825102f6057412e82c517021e04257417ba84e5c6c52688212c623c1c13283090bea005c108817a82bb2d6c5b7830d166505060cb876702ce001c1cb839b07ce023c0a0873f2a2e58c40ae85db15650576128917f23020b7c1ac87b1114e21020a0c04302ce001c1cb839b0282309c0ae8c048283059c0478007072e0e6c0a0907b09122b44559963104a209720a0c08f02ce001c1cb839b06320504568815d15650c66a138167000e0e5c1cd8dbf1aa20576128815c861b55e42a0417b8ab615420a0c13302ce05c4167839f000e0e5c1cd838529f21ff498381411c1e58dc0aec17b04b905062d78d01031a045405c815d028220844e480452e85065e02180071852065c20341418282645a153d73f187d08c661691e283d307a4be98b9a821b50143ab408f854e08c404781490086001c1cb839b021a048c6ae811721fe0c3418490fa861b0a1c144901111824432086d36109f616ecb32937128ca237c086975130be3c0c2d342a7800e08c4047814907360c344e4991728ca0a9cb3281e721fa43fc13a9010861b001c0178231011e052454e8123061a079c886430d829208c454e81230172001c9dd80430f02555471f830d022e45ac87f827121f90c366108bed1c090bd602080cc858b00bc8c54231811e05240218167000e08c46028d6305ea58b4a1382c51ac90bd62af808f00863014003824f005e059c1c291ad0f0a1e041628d65284e0c748c8949726a6) (ReplayFast.packedGroup 6 0x9cc1e185691f56088c647440b888a474c28b921d21ae0b5c2054445888a483c1e18faf059a62fc647444584e22d4c910840b842e323a203c40723ee497c1389288880f101c924828523a1101e13c827323c5075e188825d007600d4acf83b9079e06d41e585bb284e1e243c6871b0ed6075c30383bd0e91072631f864903910ffe37a863f0df10ef607a98090c7e1bd20ebc5fb02a61b9c0eb9084877313b4188825d007633f40da85bb006a0ef43c4878d0e360f3c1968153077256b21e7d6330e910ef6188825d007606d41e58cfd006a1ae41de43cb8b761da4389878a877b0ef40a943c3a382470c13991c6866f0bcc90e827124410bce142827924350a9e209819700c509f646f801f001e16ecb0783330ac65532128d3f927d9029e35986b90d7a029cad58f112ae2169cb249309020e123a0dac0350622097401d83e7036a04a435e95b3055a032407a86f519fa1b920dac251006a09740dc83110076509c1f3826f04fa4f0467e81b50f124214c0487090e221c5478386512b5a0a9c1798337077324bc1c589ce85e70bcc1c58b2317062ddc5ad8b7912d21472179cdc71b9202046e242a796f60e2c6e541b584ba09f4188803b08020e7c67e873304de094401a81b9284e1a9c41095ab0172039c07a82a70ed21c44383878b15420bcc2c784d507860f3c1dc8e0b159606d46e543b987fe0f2cac28ac9077237221ffcdf92b0a380a1e7cc21183a561460f43cb9b8e2b1c0dac38b03690f0e5bd8b772b0a2de2153c26f104256acb2496331e2206e405386b30d720ef454d865f17de1bcc29687790efe5ea213ec25d038a09440dc942704fa0a9c0bd81b907860c4401d840119fa0e7c69887a91ba20e2ca4b8ad087871ea470442a798522e0c70b8e0b1bf22b4c05f8747054d09f6a138cfd078630a45c18dd31c1609f456943c39a6205ec1e187a91ba209f456843c3923a38221c9cc6d0f5231aa053c26f0b26167c2cc85a50d9e6334ad580a70e06060a128c25d04a2048c2768035038a0c4401d83e719fa0e4c37a86d32dc2595c0948e052c6e2b345be811718150e4e188825d007633f4128839309da00d40dc81c5284e0f9c35e86b9104204a4ad583bd01e2039c2fb84ff0ed20f0c00683cb0dd213542c7878b0e121c4417c8b7d1c0a3734708894f15990f2e126820d1172327a1e1c6bd2b565924b1984ed0b8e033400f93092e5e581c3bf85391542476c1268c9f2ec6383a1dec6b3104256ac07396332c9223b4c028606872709740dc81c51845094667e8250854f05ac09782a6861b366c1e38ec4854f4f7c0c44251806a09740dc81c5062200eca1383e7054e0e4c35e882102520c34ad5832901e203d412886f7268a092445c8cc919522f9c1dcc38b292d094635e88212b5602e415386e9076e31846078c3f18e61b1c1288516876f56f40b587fd260e0624702439384ba0714a1381b9054e0c4401d87890e120de2153c2a72e7e303c1de8c7286f30c3419483791b363b1472a8ea718d23ad4363819b0b821d8c0b885b501a21214c54437989f226b42d9888d26a256f46308c57187e31cc2df848502e21d8c42a4359935a22349a895bd18c2315c0408c4c86532e5c1948bd0866f13b437c86f50c7e1b4c303802308261054136819701ce0ac4181812883b361c419b81d90f520d641c983791d56368475c8cdb18d90e4e5458aff157a2c240688d232796242a1bcc9ad111a19749a888ad2d52319c6918c5c866f61c419b83791d6e394475f8b07179a3194a75811702e2576a19bcafd1d522f0c19b8c5a86f3348c26f88ad0cba0d841c9837916d629ec4698b2e8727367c58688d318d50de60b8865d135a0c743b18b1a86c3395c5cc89ad15cd0d665e78b6d178a2cc426f88d314f907665748e5903b2045c3d4927f1ca6137c7264337935a4e2cade432997922cb45ee817729d61d8c3fe8bbf063b16fcbbd430d95722c2c5818af915c629dc5438b1509f216cc2df80d1090a05c43b1978312150c0674d8c6d06023aaa184c4e3062d0c062718bf885f32f6c7618b1318e2397413ec38b1325041e2768d1280ef198c3f7403583a20c4412e803b284e01dc35e85970d9e1e2431780353012039c07a80c901961bd40f7863f047e19d467e8967014a16ecc87933d0b421fbc3738413032d029631781ef047e0744c0895e11fee051417c8338806b097403b86bd01820c4401d87890c5e07440dc81c5056200d44cc97c12e8200340078011002a00ac08380ef09e613b413e8301014a1b9437842f79c0237dc70784b11bd50296188803b0d7a0c0426d82b104de509c1f386ed04da17d4343876b2e4e0834c8793350b52029419482f706120c3404e8f770446412a186d0c904463e0a184d0db013a41a217bc2f7061202747b885f303cd0c267c2821f21950bde11a821d1ee602747bf40a585ee0c34052913706124062052c2f1105620a440b88a9014a0c72186cf71061a0cdc7ca821f22390cde11a821d1f190c36184913685ef0ca417b81e7056e0cdc949830d20d10cde184814d1eed0bde0f385ff0be60c3411a821d05ee3ee2186c30d0fb21f7440e88d10d5e4d64b844329993e2a345f28c7f11a63252180c3c906f909f667e936a820f1be437a807d0c7e1a7c1e4830106f9030607b8bfb0df100d6188825d007601dc35e82b119fa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2edc4d48bb087732f345dd8baf135216b45e385cf266e27d209fc35902ba016c2ac803b006a1e24384837d09b613cc27680f501ee054c0319085027e1bc4328839107261dac3c685a90b76173c45688af0cba22741dc971107fe5d145bb8419079e2eba1ffcbb117aa23f433a8b38879f02045ba43b997122e1c5c5808117190e4e3c4862f03aa181c3318d4903d90e462fe8d492b4504fe34f8a4d0f1218bc134800f027e07b21bec03b03aa0f9c37a86f907fe1a7c78c956d1f9203f4b539085025224ac1e5860686b310240aec03b00b602d60ae8b4480b700ec02d80b5072e208205ac05b007602d4410426580765d440578023001e005c46086b30d720754a0293bf04ca1bbc33a809901f909963ad86f30a5a14bc3bc877f319902d602d86b30d7207543b680b509da1bbc031898304ca5014200875b0de60dd4194c77f1429099602d86b3016a13cc2768983034a15642d784db0b9e22ac9a88403007629341f38123080210241cf82691a4e04a4ade800f2e8609920d2c76d007616ec1ac8268816b016c01d80b502a61acc01d8d270b7613ec3b6812184d2003c0c097431db902d6201803b00b61acc1f380b5034a09a4007801f015e048407f81292e8630841948c1c84cb09941c98329817e1e9a132cc5b0f5231720d2cd2700b502d602d8d27080204bc01d805b0d6629342ac85cd073e09a41ba95bd17f2008c05780b50ffe03f43f6807302a2045c132891d034a382455084d484cb1acc35c81d50efe15ec0d2cdfb09be37c202dc03b006a016c0d28329072e1e24384830d06fa1bd434f82691f92003c132437d872e1e241f384db17f20e7c1be8405273203d414f4329834a016c0b585af0ab200ec1948385000e0e4426d85cf115a4c1c0c580432c690e4637a8f192c5e03fa194c05b007658c437a84db2ad62fe214fd08502510996ad1908519e1069601d81a480b700ec02d81a58b760b549b08329000e0a7cb188265034a1bc433b8359801e02cc46f8a1529590a7e01d8329000e16ec16a876b30be1dec14f88df2fda03860708152865316ec16a87890f1a1c6cc2f800f01524e242ce42d5872e53ca02dc03b00b61e241cb82d5060358c437842d580b61e24091800700760b546108117221a43fc0a9828f051240449ae90fa85ab001c1cb803b006a5c6c3928f1f1e0e03e202dc5af0ab200ec01a870900b61a7c37a84db0b9e22b432e89ad184206e42018aa905aa224a02dc03b03aa293402d82f304ce57ac1ac42f3872e099a02dc7090076045c93f84db0dea3c6402d8397000e0a7c07f405b8e12045c93f84db0dea00ec78c85af006a016c52681d5081206e4194405b822e04c4a4c80732aee03f201dc1d5006a0f9c13786bd07361e24384803b06b61db4af587a5316a5f14131858f0b5216ec0eb85bd04a21564179832902620c041ac8117135a520c685927f2932223444a834909b61fe420086f5073e1b0c02d8beb0c5a31e202dc8f1022e13e409887290f32225c2c3857900b6113c0c48391109a585a1accc6d18aa258c3d48c6b0cfa1be437897a309da1b0c62584b118bd0c061cd86bd0f121c2418683010f520f145fc84db0df23824b6d867c860305ac2ac8da107822694a36830109b61ffc9de97a3113a602c76443298f121c241948e31061a30e2194c7890e120ca46198c31022e49fc67587a909b630bc9de8c3686531e24384830d1ad627fc5fc87a909b638bc33e86f8861b04bc4d6888d08024d4443942f3806a2dbc35e839b0f1209445c1839b0d7a165c59187890f5200d4ae182f30dea1be41ff86e72bca0c3420980271292051c518430d8cfa2e02179c3c50f521ca42ac85bd09b613b42e7806311564d444789471302616042c388970f321b0c25c86f10cfa2f32128c25114d229f44808a650f5229ec33e86f909b613b428e8a7284a300d41288ab515b6244454182f30df219f43d48ad885e7136c276851d15a909461288b0f156e2a1448d87a9161a19f437c84db09da1474580425195a62a04394854d09f216f438487a90266552c0b583c50ffa1ffc47d865d10de136cba286f908922b443398ac483af1c2401a81d704a22b5c5858a77150e2be455c954b0ffa1ffc32e940913ea2bcc27993bd2f462c4c33b9441193d0946611870916fa04bc12887fd0ffe197444e9409135a366c7168ea7061a2d0c3948cc905e613cc2768e991d6a15742bf42f38df218b432897111d8509460b594712e9a55220ebce351b4e31cc7628b1517ba05ac1e09717135906d62d889f4807700d401d40a786b20ca201dc39b081206e420086bd0f1207541f2897527a2467401d829b0c5e029c1369421002e003c9ff94a5018207bc03e86ed0495029e1cd86bd2bc21e2201dc39b0d7a56ccb2b80f50da21bd201ac31104ba00ec01a81b50b7633f405381c90d7a57c4c8741c9904261543c640a7806a0974188803b2b3e029cb248748814f075c35986b90622097401d80352b3e06e41e781b5079633f42dd84fb0c0e0bcc37481c92b56029c3bc825085e7075c35986b90622097401d80352b3e0ee40e283cf036a0f2c99a942705e61bdc07a874885e7181c37786610cc619140a995ab01e2039ca7484070816111428b812b08fa0a14179924f21a6085c01f861d1df911f61e18fa923ae42fc22a8223096a32ea222c40b04f2) (ReplayFast.packedGroup 6 0x499c138929c82f745a48c18271232505ce209841509a2018a02fc05f020f03d420440bd82a6029ead680a7017a09cc14691dc817b47b414091ce814f56b4ad782932e55017e377803b00b70c0c0a9403b80b6041c02f8007038a06e43c4803b316a0b542d485bb03ad00ee083803b060200ec02f83e7017a04a408380070f121c240dc81c502ba016c0ea80350ca2066484280a72d4e4f4403e817505f213cc276817b069205ca0ccc10700be00ec07a8fc90de9029e02f80070ca200ec1f380bd0252041c3c487090372071402d90852d4e01f427984ed08020e7c0bd80a71c0905ee5858af916060204579417582ea05ec834828d210505ee14b828b252505d6944907d051e4b3a02fd42b0076016c02f410780b600ec083942b00bf017c20441078076208401d81750b76041a0bac007080206e401d839f038a016c1f3812918462df45668df3017e0eda0b9cb8f1c5a0c3461a415d8826105403184ed02e5041e16a86b30eda0e5c69382691302041a05ec5bb007602f40e4412181ee092a05ec14f00b600ec02fc04319e5016e02d803b05a1016e01d83e7017a16ec02f87890242016c378956d081204a407a90852c260e4433a871c80b700ec34f805b2c61048601d83e70dea3c647e480fd01fe030414f405bb16a100c02f8789017a16ec02d81d504a1017e01d80bd0b760f9c204812903721acc3bf86a700be016c01a8121157e29340ea826915962b4c5408ac71566243c00f80af0a9a1ea405f89a515a2561426d8aa12c0e2b22090c6b30076352208fca91152a12c454940bd817a1e3469380bd0f1a00ec359898104ce09a4083c0b3142a008c007878d0d661ae40ea938902a63b74090877709f613fc5f79806817b00ec3b6985480bf016c538805f0ed61acc34f811f0de213cc276865114de29cc05e87890f1a1c242dd808114e902f601d80b480bf00ec02f80b50811017e0ae86b90d4e00d402d8a6d0076293453e872914e2240453381d5000e06e45328133078a1ea453d89a914ea153405e805f0e2219f426f810714e5057602d803b14e22404533811f09e613b45378a732aee057400384b10f12421436186f107220e4a0aec03b05e6102208fc03b0dea3c6408f80ff020204fe05482f4823f001c1be405b8076075401a855900b605741ac81b92b8604fc35c86b3149a047c384817b033224f45d58bc3280a4d6c1e78bbb09da05d20ccc0350076016c0ae8359037204fc08f817b0e121acc52686b92b860f9c100812904ca2e0c3538559078a1ca43d4819917aa017c27184df176e06945e641998f5216b435986b90ab2075405e8943280a4d6c20284e307fe1bca05ec729078a1acc35c86a703aa017c26d84e3017a069449d940502eb0cb43c5858f02e614c43ab41738772134205ec063129a25a202fc4f90b5a16f42e788fb115622b42c2858702e605d49a888f1112e21f425481990f3210d420784a3017a033c02f86c30c7212e420c88c7127e558a132c5ad0e1229340ea892516621ea4597940526b62c9c27188fd29ca2c72100c03b027e047c38485bb280209f4ba8417b8d6629342ac81d517122e4c59282010f5205ec5c889a9171908063598a4d17262d1c5c487090d4e22ac456935110fa53ac5c294010b762e341008b8b09da06945c3979909c6106496f84a705164aba100c4df0a3a2d7208fc05b006a047c5b7417bb1aa348c5c381a51715047e01d813f0d662934353803506b2016c0dc95c30ab205ecae08349175616b43d4811f09e606945e784df1a4612147ef88ad115e01cc43e889d09465c4420b94dc834b13ccb9795fe823f1ea408f84e31771047e1a485590b7a16b43d485cf1fbe2ee445588ad115e21f444e971108b2114408f84a282f700ec09f86b3149a1a9c01a835900b606e4ae1815d0ab216f40bd8651034a08045978bb717862f8c2d684e30e52173c45588ad26a221f4a3885810b0a225c22584a28403057409f817b0ca21acc35c81d5040213b40318983280a1004132875b0de60dd43b683288403057402d813f02f619440d282010de50ee678c898109a5080601d86f71e3200d441886b304d23f2400b800f01fa568c1238098834b1acc35c81d509e62e044d495970ade50149ad932d087a6124100847682f700ec09f86b3149a016c0d283b902f61acc35c81d50ce6565c2b794050eb50ee60d2803b027e1acc52686a706b206e40ae805b03aa00d42058b77007604fc01a835900b606e4ae1815d0772138c5ba43b98b5a1acc52686b90ab207541dc85cf115622b432e84451352113c4fa89430891113e2ac85bd17622ee427c8729112e10d42468268889315642d685cf115a197435c88fd13ea2ce41ff94e50e22041a222c5c703aa2edc4a489f5065a2f5427d85bb0301102eae185590b7a12b403183cf0b5a25a4691848502a622ac456935110fa12a420584450cfa2cbc5db982917c5111695b828b25cd102e95c828b25d90f3e2de8bc3175a2f144d484e1079d069601d813f0d66293401a835900b606e4ae1815d0ab216f40ea84db09e613b41dc81a517862eb45e289a9079f10dc3949871177a173c27c97ee834b07542ac805b02ba0d6409f84db09e613b41dc898300761acc52680350372570c2de8d2311564d441e78405086e102c4d481a5165e53e45cc440ba6a22cacc138bd6880b)) (q (ReplayFast.packedGroup 6 0xb443d787ad1b590b466d387ab1b490b2ec4e9907320a377215ecca5192e1eb464f42a78d7a13b437a429181be13b436c960507b24eaa145c2df0baa0a2a141c8790456471213dc28324c62d4413d91fe8517274c4f287ad13e50a1606f84ed09aa231c2d1984e84f3037c014813d2e3a5792139c95b2619094613987a91cea39b41288e8484e739bc7438e7704a3138ca5b41d9997232da0d2c7af0f5633420ccc337042a0864128412b82560664142828721250666b1f92a4825748448f8828b208d00ee64f8c9909c6326a01ac12b006a09e40cc4035834a4822002c00505be268a002c03b000a1af41cd82b12b3e1e2406580352e81064e0ec8378806b001401d839b0d7a0ac4acf87890c5e07441488273077a039c12f87ef321e16ecc0498ad01ea1bd436181b9038a1c2405c80350c5a19dc38e86ff07ca54c417b8193054e38146f28df1096237ea153c2bd2b9252145bc8b7d16ee21fc5ba41938e860a9c0c982bd959a2b1c562887f1591064e1a495c91b6a36cc0c98db6854f36e41a48aca8523001401d839b0d7a0ac406587890d9e567c3b697c5070216ec7fb9741081203d43164273add200160a980430009086e35c9665280a01449ad954c8147645c0a9400581460014107c04b02235d0cad18788800b086c1398035000a028c08882a7057a1bdc148820f11710af607a9166854f028c0838273043600140518111006a054c1488fab0076473c8f280a70d72476c37b82a7034a459c0e280e721820af46458c851906137c23d8c87087622da15ec2cb0fb60f0a148c0f122cd09ce10d8005007600d4051811102a6476c1f38273057a03cc07286f7217e1f6c1e18221057e0a4215ec27300760014051815323b6086c1f38fa905a20af415f90bf01ce459215ec23905790b46002803b006a028c088815304360f0c08382d284e700ec00280a3006a04440a991db04360f9c139828d1f5e0b441e182d305e703d48b442d38fb61bda168c239056a0af61c788b485230e3c15e421b807600140518153014e1ae48ed821b050a09c4148844729d249942298459025603cc7e24291806a0014051811102a6086c13882850076476c16884f30dee0a443ed8336852308b43088291117a4e8415e90d701ca3f14018829285a3001401d8035014604440a991db043608b413882850c22029c35c94e924ca00fc16886f70fb60cdc14982911f8a22f407293a1057a435a168c0f52305086e0518107007600d400280a30222054c14682510062476c10d8611014e1ae437b82a705260cdc107c649041e0ade006801701990a9e223845b08b253a4957429380b218dcaea428d81e2102210dc21b04660cdcb5082519f9e09e47e042018c1a1d143e54111800a00d40884129a186479415c91d28223044420440a38076028c3a44111848e093403394a51eb9028e01d805b08120014088862f2712003c02286b3051a1dfca2a87792c2651940158011001a00d4ad28213007606e40948183316a092ca5282110dee18cc26d84ed01de08040a980a3056e2aca051c2510526028c7e79139029a4a22100c3e702a60804153828b04e6402c82f8f7520b628d480342a7852e09d414fc2bb21210a5e93682c721ad0a4e80c8f77029a41a2146c595091e13b437b80b101f904a63179389002a07441f38a15110a04a414084ff0632169a140c9050e390446b098005006a1e2408880532a9a13cc04a95e92fe603f2088c7892eb6044213fc76d070109960198868814700e413f925301464922088d6132b6a1e2400283330812100437981c5037215d41328111001a5d0a088c03b006a529410886f70c9613b49ff83e50eda50042c5858d0b2633ec1c08111028d09f62fc821084cb1e24b0980050496022cba1425f882a0a9a128d29b20de09fc927420184a209d414592691f8a0804932425184a209cc82f8f750402416a128cf7921124234100c4590c1e08e432b81d78f7a0bba0e4cc892b0a3212051cfc1249e28d4869409b9f8a49b402fc2552439013e7bc909104aa4132002c05f000a054cb5381d12ada00ec9d3938919fe4e14a3286630cee005402783030dd22a6c1e5831f013609d4139909120360aec0f3409b86aa0a2c8249063202e0b040f3400580761d2402f803b006a0f9c20481c501ce03c40a996332ada101c05386b30dd259240e48005013609e414285170256434c7e084b500ae0804007801f2c0e37f204dc1a50136473c8f790c11f561a3c05182d3096a015c12f80d507161f945c78a77114e0d243da41c98392479490791d324123ebc86182bb046a015c05184b505de03543f1882e839306640e4827125463f3c86e8057006208bc05182d3096a075c06a41c98a2e492c7e290d70452015c01882c705de20ac3e7807b088e1154a749264800b029c78881c904f20014142851721a63f0402b8031045e080400b82510c36187492c924f0ef21dfc1ca42519dfa565490d4201845e00c447080cd225201340a6924f00f2187478541d78fc21f949b188a503c217742ef86ca839359240d2809b239e47bc8608fab0d1e028c16984b500ae097c06a835f0fc21f948f088dd114a1b3436587a90c6617742f286070e161c048f8409b84e6477c7d490bf046a015c16384b505de20ac41387cf0fbe035404d800311c201e40a69110834b04ac13991e88333) (q (ReplayFast.packedGroup 6 0x1d9c1c083592a320e4409d97532da2517c27e930b0e121c4438a83192aa2058c08a958d111a22549a887f927c631047278d7502d606da1c8d3d506b20f9c1ee43598a9a1cbca8c946f1b7a30946b089eb13da26946fa84df06b237fa1c0c7672d8a1c541bd85730e5e1d6c28a951c86bf4f8ca3d94908697308c1a58dcc86b31b6c36e853e869705ac2d9818b275a4dd219dc3891b99036e1a5946706962b3c39794e101b60cec1ac8dbc8677045c2a985b302620d049fa9483323e53c43f587ed0e124c1c32e88af0ece144c7248d2319d612747278e43030e4fbc1c2858f0f15036e08b85530e5e538452a8e5b14ae241c0b883890fea239c3f6870927ea36f40a183db14fe3e2c2d2876f03620cec37980db0c92083433796bc86b3050c1ed8a7f1f1616943b881b10676037cc12434b869631649ea839f1a122bea1a5cacf2a321b0c9ea839f022e34241a594c309e213ac62798fd18c50d2e9ea839f1a12045c1f38c6f19d6313c608835907ba3104aac890707122fa4983834b05c621641fe4359822e33ac627856f28de36f41a0958f29050c3670483bd0702381c1868a85156e05ac3d58b0f0f5e2c2c57087670b72515c580948b15e2034429983b6861b0e041dc8381069e0ef470383c315c20e44186946f079e16e4a2b87a52916054c299990327fe215c36183c51be10c361c88ae1066e0d641d1876728ae0e54bc286c31be20c346fd8de5025e0d7a1e7c3a9075e30ca1e2d3511106067c62f93c918950e8e1d183af18790e465708c0d1b2a16e4a2b948b1b1214cc9e993ff073e1b0cade880111120e421e1c7ab1c150ef67048e071a720e041dcc7af1c090ede21b954309ba37c21cac5b910da5e5a1c9c38d02a50e469e48df087030cdc6ed437d842a4822049c571012625021bcc43d0dcd0d7e26e958086b305ac0b88c3c86ab163c2d0878a866f00147034333937e5c4a194c00f04d90c7e30080288633024cb7f430d8ece3e2c61043038682640a180c58309850bd66ed87ad1c1509ce1398ec6854f13640314279a8de3a320cbc2790f5a065a13cce850f523a1a139c7ad1d05067e09783af2a91065e74387af1d9105fe498931681f71dcc0be85cb29bd029e4c1837680e30cbc1988cfa80771af4066402b89da037c12f80a7005601c401d40c190362b32038c1d12aaa57cc07e403b8056037c0cb81b904be175401d81d32be6093433a82f5059500ee12382450cea57cc4f789d30f5e2792015c0df05a6029c0cb80fb0182097c2ea8273054e00ac36c86e90fb609e44bc93fd15421c4454d402b89da037c0dc825f0baa5814a1f88c7033e06840bf8071060209e4649897900762a341a0960723f64b5c874923125b200ac3088efc860313b406f825f118e150c29884d5091616842cd943f2c0a172c30f864327221d5c1ef96b30cf90aaead582ab18f501c60e88071087d0a9e0cb81b9014e037c16984ed0baa0a9c36c86e9057a09e410696a301fa0be635e82b6854f050c06f82d309da172c26a943f118e1bdc2cd85310a86110c30f8643054e1d5a169c6d7300901c6b14804500e109ce0cb80a7037209cc35e8ce8854f50e49b597cc84f3147c1128045087d09ce06080fb032e029c0dc84ed0baa09bcb1482790db21b5caff95ab01e20adc13942798372037c27685d50b96581426a943f118e1bdc0d0859b0a62150c30f86430eae1c5c148427384de58a4374820d11720af2053c197018209e405384ed0dea0a9c06f84ed01fa0acc369827305a6054a159c04b05b50a9e0788bfb1225029e13c81970182037c12f80a717f60a9a053c197037203042ea82b303a2075417a80a7055a269ca3c899e8567037c27680fd04f219b412f82b3047e01c49c242f581be0bd2159c0df09da03f406082d305650bd636c88c70b22110c44042d384de029c4c08fc909a90ace13c866d01be097c33187ef09da03f4060815326024db4af242a781e257cc84282b3131d0a465b98ac31bae37746ea8ddb0517045c675427381be097c27682b3055a5b8407881d5287209cc038427989da1be20cbc0df09da0a9c0cb41ada65a1e220cbc2850db2030406f825f09da09e414585450286065c2d085a3035a5acc00283de851713b406f825f04f20a1436c80c10352168c0cb8543035e5c9420494ae81f7030406f825f09da06cc09b8285035206bc2d1819701f609e420485a3032e150c36c9725295d03ee044965b01f6589ca3140c181be097c27682df05220a2c0608279054f040402080fe827b097caf9810080e3037c07e80cb260204f403842738fb605fc4634269855e1ba428f41e9867e0d2c55f40c18182037c276839903d209a44c086d309a907a6060839903660b7c148828b01be097c0f480f1056e00a40258399056e037ca1c88810732037ca1c829104be13b42ea82a70dae1b4c3ed815304e61e0437488b90de64ff2139d4390eda059c37c82730cfa19a4a2898150c0e53541b48464854f037c12f84ed054d07a6060839901be50e40d982df05220a2c12f84ed01fa57ccc8d81e9054f581446383690a8611040ca86f483d31b5c36981e904e629220f4d32d0de61ba40f440c185be0e7435e82910516037c27685d5054e0b4c15280c101f90b4e37286d30dae0e7435e825f09da0abc98095e50b1e16843c3932d059506960d28cce85a3) (ReplayFast.packedGroup 6 0xe24c9188e71c6a1c24399840280c310fc05e830300c204263d68acc80c302f421f83030f5a02f421f8303022e0184399814307aa50e47cd833d01de037c07580630886357c6fe86c7023d018605e843f0606279c4f18dbb0212357a005c553022e17042d984f9132a04c41eb83410e520eb40b382250fd21fac3c78899081a1864210883711e24c1c19098570646062c2bc86fd00c218f40b7816d0f32002c44f86c508710c0e56989231c220c0c399814307aa50e47cd833d01be03ac0778063088637e4224cceb1bd9110e339856f26b611fc37b87110c8e2d22181c303070a0e346e08cf912522652181ce1112460c0c6e0844182620f5c1a0822529e21fac24e9624860738a4491850302460f5c3f6885b1b260d041d483031a660e648a44403a6b65394201443f88824e1c22180bd087e3852222d0a9058e456a221d467088302f41d8ce150f5a38320fbc0df31e104261d8872907ae0d044ca813132461fa43f587ed044a20dc478865d0c32615c19081f70211101609b85cb0ae606ccb86840502f2505a21fcacf154a309221ec117159d10d61c68cf288570e246e943ed88562c520b2cd0907da05ac2d9818b0fea1fb42a988e907e251d209cca8b18ba059c62940838272020c0b2442b98e65f2c72f40b781f202dc04595f3296261da207cc2b18390bf62a48fbd314d042637e85530b8216cc27c84a50e161d8446c87990f8e1a3417e81090b11102e09b85732a0a4f34044801307be035a202c1370ae61ccc99f98b30a2a14040878a5c8807397c58a8e9f132e33421ffd37327290f5e2a9857c82cf04c41a08ffa817b059cac180bc87070e64add40bd87ae02f41c187670b660f9c613816b1ac60ffc70988eb1c020d846fb43ff870602f4613816b28de36fc987935111560f5c6b18e1313de27c42d98df706c2635470094d11bd50f5e05e8e0e872b19dcbd14383817a383c709876702ce06cc5fe93911ba238041c1811528b654ac9ff86c305ed0e0e2a680bd0b664f8c98388ad1a4637da1b0c48509be4bf214acd6f2636304a0cfc43709ba33720b3c0bd15a2154c14a8167017a16cc1c183950b7250c4a4f839f033e525c6218c510a12106462d419f82ce02f4281838507124f646218709033e4e2c1b04395a8de0a520cfd7cb033e35da1c1cd37052b02f456880bd2f3e045c0b385b3070634f414a9445290a1fac384930727b20e141cc81870316054c0b580bf18b50e0e05e850302465e7c08b91030376059a14ac0bd1a7a293c14a949707050c2e32e9394852b02f41c283891c420d04b0f948282cf02f456883e702ce07a60e381e882cf1d9c7c580bd15a202f428181232f3e045c0b39137072a0a541858dbe872b0f9c28181232f3e440c0e383d908090e0e61b8cf718850dfe4568d22861702f4098830b323e53c4a0986d9142e286426d957e861702f4098991f29e2394426f8e4a852b3974c918e3282cf059c05e8b17052a0e7c6848c74852b50c40b380bd1b7a2c5cc868c7482cf34dc05e8167080508962d99445273a144a0b3d46f02fa0f643b98167017a558414a8487072a03ac125822519450a561c180bd02ce0f64bcf817d0ee65584185837f07320ee4a70817f2a42039c14a815287070ee4a7080df0e724d0a185c51f048e334a0b3c767017a059c7c5840282cf1d9c1ec87a328de18fc0b383ff2685059e05e979f07ce0f640be87672ac2359c1bf83830732059c31283b92712037c008870482cf18fc185963902ce0f5a185c245012a022cbb3867b01ae17c40759321061510161f9914a880739846de9923162d0ffe06f83b8872b0e549f843dba7fe1adca1043cfa1ba4fcc92543c587b24caa1e1c58f0d490ef60728244877353841cac3d90a8e53521c1c3d902fa0e0a08cc60f0f95036e8cd80632ebd02f606d80bd02310ab636796b2817b0f9c3b395170da21b64c1f872f0a063d6437483b9055a0644bca839503a2075405e8399148225e44e5833f02cd0ee60319753011d0ab639783e70ece545c36886d927aa0ab4bca98c9072a004c0d993cc872b018c04742ad8ece545c39786d900c61b44a708953011d09a613491a685070ab4bb582b0817b0ab405e411981b604643b395170ad6338c37694c284d30fec8c9411981b604649ea839f1a121d9ca8b86d90e5e4efcac58acd15662b2456280d109c212fa08cd3d502320f6c1f381c7150207a62818123022e440c1fd90fe8233046406d411f9bfa379cc7e8df282330edcc6b83bd077204643b395170db2018c48693d08233635c1f387672a2e0ef41dc86f30cd209a418394e52d561bb439793bf0da21b6436193d5073e16cc550839d159a047c0f4811884d31b64031890d2ff5046600c801f002209b40f7809904d2046455580b9072a05c41418a52877b1d9ca8b86d900c60e141c489cf27a22a821dcc11731ae1cbc9df958b0ece545c36c86c30b660ee4384850b26ea223444a858502e2220c3c793f51c3a387c25d8e1a87731cbc9df87672a2e4f5428186f329ca19a437486ed2d5610ac1dc81e90682324a1dcc1170a06048c881913722a2453c88e914d0346126c85382bf1ab10ede281812307ce071c540811722060d0460a43a385c662921cacadd15bd0d665228a432aa1036e06d938706b10e46b2b863087030cfc64f435981b615cc2e485b31c1a)))) (q (q (ReplayFast.packedGroup 6 0x3f4081819d30e50bde0128dbf054e0b840a983fb05c605040058025061a25d409c831f05ea0c0c1f385bb0ece4eac35e878705ee2c1c54c839515ee2bf42aa84bd1a450bde4f7813112ea351c9eb93ff09b613cc38f939f115620dc19282c105ed0c7e4ba877307b205f46b397f086070e7c1d48a0514065fc217ac025070a0e2450b919c855f0e640a942a7804a358a140c413082a0a9a10dc137036605820a0c0251c2504e60128e0e80a31c5c9b885bb281a1db410d8786804b00947da8050823b1c5c27e4051804a014408e8a9d00a3002c7034025804a0a0409c85650b761c5c9b89665281a513c2088051055e1ccc27e812726b654e40a042af855e16bc17a87ad31fe4dc408a8dc113e63ff41c289a885eb0abcc7f82f50f5a25ca17ad66508222a7a157c2af26e204544f28dbb13520e147fe85b51be50abeb32841112ca2a7a09cc281001638141f382f51be2617403181388503002c70398ff0761098e3d68e14844b0eac7ff416380c613b40b941278aca1c64c17410b89ba531205ec1271b76327c6af83a31bf90096a3380bd0016058c11287ad004a172c08581370366343c0b68dba821700949b8966508221c5c2dd856509f6172cb0797f515ae0064085873316224d6c4b8883f320213b419640258f5a009418883ad0f220f9c54e837b03660e041ef91a8804b249c0124225801602f40b181491539058e3d68e04817b519c00581631a36382c27d85650e2e4dc4b328051004a02f454e41e98ab24fd2012d3712cca01442dd84fb044a00940f497f4844b4dc438b85bb09f6172c0be876d01ae1e2c3c383990d2a086c21441e9826e06cc68785cb02fa1db40fb98750b4e0c7c247418b826e06cca9a416daea65b444774163801663fc6f88e0712ea381409cd85d2a321b0c4ef8dfb147e12c46f2412d89a6018a05ec37b036613f405e40d78eda640205ec5cb07ce0f7c157975701ae45e450389c703ea2632005c139288e002a030c5b307fd002e0058ad1027216e4a4f80bd02ca04b405e800b02ca31d408b81390f4a0e4c0308152817b04e42ea81631a7204e400580bd28463b3c7308ebd1d622c5c242959082c704e4051c17d037617542e285b90eda50642ec852d0a6a2854b878d0f2d5a260c07486952f8a028a096c163001625bc4b58a891886648cac883a70ec605c41c489070fe2210c1b2869111ce0d8c37e87f5112223c42d985530a1218642e0870b094a236439387c70f32623431c812d3189058e00580bd1cca2c6cbe58c7880c331440308c5a827304e43d6800b017a385a09cc00b1c1d042620c8ea0818305ac0b88c42812f4a64017c3fb258d002e21f802f3076002a030c0bf030d002e04b802f001610fc0b687ad067601840b585c10ae616cc6e6876301821ccc09d945f09fa4efc32887091bce0d2c08a816300e604246f940c1867636ec98d8ffd26a2045442b80c10272327a0b6c097017a10fc005802f0f5a01841d985b313ca27a40b6873328be13f404793bf0ca21c246f38df313ea02044468dfd26a213b4369848b067a242a0b6c9e913ca01840b585730a060f9c6dd931b02661ff43ff9307281205b41c2838d19e663641c187150e220f8cb068263050105b66dd85b3031604540608c9f024e23546af4139a922357a04bc02f001610fc05e8096821316cc27c841913ea118c446889510aa1fe4249818c812f4e1c2d980970e6613f49df87091c2237b46fc89f5266e635204bce11185215cc5f783e707c6025c1058dc1194a606c1918d64812f1534a9294e5012e37046b28ded17e22692060c8f70ae6638a017c43f001602f4017813901823ed4084413995a603060608fb52f9604e43d68dcc82730304be581171f6a0fb40b68733277e0892060cfb5018204e41f38fb503d103067da8a8b01820c0c1f640c1988a2a2cc918c38805f10fc00580bd005e3ed419f83b31a12030219fcfb500c104e63d68a8680c31eb4611402f805e04e439993bf15a601846fc4139880604e42e683b6805f140c1f3867529ca048c4918709067e1ccc3dc910307e20fdc883910507320dac603802f02a50cfe19f840395a664346e0433f9516265461c433d819e13520b2c11702c904e66398c3909de04e2009c117030d002e05e843f0026002a04bc675012d0abe6e983a11b81049e1c08dba81c310dc26e976e8027140c1f380e1036604dc2b981612a0a004c0448127004e0cf2070c50331e207dc031837b036604dc2b981612a0a004c5fb80e501da023c35986f501c21a7c157433d880a102a191c33f03ea48ba190c65b2ba601fa005c43f163e002a0c3ca3b030d01866f688771949002e21f80bd00c20c843d6800b15990c86569800b80161eb4005816d060710ac181870911ce05c46e943038e66045ca72935b044a112466389971d2908967268ceb1c8905b62a985b3085605b40b899230a12239c71484190e1260ac713416d822e388c2208e4c801705b419d800b0e12239c0b88dcc8017002c2818123044a1af43998553022e16cc9ad94e506060c84ac88509092a124424b8417221a458c07a901e8643390443b8ca8844b0cec39981170b66054c11287f5112226b4384935b29ca0c0c9ca8de68607391c7488997198508969f18187017e391a005c33b001636ea0b7c6730ade23fa005d9230016391a0b6ce5f02e2) (ReplayFast.packedGroup 6 0x6c01283e71d1a397c71a838331b2047e38485bb29060c32051c36b00161eac05140bd9f9e4a7422a929a814702f40e083f1014605ac1c6801b067627a44f28cf31c1a1af417b8395036d02f60e080a3017a006ca37833a817b0fc40b5801b0016329c6dd8c9f3162357a051c0a307e2070405e811f02ca04ec39d816b00360f9c4ba9413060607a40dbcd5f1bfa37cc0db8de683d3542ca8440bd803602f4706411f8036383205ec73b003651bca0980bd3212327a05ec01b1ae6002c05e834d193d02f60b5801b2a7e357c0688dfc81470fc40e0801b017a38340b280910036047c1568dbb07ce5e5c38f83dd12ea006c6b6800b03d204cc98d80a30ffe502419281f313ca0ccc6af866d04920b840f28152855b006c6dd801b1ada002c0f4816b0e4604cc98d80a30ffa1ffc4008805260e197444e940911120c94156815305c25efc6c742ad92ea002c00d81e90b861af4c6c838307320ab41ca85a90b761c2417b96091abe1d3415f82e509f2141c44c844b1bcd0b966f88e9902163ad205ec01b017a5de40518dbc817b0f9c00d8d6d001607a408f80bd07ba327cc84928a817b006c6dd89750036028c17286bd07320ab417b80bc87e3006c611811f80161eac08f43ed80c6037c12f8986823f0dac08f43438d1e016431d82cd044b07fcbea86c8823f047c0b281c1036653b45fe81b3071a006c005826f07ce0e740f491a6823f0dac08f8d370383006c708411f82ca07040a9801b1c22383409b81b31a1e089400d83b712ea1af41ca811e85eb5e6c43a93c8823f0244a8d986f2a0e045447793ff0d86047c70242258016006c0f4957922ea46446af98a1057e0b048c090b52d1246ba0f4c3431b7507060b2801b17fa38420ddc01b004a06720b3c2e10145059600587af00362b32015c2c72989006e00587ab0036009401585b930f60c340b581650b72527c5698acf158a2b845648ab3036e2b1a051c00b06860892015c11b0b7261ec0158c25005616e4bbb85d50146059c3b38f8b0376122436185d909b6006c70385b30b72002c6de992315ea2c1457d843708325e6ca89887a82cf16e4bbb801b1c0e37e458c8ea3083207a2051c1bb0056028c3b38f8b0bae16e4bbb801b1c0e2b946de8e4302ce3922051c02b0146398a015cd392856515c0e082f500550e9608b806085eb006c012830d1502103c0f4402ba856070469c802b15c2006c012830d09f2515c0058c171502306c60f946f0b7e10dc60a82f50fd20f5a015c01b004a50ac0e0830d1a7216e45458c450056045c3d283931bf2061c6fc8c77017e240a0dbc1b701a204e609c8800803716dcc3d85b7293e0fb4005855f069e264499c8cef0ac216dc0128de907e230940b5811b1c2a1d9c80085770ba64d3c07b801b1b9e0e947e9935319420454b3d96be803716dc2bb946f1b7a358400d8723107232821f8d3390ac20fc40dd900087e3046c70a43eda6722b3a1e2c28f05e100f601e870c855b1db415641e98b6607a21dbc005275502d61cd80b48767128451c43b18e5a11921d6c5b30a250eae01989b2874f0cdc5d143a3809a526a1c0c4e5134102c62ca80b086d71ebc00540258e7e0092150c6d50da21b640318606850b1b641e282a10b420a140dc88ea86c7546436886d530ba018c996435f8e2e63021a5d86f302d0cfe2dd8aae867b0afcbfc432d92fa4f5a17ac55f12590a562e48cd8843756e43c441e98aa614220a0c4b505ae284209cc8890215046e3d5800a8057527c629401b8ee615849a787b70e2616dc27d85c52cf60934125872b2cd23ef44fb400b8036009400585b9005661ec186402b80364ce40a0401b804a383c17a801b03d204dc0d98d0f0ace009409c81410436046c0158063052a285c477429583d2006c0d981370282343c2b3821b023600ac0318295004a006c4e188ee852b009400d81e9052a159c10d8139036604dc0a08d0f023600ac0318a512a2a009410d81150b5e5c34501835f131507a61f3829502720f74012814103d225d44f797f0852b00940058295065a31ac69b800b004a0f9c0cb432d804a04e400582951cae05c46cf8df10b5e05041f387ad06c23b249d58eb68647529c1534295803604ec0a083e7052a25d4181c73b2e4a055214ac0250f5a385a09cc02507ce04e4a3782ca827304e43c881e88273006c17a8141004a04e4181829518f238dc0b5931b0ffa16ecc6c930702a65efc19642958b5e0bd40a080250ee625d4191816b306a0cb42dd962331b2054cbdf87f126a24c6c14a890b14060d840678e2b2eda0b4c2458fca865b00946fb4323804a309a181c5670b9604dc0be81b317fa343c10d873d30ea596c530943285ef1b64276984d0d6a1bd2085c48502150bd6012800b1c110a9e09b81b31a1e1f020f4c0250339006e012801b033b0f9c165401b8282002c012830d003625d41f389ef02ab1cec9ff86d50da21d9ca37919d2f920cd200dc141054e05544ba83e7038e0094005830d06061d9cb11819d07ba4eac1998a4b003600844b680d101c642e20cec02507ce4c348c882e107f2054c1cc91a682ab00940a0800b061a0a9c09c8303063e0bdc0aa802515a105560058025061a36fc2ac897505ea16bc012834102620ff442d885d0fda4f940f481550b9e045403984db13de16ec4ba85c909f64f5cc2993ed1a5a)) (q (ReplayFast.packedGroup 6 0x343421fc1bf038a00145ec8a7917be1ea41a48a1b17c110e61a7923d057e43d221ac403000208fc9c1842b07f610d45d3442b88563f8221ac3fb0dea198c27681630002189432881d10f121fbc3c687090b7602065cf8b9d174202041d3442ba0fa05d49689709245a00b412a9791018d10a691f92350a0a447a210c6831d190ab683e92cf055a4b2220bcf7905633fb42508fe680b70ac402d440fb1ca3de21f9c53109b100be1f9802e88174cb4a02875b0a62193a0dbc7af0f562f640db8be08007000c07382ba88070004b2884030006039c14b8b6888071bd407a80e9052e10241348b5e847308e410f9238843b08747f043ff846a48b21fec1d1082219c49c142e99f8a3fbc7dc82b505d220ac413881726f2620a092cfef1fc23ee40928fda87f30954160939a87ef0fdc7f5823525990fde11c82371fc10fc67e28fed111e3e1a15dd0e7259e094c92f4297852e0aec15c90f4876749a4977825321e10dae93482bb25e108be91082172511000600083b306d500061d991e500023f3c117928887df0a2497743d7843a47da1d9c00112260ecc1f7920d07ae471cb1e920b2caa481c07986f507e248221ebc3b307de00041eb920b046e47da1f7c001122608b410a83ef247248ecb2a923501e61bd491b83f189362f021f7c001045208b496683d78002084cb4f422b84563ebc11c920a845708b41158fea876700041d98faf046a47da1d9c001045608a47f04057916608ac10a8fb88003015c0008fcf06d7244c175c0f1232503560798fce8003015c489800106ca03c48b48289236d00061b586f500ae244c00080d51f5d00061b580010dea244c06ac0f1000710241348ba680030dac02b8fe91fda3fbc1d98f87058e12d4175882b104e4d8c3ef88b10002000c06a43b380ae244c0738fa287535a5c876436b80ae244c07a80f31f450d967d782891fd90d3e16082c72199080e1d180f31fce3e1c0ef82c7101220a417483fb1fc10786325821080f71a24405405780ae1bc4039824d167900c6974920d006201ec22384550cb24b8a02bc91303c21bd431880a900ae4a748f292a1040609bc0668bc1009a0d3624d929a84072d6495140579226078437a86310152080c1a680cd009a015a1a6c15316d2039c1708409174d080e137834d04064bd41b2920e840709bc48981e10dea0dac1a783650cb24ba4879846d04050dae86182c716d10d964898031069e185c3af8659101e111c3e88f6f06c90d36137836b25ea483c30b803106990dae137836a871b039c8bb436b9226078437a838d16b20dac967438da3ee0dae1fd8ba706bb039c20442f387460d741d4815305120bca1aec26f06ba03a41b590f5241e0afc175803110d627721b5c255102a4e8440488270ebe0fbc861435da5ea483412a803106ba27720f0c36b074603a41d080578c6202a40f09207241e430c8fb803300ad07860a981e107250e0e1c691c686d709bc07482f307460e0a1a7c03106d618741a7836586ca439a02bc057058e0fec177882b0f9e01e40a688e122290ea607a91b6874303d48c941e18062054c14492cf25ea4b8c1fd82c70c3a0bbc415936303c10e4e86e828921e50e36910828924750a6687690dd21ea43ac0ef886b05310e26179826f07070dac07a90b7069e464a1b5c03125c64b2494d861706cb0feca54434f83be2024414861d00620fbc1a6d4a907f64b420c0c8210eda060219dd32d0ee90cb631f8936864b0afcb3882eb274a59ba181c5e303fd0c06324869f09965a240c7946f0dcd0bf65e1834d173d0bde234938285cb126c47c42c9806659b41d542ad80720a3c25083b326de031a061c60b0942030a152c62929d1080e25a8bca83fb0f347d241e99ce23a0420c8e6883832d8c5b284dd16c106ee0fe94a4836f16e4b9d41af8d4261aa0d4cbc508322ee20bccb6b14d20d245ae41678d3209640b2c84f04d9055676882fc8287375c051c4191ba900ae73584191ce5001e00393ba804b131c0d7401ba6e2376a005c02b07260dac0518025025e05ac015800b069e006c0a181bb0ece1cec0a987a1073e55243fe9351260e215cbdf99031b1d050e012802b02a6006c6dd81671abd00961b5801b1abe0f9c0158155073a054c0a180a30292006c01281bb0ece05946dd89e913ca3734706919d32460c320b2c9b51f16071cc748c3e82ab006c6af876d0056054c00580a3069e052400d802505c206ec0aa83a93206216c3f683d7061a308c18f8e0c82ab51bc61a97d707b205f492495610591050e015801b086904f68dc82cd230500ae01581bb027a002c051834f0292006c01283e70f5e357c4f489e5184638345518155061904f61f38025003600ac69b82ca816f050c68786bd0352168c0bc86cf016e57cc09e82a526021bb41018248823f5a8c07e411b845a45a2015c00b0f5e006c6dd800b0f5e028c08f811b02e20e240a4801b004a648c1868e0d0d7a0e84098872306b6157c1a78d5f1c2227a44f298530e12351c0db83fd065a1bc426d84f30ca20edc6f38df32e2237f421b848511ca0594441802b1ed906de391885b113a5b043a641658b7e1f0c29587c9108a222441d8325056a0b0415f830106c9047e0b2800b0f5e006c6dd800b0f5e006c6e6801b1c1a0e64051800b069e05240129773023e0e0a0b2c00b0f561ebc051834f0292) (q (ReplayFast.packedGroup 6 0xa2600081cf036e11dcc5a8d86836f073c0db421984323f3a127d76b0f1108be9449221044f0c5494041cf800a000c950802f000210ec36c878900c6351c20181cf090a089cbb5937f049d089e23b91e528de1f6c11741cf8876100c01786d900c6351c38492a104260354317937f1fee0a8494d92810df6103430a81cf044e4a7c250906b08564e14925826f0d164c8c46488cd0bd61eec31b9221047a3f3c94484590fa5089e21d86d90d861bb433b929d014a126c17e40d5a54218c448991e51f920cac30b826f2536077c40888d111461ac4355849b0bc64a74376929f0cae116406a407da4fa03b491082271f9d000e5bf807d00060a0e27a86f880fb2dfc0018789005e000437c807d0e7e1c5c1b182d109060014bd184ed05065d74b4782892ed65d04022844905c608e41a882b1173d11265a08b348513000c37c84ed0002244c1168289301203a4224448389061e22168c005042600bc3c4807d00020d8c38b80030df20a0c1ca84ed2eba0b44b478b7305c2125c07680f70881125e00186f9000201f43c4802f06c60a0c276871704260e54bae82d12d1e092a24ac913065303cc12442d180b603cc07483b3068e3384b6e428396ce2db43d68b5e80fb000c3c4870900021b0c24a86d10ece1b643c685bb05a201f4c5a84772c265d04194828280fb01f424297a305c60292168c001092a1e2436c87670f1a16ec38486c3000a0e541684495800a10ea249cfc5056a3ee2248c3b30e960aea232c78d05aa1fbc011826c88772e9421d87af0f5a2f8a21dcbdb0f562f72017c1d103aa18c2001c001005e10ec001849308ca18c2001c43b005e0004109800308cb18fc4a3847c800718c402d823f00060fec5d384650811000e001805a887700bc000863f0f124c7c467843b036e62d423b8409047e121c02d846588ca2da2243c69f26865cbc136443b805e1e24000863f263e1b8c36f8fa509ce10ec34e805b09a60d740db402f800218fc376802f090e530c2498631092225d423e44938c7e0acc16d805b002a11f2248c005000218c423e848d927225143d6894a890f0014ab6863f0d02515c03e848505c62dca242cb3f166a1ebc59d402f800a1e2438480010d8619d41ca802f0ece1b643c685b90b760b4605282fd05a22f6c5e48bd12f362eca168c7af176e12c45e640a5973a2ea45cf83a72f362e8203ecb6b16be1ebc5b3402f8cea0014ab680010c7e00bc318805b03a208fc03e85b928561e3423289ab0fdd01f65d282d108ca09a2017c67500021bb4002863f0f121b3c34f968d0dce1214121842b01fa01f478c80af01be13343b6895103c608c45d280a507c600ba242c001072a19d43768005122611dc7e486590eda25445d283fb05fa4b3c964849b2595120e31882832c2511f60ea869f035911de318869f072111b600b800f013105964c180a702c9119621580e70571118e0e8839303ca0d5a116c22d042a0884905422da38e08b491c445185a2214a16ec04505ba2a9a227d237093648d2225d267056a48da1f7d46f2d110ab6866821521850a260a9863107de0a24b478f190c1e0e0c3e582ac889309bc220d1b522ee59cc85b443fa5c243b4b399234885b138c96f442b85363f22144d20705124b8a1f7c3ef2415105e3a59354872726d441843578db2018c36a86d10b920a84a1093fb09fe340a1a8d08d04424132162d1b5044245da15cc2b921ae0ad486642b985720b121a3cf8705723f12156c393218507c6123864919bd070e8e390c32416080490840818f2e4a62000c1c301024a849518bc1055a00043c4871726fe2f4c94d84a1083241ac5da976b271a19e4109826f03e24a7a19cca2714be1eb452b42ad838606dc1568bd9038a1022156c1c301024a845ef8947178200040e887a917c21d9c3c493ff2e7618bca10858f0b761a949bf9651049f4a6c250906a828b051419c41cb8942127c94d82f72539070e000808125421bd437882f72536070c83584a116ed070e00081c30de219d415941c3855a020400086f50de20bdc94d81cb25424a24204824f20d6128459b8bc306a20d1c5388b8903865cd45d58bbe85fb0d5c5e142ad8dea13d40e5808125120bf437886f525420004127906b055a1284234929a85fb0bf459b42ad8c4a4e0c692929b27fe12845d28df90f562f0a127c1cb0de20acc00041cb80021bc431286f501024a84951868903a2198c33b823f2706488494d81cb0c76103430a82ad081210041cf80f520d6016c250824f178624f420b8bbf0b7257e220bc7a9178a1aa4c0697392d9623245c48b95165217ac3b2842c855b020400086f10cee08fc91082431f9e084c37a92a3254213d49c1929b055a41ac250840397862e7c1abc7af177d0ab6b28924b06861e445d280f504d108d65318a5b144a1eac52c42258c760892040c0810de22dfa063d09105824132040c00117f6000420182ad01022f044cc8b3d018e08d420b4081800a000437a84f3270613d427682ad0ca2100c1ab87890e2e1c2406383fb01010d5e00086250d02349432293ff174a0fec21540c7a0fa05d47f092d1259e5c24964802d018e18543ee88d106ad10d68ac901b0942454a156c403086a111c33b8679088210245e0843f20fa4b3c156849f2aad110621a86790cee06de5d381b717bd10d6000823f08064e0c21584350812) (ReplayFast.packedGroup 6 0x203bc2b9069901ae15c8a2a8067002c6ef40318002088c109803100b6244c1ca806b0e7e19d431686f1270600cc07b80ed232607ec03b92ef21e604649714077851e1102019c00b052600cc03d80ef1e3209bc178882b0f76219c3e78077095257dc09292e10c6e182c32a4125b09646d203bcfeb1fce18dc307865480d700c448980010016088c109807704861be407b80ed2cf201ac0fd8441001605d414780bf02ba4bba03bc22300ee092a03dc0330016049421f82f1007220ac41487cf0bce01ec254845925de616c878407b80f63faa092c40f051e02fc97790f325c60afc0ed4033a11a423c7bc8033211101de018891304460e5402d8001001600bc109938305361bb427681631306089c09280ef018e09540a982f11056205c293807684ab0a3c19292f527420b04b0540c7818e0e3c1794125844600c41ca891327060a6c3768163044e016c27689830002002c017821308720bbc4158817064a054c03bc2130f121b3c03b859704623fdc092805904aa0cd615d92f4864b0bcc207828f04aa4bd2179cf7904aa4242113c9130002002c01792a1251241ac94d84a108b61e2403b919d2f0a3fdc1138e2485370e5448993830002002c03e8dd683f74234847900d24ba182c3e5415d8e9639d2035d2a125124a7c8358417253500c6000800b0446084c1ca815d04de00c414d938300d61be407480f305720a4c1d984af00f759cc7c3406b84460e540ae803127060a6c13780010016084c33a824300f61bb40fd80e723260bc44158829102e219c454806b236e016417982b505750bce93283ab24cd0aeeb4881fe80d73fb47e28fe700d61a2c30a849b0d5907ee0ae80310536088c33a807b0dda090c1ca938304de0004005802f04260ae412f878900ee1e342dd8ff705d60aec178882b104e205c9bc83f100b207fc0fd85dd0bc60c549db92c085d74a847e790dd24964a7494d87bf10c60eaa03dc223072a02e4000800b005e1bd40b180e909da0ae46bd84511b0a36046bc8d7d233a21fc6bf403184460d940ae826f04460e54000800b0426196403d80e501d2083c178882b26c6219c3e782e500b200c43af92090756481a03dc15d04460e5432c8631019603241378001001600bc109825f00f6024407980f10dea1a7c17582f110564d8c331821300ee0cd4091988f13ba45a203dc3950cb20004005821300f61bb410782f110564d8c3e782e500b200c43af90c32412481c24d832485cb12cc7d7420fa54247947e7929d25361154172407b8dea083c1798fed00f63eba107d1e508be3f3a0aec20f044605741b2c4950df10576318815d015200bc11188131f9257cc0a9821306ca0bcc1d086f4895f12bc1d944bb8496088a25bc245044501ee30b86ed07463fbc7f3807b03bd0d961b28fce801311649b48008896b0b5cc8944b383be3f9a1a6cb690016360a15cc2b916a5088e1118ca104460004002834c85274a847e7929f253600ce305845900660a4a257d39b1169129e2538fec895b4ffc0d242f392260bcc37a445fa542185c95186f501d2033486e826f08be5a5a253cfaf06ca3f9c30b93031022234435886ab09361a247f486ed1fdd0ffea54920887af12b48f242218a6e088410f8fea846f03c48bb4229a4420ffc7dc42238452088c1eb8fb9244248b411b8bfb24710f5e11183ff2441088e11484a7043b088c10f821c84473f3c111928884530f5c91091c7045248b21ebc4ad07ae4792256c217042a4a2210cc05704324792254c0592c2d129e02284a5ae821e22251ceb11d5a1ea475944978f2e36aa0d0c1a1038d0de61bc8b3c891b002c6eb44859d6639cc3d68eac88b739dc73887a91ce910ae0058d54884f3a240058bd8881b0de4242440388920de60058cb486e314148ad43518ade61249d78378869b002c64b42fd80da20ca171c6490fb6083400b946f0dc90b4691b9267059a4baa158cd4f31f10a86150845b1fcd0a8622984551fd50a2680690cd21e206dc8614209841245da03bd56d00ed0a0e6408c910f5a322a0ecc9c713761eb44d741a5834a0762136d091209a0b3482b407d80064ba403e908e8417483c86182d9240908268159169036f18dc30886552bda59f209ec2090416005cb5840c3827a45da03ec49d25c5000ebc6849f09364222000c001000601f406185b90f1a1da43b38789254200bc0db862f04da4a7c5e0949f176a4e0c94d849b08b2128494e8fcf01e641aa136c3712d7906de000807d0b721e343b6847683531da4ab696bc818701f41418001000601f42dc878d0ed24a8401786ed2ada5af494e8411069a24f203ecb7f000a06dc017800100fa1b4436c86d5018503560e391928187018c0d6407d836e000c9508001091a1e24136929f0df203540d484492ed65d044cc807d20d6011494d80c321b906a60008003036e123406a92a104da4a7c30587890e2e1c5439f8213051241ac02d847d0c6619541ca88bf26fe219494d8b73084e12840d487ad177d0a26109860b08564e14925826f264623343dd865b0caa111c31b952924424a6c11e84591f9d0356136929f0f121c5c318847d0c924884b1e80d484db18fc33a847d0905030e7e7809d0185073ea37826c836f073c6c381b70f120a2400181cf2e76509c2dd8ff7250236f4150929f17be1d2c94442a18d0608fc94483152441))))) (q (q (q (ReplayFast.packedGroup 6 0x20b4bfd85a90a1a228438487b30b9e22ac45688830cba07ec6f88e791ccd07ee00581430a0d072e08086f90352244c079824c835706ac7e741af8006040437c809d00b603a4bd18631270606a4025823d016e1b6403182130002002c0e9878906c64674088862f04de0d5c2ba8149035e06ac1d984910642361422c96dc83574374944929b253e1d2c13240b782021be4001809d09da5a3c02d80f501d25e8c3189383009606a411e86490dce1a6c2fe85ef00c6084c0e987890d9e1e342dd871d0e7e04440d5945f016e03541d991b31f46099485b41ab842200640369667295e06ac13f89c1236106a6001809d03520b8c24141a98006027408086f90352072c02d41a982021be4001809d0352072e276968e8353000c04e81010df21924318804b09da1b9c2f781ee82b70d1c7e7410180060274000800b03a61bb40fd8213047e19d433b866d0482244c3188fc908ee09bc0d4817506ae51bc1dc888100aa0404a7481c7041e05240ad82f1311e20ac21281ca8353000c11f863108ee0d6c4898fc904de1a7c12082130c92000400581d32d1e08d43c481a9169e181c38097610b1e1bec107967f04220c4498082f1020a20ac9b1883505ca0bfc8f9875f258107ee04e86ed000649f40fd832d01f907ee001809d03f65a74171800d05b618c20fdc09d0dda000c32481d303f65a3cb4e967f003a163c5a741fb856618c204ec6f1013a000c489823f094a0034b4e409d80061bc437a81d3074603cc04e816301d259440fe81fb04265cb4bc28881056e09bc1c480f31f9e3ebc1018fee83fb1bc40fd8675059507ee378956d0dea13cc0b180030c8a074c340969d2d5601bc03682b70e661e242cb8a2f169d072e2538fce813b000c37886f50c8a074c318823f0c4a058c279809d0d0106be7e783471f9e34141f8417587de063a0aec6452d3a01bc17e414b8c920b8c7d241418c8a0c4a083c2d9092d034eb41875a813b2d3c3f783c3035900fe39d95788063517c39882108007088c10980010016000c91d9221007e1cfc018809d2472091c069904d051e041a069c28d0495027601882230812000c91d80010016034c0a080e70139050611180030062034c03ed68b081100c601f873f000648ec91080010016088c109803112264134147807d2472041e178860b020d01f60018031209a244c01f923b0002002c11186750cf201f47394031800608dc25d803f000648ec000800b044600c402080f30cea39cca71844e813b084c04e403f800648ec91080010016088c109803f1226413414780d32472182c916874b05e2041e41588290f7622a432d8655088e01f4b3740d3a4764884826828f12260004005821305e220a445481752886128403e923708d248d201fc0d3051a00fa069c003007e48ec000800b0446084c122840901ce0276b289221243a09dc86682b90a1e223a01fc003247600040058223013a00fc489904d00f6090c91c922d0e960e5403e8e74807f0274001923b0002002c01f8e8d0ece1e243c685bb1ce60cac079844e807f027401f80f30df100fe04e8041000648ec91080010016088c10982430cda19dc8e383830c2e52a4217803f24690276111824b000648ec91080010016088c10980311226413403d828f0cee0bc441488a902ea01f62509383246900c61118003048a0e34001923b2442088c10990cd04a6594490e4003820e244c01882230006090c20480f70df2025403e40038446041c489800300621024b75824b013a03bc33c807da70601f46fa409d8006088c018824b0cf21994b758401081206e4083805b0002084c0a080d3013905063328fa5272e1b94011847c81a7002c0ff409d81fa136c1cf891300b63d447a692a11f9e4a2483590dd013a4a8c7d283d105ee072c6de929b1d5a3164749831b08ae0c5a04ec09d00b20b5cb4b86891032284411287d10fc612e43c984a9137a034c2ae814b269a56f2001c107122600c4000800b0446084c00182431dae0254204840101ee057437c81fb02820afc87890f321ce18dc3a5860b0faa0f120a0d38300fa3642001c2230006092a017c5bb0f1a076c0d74003820e016c0188401044e0a4c001863f03fa5a22001c2230062041c4898409044e0a4c077814100b60004005802f0426031c12a82f1105222a40018fed07f24bd2001c15303c618940ba80032706592c14d86670ed611920bac6af0bbe1ac20a0c9130c4a084c950906b02824a74029849f02e90a6eb25878c82eb10cc0ba84a28527088c083805b044e03f414d80010016084c14981ff818e10e412a82ef1056205c0ff805d067a0cd2149d2a11f9e437414992a2853718fc7c484e726850a4e02c821305ae1a24b5a8224844f001401841ff9f0e0fe487a41db8b760b520aec21325424a2494f90dd02ba1d2c305805d096a4a8a0aec05b04264a84944929f21ba18dc3a5860b00ba195445e93a1291e0c4418a9281308e0dcc00f830682833f3c02c815c820f00c41468223049600c40838031044612dc20480e70c4a012c000800b005e084cb2882b9270a09bc0ed92a1253a492c17590dd0d161044219814103524a8a0edc2f11056209c40b937907e201640ff82bb0bc649acb3a90f2835316ec0d4878c82eb16ecb9d415da5424a7494d80bd059104962aa83088233169c1bb80b30dc900c6018807b8066) (ReplayFast.packedGroup 6 0x8ae1138612845307440ffc07b018f1fec51340bb80be08647468ed70455017e02080010176017c3c881ff032608a41f38239009e031a11cc24b055108a605d805f0f2207fc0c98219049610320ffd22124964a8c7e782210685031e0c98229018d064e110823881770864020800100be02ec10e819307ce1a0c0ff804f02a61d9c9858f8903a201ec13684e700c507fe02095550001064e020821900be087405d81d100020764206876726163e2413680e909ce03bc031826900f6013c0a940bb80be086400092212546064c7e780bb20d61a0c1098f2910321f4425484472efa19049ff40bb80be1e4402080010552084c0ff405f84323a3411583e706ba095410e80c7009e0bc405d82e91056205c02f923d056a49b205dce8d07ce031c02782ef1b0e0ba44158827102e4de4251805f017648f4936825b00b20c0a13bcfe71f2e14147f8426da7fe150c29981d102e611e403d946484cb09d47e242558432064cb5b425381ee102211cc2391f710866002821884530bc4174882b102e017c91e926d25e20ad445a409ba0364224282909280bf3c9402f404f844e0bbc4158817009e09d404d421d843a08a211dc6bd02210866000804103a2086410fc163042d07fe0ff9220843301040008219043e084c11b823b0486093e07686f6844f064c1368275044d08ee35e81530876066400580c7a0d6031c82642378d7a08ce02588f2843f000435e81530c560aa40f681a5008a0664835904d043e3de210dcecd09ed066621d800b017e116a020c0410eb20664119807d043508ce33a83290ded0666020819900fa1d62116c0f30ded08ae15c96b6844f4874160926c83331d64020819904370ef40ec41998eb2058c10d819901ce0004112c6bd044705ec0a9419980020ae40cc421b8eb2000435e81530432039c0bd4219857211420ffd24b25460d0c7e7405b8e22086a020c1ff0eb2010402d8c8c8083001402042179a5a4ffa107c6bd0001080e31383ea83ff1d640f2805683f74cb4c5141e581e2076ec499168808301040ed84032a3210320edc75900820764072805683b30ae4309409d87ae488202dc2b901ce030a020c0410556058c00086b30d7a1ae40a9805b2a320a0c15c80e90dee06b401a405b813a016c4bf41ad834a05743398cb3195a138c655409d834a50842564041800202a4377817300ae1acc35e809d02a60ae4ad580412a3206669ff8d2d137626bc3d789c2808301040b981d908a219cc15b808f0131064e910924b059a4a8a0aec00b0891042632f867d2991030694e837d246d02a611692212c7a4a7a02bc21900ae488204ec6bd02a656ac07282190332471a03dc6bf07b5016e4c287af131500be99694c8800748f4907821725a1000603d8003005e000420083cd07a206eca8c80a9000201ec0178401079a09642e487890d9e1d9c9ff82310c5e1cd438e4001805e02a403d809d0002000c02d80c10e5e0424109823f047a5b1cb7c86f30812039c0ae414182aa3282060c0a900b600bc03d809d00060504109823f047a10240df81b901ce10041e6805b009600043c487672e761c24317829b0b7606ac19b84910182239c58b402f815201ec04e8001000600bc0c998330282084c11f86f3081206fc0d6873f0e2e0cdc091843d22ae456489c901b22b61a24305828f0c6a1954a6c86aa835b02a4b288192828302740a08ca0832700bc054807b013a0004001805b0212084c11f823d0de610240df80e701ea0ac40aec717066e048c9c0843d035644bc8ac825321510426054824f00b500be054807b013a000400181d30f1218bc084983302ba102420096b7037e06e40c983e5040a06b42dd802f0f1a0a043f741ad866e048caf0843d30d6456c85482c72271064e03d80a9013a0424b288409037e00040ed833726fe128c091843d0869057604e98670283000c054878903965d02084c0a9013a1e2431786cf00f6000c0e9805b00965dac109823f047a102407396b7130e06bc32486e30dbe5a643f7848b299a08c414d84a3066e06acb6e8491021102a64898631015201ec0a0815d272e1b940fd415d8282244c318807b013a000cc19815d081210040ff80e701e203d44c386790c8a074c3c481ad169e1d443a786a30b16163426a8cfb00e201b4440415d800602740a0891300f632840c9815d0202019c0209683291a5a820aed6ab06620cbc1e48ed1016e0e4429685ef02b9064e200807a8283244c318807b000605040f281ff0006027403d89130c6205040f280a90c8a0904204840101ea0f341e883910dca3c1c44085ef0d42032c037867b0f3e14cc14d84788283244c03d809d000605040c981ffad2610220c9c09d000618c4c19807b12260504b5b87890e1200040e98645263e0904204840101ce03d40df81b9073e0a04bba8b4f0b76128c19583372e02064c67e8881278a10f422241939426064a0a0d867028207f6146810083f71cbca8b984d0ee20e4203dc09d00f507961719739301a22ea0e5c00d008a5a740aa41af852e0f3a0d4d80d2af105561fb929f251208ec7e74101845647947e78233253d0276002809c816f05541a98f4e813b0004005800303a60274361864902021be426d81a9042602dc3c885c90db2018cbd181af07260c044c1826f039608f4231938303ca14b42a581ab27f60ccc17881f90232)) (q (ReplayFast.packedGroup 6 0x4e009823903fe08640f280010496091c3798091012a022c38b9845044e0ae4128c0eb045508e60f281ff0002076c12582470116004cc22823385723582115c269052108a621382630521089e6d58da30f5a360a086d32d0219088619c950e84330794009800100063a3410c853903b50866009800104325adc10ed653057108660ff824703c908560c98ca0841333146658cbf2f32106409541e5802632840ff81e5000108063f78707263107660ec875313124cb20ffc0010a72000a0f2c0a90c56070a0edc40901d6092a0e1c0a9032601140f741b781d60b148c941ada65a4d6a0c0d26904ea4232009c00500021af4009412ba11248d490381b725c1004e000800300263c640c0812b01ca1d620c0c00300021ba40a980131e3206041259628834b002c5478cad195632cc1458cb0832f413415a905683031ba40c986eb0d261d648ed8035049206941a882a5054232ac66087ad197904b6114906a80bf042420c819703d1004e000801300be04ae022823a80bf000400980030dd6555407e40138002000c3748247002501761389264807b104c20a812c8027000c00086e90d7a004c0a980a91a4e3b7405d9041029a11243bf800b025632b405f805e8027000400186e901520ae414140038002004c001803d2e724d1c02e413f97e6236c054405d8026000434c8003007a5ce413381d5050201ea01ec0130002017401e965280bb000c000801303aa00f402e80af02ae4d1c3b9951703fd017600180010026060410982810d3207549ff807b2842054c240956d0c4e04fc02e9040830300f4001951902bb1084054840c80bb01743a2812a807b0004009803d0005010634c81d5284261349a3403d83aa085c35e802302ad000e000801300060104b2940038006091c01e414d8d32060201ec0030152000c02098670002004c0ea8699131200f202ed0410c12189c095805f029a488495190dd00ba12d20a6c287038500f6101803c8213116c6fc87ab0f5a3aba020c0010026010414e80c38c564e3c0ab40c1a5360a1c903405fa0d64134100900c80b308248da40418006091c002800301520af201ec40b0de5000e00980010006625c14e96530dde59445aa80fc800700f402f80030812004c76b8213018609bc0008d2707ce595407b810900b1000e06180010026017c01e80411a4e030412996550002187c009826f1a4e0f9c0ea8ed70812100402c81bf03720e7c001821881835954239986709460534060849d3121030e00080130082030a084c09d08720bb44159363102e04240ef91c7241e5a5c8614109a46a0ea4972409da3ca08a486e929b006e077cadb985880070304c48849d00720f9c76b8003013a0d3c17688290bce61641564059a0d64244826814d067a4032020c005007b017c000861f00261a640ea815d0082595408486790cca024401e84f701da016201ec6650cf2599439f80010c3e05cca02950f265a1fbc24286fb0eae1e2c298858f09a2109c0918e9704e6455496f92ed083200f2084c05f00820004084965500260a8c2019891029a06b407b81da835b030424e848482130104000861f26ee004a020c15d00be004c02080010d32075430f86ef02e6197c30386730cea042499687ef0762164c00086bd0d320754047945103b603ac0e381b106e611b4135415d80be000400981d50d4e3a3411a86bd2caa054c0ae86630cee2a6c1e58091011606b421d819900160c34844907d08b607a420c82510e8e39b20d6ce8d00021af463e415d80023a3435e815300be06940f28199029b41ac82682152075017e122805f00ae3282061c61f26ed02ee78b8f4f050e3baa03ccccd020603f40df81b9019e2a5c59e8be902d653043fe93072a66217c08a93711995017e00086bd0026000437786991a4e17a407e40418ce60004377867503aa26a40ae8cad035a5e6465895651955004e02080010026011402f862b03a208ec03c97430d6e1bcc4f6840a80f301045fd8012809f2da455d94971821004e10e824b00be02ec10e821301860f9c00080410c56074433c8665081206fc009826f0d6e4e0c54e83370246013c27b80ef00b30a043f7932d280a1e2c3ab858f07e5013e0b9932d2e4210a417483f90441004e10e80410176084c06183e70002054c0098227009e48849518fcf20d64a240168f2900b220643e88079029a5d6c89c40138176017c0208409037e19e4000862b03a202e41ae82b905022da455d835f1b3a36340098d9084434b941b892f6843b0004020862b0176030c02f81d1043a102420081bf03720e7c10c80ef0572323210cc17306be11ba0ecc9892809030e000804100be5bac06140d3808a034a05dc05f0002010431581d12a3202ec0ec804504761bccad186b70672102a0ecc05f017654640ec81930496100a0c9c221032648820ecc0410176092c00080c38d7a58a205dc0bb03b2086407780c30c250866020805f017608ac10c86790cca000435b862b03a205cca02932d0fde1d5c3c585310b1e13442138ea505a2184a10cc04117f602ec10c422b817607640208153046608aa114d29b093a4a7210cc05f2a32087420140bb80be546400080410cea1af437782a902a65a9c10e815d035a013c94e405f80820744000805f008a02ec10c840901d60a0403d8110843302ec020805f008a086400082290221) (q (ReplayFast.packedGroup 6 0x402c82a301b9015e0f582a901721a9c07983a309ce015cb328b3d001632b46598caf2b0a32c2032d64b0ba10166016801f00b210842068193036e00b400f80590842103405480010c56064c022806a80b3000c000807700b23c6440685e080b3065c00080030026007c016807700fa1cbc39f826f013e019407580d30152016204fc1970002000c009801f005a01dc03e819306f101f605893d50e5e1d9c2e486930c3e18fc0f588c30dc215bc25580d903ba027c18c808d30465a2408c9847052a01f204fc6930c7e01fc0818411028d01de0008203032e000400180130b92007c016872f27aa03f407f809f0bc201dc14e81a4813f187c31f81eb11860c6423a84670956077404f4197805a007c00081970842103405481930c560114076806b83da0a7403541978002000c009801f005a065c0d085e10c5606960548378834300040018013005a065c12a80010006004c016819709ce06840d2800132225994137873f005a0a740548208834b00b416e87588343000435f80030026007c01681970d26064c25586dd09ce07642b98565034a2cf20cbc6930c3e18fc0f584e708e2018c2f084ab31cd04fe8da91a70e9604d6745800b17bd04ae23d82a11cd63a843d78e9c8243163c0ff40dd803e01da016c001005a349c00f9555069a0ef415c407d8efe0802016c00301ba0004016807c81bb048400f802d14560004001869301ba1b8431f8647043a04d478c812b04960254075842704d239ea09ac29d025604d404a847b08fe158c9bf41359d4a3a7475684dd1d7504ae225929c81bb000c0008013003e00b451581210dba087426780d901be037431581d10b9217840f1809d09fe180c39a83cb005204ac048809504a104ae08181c7026a15242b88f8882430004001869302421b8431f813f0006000434981210dc218fc00f802d1456594c15c80ed0495048600f802d1456004c00080030dba132c27382b92efa594c123409d818e4c62016c0130426000400186930e7e4f5404e81210eb2065c370863f0492021404a802d2d1202bc1ec80e2805b18cc519991104de00b409582892ce248e48268823246d065e090875903aa027400993d50ece172400080030d261b74a5e819701b21334b448f19308e0dd435f83b104622714bcc8158832f00f4996835503ca134a090c09d0026000400186c30242065c34986e10c7e4f543b385c90496021467186f30a5a1dfca679349034e038a0cbc00101fa022c04a9845057236446cc8da309623632090c001013a007c00980030d261b74090817981b2037c06e94bd0dba18ac0e893d50e5e1d9c34985e12706078c0ac932d138a0804a9181cd060a0f720acca4519ae28dc52b84190859051e996948102b104860e8803d01fa4cb412186f2813b00040018693013a0484370863f027f5c141244121813a007ca5e824501ee024400099112cca08aa04fc1a10a910276009800100061a4c04e86e10c7e095204ec001003e000c265965300ed026e31585e080ff1a4c31f81eb0dc2133c1b7407d848e091431f977e805b0274835401f80fa007c0098003000200b4b1c813f000258e415496532d9662d4a138dbd081206fc03f80eb042901fe15c80fd1b5235d455d8c1100e6564ca63402d805a091c000965303b608ca016c07d0002000c31f977d012a0914009800100061a4cc5a863f0dc201f4bbe972f0dca509c461986904de02542238213003e0f9c3c8955503c603f404d807f2442492c7e7906b0952027c01687cd0bce0314096937f07960ff203fc493032e36f4178882b105a1f3c45084a900fe1ec41a4922c81370004aaa81d1012a111c10983e7135619c4a9183cb26fe284c4a08337024614d404d87091fee044c0b481e722924dd40bc409bae4210a404d82e710561f3c254827680fb004c00f8001000601f4090813f272e1a4c31f88c303d61b842b784870eb2032cc7f828d128104869cb862b0552594c2f096cb284e04840e1982304323234b5c82b88243509c9cb86930c7e0864370407da72e1a4c10184010bc2051c03e82470eb20914255863f03ba3b5c12c86e1024207fe269877f03cb14c4a3e4147840617841378693081206fc20083d107a61cbcb638213272e1cfc1f385c90f220744b29938331fe0cdc0a386f303b636f43d89863057208bc45094b2828f048c31f814703ca1d44c8a932c83cb5c8421482b524ca44bc282926e828f048c39f81e4824317243cd8118803f0004001801f03fe08e427b8367024204fe0548ca082430004b298121057203bc20441218002000c00f81ff047213dc1b38252803f0004001801303fe08e42e486930dba132c26284c909ce048412d80a9027e089c64683d30f3a1e6c1e683d105721b941338017003e008c0598409037e051c131d319046213fcb69425b8002000c0ff82390242132cb2982b904a73234129819284731a4c31f8b572ef907fe00981ff047209565ff84f6847308e40ff80030996000c00986dd272e00043499427043202a411386f30efe148c99642198dba1a4c3158218847307fc090c1210811089e0ea82b912ed08660e881ef002200541839551265a4fda0ffc00300021a4c31f86e10996004c39f83e70f22139c0f588c3042609bcb74833f066e06fc07b846b048a61bc14e82b9024607964d5932d2e420b9c41688a10f61) (ReplayFast.packedGroup 6 0x17600c80030002192402e86eb023d017600180190002052c3ac862b0bc21924106800d3045016627394cd0ade00f42c781fa8097192476d87da806f0204951401f8182422200cc01f0032000c02c8037048208b201bc0010032016401b824d009608ea01bc059006e007c00c825f0006000411f86750cee017c69381530006191432c805d0006074c000821715360f2c02ac19d00a9017e002801880bb481c02e929a80b300dc00f80190006001402c823d04821bdc07b82690002054cad58edd017605343bf94e50d76378202dc0010d72000c0e9860700260f2c02d40598002006400f803702a6084c07e86ef09e609349c180c300b1016e02a8199211101660d581af0302008c01a874b07f6075c022405583d2017c027ce6f0f5239b2022c60f0cb6195422c86351fdd008e0119088806f083c00c402da112481c970802d253500d6968907d1e4a497a011d2e51e4a499200fc0010032000c00f8022805f1874a54401f8db2172437586e90c921a4c12f81d30d721af48ce8a9b00260ccc0a9839309fe007caaa8e3f03e20934ada8071012215d2016c0372bad008e0018001268a171c00c86e90c921a4c12f81d30d7a001454d801309fe11440118831029a58c43bf87748047074c324825f15360f2c35e81530d261ba400986eb003e38fcada96dd2aaa476c20380350e96278200fd5ab047a03f200cc01f00320a0400181d3000254643b393ff00f65e143258023145608440d7801702ad008e0008003003e00649ff864b03a60a0403d81530a8614cc3b397852e722084108800d002e033403395ab01fa18ac11f94650d82021c10d401980021a4c0018649003e006437087670b92074c01180c7005a349c1c986bf053a0274a1084ff0f4200bc3bf811902ce1314a3780fd00ce5292016c01f0ece0004349800303a6011435f802d2b95011601180010032054c04d84070bc2230c31392f3026900b600f8019004628ac000869300061924370821303a609bc04e86fb079600b4aaa8e3f0196032409496dd03be201c3e3802f0e020114188830f2ee2041402782fb2345013e07881c701265d3a022c1290c92084ca5281f100aa019cbbe8447009d00be34986490dc20d549fb94cd064e5df40f8402d8eb208f49bf80fd2dba139c014c135084e1ebc0158e828047007c001864900021a4c0e993d5040600a41c981f900ae007401181cf042100a600082030d26000c324801f0dc252f40148603082226acb6e835919ae106451b40298002080c34980030c92007c00c86e1297a1cbc0e98013265a00bc1af823f290204843ac80f504550066001801f00021a4c32482cf0f3a509ca52800d003a01bc014806703a61b8400c8055002e62d40dd96cb07ce1d9cb3485c9042610240df8183005a555415b81f104de4c640ee977d08620f2c2238337278a011409496dd009f3dac0ad4045b11e079c89c9153222a364420f94a8805b1d6407e862b09ce131413185e0805362d4a1381d300264cb4a87984327ed007e0008003130e01340e9801f1a4e06bc30996b704061004204835f073e224c0df804f066d007e0008003130e013400f802914660112014c0010006261c026801f069a06bc14e86bf04de1a64746821303a60d7c014820b00b217dcc0b8095322200b414c405983a650149968013005e5144a4082410b2603e40d881c68053074c34c86bf280a0a740fc80570bee191410282070e62605c3ad83df011614d41ba82610052048c089402d805a4a8c0839298805b0b1c16192dc803f55f40008003130e013400f85f50d321adc0168758803f0004101800303a6261c1af8337081206e420089b9009a5014b63958b003e1d6436081f903a6080ca0281b900ae17dc322864d040a28f41a5875b07ca1dfc07b852d0a5e135c0534057a80a4cb4100401f930e074c101940506be0cdc20083e7009a084c11f86f300261d6c384877f040a14b429783e5003e4e640a6827f035e05a45b481e726e9007e137829d003e06bc5b4404d83a61a4c32489fb17ea181a022ce8d005a1d641019376805b074c140805b0c5608fc11e860701fa1a5ca3294db1a9e5c0a00fc123087a456c897913925f642a2009d32d0de5000e00f8001005a015c00182a91a4e03c41124003803e004c00080030b921a4c022875900ee054c0ab8267130202ec05987730b4e0754375897d0d721dfc19994732ff5011602b802d003e000431580450099015e016801f0002015c1548d2700b20196073822480b3004c001801f0002015c69380b90dd2064c01686eb12fa1b6435382270572322c643919d0391015e0008003003e00b400986eb12fa1b6407e810300ae1d6435e8f1880af0744315833303465ae4026c6bd03d900b60098003003e1b6400086eb0dd2013402b8d2700b2039404a80f100ca088c69382b904de00b40e0800b00d5015e0098003003e1b6400086e900ae01941248759010a03acb4480af02fe038a032c00100ca022cba1807780021af400f406b9af65fa46c04065803e000400180598dd2092a02bc01f0002000c37482470006007c00086eb01fa022c35e9742809b001400f402da53a43bc9739673246d007e016801f00020164154815d0002007c0168059055206940008013003e00b402c87670006187c02b806b01ca01fc71f804d00c901ae00180011186)))) (q (q (ReplayFast.packedGroup 6 0x39f400198fc805301840b58c48802f0b7c2dc801930f6005c1869495003f13d401940178b7261ec00c8385002e002c6ef85b9293e61ec00583851a72007c0118061030e05ac0b880bf300230ea011c00b022e2b0a00fc00b1ba9005e0058aeb1ce634e400b8c4680332e0405a801916e500760058b808027002cbc38013183100663d58b82802f264c3a38012802b5e1c9864013825e05ac2d9811727c25112006c7232639002618683a680073a3c6c2400180060034004801300d25a7493e824f00060024006927d007e00040098ed7002a01a4b4e8f0d1d1a100c072945f0eb24d1c0758f9b00b2035200ad3b10c9617b4034969d24fa5a94069803f0d7a3a32009c00300120034034969d002649f4000803f002a0aa4080840301d21bda00ac0030012003493e803f00d25a740098001002a1d640808b550d7a100a00ac013001200040aa84030d7a01f2009c005001a10240738003001a002493e80692d3a00fc02f800d0012055420480ef00f10026001800d00020024009801f1dae3a340e9801701da2d540ba817300f5004e00680130002005400c80650eb1006635e8b54802b0064006801501ce09a46ef4019801a0d7400ac00d0002004c3ac934700062d5400480690d7e0054746827902ea09f40204015801a000c00080130eb24d1c0348cfd1101004e0068001002608dc0098003047e002400680e7081204fa009c001000600340048013000a1af40a9801903a600540b1821708a2066482b829f20d5005600080130d7a0034001818f002a1b6469b96b9022100560068003000251fc32480090026001435e81530d6608fc11a845102125194ada812d05c2016a009c0090006003403480131d1a1d9c00a93ff2f0a078200ac0090026000c11f80010c5600340e986930c9251fc063860707964dfc23d802925c204ac96f40138002000c0068019047e002410980690812100407781b9002a05cc01180130c56014cb25823f00d2074cb3d804726fe158c1e593eb08fe038c29e864d015a1a543034013803a11ec009402387a207849ff401380265adc251812d006a0dac3a584591d41005634986490dbe0f440c740098002000c0068009002a007e35e8b55002d006614e8b54802b0024a728675049a000c00680190426074c00086bd0d6655544d4823b002a0d8c3bc877f26fe054c5aa864917de536c00f852d0dee5aec00780ef09da004c13496b9091e169c0d38de3006e060422c8dd4803f01fc7e7401d9f9e3f147f78f251ef1006600280098002000c004820304821bcc11e8213001a074c00b80ed01ca025404580eb0d322d5476b826904de289c7359405236a1d6c2b295271d0600b420e841b08a60ffc94e40098002080c006800303a60064bb2824d040a5564004946f268e1d6407482a527aa546419386931186056402b4009801a0064bb295590006081412680090002080c10981d30a720d3400e8327003e1d647e380e901ce05cca2983e915da39ac1af80751c7e02f48b4817b005e46ca00fc699268e088419c833a803b0004101800d0006074c00e875901d2039c0b982691d1239ac1af82731c7e1214015842c803b1a649bb833900ad006600480190006003400095190d261924a3f81790dc10066001800d00d2002400c801d040a36f46ef83f5012d007611f86f30e2e00c41089559045100660008003047e1bcc0049555001a006432582050eb60f8c2b780df034613dc08140198006000400c83390e221c5caaa8213001a01a40e98211265a4c64aac869928ca1214009862304e61064015800b1769002600680010802102407380092eca1d641e4934680130034000800300125464a13818e80131024077823f05621bcc38b93811a9e10040d180e707ce1cfc10981d30032007410283e506b628cc13796530026007c7e7929f025a002200fc2f11056209c3dd9379008a4234934836b04ad00760b98711265a4c6434b811109a25ae200cc69310a1005603b80150475005e072823d0eb1004e011929a801b000400c801f0552000c0e9801304be007469381af001a1bdc0798101042e0014141400d8032000cb4e8017001a000400f803b0025007600980010032007c001864905f20832009c0190006013401f80010032007c15480030d26192437096a3041a007402a8101002610340258bf280271a4c32481d300250156349861f00a9013600f80011a4e00641548003130e01340d78613191a5adc0fe86450c3e5a74b55867f00da1ccc2b780b680b3046c8da40558c92074cb1c805903d5007e033805d0502000c0e98001042e019c02e80010006006403786f709e601ac038815300fa1d6476e813d10c220840ab89812a721db400b80b3003e08c404081010132517c02a40818892002c6568cab083232c203fc2651ef101f6b14800080ef1acc0094071841e019a037c6450dde047a035c00500cf017400c800300ce00fe01f93fe80cf019c00c8e8d0002017430981af0d320a0400181d304060d7c03594051eb21d6c2b7822880d7080c14081d30c8a19fc2b7810d0d6e1a6467f875880cf017400c80030352017400c80030002019cabe820300020a0434c840103f201ac0e994050de61d6c3bf87790a5a14bc0b38cfd2d420502035c1d30c8a187c46d80570d81019e0018001035e1d64646862b039607ba02fc15530cd) (q (ReplayFast.packedGroup 6 0xd6019806315c213a42dc9457318e15b402083ed00c613a401e80cf28aa00fc49c8a21144628744ae94c1022e00d2020c013001621c201cc013046900ce019806314ae16e44a3800b2b8e289a019c0130b9a031c0068946802700e400989190822599401940398072004e03184ed298626ac4ba83ed00260104023804b000a28944ae8939078e04bc021404b802625d40254047802625d4023804b800a28b2023c013008e001451240478026011c0028914808f01040098063135625d41f685c72da200144ae893913f20f1c0998043824a2882020c0131a3a001450e401387ce01043d680128083002c4ba894a807f24540058900806700cc4a34039928e002c513403780162c8c1d78b5a805f274c005892e804f001401780271c1900d618587fc805f0714b744027b0d2009c5bf800d153a384a013c5cd280661a401385bb07365b2c167973b073e0f2c2918b7f184a2b3c4f58df517f200bc03d84df0dba37fa013c00d16fd003ec5a8b7f001a610400740118022009c08781448067003452b40319706000c708402f8ece0e6c3c68523263100b6384801e8043001c204400d800a00341cb89a3001a0084c5a8dbd066e38540018c2502d6552c21e802c804333f4006401fb1aa4cdc0da400d800a373c00f8171001a1d9ca508337087a36f401094f9005b576c6fa400d9b9e0cdc70a801f0042173400d800d159d00860018c24803f173400d986902a500361df876302e2153427c85af0b7a045ca75812f17f21ff43ff95db260e197444d87ed03120eb405081510072115406287d710ce26b430c8422800700840068bfd000601040058de280070034001800b0082007c3c887a9005a145406b8a09005e38ea016ca631452062a010c01f0082005a001c00d0a2a17340068041003e1e4401087a9001600cc018804f03ee000c258802c806301043c8800b13a600c2019c04100161ea473a87910082002c50f80308043002c50480208063002c0068041003e173401081f700c600c408a8ddb001a63c406781f70082002c0198dd90d8e3754c7e8dd6806735f46bc80e11af5008600580211c7100c62b9813703660decc7898f306460a9c0af836906e60044072884a803f007c020800b13a5007e018801f001a00cc09b81b31a1e25d4477402f8b761c5cb32940d0822023a00fc00d006600c401b85150b9a010401786bd001a002c0d982851bb6002c6f08dd51bae376400f80350d860454a9593fe806f15cc1b1947c806317340208031059500d6c7e96c3033d00c6020835b00420032017c35b073a5d1c0004021805e15cc0d981372a0a0584044803107be0082018c02708221182017c1370366343c2e580372da200d200dc0430061003e2e6957c801b00fc00787670016275456189d3003637847c58ddf002a36c414281311aaa376400683d929c20ee40bf831f066634b4077830d0df253c433584e11ba900360988559001616bc6e183b51bae137c6918fdf115601cc41b8883001a07cc0fa802f192e55ec6ea401b807e002c561800f0ece1cbc7c58db131fe376c00d80551bb2504c6ef401b803604c400594f12a0649fc1a28709192e1d740a1403fad96003e025803f008200cc2e6800b0596378c0058db10e52274c4ea8a9f001636c4098801b0ab216bc2e685bd1bb60a442798673305615bc384800f29ad00fe02383d502fa00cc02085cd28723e6c07780eb0eda359c1f682cb0e66014401f8052808f01042e682cb0e66010402580330016274c00d80471bb601346ec805326b61c2493f805589be375a029c04100161734148404d8082002c4e989d50e6600cc2e680df05a6013414840479352011c1ce404d870206b2025c04100162b0a023c6bd008a4dc4b3281272661011633997a280830014019c0410065006e0058115022e006a020c1b904b9007e26e801e8033002c00c400d8692003200ad79f002900feacb8442807716b41b04037827605b201ad753080900c61c58000805f042c16b84b0805b39fc3d48e7c805313e408b83ad112e11340a8402587c2528a010c137004a51a2009c94500162892007c073293100260b5885e800f0b7c00780330026344400381490042003a003c00f000e3ed40058de0800f003c005873f000e4ce400440178016370a003c029001e0e1400380210016005ca2b8dd4800f001c007800b002633a4014873f1832140c09180230ece002c7c580150b72515c35e87872a7a028c8a64029891a003a009c0430b72004c2b5948a8027003c0058de1001e0e14003826f073a16e407d80130043002c22e8ac2802751bc0a4933900260c32007c0070ece003c0e2814f0b720e6c00284892776571c44587872bc21b842f695a8801f2dfc2dc949f000e1d9c57084f529164ce4a61853327fe1b0c007839d0d7a1e1c3848b8116ee2dd45bc979b16f5003e0038ae10b7261eca45853327a61d9c29685c527fe1b440b286d50d8613d4a61933912ea527ca3782af07320db41b48a1531c2003c01080ab032a1e1c38495a3014a006413d401f8832153c21b82f4802f05ac1d24007803e001c00b401f802e530c00f802880573eccbcc86f88053005c2b580288033006453540298b72522c5bf401986822dba00bc2df002e006400583850b7200a4742949509ea04d2014c00b293e39b4c3d8aef1cea045c00580290baa) (ReplayFast.packedGroup 5 0x5c1c5838716e5000e003800305be00ca001c01905be00240258003008e05ac0128007070a0abc165946f002236c2004c0250036003c009800f00320b7c0278de3000e012c0018009038e011c0b58025070a0abc0148ddb2c4213f46ea802d1bad002601280090096000c023816b05be00641c2946f1b620abc008cd550022600a004c025003600c40048013001d00c616f80308013006416f8025055e378c0258003008e05ac1c28009005336c4aa580118ffa4c1cbd58dd680130b7c00c8de30096376c007854d0006011c0b585bd070a1ccc0088ac3025e0024a4b88e70fe21fd43ca87090fda2244014804880231ccc00d8573267e62cc4ac945f0106291cb4e8010804b0b7c00c8025008e00ae0018b72804b00646aa802b1bc21ea46f187670322009400c8dc307762dcc0158de10f52378c2ab803512164d44455800f0db237646918dd6806b00640158de10f52378c0688dd9076e003a015c01905be00ac6ed804d007a013c6f183bf070a2dcc2d79371022a23a44ab8ac3023a36c2015c04d007a006416f804f1bc60efc3b18b730086003c40f85ab0a0605dc00c85bd070a375c02880531bb24c1c49984ed008a06340158dd5093200d2029c1770ffa22b448494f931aa2b0c6d896211ba901462a6831d06fd013e16f8019001e0106397801b2a32504c02086c31bb2375c2588dd4809b011c001804b80320b7c5b94049a6b6375201ec01905be370a018c0070595006600c800700761eb4018403b8f5e002c5c0801b2a321b0c007985d00822de45ba84b116ed006600783e70072011c005801916e205dc3d78b81007a002cc2e8b7900762dda00cc00b003200f63d68b82803301243d7800b1702006c9ea946f06d2006401e800e80930f9c02387af00162e041c2946f055e2dbc01c82e1314a2de4c2e800e808f001c611801b05be30643d687af001e30a46139519008261743618c1b183a12c460f4017802e2dc2021c26f0739004e00980508083004c51f403f8026467201ec013268100be0099732804307140104027903e1e2200dc02f000a003e01f803d159e006c612800f1c1a001c0138153037a52d4a058dcf16fe048c024838b220900f600d8c25001e508c706401b807e2dfc0b5801b159e2dfc0138153001e38340a789211c0e01246f485531bea106405f88e28037003c83d8e0c801f00fc0078dcf004e054c2e6801b16fd003e01e800f1bbd00fe6ef803d80162dfa01cc42b16b500ce6ee800b16f9004e00989f1007200cc03184eb292900e601980130072031c52b87a90b76148c52f4039800a25d401c403589c65432019c03312ea00cc01a80050071))) (q (ReplayFast.packedGroup 4 0x1400d8001000600246ee800d1352376c6f18dd7003e33acc6a8709004622ac27e93512a9636c2006c0010012001400380411bb90006004800502d6000c00080071bba006c6f082cb0aae00fc6eb8ddb002206140068dd5003e21fc3848dd90f121b6410f400d800e0014001801b00120b2c6ee8de1007e376c0b585571bae00346ec8d2300a2137c455954101a2002a008c007000a000c00d803f1bb6375c6758dd5001a376426f88d724fe02fc3848026801b00bc2c788ca8013001400384f508ba52546eb8b731586376c0b580230aa600246f18fb51bc2253c00b890328ae02fc0a188e28013006c06d8007000a00346e18ae11bb2117456184f5292a376c5b98de10016066c1dd87fd00125a12006c005000e2b846ec845d15862dcc27a94951bb651bc0058db103360f04b42891f0029002e0058d5f000e00846aa400b8072000c00d800f001626a40068b5a8017000c00d89b71aca2d6c01f800c800f002c003801916f9001e00580071646004c007845d14d62ddc5708b7928ae2dd401b801116b5006601d801380162e0c3d68012800f003c00580071a722df2003c00f0036000c00583e70b9a1eb43d7800117062e04c6b8363000e009a009cb7d001e3ed4009401181a20042009c7ab0039004609c9812801319743a389ac800f) (q (ReplayFast.packedGroup 1 0xac6ee4001800a001c5b980030012001c0028ddd003600040068de30022375400580131bb2015428e40138ce615bc4d493eb02de0234be14011800e) (ReplayFast.packedGroup 0 0xf000e00140008c191a72)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36767 : (runProg 6 (evenMask 217) (s36767,get4 s36767 0) p36767).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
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
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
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
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1996 := (m.sepC 38 (by decide))
  have Z1997 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1999 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2193 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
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
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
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
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6117 := (m.poolC false [6, 20] [40] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [40] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6537 := (m.poolC false [27, 30] [40] 0 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6557 := (m.poolC false [27, 54] [40] 0 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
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
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h16 h26 h56 h64 h72 h78 h87 h88 h90 h92 h102 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s36767 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3464,Z6872,(R u1 Z3 1)⟩,⟨Z960,Z4496,(R Z7450 u92 92),Z960⟩,⟨(R (R (R Z1673 u88 88) u92 92) u128 128),Z5219,(R (R (R Z1673 u88 88) u92 92) u128 128),(R (R (R Z1673 u88 88) u92 92) u128 128)⟩,⟨(R u113 Z2517 113),(R (R Z5635 u26 26) u90 90),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z167 u8 8),Z3675,(R Z6996 u92 92),(R Z167 u8 8)⟩,⟨Z1104,(R (R Z4924 u26 26) u90 90),(R Z7634 u88 88),Z1104⟩,⟨Z1889,(R Z5330 u87 87),Z1889,Z1889⟩,⟨Z2678,Z5774,Z2678,Z2678⟩⟩,⟨⟨(R (R u72 Z404 72) u88 88),(R Z4052 u78 78),(R Z7177 u16 16),(R (R u72 Z404 72) u88 88)⟩,⟨Z1293,Z5036,Z7844,Z1293⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5448,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u113 Z2928 113),Z6182,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u109 Z664 109),Z4276,(R (R Z7322 u16 16) u92 92),(R u109 Z664 109)⟩,⟨Z1517,(R (R (R Z5124 u26 26) u78 78) u90 90),Z1517,Z1517⟩,⟨(R u45 Z2308 45),(R Z5546 u87 87),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u126 Z3202 126),Z6735,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3521,Z6914,(R u65 Z29 65)⟩,⟨Z996,(R Z4560 u102 102),(R Z7503 u88 88),Z996⟩,⟨Z1749,(R (R Z5241 u26 26) u90 90),Z1749,Z1749⟩,⟨(R u113 Z2550 113),Z5660,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3724,Z7031,(R u1 Z201 1)⟩,⟨Z1130,Z4955,(R Z7656 u88 88),Z1130⟩,⟨Z1962,(R (R (R Z5348 u26 26) u56 56) u90 90),Z1962,Z1962⟩,⟨(R u113 Z2725 113),(R Z5811 u56 56),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z507 u78 78),Z4112,Z7207,(R Z507 u78 78)⟩,⟨Z1383,(R (R Z5059 u78 78) u87 87),Z1383,Z1383⟩,⟨(R u43 Z2214 43),Z5476,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u43 Z3005 43),Z6350,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z756,Z4352,(R (R Z7341 u16 16) u88 88),Z756⟩,⟨Z1573,(R Z5150 u78 78),Z1573,Z1573⟩,⟨(R u109 Z2325 109),(R Z5576 u87 87),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3260 u128 128),(R (R Z6767 u16 16) u88 88),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3587,Z6941,(R u65 Z62 65)⟩,⟨Z1025,(R Z4632 u102 102),Z7539,Z1025⟩,⟨(R u107 Z1827 107),(R Z5264 u56 56),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2603 113),Z5720,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z268 u8 8),Z3795,(R Z7070 u88 88),(R Z268 u8 8)⟩,⟨Z1155,(R (R Z4980 u26 26) u90 90),Z7701,Z1155⟩,⟨Z2021,Z5389,Z2021,Z2021⟩,⟨(R Z2783 u102 102),(R Z5853 u56 56),(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4166 u78 78),(R Z7234 u88 88),(R u107 Z556 107)⟩,⟨Z1419,(R Z5087 u78 78),Z1419,Z1419⟩,⟨(R u107 Z2237 107),Z5496,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u64 Z3053 64),Z6434,(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩,⟨⟨(R u72 Z821 72),(R (R Z4408 u56 56) u87 87),Z7398,(R u72 Z821 72)⟩,⟨Z1589,(R (R (R Z5168 u56 56) u78 78) u102 102),Z1589,Z1589⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z5597 u26 26) u90 90),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3325,(R Z6806 u88 88),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3620,Z6967,(R u1 Z104 1)⟩,⟨Z1076,Z4726,(R Z7589 u92 92),Z1076⟩,⟨Z1862,Z5293,Z1862,Z1862⟩,⟨Z2660,(R Z5747 u56 56),Z2660,Z2660⟩⟩,⟨⟨Z341,Z3849,(R Z7115 u88 88),Z341⟩,⟨Z1203,Z5005,Z7777,Z1203⟩,⟨Z2054,(R (R Z5427 u56 56) u87 87),Z2054,Z2054⟩,⟨(R Z2836 u87 87),Z6052,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R Z614 u92 92),(R Z4224 u102 102),Z7268,(R Z614 u92 92)⟩,⟨Z1477,(R (R Z5106 u78 78) u87 87),Z1477,Z1477⟩,⟨(R u107 Z2269 107),(R (R (R (R Z5517 u26 26) u56 56) u87 87) u90 90),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u45 Z3119 45),(R Z6488 u88 88),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R Z907 u26 26),(R (R Z4448 u26 26) u90 90),(R Z7423 u88 88),(R Z907 u26 26)⟩,⟨(R Z1622 u87 87),(R (R Z5189 u56 56) u78 78),(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨(R u49 Z2492 49),(R (R Z5614 u26 26) u90 90),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3385,(R Z6839 u92 92),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3489,(R Z6889 u88 88),(R u1 Z12 1)⟩,⟨(R Z983 u87 87),Z4514,Z7455,(R Z983 u87 87)⟩,⟨(R (R (R Z1677 u88 88) u92 92) u128 128),(R Z5224 u87 87),(R (R (R Z1677 u88 88) u92 92) u128 128),(R (R (R Z1677 u88 88) u92 92) u128 128)⟩,⟨Z2522,(R (R Z5640 u26 26) u90 90),Z2522,Z2522⟩⟩,⟨⟨(R u72 Z178 72),Z3684,Z7002,(R u72 Z178 72)⟩,⟨Z1108,Z4934,(R (R Z7643 u88 88) u92 92),Z1108⟩,⟨(R u45 Z1905 45),(R Z5334 u87 87),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u49 Z2682 49),(R Z5779 u56 56),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u1 Z423 1),Z4064,(R Z7181 u16 16),(R u1 Z423 1)⟩,⟨(R Z1302 u90 90),Z5041,(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2177,Z5453,Z2177,Z2177⟩,⟨Z2946,(R (R Z6253 u16 16) u92 92),Z2946,Z2946⟩⟩,⟨⟨(R Z693 u16 16),(R Z4300 u56 56),(R Z7327 u16 16),(R Z693 u16 16)⟩,⟨Z1522,(R (R Z5130 u78 78) u102 102),Z1522,Z1522⟩,⟨(R u45 Z2312 45),(R Z5553 u87 87),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R (R u126 Z3206 126) u128 128),Z6740,(R (R u126 Z3206 126) u128 128),(R (R u126 Z3206 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3546,(R (R Z6922 u16 16) u92 92),(R u65 Z34 65)⟩,⟨Z1000,Z4578,(R Z7508 u88 88),Z1000⟩,⟨Z1771,(R (R Z5246 u26 26) u90 90),Z1771,Z1771⟩,⟨(R u113 Z2554 113),(R Z5686 u102 102),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3756,Z7044,(R u65 Z226 65)⟩,⟨Z1140,Z4960,(R Z7662 u88 88),Z1140⟩,⟨Z1967,Z5368,Z1967,Z1967⟩,⟨(R (R Z2755 u56 56) u62 62),(R Z5825 u102 102),(R (R Z2755 u56 56) u62 62),(R (R Z2755 u56 56) u62 62)⟩⟩,⟨⟨(R (R Z511 u78 78) u90 90),(R Z4130 u78 78),(R Z7215 u88 88),(R (R Z511 u78 78) u90 90)⟩,⟨Z1398,(R (R Z5065 u78 78) u102 102),Z1398,Z1398⟩,⟨(R u43 Z2224 43),(R Z5481 u102 102),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u43 Z3018 43),Z6372,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z772,(R (R (R Z4370 u26 26) u87 87) u90 90),(R (R Z7354 u16 16) u92 92),Z772⟩,⟨Z1577,(R Z5154 u78 78),Z1577,Z1577⟩,⟨Z2329,(R (R Z5581 u56 56) u87 87),Z2329,Z2329⟩,⟨(R u64 Z3270 64),Z6780,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3595,Z6946,(R u65 Z66 65)⟩,⟨(R Z1038 u88 88),(R Z4648 u102 102),(R (R Z7568 u88 88) u92 92),(R Z1038 u88 88)⟩,⟨Z1838,Z5274,Z1838,Z1838⟩,⟨(R u113 Z2614 113),(R (R Z5728 u56 56) u102 102),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u72 Z276 72),Z3810,(R Z7083 u88 88),(R u72 Z276 72)⟩,⟨Z1159,(R (R Z4984 u26 26) u90 90),(R Z7734 u92 92),Z1159⟩,⟨Z2028,Z5403,Z2028,Z2028⟩,⟨(R Z2809 u56 56),Z5861,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨Z565,(R Z4180 u78 78),(R Z7248 u92 92),Z565⟩,⟨Z1423,(R Z5091 u78 78),Z1423,Z1423⟩,⟨(R u107 Z2241 107),Z5502,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3067,(R (R Z6454 u88 88) u92 92),Z3067,Z3067⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4420 u87 87),Z7405,(R u49 (R u1 Z840 1) 49)⟩,⟨Z1599,(R Z5173 u78 78),Z1599,Z1599⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z5601 u26 26) u90 90),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3349,Z6812,Z3349,Z3349⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3637,(R (R Z6972 u88 88) u92 92),(R u65 Z126 65)⟩,⟨(R Z1091 u87 87),(R (R Z4907 u78 78) u87 87),Z7600,(R Z1091 u87 87)⟩,⟨Z1875,Z5298,Z1875,Z1875⟩,⟨Z2665,Z5756,Z2665,Z2665⟩⟩,⟨⟨(R u72 Z383 72),Z3861,(R Z7131 u92 92),(R u72 Z383 72)⟩,⟨(R Z1223 u56 56),Z5011,Z7783,(R Z1223 u56 56)⟩,⟨Z2083,(R (R Z5433 u26 26) u90 90),Z2083,Z2083⟩,⟨Z2867,(R Z6064 u92 92),Z2867,Z2867⟩⟩,⟨⟨Z618,(R Z4240 u56 56),(R Z7298 u16 16),Z618⟩,⟨Z1493,(R (R (R Z5111 u56 56) u78 78) u87 87),Z1493,Z1493⟩,⟨(R u107 Z2273 107),(R Z5522 u87 87),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u126 (R u109 Z3137 109) 126),(R Z6540 u92 92),(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩,⟨⟨(R Z930 u90 90),(R (R Z4452 u26 26) u90 90),(R Z7428 u88 88),(R Z930 u90 90)⟩,⟨Z1626,(R Z5204 u56 56),Z1626,Z1626⟩,⟨(R u49 Z2499 49),(R (R (R Z5621 u26 26) u56 56) u90 90),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3432,Z6850,Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3496,(R Z6901 u16 16),(R u65 Z21 65)⟩,⟨(R Z988 u87 87),Z4532,Z7459,(R Z988 u87 87)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5231 u56 56) u87 87),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2526 49),(R (R Z5646 u26 26) u90 90),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u72 Z184 72),Z3710,Z7006,(R u72 Z184 72)⟩,⟨Z1112,Z4943,(R (R Z7647 u88 88) u92 92),Z1112⟩,⟨Z1944,(R Z5339 u87 87),Z1944,Z1944⟩,⟨(R u49 Z2700 49),(R Z5791 u102 102),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u65 Z446 65),Z4076,Z7189,(R u65 Z446 65)⟩,⟨Z1360,(R Z5047 u56 56),Z1360,Z1360⟩,⟨Z2201,Z5458,Z2201,Z2201⟩,⟨(R u126 Z2973 126),Z6300,(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨Z724,(R (R Z4320 u26 26) u90 90),(R (R (R Z7333 u16 16) u88 88) u92 92),Z724⟩,⟨(R (R Z1541 u26 26) u62 62),(R Z5135 u78 78),(R (R Z1541 u26 26) u62 62),(R (R Z1541 u26 26) u62 62)⟩,⟨(R u109 Z2316 109),(R (R (R Z5562 u56 56) u87 87) u102 102),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3211,(R Z6752 u88 88),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3553,Z6932,(R u1 Z38 1)⟩,⟨Z1004,Z4596,(R Z7525 u92 92),Z1004⟩,⟨Z1781,(R Z5250 u102 102),Z1781,Z1781⟩,⟨(R u113 Z2558 113),Z5697,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3761,(R Z7055 u16 16),(R u65 Z233 65)⟩,⟨(R Z1145 u88 88),Z4965,(R Z7668 u88 88),(R Z1145 u88 88)⟩,⟨Z1999,Z5376,Z1999,Z1999⟩,⟨(R (R Z2760 u56 56) u62 62),(R (R Z5832 u56 56) u102 102),(R (R Z2760 u56 56) u62 62),(R (R Z2760 u56 56) u62 62)⟩⟩,⟨⟨(R u43 Z522 43),(R (R (R Z4140 u26 26) u78 78) u90 90),Z7219,(R u43 Z522 43)⟩,⟨Z1404,(R Z5072 u78 78),Z1404,Z1404⟩,⟨(R u107 Z2228 107),(R Z5485 u102 102),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u107 Z3033 107),(R Z6410 u92 92),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z776,(R Z4384 u87 87),(R Z7362 u16 16),Z776⟩,⟨Z1581,(R Z5159 u78 78),Z1581,Z1581⟩,⟨(R u45 Z2334 45),(R (R Z5588 u26 26) u90 90),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u64 (R (R Z3286 u56 56) u62 62) 64),Z6785,(R u64 (R (R Z3286 u56 56) u62 62) 64),(R u64 (R (R Z3286 u56 56) u62 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3602,Z6956,(R u65 Z70 65)⟩,⟨Z1044,Z4684,(R Z7572 u88 88),Z1044⟩,⟨Z1847,Z5282,Z1847,Z1847⟩,⟨Z2628,Z5735,Z2628,Z2628⟩⟩,⟨⟨Z320,Z3817,Z7092,Z320⟩,⟨Z1163,(R (R Z4988 u26 26) u90 90),(R Z7738 u92 92),Z1163⟩,⟨Z2043,Z5411,Z2043,Z2043⟩,⟨Z2815,Z5972,Z2815,Z2815⟩⟩,⟨⟨(R Z587 u16 16),(R Z4200 u87 87),(R Z7253 u92 92),(R Z587 u16 16)⟩,⟨Z1433,(R Z5096 u78 78),Z1433,Z1433⟩,⟨(R u43 Z2245 43),(R (R (R Z5509 u26 26) u87 87) u90 90),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3092,(R Z6459 u88 88),Z3092,Z3092⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4428 u26 26) u90 90),(R Z7413 u92 92),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1605,(R Z5178 u78 78),Z1605,Z1605⟩,⟨Z2479,(R (R Z5605 u26 26) u90 90),Z2479,Z2479⟩,⟨Z3357,(R Z6821 u88 88),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z139,Z3652,(R Z6976 u88 88),Z139⟩,⟨Z1096,(R (R Z4913 u78 78) u102 102),Z7607,Z1096⟩,⟨Z1880,Z5304,Z1880,Z1880⟩,⟨Z2670,(R Z5763 u102 102),Z2670,Z2670⟩⟩,⟨⟨(R u72 Z390 72),Z3880,Z7140,(R u72 Z390 72)⟩,⟨(R (R Z1227 u8 8) u56 56),Z5023,Z7788,(R (R Z1227 u8 8) u56 56)⟩,⟨(R u72 Z2093 72),(R (R Z5437 u26 26) u90 90),(R u72 Z2093 72),(R u72 Z2093 72)⟩,⟨(R (R Z2888 u88 88) u128 128),Z6072,(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨(R u45 Z628 45),Z4244,(R Z7307 u16 16),(R u45 Z628 45)⟩,⟨Z1500,(R (R (R Z5116 u26 26) u78 78) u90 90),Z1500,Z1500⟩,⟨(R u107 Z2277 107),(R Z5532 u87 87),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u109 Z3145 109),Z6714,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R Z934 u90 90),(R (R Z4460 u26 26) u90 90),(R Z7432 u88 88),(R Z934 u90 90)⟩,⟨(R u64 Z1632 64),Z5210,(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨(R u113 Z2508 113),(R (R (R Z5626 u26 26) u90 90) u102 102),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3451,Z6854,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3505,(R Z6905 u88 88),(R u65 Z25 65)⟩,⟨Z992,Z4544,Z7481,Z992⟩,⟨Z1742,(R (R Z5237 u26 26) u90 90),Z1742,Z1742⟩,⟨(R u49 Z2530 49),Z5653,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z191,Z3718,Z7014,Z191⟩,⟨Z1126,Z4949,(R Z7652 u88 88),Z1126⟩,⟨Z1953,(R (R Z5343 u26 26) u90 90),Z1953,Z1953⟩,⟨(R u113 Z2714 113),Z5802,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z484 u26 26),(R Z4092 u102 102),(R Z7203 u88 88),(R Z484 u26 26)⟩,⟨Z1365,(R Z5053 u56 56),Z1365,Z1365⟩,⟨Z2205,Z5463,Z2205,Z2205⟩,⟨Z2986,Z6316,Z2986,Z2986⟩⟩,⟨⟨(R Z749 u16 16),(R Z4338 u102 102),(R (R Z7337 u16 16) u88 88),(R Z749 u16 16)⟩,⟨(R u126 Z1554 126),(R Z5145 u78 78),(R u126 Z1554 126),(R u126 Z1554 126)⟩,⟨(R u109 Z2321 109),(R (R Z5568 u56 56) u87 87),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3237,Z6756,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3575,(R Z6936 u92 92),(R u1 Z42 1)⟩,⟨Z1008,Z4612,Z7534,Z1008⟩,⟨Z1807,Z5257,Z1807,Z1807⟩,⟨(R u49 Z2587 49),Z5712,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z247,Z3765,(R Z7060 u16 16),Z247⟩,⟨Z1151,(R Z4974 u87 87),(R Z7676 u88 88),Z1151⟩,⟨Z2015,Z5381,Z2015,Z2015⟩,⟨(R u126 Z2771 126),Z5842,(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨(R u107 Z547 107),(R Z4152 u78 78),(R Z7229 u88 88),(R u107 Z547 107)⟩,⟨(R Z1410 u92 92),(R Z5082 u78 78),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u107 Z2233 107),Z5491,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u107 Z3042 107),Z6420,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u72 Z811 72),(R (R Z4392 u87 87) u102 102),(R Z7367 u16 16),(R u72 Z811 72)⟩,⟨Z1585,(R Z5164 u78 78),Z1585,Z1585⟩,⟨(R u126 (R u109 Z2358 109) 126),(R (R Z5592 u26 26) u90 90),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,⟨Z3320,Z6797,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3615,Z6963,(R u1 Z91 1)⟩,⟨Z1064,Z4700,(R Z7576 u88 88),Z1064⟩,⟨Z1853,(R (R Z5288 u56 56) u102 102),Z1853,Z1853⟩,⟨Z2652,Z5742,Z2652,Z2652⟩⟩,⟨⟨(R u72 Z330 72),Z3842,Z7104,(R u72 Z330 72)⟩,⟨Z1168,Z4999,(R Z7756 u92 92),Z1168⟩,⟨Z2048,(R (R (R Z5418 u26 26) u87 87) u90 90),Z2048,Z2048⟩,⟨Z2821,Z6006,Z2821,Z2821⟩⟩,⟨⟨Z602,Z4208,Z7261,Z602⟩,⟨(R Z1439 u26 26),(R Z5101 u78 78),(R Z1439 u26 26),(R Z1439 u26 26)⟩,⟨(R u43 Z2249 43),(R (R (R (R Z5513 u26 26) u87 87) u90 90) u102 102),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R Z3102 u92 92),(R Z6476 u88 88),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨Z883,(R (R (R Z4438 u26 26) u90 90) u102 102),Z7417,Z883⟩,⟨Z1614,(R (R Z5183 u56 56) u78 78),Z1614,Z1614⟩,⟨(R Z2485 u128 128),(R (R Z5610 u26 26) u90 90),(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨Z3376,(R Z6826 u88 88),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3660,(R Z6980 u88 88),(R Z162 u8 8)⟩,⟨Z1100,(R (R Z4917 u56 56) u78 78),Z7614,Z1100⟩,⟨Z1885,Z5311,Z1885,Z1885⟩,⟨Z2674,Z5768,Z2674,Z2674⟩⟩,⟨⟨(R (R u72 Z400 72) u88 88),Z3885,Z7167,(R (R u72 Z400 72) u88 88)⟩,⟨(R Z1276 u26 26),(R Z5031 u102 102),Z7813,(R Z1276 u26 26)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z5442 u26 26) u90 90),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R (R Z2892 u88 88) u128 128),(R Z6121 u88 88),(R (R Z2892 u88 88) u128 128),(R (R Z2892 u88 88) u128 128)⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4262 u26 26) u90 90),(R Z7312 u16 16),(R u109 Z657 109)⟩,⟨Z1513,(R (R (R Z5120 u26 26) u78 78) u90 90),Z1513,Z1513⟩,⟨(R u45 Z2300 45),(R Z5542 u87 87),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u126 Z3189 126),Z6722,(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩,⟨⟨Z956,Z4476,(R Z7445 u92 92),Z956⟩,⟨(R u64 Z1640 64),Z5215,(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R u113 Z2513 113),(R (R (R Z5631 u26 26) u90 90) u102 102),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3458,Z6863,Z3458,Z3458⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3465,Z6884,(R u1 Z4 1)⟩,⟨Z970,Z4502,(R Z7451 u92 92),Z970⟩,⟨(R (R Z1674 u92 92) u128 128),Z5221,(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨(R u113 Z2518 113),(R (R Z5637 u26 26) u90 90),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u72 Z172 72),Z3680,(R Z6997 u92 92),(R u72 Z172 72)⟩,⟨Z1105,Z4925,(R Z7635 u88 88),Z1105⟩,⟨Z1890,(R Z5331 u87 87),Z1890,Z1890⟩,⟨Z2679,(R Z5775 u56 56),Z2679,Z2679⟩⟩,⟨⟨(R (R u72 Z405 72) u88 88),Z4056,(R (R Z7178 u16 16) u92 92),(R (R u72 Z405 72) u88 88)⟩,⟨Z1296,Z5037,Z1296,Z1296⟩,⟨Z2155,Z5449,Z2155,Z2155⟩,⟨(R u113 Z2934 113),(R Z6236 u16 16),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z665 u78 78),Z4280,(R Z7323 u16 16),(R Z665 u78 78)⟩,⟨Z1518,(R (R (R Z5126 u26 26) u78 78) u90 90),Z1518,Z1518⟩,⟨(R u45 Z2309 45),(R (R Z5547 u56 56) u87 87),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u126 Z3203 126),(R Z6736 u88 88),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3524,(R Z6917 u16 16),(R u65 Z30 65)⟩,⟨Z997,Z4568,(R Z7504 u88 88),Z997⟩,⟨Z1754,(R (R Z5242 u26 26) u90 90),Z1754,Z1754⟩,⟨(R u113 Z2551 113),Z5662,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3733,(R Z7041 u88 88),(R u1 Z206 1)⟩,⟨Z1131,Z4957,(R Z7657 u88 88),Z1131⟩,⟨Z1964,(R (R Z5349 u26 26) u90 90),Z1964,Z1964⟩,⟨(R u113 Z2726 113),(R Z5813 u56 56),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R Z508 u78 78) u90 90),Z4120,Z7208,(R (R Z508 u78 78) u90 90)⟩,⟨Z1384,(R (R (R Z5060 u26 26) u78 78) u90 90),Z1384,Z1384⟩,⟨(R u43 Z2216 43),(R Z5477 u56 56),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u43 Z3009 43),(R Z6354 u88 88),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z758,Z4358,(R Z7344 u16 16),Z758⟩,⟨Z1574,(R Z5151 u78 78),Z1574,Z1574⟩,⟨(R u109 Z2326 109),(R (R Z5577 u56 56) u87 87),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3261 u128 128),(R Z6770 u16 16),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3589,Z6942,(R u65 Z63 65)⟩,⟨Z1031,(R (R Z4634 u56 56) u102 102),Z7543,Z1031⟩,⟨(R u107 Z1828 107),Z5265,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2604 113),(R Z5721 u56 56),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z269 u8 8),Z3797,Z7073,(R Z269 u8 8)⟩,⟨Z1156,(R (R Z4981 u26 26) u90 90),Z7702,Z1156⟩,⟨Z2022,(R Z5392 u102 102),Z2022,Z2022⟩,⟨Z2787,Z5854,Z2787,Z2787⟩⟩,⟨⟨(R u107 Z557 107),(R Z4168 u78 78),(R Z7235 u88 88),(R u107 Z557 107)⟩,⟨Z1420,(R (R Z5088 u78 78) u87 87),Z1420,Z1420⟩,⟨(R u107 Z2238 107),Z5498,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u64 Z3059 64),Z6438,(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨Z822,(R Z4410 u87 87),(R Z7399 u88 88),Z822⟩,⟨Z1590,(R (R Z5169 u78 78) u102 102),Z1590,Z1590⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z5598 u26 26) u90 90),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3327,(R Z6808 u92 92),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z113,Z3632,Z6968,Z113⟩,⟨Z1077,Z4728,(R Z7593 u92 92),Z1077⟩,⟨Z1863,(R Z5294 u56 56),Z1863,Z1863⟩,⟨Z2661,(R Z5749 u56 56),Z2661,Z2661⟩⟩,⟨⟨(R Z352 u87 87),Z3854,Z7119,(R Z352 u87 87)⟩,⟨Z1206,Z5007,Z7778,Z1206⟩,⟨Z2060,(R Z5428 u87 87),Z2060,Z2060⟩,⟨(R Z2837 u87 87),(R Z6054 u88 88),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R Z615 u92 92),Z4232,Z7279,(R Z615 u92 92)⟩,⟨Z1489,(R (R (R Z5107 u78 78) u87 87) u102 102),Z1489,Z1489⟩,⟨(R u107 Z2270 107),(R (R (R Z5518 u26 26) u87 87) u90 90),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u45 Z3121 45),(R Z6534 u92 92),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z921,(R (R Z4449 u26 26) u90 90),(R (R Z7424 u88 88) u92 92),Z921⟩,⟨(R Z1623 u87 87),(R Z5191 u78 78),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u49 Z2495 49),(R (R Z5616 u26 26) u90 90),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3388,(R Z6842 u92 92),Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3491,(R Z6891 u92 92),(R u1 Z18 1)⟩,⟨(R Z984 u87 87),Z4516,Z7456,(R Z984 u87 87)⟩,⟨Z1678,(R Z5225 u87 87),Z1678,Z1678⟩,⟨(R u49 Z2523 49),(R (R Z5642 u26 26) u90 90),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u72 Z179 72),Z3688,Z7003,(R u72 Z179 72)⟩,⟨Z1109,Z4936,(R (R Z7644 u88 88) u92 92),Z1109⟩,⟨(R u109 Z1930 109),(R Z5335 u87 87),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u49 Z2688 49),(R Z5783 u56 56),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4068 u87 87),(R Z7183 u16 16),(R u65 Z434 65)⟩,⟨(R Z1304 u90 90),Z5042,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2178,Z5455,Z2178,Z2178⟩,⟨(R (R Z2968 u26 26) u62 62),(R Z6280 u16 16),(R (R Z2968 u26 26) u62 62),(R (R Z2968 u26 26) u62 62)⟩⟩,⟨⟨(R Z694 u16 16),Z4302,(R Z7328 u16 16),(R Z694 u16 16)⟩,⟨Z1527,(R Z5131 u78 78),Z1527,Z1527⟩,⟨(R u109 Z2313 109),(R Z5554 u87 87),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R u126 Z3207 126) u128 128),Z6742,(R (R u126 Z3207 126) u128 128),(R (R u126 Z3207 126) u128 128)⟩⟩⟩,⟨⟨⟨Z35,Z3547,(R Z6923 u16 16),Z35⟩,⟨Z1001,Z4580,(R Z7509 u88 88),Z1001⟩,⟨(R Z1778 u102 102),Z5247,(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u113 Z2555 113),Z5690,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3758,Z7045,(R u65 Z227 65)⟩,⟨(R Z1142 u88 88),Z4961,(R Z7663 u88 88),(R Z1142 u88 88)⟩,⟨Z1969,Z5373,Z1969,Z1969⟩,⟨(R (R Z2756 u56 56) u62 62),(R Z5827 u102 102),(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨Z512,(R Z4132 u78 78),Z7216,Z512⟩,⟨Z1399,(R Z5067 u78 78),Z1399,Z1399⟩,⟨(R u43 Z2225 43),(R Z5482 u102 102),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u43 Z3019 43),(R Z6402 u88 88),(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨Z773,(R (R (R Z4372 u26 26) u87 87) u90 90),(R (R Z7356 u16 16) u92 92),Z773⟩,⟨Z1578,(R Z5156 u78 78),Z1578,Z1578⟩,⟨(R u45 Z2330 45),(R (R Z5583 u56 56) u87 87),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u64 Z3271 64),(R Z6781 u88 88),(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3598,(R Z6947 u88 88),(R u65 Z67 65)⟩,⟨(R (R Z1040 u88 88) u92 92),Z4662,(R Z7569 u88 88),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1840,Z5279,Z1840,Z1840⟩,⟨(R u113 Z2616 113),(R Z5729 u102 102),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u72 Z285 72),Z3811,(R Z7085 u92 92),(R u72 Z285 72)⟩,⟨Z1160,(R (R Z4985 u26 26) u90 90),(R Z7735 u92 92),Z1160⟩,⟨Z2032,(R Z5404 u56 56),Z2032,Z2032⟩,⟨(R Z2810 u56 56),(R Z5863 u56 56),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z573,(R Z4188 u78 78),(R Z7249 u92 92),Z573⟩,⟨Z1430,(R Z5093 u78 78),Z1430,Z1430⟩,⟨Z2242,(R Z5503 u56 56),Z2242,Z2242⟩,⟨(R u64 Z3070 64),(R (R Z6456 u88 88) u92 92),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4422 u26 26) u90 90),Z7406,(R u49 (R u1 Z846 1) 49)⟩,⟨Z1601,(R (R Z5174 u56 56) u78 78),Z1601,Z1601⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z5602 u26 26) u90 90),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3351,Z6815,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3639,(R Z6973 u88 88),(R u65 Z127 65)⟩,⟨Z1093,(R (R (R Z4908 u26 26) u78 78) u90 90),Z7601,Z1093⟩,⟨Z1876,Z5300,Z1876,Z1876⟩,⟨Z2666,(R Z5757 u56 56),Z2666,Z2666⟩⟩,⟨⟨(R u72 Z384 72),Z3866,Z7137,(R u72 Z384 72)⟩,⟨(R (R Z1224 u8 8) u56 56),(R Z5013 u102 102),Z7784,(R (R Z1224 u8 8) u56 56)⟩,⟨(R u72 Z2084 72),(R (R Z5434 u26 26) u90 90),(R u72 Z2084 72),(R u72 Z2084 72)⟩,⟨Z2869,Z6066,Z2869,Z2869⟩⟩,⟨⟨(R u45 Z622 45),Z4241,(R Z7300 u16 16),(R u45 Z622 45)⟩,⟨Z1494,(R (R Z5112 u78 78) u87 87),Z1494,Z1494⟩,⟨(R u107 Z2274 107),(R Z5526 u87 87),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u126 (R u109 Z3139 109) 126),(R Z6552 u92 92),(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩,⟨⟨(R Z931 u90 90),(R (R (R Z4454 u26 26) u56 56) u90 90),(R Z7429 u88 88),(R Z931 u90 90)⟩,⟨Z1627,Z5207,Z1627,Z1627⟩,⟨(R u49 Z2505 49),(R (R Z5622 u26 26) u90 90),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3433,Z6851,Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3498,Z6902,(R u65 Z22 65)⟩,⟨Z989,Z4536,Z7463,Z989⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5232 u87 87),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2527 49),(R (R (R Z5647 u26 26) u56 56) u90 90),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u72 Z185 72),Z3712,Z7007,(R u72 Z185 72)⟩,⟨Z1113,(R Z4944 u102 102),(R (R Z7648 u88 88) u92 92),Z1113⟩,⟨Z1947,(R (R Z5340 u26 26) u90 90),Z1947,Z1947⟩,⟨(R u113 Z2708 113),(R (R Z5792 u56 56) u102 102),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z455,Z4080,(R Z7190 u88 88),Z455⟩,⟨Z1361,Z5048,Z1361,Z1361⟩,⟨Z2202,Z5459,Z2202,Z2202⟩,⟨(R u126 Z2978 126),(R Z6304 u88 88),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R Z746 u16 16),Z4322,(R (R Z7334 u16 16) u88 88),(R Z746 u16 16)⟩,⟨(R (R Z1545 u26 26) u62 62),(R Z5137 u78 78),(R (R Z1545 u26 26) u62 62),(R (R Z1545 u26 26) u62 62)⟩,⟨(R u109 Z2317 109),(R (R Z5565 u87 87) u102 102),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u64 Z3216 64),Z6753,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3555,Z6933,(R u1 Z39 1)⟩,⟨Z1005,Z4600,(R Z7526 u92 92),Z1005⟩,⟨(R Z1782 u102 102),Z5252,(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨Z2575,Z5699,Z2575,Z2575⟩⟩,⟨⟨(R u65 Z237 65),Z3762,(R (R Z7056 u16 16) u88 88),(R u65 Z237 65)⟩,⟨(R Z1147 u88 88),(R (R (R Z4966 u26 26) u87 87) u90 90),(R Z7669 u88 88),(R Z1147 u88 88)⟩,⟨Z2000,Z5377,Z2000,Z2000⟩,⟨(R u126 Z2762 126),(R (R Z5834 u56 56) u102 102),(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨(R u43 Z531 43),(R Z4142 u78 78),Z7223,(R u43 Z531 43)⟩,⟨(R Z1407 u92 92),(R (R (R Z5075 u26 26) u78 78) u90 90),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u107 Z2229 107),(R Z5487 u102 102),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u107 Z3035 107),Z6414,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u72 Z808 72),(R Z4386 u87 87),(R Z7363 u16 16),(R u72 Z808 72)⟩,⟨Z1582,(R Z5160 u78 78),Z1582,Z1582⟩,⟨(R u45 Z2336 45),(R (R Z5589 u26 26) u90 90),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u64 (R (R Z3288 u56 56) u62 62) 64),Z6788,(R u64 (R (R Z3288 u56 56) u62 62) 64),(R u64 (R (R Z3288 u56 56) u62 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3603,(R Z6959 u88 88),(R u65 Z71 65)⟩,⟨Z1057,Z4692,(R Z7573 u88 88),Z1057⟩,⟨Z1849,Z5284,Z1849,Z1849⟩,⟨Z2648,Z5737,Z2648,Z2648⟩⟩,⟨⟨(R Z321 u8 8),Z3823,(R Z7095 u88 88),(R Z321 u8 8)⟩,⟨Z1164,(R (R Z4990 u26 26) u90 90),(R Z7741 u92 92),Z1164⟩,⟨Z2044,(R Z5412 u56 56),Z2044,Z2044⟩,⟨Z2816,Z5978,Z2816,Z2816⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4202 u26 26) u90 90),Z7258,(R Z588 u16 16)⟩,⟨(R Z1434 u26 26),(R Z5097 u78 78),(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R u43 Z2246 43),(R (R (R Z5510 u26 26) u87 87) u90 90),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R Z3099 u128 128),(R Z6460 u88 88),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4430 u26 26) u90 90),Z7414,(R u113 (R u65 Z872 65) 113)⟩,⟨Z1608,(R (R Z5179 u56 56) u78 78),Z1608,Z1608⟩,⟨(R Z2482 u128 128),(R (R Z5607 u26 26) u90 90),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3359,(R Z6823 u88 88),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z141,Z3653,(R Z6977 u88 88),Z141⟩,⟨Z1097,(R Z4914 u78 78),Z7608,Z1097⟩,⟨Z1882,Z5306,Z1882,Z1882⟩,⟨Z2671,(R (R Z5764 u56 56) u102 102),Z2671,Z2671⟩⟩,⟨⟨(R u72 Z392 72),Z3881,Z7141,(R u72 Z392 72)⟩,⟨Z1254,Z5024,Z7789,Z1254⟩,⟨(R u72 Z2094 72),(R (R Z5438 u26 26) u90 90),(R u72 Z2094 72),(R u72 Z2094 72)⟩,⟨(R Z2889 u88 88),(R Z6108 u16 16),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u45 Z631 45),Z4250,(R (R Z7308 u16 16) u88 88),(R u45 Z631 45)⟩,⟨Z1503,(R (R (R Z5117 u26 26) u78 78) u90 90),Z1503,Z1503⟩,⟨(R u107 Z2278 107),(R Z5537 u87 87),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u109 Z3147 109),Z6717,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨Z936,(R (R Z4466 u26 26) u90 90),Z7435,Z936⟩,⟨(R u64 Z1634 64),Z5211,(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u113 Z2509 113),(R (R (R Z5627 u26 26) u90 90) u102 102),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3452,Z6857,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3506,Z6908,(R u65 Z26 65)⟩,⟨Z993,Z4552,(R Z7489 u88 88),Z993⟩,⟨Z1745,(R (R Z5238 u26 26) u90 90),Z1745,Z1745⟩,⟨(R u49 Z2531 49),Z5654,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z194,Z3719,Z7016,Z194⟩,⟨Z1127,(R Z4952 u87 87),(R Z7653 u88 88),Z1127⟩,⟨Z1955,(R (R (R Z5344 u26 26) u90 90) u102 102),Z1955,Z1955⟩,⟨(R u113 Z2718 113),Z5806,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z489,Z4100,Z7204,Z489⟩,⟨Z1368,Z5055,Z1368,Z1368⟩,⟨Z2206,(R Z5473 u102 102),Z2206,Z2206⟩,⟨(R u126 Z2989 126),Z6318,(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨Z750,Z4346,(R (R Z7338 u16 16) u88 88),Z750⟩,⟨(R u126 Z1560 126),(R Z5147 u78 78),(R u126 Z1560 126),(R u126 Z1560 126)⟩,⟨(R u109 Z2322 109),(R Z5572 u87 87),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3252,Z6758,Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3578,Z6937,(R u1 Z43 1)⟩,⟨Z1009,Z4620,Z7535,Z1009⟩,⟨(R u107 Z1815 107),Z5258,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2588 49),(R Z5713 u56 56),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z256,Z3773,(R Z7062 u16 16),Z256⟩,⟨Z1152,(R (R Z4975 u56 56) u87 87),(R Z7680 u88 88),Z1152⟩,⟨Z2017,Z5383,Z2017,Z2017⟩,⟨Z2773,(R Z5843 u56 56),Z2773,Z2773⟩⟩,⟨⟨(R u107 Z548 107),(R Z4156 u78 78),(R Z7230 u88 88),(R u107 Z548 107)⟩,⟨(R Z1411 u92 92),(R Z5083 u78 78),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u107 Z2234 107),Z5493,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u107 Z3044 107),Z6422,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u72 Z812 72),(R Z4402 u87 87),(R Z7374 u16 16),(R u72 Z812 72)⟩,⟨Z1586,(R (R Z5165 u78 78) u102 102),Z1586,Z1586⟩,⟨(R u126 (R u109 Z2361 109) 126),(R (R Z5593 u26 26) u90 90),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,⟨Z3321,Z6798,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3616,Z6964,(R u1 Z92 1)⟩,⟨Z1065,Z4708,Z7579,Z1065⟩,⟨Z1856,(R Z5289 u102 102),Z1856,Z1856⟩,⟨(R Z2653 u56 56),(R Z5743 u56 56),(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨(R u72 Z331 72),Z3843,(R (R Z7108 u88 88) u92 92),(R u72 Z331 72)⟩,⟨Z1172,Z5001,(R Z7763 u92 92),Z1172⟩,⟨Z2049,(R Z5420 u87 87),Z2049,Z2049⟩,⟨Z2827,Z6008,Z2827,Z2827⟩⟩,⟨⟨Z604,Z4212,Z7262,Z604⟩,⟨Z1466,(R (R (R (R Z5102 u26 26) u78 78) u87 87) u90 90),Z1466,Z1466⟩,⟨(R u43 Z2250 43),(R (R (R Z5514 u26 26) u87 87) u90 90),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R (R Z3103 u92 92) u128 128),(R Z6482 u88 88),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨(R Z904 u26 26),(R (R (R Z4440 u26 26) u90 90) u102 102),Z7418,(R Z904 u26 26)⟩,⟨Z1617,(R Z5184 u78 78),Z1617,Z1617⟩,⟨(R Z2486 u128 128),(R (R Z5611 u26 26) u90 90),(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨Z3378,Z6830,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3671,Z6984,(R Z164 u8 8)⟩,⟨Z1101,(R Z4918 u78 78),Z7625,Z1101⟩,⟨Z1886,(R (R Z5314 u26 26) u90 90),Z1886,Z1886⟩,⟨Z2675,(R Z5770 u56 56),Z2675,Z2675⟩⟩,⟨⟨(R u72 Z401 72),Z3888,(R Z7173 u16 16),(R u72 Z401 72)⟩,⟨(R Z1278 u26 26),(R (R Z5032 u56 56) u102 102),Z7815,(R Z1278 u26 26)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5443,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2893,(R Z6124 u88 88),Z2893,Z2893⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4264 u26 26) u90 90),(R Z7314 u16 16),(R u109 Z659 109)⟩,⟨Z1514,(R (R (R Z5121 u26 26) u78 78) u90 90),Z1514,Z1514⟩,⟨(R u45 Z2301 45),(R (R Z5543 u87 87) u102 102),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u126 Z3191 126),Z6723,(R u126 Z3191 126),(R u126 Z3191 126)⟩⟩,⟨⟨Z957,Z4480,(R Z7447 u92 92),Z957⟩,⟨(R u64 Z1643 64),Z5216,(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨(R u113 Z2514 113),(R (R Z5632 u26 26) u90 90),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3460,Z6869,Z3460,Z3460⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3467,Z6887,(R u1 Z8 1)⟩,⟨Z971,Z4504,Z7453,Z971⟩,⟨(R (R Z1675 u88 88) u128 128),(R (R (R Z5222 u26 26) u87 87) u90 90),(R (R Z1675 u88 88) u128 128),(R (R Z1675 u88 88) u128 128)⟩,⟨(R u113 Z2519 113),(R (R Z5638 u26 26) u90 90),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u72 Z173 72),Z3682,(R Z6998 u92 92),(R u72 Z173 72)⟩,⟨Z1106,Z4931,(R Z7636 u88 88),Z1106⟩,⟨(R u45 Z1892 45),(R (R Z5332 u87 87) u102 102),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2680,Z5776,Z2680,Z2680⟩⟩,⟨⟨Z406,Z4060,(R Z7179 u16 16),Z406⟩,⟨Z1299,(R Z5038 u56 56),Z1299,Z1299⟩,⟨Z2175,(R Z5450 u56 56),Z2175,Z2175⟩,⟨(R u113 Z2937 113),(R Z6242 u16 16),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z688,Z4294,(R Z7324 u16 16),Z688⟩,⟨Z1519,(R Z5127 u78 78),Z1519,Z1519⟩,⟨(R u45 Z2310 45),(R Z5548 u87 87),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u126 Z3204 126),(R Z6738 u92 92),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3540,(R Z6919 u16 16),(R u65 Z31 65)⟩,⟨Z998,Z4572,(R Z7506 u88 88),Z998⟩,⟨Z1755,(R (R (R Z5243 u26 26) u56 56) u90 90),Z1755,Z1755⟩,⟨(R u113 Z2552 113),(R Z5664 u102 102),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3735,Z7042,(R u65 Z221 65)⟩,⟨Z1138,(R Z4958 u102 102),(R Z7658 u88 88),Z1138⟩,⟨Z1965,(R (R Z5351 u26 26) u90 90),Z1965,Z1965⟩,⟨Z2731,(R (R Z5819 u56 56) u102 102),Z2731,Z2731⟩⟩,⟨⟨(R Z509 u90 90),(R Z4124 u78 78),Z7211,(R Z509 u90 90)⟩,⟨Z1385,(R Z5061 u78 78),Z1385,Z1385⟩,⟨(R u43 Z2218 43),Z5478,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u43 Z3015 43),(R Z6356 u88 88),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨Z762,Z4360,(R Z7350 u16 16),Z762⟩,⟨Z1575,(R Z5152 u78 78),Z1575,Z1575⟩,⟨(R u109 Z2327 109),(R Z5578 u87 87),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R Z3262 u128 128),(R Z6773 u16 16),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3591,Z6943,(R u65 Z64 65)⟩,⟨(R (R Z1036 u88 88) u92 92),(R (R Z4636 u56 56) u102 102),Z7546,(R (R Z1036 u88 88) u92 92)⟩,⟨Z1833,Z5267,Z1833,Z1833⟩,⟨(R u113 Z2605 113),Z5724,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z270 u8 8),Z3799,Z7074,(R Z270 u8 8)⟩,⟨Z1157,(R (R Z4982 u26 26) u90 90),Z7708,Z1157⟩,⟨Z2025,(R (R Z5393 u56 56) u102 102),Z2025,Z2025⟩,⟨Z2801,Z5856,Z2801,Z2801⟩⟩,⟨⟨(R u107 Z558 107),(R Z4172 u78 78),Z7239,(R u107 Z558 107)⟩,⟨Z1421,(R (R (R Z5089 u26 26) u78 78) u90 90),Z1421,Z1421⟩,⟨(R u107 Z2239 107),(R Z5499 u56 56),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u64 Z3063 64),Z6442,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R u72 Z823 72),(R Z4412 u87 87),(R Z7401 u92 92),(R u72 Z823 72)⟩,⟨Z1591,(R (R Z5171 u78 78) u102 102),Z1591,Z1591⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z5599 u26 26) u90 90),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3328,Z6809,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3633,Z6969,(R u65 Z115 65)⟩,⟨(R Z1089 u87 87),(R Z4904 u78 78),Z7598,(R Z1089 u87 87)⟩,⟨Z1866,Z5295,Z1866,Z1866⟩,⟨Z2663,Z5751,Z2663,Z2663⟩⟩,⟨⟨(R u72 Z380 72),Z3858,Z7125,(R u72 Z380 72)⟩,⟨Z1212,(R Z5008 u56 56),Z7779,Z1212⟩,⟨Z2081,(R (R Z5431 u26 26) u90 90),Z2081,Z2081⟩,⟨(R Z2838 u87 87),(R Z6056 u88 88),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R Z616 u92 92),Z4234,(R Z7294 u16 16),(R Z616 u92 92)⟩,⟨Z1490,(R (R Z5108 u78 78) u87 87),Z1490,Z1490⟩,⟨(R u107 Z2271 107),(R (R (R Z5520 u26 26) u87 87) u90 90),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u45 Z3124 45),(R Z6537 u92 92),(R u45 Z3124 45),(R u45 Z3124 45)⟩⟩,⟨⟨Z922,(R (R Z4450 u26 26) u90 90),(R Z7425 u88 88),Z922⟩,⟨(R Z1624 u87 87),(R (R Z5195 u26 26) u90 90),(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨(R u49 Z2496 49),(R (R Z5619 u26 26) u90 90),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3390,(R Z6843 u92 92),Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3493,Z6892,(R u65 Z19 65)⟩,⟨(R Z985 u87 87),Z4520,Z7457,(R Z985 u87 87)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5229 u87 87),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2524 49),(R (R (R Z5643 u26 26) u56 56) u90 90),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u72 Z180 72),Z3707,Z7004,(R u72 Z180 72)⟩,⟨Z1110,(R (R Z4939 u26 26) u90 90),(R (R Z7645 u88 88) u92 92),Z1110⟩,⟨(R u109 Z1931 109),(R (R Z5336 u56 56) u87 87),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u49 Z2693 49),(R Z5785 u56 56),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4070 u26 26) u90 90),(R Z7184 u16 16),(R u65 Z437 65)⟩,⟨(R Z1305 u90 90),Z5044,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2193,(R Z5456 u102 102),Z2193,Z2193⟩,⟨(R Z2970 u26 26),Z6296,(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R Z695 u16 16),Z4310,(R Z7329 u16 16),(R Z695 u16 16)⟩,⟨Z1533,(R Z5132 u78 78),Z1533,Z1533⟩,⟨(R u109 Z2314 109),(R (R Z5555 u56 56) u87 87),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R u126 Z3208 126) u128 128),Z6750,(R (R u126 Z3208 126) u128 128),(R (R u126 Z3208 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3548,(R Z6925 u16 16),(R u1 Z36 1)⟩,⟨Z1002,Z4588,(R Z7522 u92 92),Z1002⟩,⟨(R Z1779 u102 102),Z5248,(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u113 Z2556 113),Z5693,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3759,Z7050,(R u65 Z231 65)⟩,⟨(R Z1143 u88 88),(R Z4962 u56 56),(R Z7665 u88 88),(R Z1143 u88 88)⟩,⟨Z1996,(R Z5374 u102 102),Z1996,Z1996⟩,⟨(R Z2757 u56 56),(R (R Z5828 u56 56) u102 102),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u43 Z516 43),(R (R Z4136 u78 78) u87 87),(R Z7217 u92 92),(R u43 Z516 43)⟩,⟨Z1400,(R Z5068 u78 78),Z1400,Z1400⟩,⟨(R u107 Z2226 107),(R Z5483 u102 102),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u107 Z3028 107),(R Z6404 u88 88),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z774,(R Z4380 u87 87),(R (R Z7358 u16 16) u92 92),Z774⟩,⟨Z1579,(R (R Z5157 u78 78) u102 102),Z1579,Z1579⟩,⟨(R u45 Z2331 45),(R Z5585 u87 87),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u64 Z3274 64),(R Z6783 u92 92),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3599,Z6950,(R u65 Z68 65)⟩,⟨(R (R Z1041 u88 88) u92 92),Z4676,(R Z7570 u88 88),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1841,Z5280,Z1841,Z1841⟩,⟨(R u113 Z2617 113),(R Z5731 u102 102),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z3813,Z7086,(R (R Z298 u78 78) u102 102)⟩,⟨Z1161,(R (R Z4986 u26 26) u90 90),(R Z7736 u92 92),Z1161⟩,⟨Z2038,(R Z5408 u56 56),Z2038,Z2038⟩,⟨(R Z2811 u56 56),(R Z5865 u56 56),(R Z2811 u56 56),(R Z2811 u56 56)⟩⟩,⟨⟨Z579,Z4194,(R Z7250 u92 92),Z579⟩,⟨Z1431,(R (R Z5094 u78 78) u102 102),Z1431,Z1431⟩,⟨(R u43 Z2243 43),(R Z5505 u56 56),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3076,(R Z6457 u88 88),Z3076,Z3076⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4424 u26 26) u90 90),Z7407,(R u49 (R u1 Z849 1) 49)⟩,⟨Z1602,(R Z5175 u78 78),Z1602,Z1602⟩,⟨Z2435,(R (R Z5603 u26 26) u90 90),Z2435,Z2435⟩,⟨Z3352,(R (R Z6819 u88 88) u92 92),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3641,(R Z6974 u88 88),(R u65 Z128 65)⟩,⟨(R Z1094 u87 87),(R Z4909 u78 78),Z7602,(R Z1094 u87 87)⟩,⟨Z1877,Z5302,Z1877,Z1877⟩,⟨Z2667,Z5758,Z2667,Z2667⟩⟩,⟨⟨(R u72 Z386 72),Z3868,Z7138,(R u72 Z386 72)⟩,⟨(R (R Z1225 u8 8) u56 56),(R Z5017 u56 56),Z7785,(R (R Z1225 u8 8) u56 56)⟩,⟨(R u72 Z2085 72),(R (R (R Z5435 u26 26) u90 90) u102 102),(R u72 Z2085 72),(R u72 Z2085 72)⟩,⟨Z2872,Z6068,Z2872,Z2872⟩⟩,⟨⟨(R u45 Z625 45),Z4242,(R Z7303 u16 16),(R u45 Z625 45)⟩,⟨Z1495,(R (R Z5114 u78 78) u87 87),Z1495,Z1495⟩,⟨(R u107 Z2275 107),(R Z5527 u87 87),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u126 (R u109 Z3141 109) 126),(R Z6557 u92 92),(R u126 (R u109 Z3141 109) 126),(R u126 (R u109 Z3141 109) 126)⟩⟩,⟨⟨Z932,(R (R (R Z4456 u26 26) u56 56) u90 90),(R Z7430 u88 88),Z932⟩,⟨(R u64 Z1629 64),(R Z5208 u87 87),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R u113 Z2506 113),(R (R Z5624 u26 26) u90 90),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3434,Z6852,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3500,Z6903,(R u65 Z23 65)⟩,⟨Z990,(R Z4540 u56 56),Z7464,Z990⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5235 u26 26) u90 90),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2528 49),(R (R (R Z5649 u26 26) u56 56) u90 90),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u72 Z186 72),Z3715,Z7011,(R u72 Z186 72)⟩,⟨Z1114,Z4945,(R (R Z7649 u88 88) u92 92),Z1114⟩,⟨Z1949,(R (R Z5341 u26 26) u90 90),Z1949,Z1949⟩,⟨(R u113 Z2712 113),(R Z5795 u102 102),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z459,Z4084,Z7193,Z459⟩,⟨Z1362,Z5050,Z1362,Z1362⟩,⟨Z2203,(R Z5460 u56 56),Z2203,Z2203⟩,⟨(R u126 Z2983 126),(R Z6312 u92 92),(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨(R Z747 u16 16),Z4324,(R (R Z7335 u16 16) u88 88),(R Z747 u16 16)⟩,⟨Z1547,(R (R Z5140 u78 78) u102 102),Z1547,Z1547⟩,⟨(R u109 Z2319 109),(R Z5566 u87 87),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u64 Z3218 64),(R Z6754 u92 92),(R u64 Z3218 64),(R u64 Z3218 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3557,(R Z6934 u88 88),(R u1 Z40 1)⟩,⟨Z1006,Z4604,Z7532,Z1006⟩,⟨Z1784,Z5253,Z1784,Z1784⟩,⟨(R u49 Z2576 49),Z5701,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3763,(R (R Z7058 u16 16) u92 92),(R u65 Z239 65)⟩,⟨Z1149,(R Z4967 u87 87),(R Z7670 u88 88),Z1149⟩,⟨Z2006,(R Z5378 u56 56),Z2006,Z2006⟩,⟨Z2764,Z5838,Z2764,Z2764⟩⟩,⟨⟨(R u107 Z542 107),(R Z4144 u78 78),(R Z7227 u88 88),(R u107 Z542 107)⟩,⟨(R Z1408 u92 92),(R Z5078 u78 78),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u107 Z2230 107),Z5488,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u107 Z3037 107),Z6416,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z809,(R Z4388 u87 87),(R Z7365 u16 16),Z809⟩,⟨Z1583,(R (R Z5161 u56 56) u78 78),Z1583,Z1583⟩,⟨(R u45 Z2338 45),(R (R (R Z5590 u26 26) u90 90) u102 102),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u64 (R (R Z3290 u56 56) u62 62) 64),(R Z6794 u88 88),(R u64 (R (R Z3290 u56 56) u62 62) 64),(R u64 (R (R Z3290 u56 56) u62 62) 64)⟩⟩⟩,⟨⟨⟨Z88,Z3613,(R Z6961 u92 92),Z88⟩,⟨Z1062,(R Z4694 u56 56),(R Z7574 u88 88),Z1062⟩,⟨Z1850,(R Z5286 u102 102),Z1850,Z1850⟩,⟨(R Z2650 u56 56),Z5738,(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨(R Z323 u8 8),Z3825,(R Z7097 u92 92),(R Z323 u8 8)⟩,⟨Z1166,Z4995,(R Z7744 u92 92),Z1166⟩,⟨Z2046,(R Z5414 u56 56),Z2046,Z2046⟩,⟨Z2818,(R Z5984 u88 88),Z2818,Z2818⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4204 u26 26) u90 90),Z7259,(R Z590 u16 16)⟩,⟨(R Z1435 u26 26),(R (R Z5098 u56 56) u78 78),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u43 Z2247 43),(R (R (R Z5511 u26 26) u87 87) u90 90),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R (R Z3100 u92 92) u128 128),(R Z6462 u88 88),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4432 u26 26) u90 90),Z7415,(R u113 (R u65 Z875 65) 113)⟩,⟨Z1610,(R Z5180 u78 78),Z1610,Z1610⟩,⟨Z2483,(R (R Z5608 u26 26) u90 90),Z2483,Z2483⟩,⟨Z3373,(R Z6824 u88 88),Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z156,Z3654,(R Z6978 u88 88),Z156⟩,⟨Z1098,(R Z4915 u78 78),Z7609,Z1098⟩,⟨Z1883,(R Z5307 u56 56),Z1883,Z1883⟩,⟨Z2672,(R Z5765 u102 102),Z2672,Z2672⟩⟩,⟨⟨(R u72 Z394 72),Z3882,Z7142,(R u72 Z394 72)⟩,⟨Z1266,(R Z5025 u56 56),Z7791,Z1266⟩,⟨(R u72 Z2095 72),(R (R (R Z5439 u26 26) u56 56) u90 90),(R u72 Z2095 72),(R u72 Z2095 72)⟩,⟨(R (R Z2890 u88 88) u128 128),Z6117,(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩⟩,⟨⟨(R u45 Z633 45),Z4252,(R (R Z7310 u16 16) u92 92),(R u45 Z633 45)⟩,⟨Z1506,(R (R (R Z5118 u26 26) u78 78) u90 90),Z1506,Z1506⟩,⟨Z2294,(R (R Z5538 u56 56) u87 87),Z2294,Z2294⟩,⟨(R u109 Z3150 109),Z6718,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z941,(R (R Z4468 u26 26) u90 90),Z7436,Z941⟩,⟨Z1636,Z5213,Z1636,Z1636⟩,⟨(R u113 Z2511 113),(R (R (R (R Z5628 u26 26) u56 56) u90 90) u102 102),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3454,Z6859,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3517,Z6909,(R u65 Z27 65)⟩,⟨Z994,Z4556,Z7492,Z994⟩,⟨Z1746,(R (R (R Z5239 u26 26) u90 90) u102 102),Z1746,Z1746⟩,⟨(R u49 Z2532 49),Z5656,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3721,Z7017,(R u1 Z195 1)⟩,⟨Z1128,(R (R Z4953 u26 26) u90 90),(R Z7654 u88 88),Z1128⟩,⟨Z1956,(R (R Z5346 u26 26) u90 90),Z1956,Z1956⟩,⟨(R u113 Z2719 113),(R Z5807 u56 56),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z500,Z4104,(R Z7205 u92 92),Z500⟩,⟨Z1371,(R Z5057 u78 78),Z1371,Z1371⟩,⟨(R u43 Z2212 43),Z5474,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z2996 u90 90),Z6320,(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨Z752,Z4348,(R (R Z7339 u16 16) u88 88),Z752⟩,⟨(R (R Z1566 u78 78) u90 90),(R Z5148 u78 78),(R (R Z1566 u78 78) u90 90),(R (R Z1566 u78 78) u90 90)⟩,⟨(R u109 Z2323 109),(R (R Z5573 u56 56) u87 87),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3255,Z6761,Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3582,Z6938,(R u1 Z44 1)⟩,⟨Z1018,(R Z4624 u102 102),Z7536,Z1018⟩,⟨(R u107 Z1818 107),Z5262,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2591 49),Z5714,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z266,Z3793,(R Z7065 u16 16),Z266⟩,⟨Z1153,(R Z4978 u87 87),(R Z7682 u88 88),Z1153⟩,⟨Z2018,Z5385,Z2018,Z2018⟩,⟨(R u126 Z2775 126),(R Z5847 u56 56),(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4160 u78 78) u102 102),(R Z7231 u88 88),(R u107 Z551 107)⟩,⟨Z1412,(R (R Z5084 u56 56) u78 78),Z1412,Z1412⟩,⟨(R u107 Z2235 107),Z5494,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3047,Z6426,Z3047,Z3047⟩⟩,⟨⟨Z813,(R Z4404 u87 87),(R Z7385 u16 16),Z813⟩,⟨Z1587,(R (R Z5166 u78 78) u102 102),Z1587,Z1587⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R (R Z5594 u26 26) u56 56) u90 90),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3322,Z6800,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3618,Z6965,(R u1 Z100 1)⟩,⟨Z1067,(R Z4712 u56 56),Z7580,Z1067⟩,⟨Z1858,(R Z5291 u102 102),Z1858,Z1858⟩,⟨(R Z2654 u56 56),Z5744,(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨(R u72 Z333 72),Z3845,(R Z7109 u88 88),(R u72 Z333 72)⟩,⟨Z1174,Z5003,Z7773,Z1174⟩,⟨Z2050,(R Z5425 u87 87),Z2050,Z2050⟩,⟨Z2830,Z6044,Z2830,Z2830⟩⟩,⟨⟨(R Z612 u92 92),Z4216,Z7265,(R Z612 u92 92)⟩,⟨Z1468,(R (R Z5103 u78 78) u87 87),Z1468,Z1468⟩,⟨(R u43 Z2251 43),(R (R (R Z5515 u26 26) u87 87) u90 90),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R (R Z3104 u92 92) u128 128),(R Z6484 u88 88),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨(R Z905 u26 26),(R (R Z4444 u26 26) u90 90),Z7419,(R Z905 u26 26)⟩,⟨(R Z1619 u87 87),(R Z5186 u78 78),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u49 Z2490 49),(R (R Z5612 u26 26) u90 90),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3380,Z6831,Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z165,Z3672,(R Z6992 u92 92),Z165⟩,⟨Z1102,(R Z4920 u78 78),Z7630,Z1102⟩,⟨Z1887,(R Z5323 u56 56),Z1887,Z1887⟩,⟨Z2676,Z5771,Z2676,Z2676⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z3890,(R Z7175 u16 16),(R (R u72 Z402 72) u88 88)⟩,⟨(R Z1279 u26 26),(R Z5033 u102 102),Z7819,(R Z1279 u26 26)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5445,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u49 Z2902 49),Z6140,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u109 Z660 109),Z4268,(R Z7317 u16 16),(R u109 Z660 109)⟩,⟨Z1515,(R (R (R Z5122 u26 26) u78 78) u90 90),Z1515,Z1515⟩,⟨(R u45 Z2306 45),(R Z5544 u87 87),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u126 Z3193 126),Z6725,(R u126 Z3193 126),(R u126 Z3193 126)⟩⟩,⟨⟨Z958,(R Z4484 u102 102),(R Z7448 u92 92),Z958⟩,⟨(R Z1646 u16 16),Z5217,(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u113 Z2515 113),(R (R Z5633 u26 26) u90 90),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3462,Z6870,Z3462,Z3462⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3488,Z6888,(R u1 Z9 1)⟩,⟨Z972,Z4510,Z7454,Z972⟩,⟨(R (R (R Z1676 u88 88) u92 92) u128 128),(R Z5223 u87 87),(R (R (R Z1676 u88 88) u92 92) u128 128),(R (R (R Z1676 u88 88) u92 92) u128 128)⟩,⟨(R u113 Z2521 113),(R (R (R Z5639 u26 26) u56 56) u90 90),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z177,Z3683,(R Z6999 u92 92),Z177⟩,⟨Z1107,Z4932,(R Z7641 u88 88),Z1107⟩,⟨(R u45 Z1904 45),(R Z5333 u87 87),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2681,Z5778,Z2681,Z2681⟩⟩,⟨⟨(R u1 Z414 1),Z4062,(R Z7180 u16 16),(R u1 Z414 1)⟩,⟨(R Z1301 u90 90),Z5039,(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2176,Z5451,Z2176,Z2176⟩,⟨Z2942,(R (R Z6248 u16 16) u88 88),Z2942,Z2942⟩⟩,⟨⟨(R Z692 u16 16),Z4296,(R Z7325 u16 16),(R Z692 u16 16)⟩,⟨Z1521,(R Z5129 u78 78),Z1521,Z1521⟩,⟨(R u45 Z2311 45),(R Z5550 u87 87),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R (R u126 Z3205 126) u128 128),Z6739,(R (R u126 Z3205 126) u128 128),(R (R u126 Z3205 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3545,(R (R Z6920 u16 16) u88 88),(R u65 Z32 65)⟩,⟨Z999,(R Z4576 u56 56),(R Z7507 u88 88),Z999⟩,⟨Z1756,(R (R Z5244 u26 26) u90 90),Z1756,Z1756⟩,⟨(R u113 Z2553 113),Z5679,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3737,(R Z7043 u92 92),(R u65 Z225 65)⟩,⟨Z1139,Z4959,(R Z7660 u88 88),Z1139⟩,⟨Z1966,Z5358,Z1966,Z1966⟩,⟨Z2734,(R Z5823 u102 102),Z2734,Z2734⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R Z4128 u78 78),Z7212,(R (R Z510 u78 78) u90 90)⟩,⟨Z1397,(R Z5064 u78 78),Z1397,Z1397⟩,⟨(R u43 Z2223 43),Z5480,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u43 Z3016 43),(R Z6364 u92 92),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨Z764,Z4366,(R (R Z7353 u16 16) u92 92),Z764⟩,⟨Z1576,(R (R Z5153 u56 56) u78 78),Z1576,Z1576⟩,⟨(R u109 Z2328 109),(R Z5580 u87 87),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3263,Z6779,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3593,Z6944,(R u65 Z65 65)⟩,⟨(R (R Z1037 u88 88) u92 92),(R Z4640 u102 102),Z7561,(R (R Z1037 u88 88) u92 92)⟩,⟨Z1837,(R Z5269 u102 102),Z1837,Z1837⟩,⟨(R u113 Z2613 113),(R Z5727 u102 102),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z273 u8 8),Z3800,Z7078,(R Z273 u8 8)⟩,⟨Z1158,(R (R (R Z4983 u26 26) u90 90) u102 102),(R Z7733 u92 92),Z1158⟩,⟨Z2026,(R Z5396 u102 102),Z2026,Z2026⟩,⟨Z2807,(R Z5859 u56 56),Z2807,Z2807⟩⟩,⟨⟨Z559,(R (R Z4176 u56 56) u78 78),Z7240,Z559⟩,⟨Z1422,(R Z5090 u78 78),Z1422,Z1422⟩,⟨(R u107 Z2240 107),Z5500,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u64 Z3065 64),(R Z6450 u88 88),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨(R Z826 u78 78),(R Z4418 u87 87),Z7402,(R Z826 u78 78)⟩,⟨Z1592,(R Z5172 u78 78),Z1592,Z1592⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R (R Z5600 u26 26) u90 90) u102 102),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3339,Z6810,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3635,(R Z6971 u88 88),(R u65 Z117 65)⟩,⟨(R Z1090 u87 87),(R Z4906 u78 78),Z7599,(R Z1090 u87 87)⟩,⟨Z1873,Z5297,Z1873,Z1873⟩,⟨Z2664,Z5755,Z2664,Z2664⟩⟩,⟨⟨(R u72 Z381 72),Z3860,(R Z7128 u92 92),(R u72 Z381 72)⟩,⟨(R Z1222 u8 8),Z5009,Z7782,(R Z1222 u8 8)⟩,⟨(R u72 Z2082 72),(R (R Z5432 u26 26) u90 90),(R u72 Z2082 72),(R u72 Z2082 72)⟩,⟨(R Z2839 u87 87),(R Z6062 u92 92),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R Z617 u92 92),Z4236,(R (R Z7295 u16 16) u88 88),(R Z617 u92 92)⟩,⟨Z1492,(R (R Z5110 u78 78) u87 87),Z1492,Z1492⟩,⟨(R u107 Z2272 107),(R Z5521 u87 87),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u126 (R u109 Z3134 109) 126),(R Z6538 u92 92),(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩,⟨⟨Z925,(R (R Z4451 u26 26) u90 90),(R Z7426 u88 88),Z925⟩,⟨Z1625,Z5203,Z1625,Z1625⟩,⟨(R u49 Z2497 49),(R (R Z5620 u26 26) u90 90),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3412,Z6849,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3495,Z6898,(R u65 Z20 65)⟩,⟨Z986,(R Z4524 u102 102),Z7458,Z986⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5230 u87 87),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2525 49),(R (R Z5644 u26 26) u90 90),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z181,Z3708,Z7005,Z181⟩,⟨Z1111,Z4942,(R (R Z7646 u88 88) u92 92),Z1111⟩,⟨(R Z1939 u102 102),(R Z5337 u87 87),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R u49 Z2694 49),Z5787,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4072 u26 26) u90 90),(R Z7186 u16 16),(R u65 Z440 65)⟩,⟨Z1306,Z5046,Z1306,Z1306⟩,⟨Z2197,Z5457,Z2197,Z2197⟩,⟨(R (R Z2972 u26 26) u62 62),Z6298,(R (R Z2972 u26 26) u62 62),(R (R Z2972 u26 26) u62 62)⟩⟩,⟨⟨(R Z697 u16 16),(R (R Z4318 u26 26) u90 90),(R Z7330 u16 16),(R Z697 u16 16)⟩,⟨(R Z1540 u26 26),(R Z5133 u78 78),(R Z1540 u26 26),(R Z1540 u26 26)⟩,⟨(R u109 Z2315 109),(R (R Z5561 u87 87) u102 102),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R u126 Z3210 126) u128 128),Z6751,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3550,(R Z6928 u16 16),(R u1 Z37 1)⟩,⟨Z1003,(R Z4592 u102 102),(R Z7523 u92 92),Z1003⟩,⟨(R Z1780 u102 102),Z5249,(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u113 Z2557 113),Z5695,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3760,(R Z7054 u16 16),(R u65 Z232 65)⟩,⟨(R Z1144 u88 88),Z4963,(R Z7667 u88 88),(R Z1144 u88 88)⟩,⟨Z1997,Z5375,Z1997,Z1997⟩,⟨(R (R Z2758 u56 56) u62 62),(R Z5829 u102 102),(R (R Z2758 u56 56) u62 62),(R (R Z2758 u56 56) u62 62)⟩⟩,⟨⟨(R u43 Z519 43),(R (R (R Z4138 u26 26) u78 78) u90 90),Z7218,(R u43 Z519 43)⟩,⟨Z1403,(R Z5070 u78 78),Z1403,Z1403⟩,⟨(R u107 Z2227 107),(R (R Z5484 u56 56) u102 102),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u107 Z3031 107),Z6406,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z775,(R Z4382 u87 87),(R (R Z7359 u16 16) u92 92),Z775⟩,⟨Z1580,(R Z5158 u78 78),Z1580,Z1580⟩,⟨(R u45 Z2333 45),(R (R Z5587 u26 26) u90 90),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u64 Z3283 64),Z6784,(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3601,Z6955,(R u65 Z69 65)⟩,⟨Z1042,(R Z4680 u56 56),(R Z7571 u88 88),Z1042⟩,⟨Z1844,(R Z5281 u56 56),Z1844,Z1844⟩,⟨Z2626,(R Z5734 u56 56),Z2626,Z2626⟩⟩,⟨⟨Z300,Z3814,Z7091,Z300⟩,⟨Z1162,(R (R (R Z4987 u26 26) u56 56) u90 90),(R Z7737 u92 92),Z1162⟩,⟨Z2041,Z5409,Z2041,Z2041⟩,⟨(R Z2812 u56 56),(R Z5870 u56 56),(R Z2812 u56 56),(R Z2812 u56 56)⟩⟩,⟨⟨(R Z586 u16 16),Z4196,(R Z7251 u92 92),(R Z586 u16 16)⟩,⟨Z1432,(R Z5095 u78 78),Z1432,Z1432⟩,⟨(R u43 Z2244 43),Z5507,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3080,(R Z6458 u88 88),Z3080,Z3080⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4426 u26 26) u90 90),(R Z7411 u88 88),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1604,(R Z5177 u78 78),Z1604,Z1604⟩,⟨(R Z2457 u16 16),(R (R (R Z5604 u26 26) u56 56) u90 90),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3353,(R Z6820 u88 88),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3651,(R Z6975 u88 88),(R u65 Z130 65)⟩,⟨Z1095,(R Z4912 u78 78),Z7603,Z1095⟩,⟨Z1879,(R Z5303 u56 56),Z1879,Z1879⟩,⟨Z2669,Z5760,Z2669,Z2669⟩⟩,⟨⟨(R u72 Z388 72),Z3875,Z7139,(R u72 Z388 72)⟩,⟨(R (R Z1226 u8 8) u56 56),Z5018,Z7787,(R (R Z1226 u8 8) u56 56)⟩,⟨Z2092,(R (R Z5436 u26 26) u90 90),Z2092,Z2092⟩,⟨Z2878,Z6070,Z2878,Z2878⟩⟩,⟨⟨(R u45 Z627 45),Z4243,(R Z7305 u16 16),(R u45 Z627 45)⟩,⟨Z1497,(R (R (R Z5115 u26 26) u78 78) u90 90),Z1497,Z1497⟩,⟨(R u107 Z2276 107),(R Z5529 u87 87),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u109 Z3143 109),Z6620,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R Z933 u90 90),(R (R Z4458 u26 26) u90 90),(R Z7431 u88 88),(R Z933 u90 90)⟩,⟨Z1630,(R (R Z5209 u26 26) u90 90),Z1630,Z1630⟩,⟨(R u113 Z2507 113),(R (R (R Z5625 u26 26) u90 90) u102 102),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3439,Z6853,Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3501,Z6904,(R u65 Z24 65)⟩,⟨Z991,Z4542,Z7468,Z991⟩,⟨Z1731,(R (R Z5236 u26 26) u90 90),Z1731,Z1731⟩,⟨(R u49 Z2529 49),(R (R Z5651 u26 26) u90 90),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z187,Z3716,Z7012,Z187⟩,⟨Z1115,(R Z4948 u56 56),(R (R Z7650 u88 88) u92 92),Z1115⟩,⟨Z1950,(R (R Z5342 u26 26) u90 90),Z1950,Z1950⟩,⟨(R u113 Z2713 113),(R Z5798 u56 56),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z472,Z4088,Z7202,Z472⟩,⟨Z1364,(R Z5051 u56 56),Z1364,Z1364⟩,⟨Z2204,Z5461,Z2204,Z2204⟩,⟨(R u126 Z2984 126),Z6314,(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨(R Z748 u16 16),Z4336,(R (R Z7336 u16 16) u88 88),(R Z748 u16 16)⟩,⟨(R u126 Z1549 126),(R Z5143 u78 78),(R u126 Z1549 126),(R u126 Z1549 126)⟩,⟨(R u109 Z2320 109),(R Z5567 u87 87),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u64 Z3220 64),Z6755,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3572,Z6935,(R u1 Z41 1)⟩,⟨Z1007,(R Z4608 u56 56),Z7533,Z1007⟩,⟨(R u43 Z1789 43),Z5255,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2579 49),Z5706,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z244,Z3764,(R Z7059 u16 16),Z244⟩,⟨Z1150,(R Z4973 u87 87),(R Z7673 u88 88),Z1150⟩,⟨Z2012,Z5379,Z2012,Z2012⟩,⟨(R u126 Z2769 126),Z5840,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨(R u107 Z545 107),(R Z4148 u78 78),(R (R Z7228 u88 88) u92 92),(R u107 Z545 107)⟩,⟨(R Z1409 u92 92),(R (R Z5080 u78 78) u102 102),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u107 Z2232 107),Z5489,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u107 Z3041 107),Z6418,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z810,(R (R Z4390 u87 87) u102 102),(R Z7366 u16 16),Z810⟩,⟨Z1584,(R Z5162 u78 78),Z1584,Z1584⟩,⟨(R u109 Z2356 109),(R (R Z5591 u26 26) u90 90),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3318,(R Z6796 u92 92),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3614,Z6962,(R u1 Z89 1)⟩,⟨Z1063,(R Z4696 u56 56),(R Z7575 u88 88),Z1063⟩,⟨Z1852,(R Z5287 u102 102),Z1852,Z1852⟩,⟨(R Z2651 u56 56),Z5740,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R u72 Z328 72),Z3830,Z7098,(R u72 Z328 72)⟩,⟨Z1167,Z4997,(R Z7754 u92 92),Z1167⟩,⟨Z2047,Z5416,Z2047,Z2047⟩,⟨Z2819,(R Z5992 u92 92),Z2819,Z2819⟩⟩,⟨⟨(R Z591 u16 16),Z4206,Z7260,(R Z591 u16 16)⟩,⟨(R Z1437 u26 26),(R Z5099 u78 78),(R Z1437 u26 26),(R Z1437 u26 26)⟩,⟨(R u43 Z2248 43),(R (R (R Z5512 u26 26) u87 87) u90 90),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R (R Z3101 u92 92) u128 128),(R Z6464 u88 88),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4436 u26 26) u90 90),Z7416,(R u113 (R u65 Z876 65) 113)⟩,⟨Z1611,(R Z5182 u78 78),Z1611,Z1611⟩,⟨(R Z2484 u128 128),(R (R (R Z5609 u26 26) u90 90) u102 102),(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3375,(R Z6825 u88 88),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z161,Z3656,(R Z6979 u88 88),Z161⟩,⟨Z1099,(R Z4916 u78 78),Z7610,Z1099⟩,⟨Z1884,(R Z5309 u56 56),Z1884,Z1884⟩,⟨Z2673,(R Z5767 u102 102),Z2673,Z2673⟩⟩,⟨⟨(R u72 Z397 72),Z3884,Z7149,(R u72 Z397 72)⟩,⟨(R Z1275 u26 26),Z5026,Z7794,(R Z1275 u26 26)⟩,⟨(R Z2096 u102 102),(R (R Z5440 u26 26) u90 90),(R Z2096 u102 102),(R Z2096 u102 102)⟩,⟨(R (R Z2891 u88 88) u128 128),Z6118,(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨(R u45 Z634 45),(R Z4258 u87 87),(R Z7311 u16 16),(R u45 Z634 45)⟩,⟨Z1507,(R (R (R (R Z5119 u26 26) u78 78) u90 90) u102 102),Z1507,Z1507⟩,⟨(R u45 Z2299 45),(R Z5539 u87 87),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u109 Z3151 109),(R Z6719 u88 88),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z954,Z4472,(R Z7444 u92 92),Z954⟩,⟨(R u64 Z1638 64),(R Z5214 u102 102),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨(R u113 Z2512 113),(R (R (R Z5629 u26 26) u90 90) u102 102),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3456,Z6860,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3519,Z6913,(R u65 Z28 65)⟩,⟨Z995,(R Z4558 u102 102),(R (R Z7502 u88 88) u92 92),Z995⟩,⟨Z1748,(R (R Z5240 u26 26) u90 90),Z1748,Z1748⟩,⟨(R u113 Z2549 113),Z5658,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3722,Z7029,(R u1 Z200 1)⟩,⟨Z1129,Z4954,(R Z7655 u88 88),Z1129⟩,⟨Z1959,(R (R Z5347 u26 26) u90 90),Z1959,Z1959⟩,⟨(R u113 Z2720 113),Z5810,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),(R Z4108 u56 56),Z7206,(R (R Z506 u78 78) u90 90)⟩,⟨Z1375,(R Z5058 u78 78),Z1375,Z1375⟩,⟨(R u43 Z2213 43),Z5475,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2999,Z6332,Z2999,Z2999⟩⟩,⟨⟨Z753,Z4350,(R (R Z7340 u16 16) u88 88),Z753⟩,⟨Z1572,(R (R Z5149 u78 78) u102 102),Z1572,Z1572⟩,⟨(R u109 Z2324 109),(R Z5574 u87 87),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3258 u128 128),(R Z6766 u16 16),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3585,Z6940,(R u1 Z45 1)⟩,⟨Z1019,(R Z4628 u102 102),Z7537,Z1019⟩,⟨(R u107 Z1819 107),Z5263,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2602 113),Z5716,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z267,Z3794,Z7069,Z267⟩,⟨Z1154,(R (R Z4979 u26 26) u90 90),(R Z7685 u88 88),Z1154⟩,⟨Z2020,(R Z5386 u56 56),Z2020,Z2020⟩,⟨(R u126 Z2778 126),Z5851,(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R u107 Z554 107),(R Z4161 u78 78),(R Z7233 u88 88),(R u107 Z554 107)⟩,⟨Z1418,(R Z5085 u78 78),Z1418,Z1418⟩,⟨(R u107 Z2236 107),(R Z5495 u56 56),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3052,Z6430,Z3052,Z3052⟩⟩,⟨⟨(R u72 Z820 72),(R (R Z4406 u56 56) u87 87),(R Z7390 u16 16),(R u72 Z820 72)⟩,⟨Z1588,(R (R Z5167 u78 78) u102 102),Z1588,Z1588⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z5595 u26 26) u90 90),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3324,Z6801,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3619,Z6966,(R u1 Z101 1)⟩,⟨Z1068,(R Z4720 u56 56),(R Z7588 u92 92),Z1068⟩,⟨Z1859,Z5292,Z1859,Z1859⟩,⟨Z2659,Z5746,Z2659,Z2659⟩⟩,⟨⟨(R u72 Z335 72),Z3847,(R Z7114 u88 88),(R u72 Z335 72)⟩,⟨Z1202,(R Z5004 u102 102),Z7776,Z1202⟩,⟨Z2051,(R Z5426 u87 87),Z2051,Z2051⟩,⟨(R Z2835 u87 87),Z6050,(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨Z613,Z4220,Z7267,Z613⟩,⟨Z1471,(R (R Z5105 u78 78) u87 87),Z1471,Z1471⟩,⟨(R u43 Z2252 43),(R (R (R Z5516 u26 26) u87 87) u90 90),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3105,(R Z6486 u88 88),Z3105,Z3105⟩⟩,⟨⟨Z906,(R (R Z4446 u26 26) u90 90),Z7420,Z906⟩,⟨(R Z1620 u87 87),(R (R Z5187 u56 56) u78 78),(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨(R u49 Z2491 49),(R (R (R Z5613 u26 26) u56 56) u90 90),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3382,Z6833,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3674,(R Z6993 u92 92),(R Z166 u8 8)⟩,⟨Z1103,Z4922,(R (R Z7633 u88 88) u92 92),Z1103⟩,⟨Z1888,(R (R (R Z5327 u26 26) u87 87) u90 90),Z1888,Z1888⟩,⟨Z2677,Z5773,Z2677,Z2677⟩⟩,⟨⟨(R (R u72 Z403 72) u88 88),Z3892,(R (R Z7176 u16 16) u88 88),(R (R u72 Z403 72) u88 88)⟩,⟨Z1280,(R Z5035 u102 102),Z7838,Z1280⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5446 u102 102),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u113 Z2921 113),Z6160,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u109 Z663 109),Z4274,(R (R Z7320 u16 16) u88 88),(R u109 Z663 109)⟩,⟨Z1516,(R (R (R (R Z5123 u26 26) u56 56) u78 78) u90 90),Z1516,Z1516⟩,⟨(R u45 Z2307 45),(R Z5545 u87 87),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u126 Z3201 126),Z6734,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z959,Z4492,(R Z7449 u92 92),Z959⟩,⟨Z1654,(R Z5218 u56 56),Z1654,Z1654⟩,⟨(R u113 Z2516 113),(R (R (R Z5634 u26 26) u56 56) u90 90),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3463,Z6871,Z3463,Z3463⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36767 ok36767)
