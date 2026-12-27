import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s39849 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 114852675792889672121417788) (lf 9445795908718429044778) (lf 57349)) (node (lf 86441664369572064459407374) (lf 927853686511222860) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 16845889707) (lf 122604674154504) (lf 16845889707) (lf 16845889707)) (node (lf 2056403) (lf 1062924286098735112) (lf 2056403) (lf 2056403))) (node (node (lf 84122371432583) (lf 3424537) (lf 1098981670956531768) (lf 84122371432583)) (node (lf 57727112241189) (lf 11543969816) (lf 57727112241189) (lf 57727112241189)) (node (lf 13893181639) (lf 950373881590972452) (lf 13893181639) (lf 13893181639)) (node (lf 16443547813) (lf 9445831921022773657612) (lf 16443547813) (lf 16443547813))) (node (node (lf 113809185431691) (lf 3342661) (lf 113809185431691) (lf 113809185431691)) (node (lf 25841409253391) (lf 98966650126366) (lf 25841409253391) (lf 25841409253391)) (node (lf 8707854109071898132676) (lf 1153044112099770418) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 69826438291503) (lf 6936723459416915230756) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 83418980840616371656237074) (lf 3375481) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 33538661720085) (lf 112162266251316) (lf 33538661720085) (lf 33538661720085)) (node (lf 8117540287063797563540) (lf 9002641686692668473352) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 134705544077493) (lf 882796790993518630) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 1597579) (lf 9335178535360133824700) (lf 882808885621522480) (lf 1597579)) (node (lf 6509797393) (lf 86871082516496) (lf 6509797393) (lf 6509797393)) (node (lf 16980091053) (lf 950350790370050062) (lf 16980091053) (lf 16980091053)) (node (lf 8389369885) (lf 9002749775282748817420) (lf 8389369885) (lf 8389369885))) (node (node (lf 7379382255801213173892) (lf 3326245) (lf 140746079141944) (lf 7379382255801213173892)) (node (lf 57728185999369) (lf 756691601501437980) (lf 57728185999369) (lf 57728185999369)) (node (lf 99135164195684672269221896) (lf 1004407181648838694) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 13282196222757368004648) (lf 846754802251038734) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 7600842263877932630150) (lf 3391829) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 131403384971407) (lf 9150368779262130241576) (lf 131403384971407) (lf 131403384971407)) (node (lf 131405532717199) (lf 140752454680632) (lf 131405532717199) (lf 131405532717199)) (node (lf 9372022478413690945710) (lf 90163711967268) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 954862087250813060) (lf 3441023) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1098981675319574692) (lf 139650191573046) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 2023641) (lf 7674584199774221926408) (lf 2023641) (lf 2023641)) (node (lf 17114783987) (lf 7010609516003201613862) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 11074084997) (lf 9408965512754617893054) (lf 140746079141936) (lf 11074084997)) (node (lf 125906229469349) (lf 95667175669776) (lf 125906229469349) (lf 125906229469349)) (node (lf 140200551833775) (lf 1153037512614084622) (lf 140200551833775) (lf 140200551833775)) (node (lf 876645) (lf 936825693676109836) (lf 876645) (lf 876645))) (node (node (lf 13624500363) (lf 3211569) (lf 1062952873401057340) (lf 13624500363)) (node (lf 129204361732267) (lf 100067101294620) (lf 129204361732267) (lf 129204361732267)) (node (lf 1663051) (lf 116009886089258) (lf 1663051) (lf 1663051)) (node (lf 16040943819) (lf 747678905762365460) (lf 16040943819) (lf 16040943819))) (node (node (lf 26939175837705) (lf 3473761) (lf 26939175837705) (lf 26939175837705)) (node (lf 63225610018867) (lf 810743601981456430) (lf 63225610018867) (lf 63225610018867)) (node (lf 53331750395921) (lf 1062965523287736382) (lf 53331750395921) (lf 53331750395921)) (node (lf 16443662515) (lf 846766893926121508) (lf 16443662515) (lf 16443662515))) (node (node (lf 3825410069) (lf 286748) (lf 3825410069) (lf 3825410069)) (node (lf 135801968418983) (lf 136353267253326) (lf 135801968418983) (lf 135801968418983)) (node (lf 5973385241) (lf 74773770403848) (lf 5973385241) (lf 5973385241)) (node (lf 113643749955258445145505848) (lf 9445795906519405789222) (lf 113643749955258445145505848) (lf 113643749955258445145505848)))) (node (node (node (lf 10134560903) (lf 3318163) (lf 8781532982476628590642) (lf 10134560903)) (node (lf 127005338443943) (lf 138548129792016) (lf 127005338443943) (lf 127005338443943)) (node (lf 117111747322053) (lf 122605479460884) (lf 117111747322053) (lf 117111747322053)) (node (lf 1089999768121016514) (lf 1152998479011184652) (lf 1089999768121016514) (lf 1089999768121016514))) (node (node (lf 112711552835717) (lf 3178809) (lf 1153035862406922320) (lf 112711552835717)) (node (lf 846771849111306380) (lf 13690830876) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 100344237589254090412032012) (lf 134154579509296) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 130307900154029) (lf 855765297222058004) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 114358941237384) (lf 3244397) (lf 114358941237384) (lf 114358941237384)) (node (lf 33538930286643) (lf 954875282731991116) (lf 33538930286643) (lf 33538930286643)) (node (lf 1745107) (lf 134154579509352) (lf 1745107) (lf 1745107)) (node (lf 112434676557187076642734132) (lf 9445615761434799013924) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 10671579283) (lf 918841538447507508) (lf 10671579283) (lf 10671579283)) (node (lf 66524279119897) (lf 950340894362599432) (lf 66524279119897) (lf 66524279119897)) (node (lf 680011) (lf 7674692286165279014920) (lf 680011) (lf 680011)) (node (lf 16980599019) (lf 1098971775351849002) (lf 16980599019) (lf 16980599019))))) (node (node (node (node (lf 155659) (lf 139105067245805) (lf 882803388063301680) (lf 155659)) (node (lf 999903581552459926) (lf 5829855753602429288464) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1126004373065187498) (lf 950340894631034892) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 2056347) (lf 7674485122781442850828) (lf 2056347) (lf 2056347))) (node (node (lf 110511187370119) (lf 3522845) (lf 936856480001851448) (lf 110511187370119)) (node (lf 31338833174537) (lf 98966247473176) (lf 31338833174537) (lf 31338833174537)) (node (lf 13893165191) (lf 1071972720797663268) (lf 13893165191) (lf 13893165191)) (node (lf 7449944167) (lf 6936741461720796839950) (lf 7449944167) (lf 7449944167))) (node (node (lf 96217938927759) (lf 3457353) (lf 96217938927759) (lf 96217938927759)) (node (lf 61026049810447) (lf 113260301500446) (lf 61026049810447) (lf 61026049810447)) (node (lf 8707854107422429315212) (lf 122608297689144) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17114718443) (lf 8781397866791225835556) (lf 17114718443) (lf 17114718443))) (node (node (lf 99516071190675) (lf 3473785) (lf 99516071190675) (lf 99516071190675)) (node (lf 93091568025198314593222676) (lf 136351522422836) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 729159) (lf 639585917635510280) (lf 729159) (lf 729159)) (node (lf 9150688575524852891828) (lf 1098969576328527910) (lf 9150688575524852891828) (lf 9150688575524852891828)))) (node (node (node (lf 872488965) (lf 115457138711704186634747998) (lf 1071960072789655600) (lf 872488965)) (node (lf 352291) (lf 7379454313390888255504) (lf 352291) (lf 352291)) (node (lf 34638307647519) (lf 116008006647822) (lf 34638307647519) (lf 34638307647519)) (node (lf 138553297895628) (lf 7010510422517748121612) (lf 138553297895628) (lf 138553297895628))) (node (node (lf 7379454317793767399556) (lf 3309863) (lf 1153055653616320568) (lf 7379454317793767399556)) (node (lf 11342758052) (lf 783718697226534940) (lf 11342758052) (lf 11342758052)) (node (lf 114912455614661) (lf 1062965521677123622) (lf 114912455614661) (lf 114912455614661)) (node (lf 13282196222757233557544) (lf 9445615749340171108366) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 1187857) (lf 3539285) (lf 1187857) (lf 1187857)) (node (lf 131404458745999) (lf 100066832859176) (lf 131404458745999) (lf 131404458745999)) (node (lf 8781650092566125297806) (lf 116011094048828) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 17248919761) (lf 936838887815643172) (lf 17248919761) (lf 17248919761))) (node (node (lf 10268893331) (lf 878285499884830736) (lf 10268893331) (lf 10268893331)) (node (lf 34638441930803) (lf 13422559304) (lf 34638441930803) (lf 34638441930803)) (node (lf 1728663) (lf 747672308692598792) (lf 1728663) (lf 1728663)) (node (lf 16577781943) (lf 8707709970787567370278) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 13221601413) (lf 70927023808609) (lf 1153055653616320560) (lf 13221601413)) (node (lf 1026919682631073957) (lf 9371729694952907980816) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 565315) (lf 950352989795991572) (lf 565315) (lf 565315)) (node (lf 942187) (lf 801717703244398604) (lf 942187) (lf 942187))) (node (node (lf 9887580933094851559428) (lf 3326257) (lf 9445795918614033694780) (lf 9887580933094851559428)) (node (lf 11745452171) (lf 116559775957020) (lf 11745452171) (lf 11745452171)) (node (lf 13758980235) (lf 1098994318964588586) (lf 13758980235) (lf 13758980235)) (node (lf 1941613) (lf 801722100888240148) (lf 1941613) (lf 1941613))) (node (node (lf 3288473609) (lf 3195235) (lf 3288473609) (lf 3288473609)) (node (lf 11289920812058490978322) (lf 12081004596) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 14027448525) (lf 1153037515835310142) (lf 14027448525) (lf 14027448525)) (node (lf 66528306159701) (lf 1071946878650089508) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 84122774184073) (lf 13087014940) (lf 84122774184073) (lf 84122774184073)) (node (lf 1107989974220161190) (lf 136353669906516) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 8120901705) (lf 801715504221143048) (lf 8120901705) (lf 8120901705)) (node (lf 1153058410315284696) (lf 936842186350526506) (lf 1153058410315284696) (lf 1153058410315284696)))) (node (node (node (lf 11208351879) (lf 3293449) (lf 9445669812326908952626) (lf 11208351879)) (node (lf 127005875364007) (lf 9298275985030361579536) (lf 127005875364007) (lf 127005875364007)) (node (lf 117111478853765) (lf 1153037513016737812) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047258181) (lf 8707709956493916209164) (lf 7047258181) (lf 7047258181))) (node (node (lf 918828891648401546) (lf 3244349) (lf 1153051255569743976) (lf 918828891648401546)) (node (lf 1062952877763625100) (lf 16643981340) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 114912724082829) (lf 122607492333618) (lf 114912724082829) (lf 114912724082829)) (node (lf 16980484301) (lf 1098959680723943444) (lf 16980484301) (lf 16980484301))) (node (node (lf 3422724115) (lf 3162479) (lf 3422724115) (lf 3422724115)) (node (lf 33538661834789) (lf 100067235512366) (lf 33538661834789) (lf 33538661834789)) (node (lf 1744981) (lf 1099008065611399276) (lf 1744981) (lf 1744981)) (node (lf 139104664576213) (lf 9445669804630327558180) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1269899) (lf 13826023502) (lf 1269899) (lf 1269899)) (node (lf 11511308765289616048152) (lf 950352988990685192) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 614427) (lf 9002857859474782650376) (lf 614427) (lf 614427)) (node (lf 2089211) (lf 846770195413827626) (lf 2089211) (lf 2089211))))) (node (node (node (node (lf 1106053) (lf 141304224522429) (lf 1153019369732063280) (lf 1106053)) (node (lf 2080612377) (lf 94567663894544) (lf 2080612377) (lf 2080612377)) (node (lf 1126004372394033306) (lf 122604942131212) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 6510321741) (lf 6272631652368769122316) (lf 6510321741) (lf 6510321741))) (node (node (lf 110510650499205) (lf 3473695) (lf 1153029265336860728) (lf 110510650499205)) (node (lf 26940786647049) (lf 112160387203096) (lf 26940786647049) (lf 26940786647049)) (node (lf 44535120453701) (lf 1153044111160246308) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577847527) (lf 936826793187737614) (lf 16577847527) (lf 16577847527))) (node (node (lf 113810124955787) (lf 3359055) (lf 113810124955787) (lf 113810124955787)) (node (lf 61027123585039) (lf 138549069316126) (lf 61027123585039) (lf 61027123585039)) (node (lf 100948774286038799349235726) (lf 14160822328) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16040911055) (lf 765702100364902436) (lf 16040911055) (lf 16040911055))) (node (node (lf 117108257235077) (lf 3375485) (lf 117108257235077) (lf 117108257235077)) (node (lf 99517816152213) (lf 9150539922645040398388) (lf 99517816152213) (lf 99517816152213)) (node (lf 679959) (lf 666607515399782408) (lf 679959) (lf 679959)) (node (lf 8523817079) (lf 846767993437749286) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 1409392645) (lf 115457101795695841518534718) (lf 107759119401008) (lf 1409392645)) (node (lf 10773348927599102173218) (lf 9150341744470226436112) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 1432179319744348190) (lf 1004407180038225934) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 778271) (lf 9445480640251838119948) (lf 778271) (lf 778271))) (node (node (lf 2885804043) (lf 3195179) (lf 7674728343549600366652) (lf 2885804043)) (node (lf 1400875) (lf 918826688060915740) (lf 1400875) (lf 1400875)) (node (lf 114912455598217) (lf 1099000915765919782) (lf 114912455598217) (lf 114912455598217)) (node (lf 7315742795) (lf 6567779561946705330196) (lf 7315742795) (lf 7315742795))) (node (node (lf 44531361898509) (lf 3490135) (lf 44531361898509) (lf 44531361898509)) (node (lf 1071961176664260750) (lf 116559507521576) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 44535523156041) (lf 1098994320172548156) (lf 44535523156041) (lf 44535523156041)) (node (lf 140753462198480) (lf 1153011673150652452) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 10671546515) (lf 9663963152) (lf 10671546515) (lf 10671546515)) (node (lf 34638307680295) (lf 113263388508236) (lf 34638307680295) (lf 34638307680295)) (node (lf 2023623) (lf 765686707202113544) (lf 2023623) (lf 2023623)) (node (lf 70926621122665) (lf 9445588740936546369574) (lf 70926621122665) (lf 70926621122665)))) (node (node (node (lf 7231862348606289805445) (lf 17249067257) (lf 97863514652722) (lf 7231862348606289805445)) (node (lf 1368103) (lf 100065222246416) (lf 1368103) (lf 1368103)) (node (lf 1613893) (lf 116008409301012) (lf 1613893) (lf 1613893)) (node (lf 1990885) (lf 9002812825677532119052) (lf 1990885) (lf 1990885))) (node (node (lf 9887797112474035109892) (lf 3277107) (lf 9003083069142965534782) (lf 9887797112474035109892)) (node (lf 95119232770189) (lf 900815587817930780) (lf 95119232770189) (lf 95119232770189)) (node (lf 8634004080183119200394) (lf 116011093688368) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1639370194860933196) (lf 801722101290909716) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 79724190736521) (lf 3342691) (lf 79724190736521) (lf 79724190736521)) (node (lf 12148170899) (lf 13423181896) (lf 12148170899) (lf 12148170899)) (node (lf 14027448465) (lf 1071972722945146948) (lf 14027448465) (lf 14027448465)) (node (lf 68727597867061) (lf 846766896878944292) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 118757524684948) (lf 13087522846) (lf 118757524684948) (lf 118757524684948)) (node (lf 31339772813353) (lf 16912449632) (lf 31339772813353) (lf 31339772813353)) (node (lf 16711885013) (lf 882780298319167496) (lf 16711885013) (lf 16711885013)) (node (lf 140754200477912) (lf 801734195918815274) (lf 140754200477912) (lf 140754200477912)))) (node (node (node (lf 7305658333200028598407) (lf 3244301) (lf 9445804920315730313266) (lf 7305658333200028598407)) (node (lf 1035927981531660455) (lf 783709901133414424) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 7822338331541218279556) (lf 1004396186398179364) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7315693605) (lf 8781532961585907662860) (lf 7315693605) (lf 7315693605))) (node (node (lf 25840603766799) (lf 3162431) (lf 25840603766799) (lf 25840603766799)) (node (lf 26941189349391) (lf 927851479636181020) (lf 26941189349391) (lf 26941189349391)) (node (lf 121510062301381) (lf 1004417078058942514) (lf 121510062301381) (lf 121510062301381)) (node (lf 139104127590573) (lf 9002857866071852417044) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 12013723795) (lf 3342703) (lf 12013723795) (lf 12013723795)) (node (lf 64324987412517) (lf 116559910174766) (lf 64324987412517) (lf 64324987412517)) (node (lf 102762974726248130400632852) (lf 1153055659186454644) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139104933028053) (lf 9003083054849314373668) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 4093878285) (lf 1597536) (lf 4093878285) (lf 4093878285)) (node (lf 16845889725) (lf 116007603994632) (lf 16845889725) (lf 16845889725)) (node (lf 1810643) (lf 8781532959386884407304) (lf 1810643) (lf 1810643)) (node (lf 70926889607229) (lf 9445588743135569625130) (lf 70926889607229) (lf 70926889607229))))) (node (node (node (node (lf 1138823) (lf 9445872513900345131228) (lf 114354578456624) (lf 1138823)) (node (lf 6509813785) (lf 918813493921284112) (lf 6509813785) (lf 6509813785)) (node (lf 173731159187508) (lf 116007872823308) (lf 173731159187508) (lf 173731159187508)) (node (lf 8389369941) (lf 7231862344203410636812) (lf 8389369941) (lf 8389369941))) (node (node (lf 110511187435657) (lf 3195173) (lf 1098992666072973368) (lf 110511187435657)) (node (lf 57727112224777) (lf 136349643374616) (lf 57727112224777) (lf 57727112224777)) (node (lf 44535120437257) (lf 116009617260582) (lf 44535120437257) (lf 44535120437257)) (node (lf 15503777959) (lf 936826793187803150) (lf 15503777959) (lf 15503777959))) (node (node (lf 113811198697607) (lf 3490127) (lf 113811198697607) (lf 113811198697607)) (node (lf 96218744414351) (lf 1116987276863143976) (lf 96218744414351) (lf 96218744414351)) (node (lf 114912858300559) (lf 130856044576824) (lf 114912858300559) (lf 114912858300559)) (node (lf 16040714415) (lf 8781415881189735350308) (lf 16040714415) (lf 16040714415))) (node (node (lf 954846693886673028) (lf 3506557) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 134702859460773) (lf 116560447045686) (lf 134702859460773) (lf 134702859460773)) (node (lf 103367511432038938879508502) (lf 6272631650169745866760) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16712130803) (lf 1062940778772758566) (lf 16712130803) (lf 16712130803)))) (node (node (node (lf 4630683653) (lf 9445881521099734106334) (lf 1098992666072973360) (lf 4630683653)) (node (lf 99517413531813) (lf 810742500590780432) (lf 99517413531813) (lf 99517413531813)) (node (lf 12819226783) (lf 1062965520066510862) (lf 12819226783) (lf 12819226783)) (node (lf 8657838169) (lf 9445498654650347634700) (lf 8657838169) (lf 8657838169))) (node (node (lf 13624254603) (lf 3326251) (lf 9445615774628938547260) (lf 13624254603)) (node (lf 1342130965958639626) (lf 1116985074618007580) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 936859236700815496) (lf 116009885696042) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16846266603) (lf 7231862348601457147924) (lf 16846266603) (lf 16846266603))) (node (node (lf 3288473615) (lf 3318163) (lf 3288473615) (lf 3288473615)) (node (lf 1369121227842846736) (lf 139649252048936) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 44535523123217) (lf 1153044112770859068) (lf 44535523123217) (lf 44535523123217)) (node (lf 7852679219) (lf 7674647265562168016932) (lf 7852679219) (lf 7852679219))) (node (node (lf 12282159239) (lf 878301993096364056) (lf 12282159239) (lf 12282159239)) (node (lf 93696104730989123407757334) (lf 138552156323916) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1777753) (lf 74770549178376) (lf 1777753) (lf 1777753)) (node (lf 66527500640313) (lf 8781587019075087368230) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 2617368583) (lf 3219847) (lf 8781496953679609561138) (lf 2617368583)) (node (lf 88859811084653856798556166) (lf 113259361976336) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 55531042086981) (lf 950367283447365652) (lf 55531042086981) (lf 55531042086981)) (node (lf 1892547) (lf 936825693676175372) (lf 1892547) (lf 1892547))) (node (node (lf 112711552835723) (lf 3359031) (lf 1153029265337155652) (lf 112711552835723)) (node (lf 103915460010125) (lf 12080021532) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535388872717) (lf 14966128688) (lf 44535388872717) (lf 44535388872717)) (node (lf 16980484331) (lf 7674647256766074994708) (lf 16980484331) (lf 16980484331))) (node (node (lf 79724123619464) (lf 3309929) (lf 79724123619464) (lf 79724123619464)) (node (lf 16308953267) (lf 1409120) (lf 16308953267) (lf 16308953267)) (node (lf 14027399313) (lf 129756532932712) (lf 14027399313) (lf 14027399313)) (node (lf 68727329300533) (lf 7231979450987862016036) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1269787) (lf 878301994572759086) (lf 1269787) (lf 1269787)) (node (lf 66524279136297) (lf 139654889193596) (lf 66524279136297) (lf 66524279136297)) (node (lf 16711884953) (lf 1071931485487300616) (lf 16711884953) (lf 16711884953)) (node (lf 8523833459) (lf 9445534699940041080874) (lf 8523833459) (lf 8523833459)))) (node (node (node (lf 79790579942186610048679940) (lf 3178773) (lf 936852081955274808) (lf 79790579942186610048679940)) (node (lf 1384489) (lf 86871619387416) (lf 1384489) (lf 1384489)) (node (lf 1630279) (lf 116009483042852) (lf 1630279) (lf 1630279)) (node (lf 16443613413) (lf 9445669791436188024844) (lf 16443613413) (lf 16443613413))) (node (node (lf 81604190059559036492267526) (lf 3195205) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 61026184060967) (lf 756691605259616286) (lf 61026184060967) (lf 61026184060967)) (node (lf 130306155323533) (lf 1071972721737187378) (lf 130306155323533) (lf 130306155323533)) (node (lf 1957999) (lf 9445795896623801139220) (lf 1957999) (lf 1957999))) (node (node (lf 46731190542357) (lf 3178869) (lf 46731190542357) (lf 46731190542357)) (node (lf 64325524332597) (lf 139649654702126) (lf 64325524332597) (lf 64325524332597)) (node (lf 121510330671253) (lf 6936606350433440595976) (lf 121510330671253) (lf 121510330671253)) (node (lf 136905641074869) (lf 765703203097755686) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 2080595983) (lf 918844288233209928) (lf 2080595983) (lf 2080595983)) (node (lf 12684976283) (lf 950367282642059272) (lf 12684976283) (lf 12684976283)) (node (lf 1827019) (lf 8707800026287440527368) (lf 1827019) (lf 1827019)) (node (lf 70926889492541) (lf 9445669807928862441514) (lf 70926889492541) (lf 70926889492541)))))) (node (node (node (node (node (lf 90117) (lf 114852565098911132447113276) (lf 9003083058147849257002) (lf 90117)) (node (lf 105014032031887) (lf 116561319559252) (lf 105014032031887) (lf 105014032031887)) (node (lf 12013887643) (lf 1062965519663857672) (lf 12013887643) (lf 12013887643)) (node (lf 1728667) (lf 639588116121894924) (lf 1728667) (lf 1728667))) (node (node (lf 92918464454791) (lf 3375389) (lf 1153024867290284088) (lf 92918464454791)) (node (lf 31339370061863) (lf 954857689203769368) (lf 31339370061863) (lf 31339370061863)) (node (lf 15503794375) (lf 1004417077119418404) (lf 15503794375) (lf 15503794375)) (node (lf 15369543845) (lf 738668407435853838) (lf 15369543845) (lf 15369543845))) (node (node (lf 87420906365063) (lf 3375433) (lf 87420906365063) (lf 87420906365063)) (node (lf 61026049810471) (lf 100066161770526) (lf 61026049810471) (lf 61026049810471)) (node (lf 8117504253868195217548) (lf 116011093688376) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 69826438094895) (lf 7674593222366639472676) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 83418980840614172431630340) (lf 3408249) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 64325524299813) (lf 113261777895476) (lf 64325524299813) (lf 64325524299813)) (node (lf 9003002018649834406036) (lf 9445363544462503018504) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 9298276040563618513108) (lf 936839987327270950) (lf 9298276040563618513108) (lf 9298276040563618513108)))) (node (node (node (lf 1597587) (lf 9445872510601273245884) (lf 936852081955274800) (lf 1597587)) (node (lf 6509764625) (lf 9150296708473952649232) (lf 6509764625) (lf 6509764625)) (node (lf 139100905971885) (lf 950352989393338382) (lf 139100905971885) (lf 139100905971885)) (node (lf 14832804045) (lf 9445471633052583362572) (lf 14832804045) (lf 14832804045))) (node (node (lf 7379454313395251101828) (lf 3162407) (lf 1099008059235991608) (lf 7379454313395251101828)) (node (lf 89464347826477860678582280) (lf 783713199668314140) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 99135754527523827993837576) (lf 950367284655325222) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 13282128667113555558440) (lf 8707709957593427836942) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 7600842271574581174410) (lf 3424597) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 105015105872015) (lf 9297942731852075089960) (lf 105015105872015) (lf 105015105872015)) (node (lf 131405532684431) (lf 950363987596787772) (lf 131405532684431) (lf 131405532684431)) (node (lf 17248936173) (lf 846766893926055972) (lf 17248936173) (lf 17248936173))) (node (node (lf 1237015) (lf 3473791) (lf 1237015) (lf 1237015)) (node (lf 1098981675319574676) (lf 112163608428616) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1777815) (lf 738665112659066888) (lf 1777815) (lf 1777815)) (node (lf 16577880247) (lf 7231970444888118886438) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 13221568645) (lf 2105473) (lf 1153051255569743920) (lf 13221568645)) (node (lf 99517413499013) (lf 783705506442493968) (lf 99517413499013) (lf 99517413499013)) (node (lf 140200551833759) (lf 950349691261059092) (lf 140200551833759) (lf 140200551833759)) (node (lf 942181) (lf 76972793659404) (lf 942181) (lf 942181))) (node (node (lf 7453250302387237781643) (lf 3244337) (lf 1071960072790016060) (lf 7453250302387237781643)) (node (lf 11611234443) (lf 1409052) (lf 11611234443) (lf 11611234443)) (node (lf 5302231115) (lf 1062965521945559082) (lf 5302231115) (lf 5302231115)) (node (lf 16040943787) (lf 8781397857995132813332) (lf 16040943787) (lf 16040943787))) (node (node (lf 44531361882121) (lf 3490145) (lf 44531361882121) (lf 44531361882121)) (node (lf 11289650596080848748562) (lf 11678351406) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 53331750363153) (lf 1071972722542493758) (lf 53331750363153) (lf 53331750363153)) (node (lf 16577880243) (lf 855774093315080228) (lf 16577880243) (lf 16577880243))) (node (node (lf 31337759285257) (lf 548892) (lf 31337759285257) (lf 31337759285257)) (node (lf 105015642742935) (lf 138552290541646) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510288969) (lf 1062924286098276360) (lf 6510288969) (lf 6510288969)) (node (lf 113643749955257345633878072) (lf 9003083055948826001446) (lf 113643749955257345633878072) (lf 113643749955257345633878072)))) (node (node (node (lf 11208302727) (lf 3350935) (lf 9445615769131380408370) (lf 11208302727)) (node (lf 100616656707719) (lf 139647641436176) (lf 100616656707719) (lf 100616656707719)) (node (lf 125907840344261) (lf 1062965520469164052) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876069) (lf 7231970430594467725324) (lf 1876069) (lf 1876069))) (node (node (lf 774698310208405636) (lf 3211577) (lf 9445795929609149972560) (lf 774698310208405636)) (node (lf 1062952877763674276) (lf 13825064988) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 100344827939109294114947084) (lf 134155384815664) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16980484325) (lf 882786895388934164) (lf 16980484325) (lf 16980484325))) (node (node (lf 114358941221000) (lf 3260781) (lf 114358941221000) (lf 114358941221000)) (node (lf 31339638579237) (lf 1117004869317623884) (lf 31339638579237) (lf 31339638579237)) (node (lf 1728707) (lf 134155384815720) (lf 1728707) (lf 1728707)) (node (lf 139104933028083) (lf 936838889426518052) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10671579275) (lf 13087719478) (lf 10671579275) (lf 10671579275)) (node (lf 66524279021593) (lf 1004392885984198664) (lf 66524279021593) (lf 66524279021593)) (node (lf 1007699) (lf 846751503716155400) (lf 1007699) (lf 1007699)) (node (lf 2072827) (lf 1153014971685601322) (lf 2072827) (lf 2072827))))) (node (node (node (node (lf 548875) (lf 141304224719085) (lf 936846584397054000) (lf 548875)) (node (lf 999903581552459918) (lf 83572547584016) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1126004373065187482) (lf 1004392886252634124) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 9224371956932425629850) (lf 6051198665889813790732) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 110512261111943) (lf 3359007) (lf 107759119401016) (lf 110512261111943)) (node (lf 57728185999399) (lf 7379508360984463310872) (lf 57728185999399) (lf 57728185999399)) (node (lf 15503777927) (lf 1071979317867429924) (lf 15503777927) (lf 15503777927)) (node (lf 7047274535) (lf 9445498655749859262478) (lf 7047274535) (lf 7047274535))) (node (node (lf 113810124972175) (lf 3375437) (lf 113810124972175) (lf 113810124972175)) (node (lf 34637770711055) (lf 116558836432926) (lf 34637770711055) (lf 34637770711055)) (node (lf 8707854109071898083468) (lf 116011630624824) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040943823) (lf 9445480653445977653284) (lf 16040943823) (lf 16040943823))) (node (node (lf 117108257235091) (lf 3506553) (lf 117108257235091) (lf 117108257235091)) (node (lf 103915996995749) (lf 138550545711156) (lf 103915996995749) (lf 103915996995749)) (node (lf 974937) (lf 6936615357632695353352) (lf 974937) (lf 974937)) (node (lf 9298262528114529304756) (lf 1153012772662280230) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 1409359877) (lf 115457138711704186634616894) (lf 1153024867290284080) (lf 1409359877)) (node (lf 417827) (lf 7527028265980833103888) (lf 417827) (lf 417827)) (node (lf 69823216672815) (lf 122605076414478) (lf 69823216672815) (lf 69823216672815)) (node (lf 794719) (lf 7231871351402665394188) (lf 794719) (lf 794719))) (node (node (lf 1138699) (lf 3326247) (lf 7674701321951836094524) (lf 1138699)) (node (lf 92919873962120) (lf 819747494782369820) (lf 92919873962120) (lf 92919873962120)) (node (lf 110514274869385) (lf 1062972118746890278) (lf 110514274869385) (lf 110514274869385)) (node (lf 1925227) (lf 1152999578523205646) (lf 1925227) (lf 1925227))) (node (node (lf 9346855575561) (lf 3359063) (lf 9346855575561) (lf 9346855575561)) (node (lf 855780147877691534) (lf 109962437656616) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8781650092566125265038) (lf 122608163815484) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 140753462198480) (lf 90166933192740) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 10671562903) (lf 107212047613968) (lf 10671562903) (lf 10671562903)) (node (lf 31339772796967) (lf 136352864600136) (lf 31339772796967) (lf 31339772796967)) (node (lf 1827015) (lf 6936723444023752441864) (lf 1827015) (lf 1827015)) (node (lf 9372063017957968363702) (lf 9445579733737291612198) (lf 9372063017957968363702) (lf 9372063017957968363702)))) (node (node (node (lf 11074183301) (lf 70926889590881) (lf 846774590507515954) (lf 11074183301)) (node (lf 1026915284316102788) (lf 98965710602256) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 1614019) (lf 116008409235476) (lf 1614019) (lf 1614019)) (node (lf 106994141370981130044981282) (lf 7231925394598193938444) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 81000833945388945089052676) (lf 3162419) (lf 9445804925813288452156) (lf 81000833945388945089052676)) (node (lf 15772016811) (lf 136350985551900) (lf 15772016811) (lf 15772016811)) (node (lf 15772278987) (lf 1153014971685822506) (lf 15772278987) (lf 15772278987)) (node (lf 68726792478797) (lf 81367618945044) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 5435957257) (lf 3228003) (lf 5435957257) (lf 5435957257)) (node (lf 12282405043) (lf 918833291573428276) (lf 12282405043) (lf 12282405043)) (node (lf 114912858316945) (lf 1153044112905076798) (lf 114912858316945) (lf 114912858316945)) (node (lf 66528306159669) (lf 1098968476816965668) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 119307280490633) (lf 138551552344092) (lf 119307280490633) (lf 119307280490633)) (node (lf 1107989974220161174) (lf 138552693194836) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 5973286937) (lf 7674647250169005228040) (lf 5973286937) (lf 5973286937)) (node (lf 140754200477940) (lf 93465468076074) (lf 140754200477940) (lf 140754200477940)))) (node (node (node (lf 13355835527) (lf 3326217) (lf 1071954575231877170) (lf 13355835527)) (node (lf 127005338427527) (lf 711652306021744664) (lf 127005338427527) (lf 127005338427527)) (node (lf 125908377247941) (lf 950350791846445092) (lf 125908377247941) (lf 125908377247941)) (node (lf 7047258149) (lf 8781496932788888633356) (lf 7047258149) (lf 7047258149))) (node (node (lf 918828891447050372) (lf 3277117) (lf 9445831973799331790956) (lf 918828891447050372)) (node (lf 1433647) (lf 16912449564) (lf 1433647) (lf 1433647)) (node (lf 130305886871749) (lf 950362887414054962) (lf 130305886871749) (lf 130305886871749)) (node (lf 16980484269) (lf 1153002877057695764) (lf 16980484269) (lf 16980484269))) (node (node (lf 10134659219) (lf 3211631) (lf 10134659219) (lf 10134659219)) (node (lf 33538661834773) (lf 109962840309806) (lf 33538661834773) (lf 33538661834773)) (node (lf 64327135043605) (lf 1153051261139943532) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104664576181) (lf 1071946878650482724) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 4093878299) (lf 14228676692) (lf 4093878299) (lf 4093878299)) (node (lf 12819341491) (lf 116007603929096) (lf 12819341491) (lf 12819341491)) (node (lf 1007643) (lf 9445579717244617195528) (lf 1007643) (lf 1007643)) (node (lf 2056435) (lf 8781496949281563050026) (lf 2056435) (lf 2056435))))) (node (node (node (node (lf 1138821) (lf 139104664527069) (lf 103358120001584) (lf 1138821)) (node (lf 2080612369) (lf 783705503086903312) (lf 2080612369) (lf 2080612369)) (node (lf 1548349) (lf 116007872430092) (lf 1548349) (lf 1548349)) (node (lf 8389402717) (lf 738667307924226060) (lf 8389402717) (lf 8389402717))) (node (node (lf 92919001325701) (lf 3490079) (lf 114356189265976) (lf 92919001325701)) (node (lf 57727649128485) (lf 113259898847256) (lf 57727649128485) (lf 57727649128485)) (node (lf 44535120453641) (lf 950352991003951142) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040911047) (lf 1098956382188994574) (lf 16040911047) (lf 16040911047))) (node (node (lf 113811198697611) (lf 3408207) (lf 113811198697611) (lf 113811198697611)) (node (lf 91277957943850287122137102) (lf 139648580960286) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 100949364644900102929465358) (lf 14966128696) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040911023) (lf 7231889378995314442276) (lf 16040911023) (lf 16040911023))) (node (node (lf 117110136316053) (lf 3391869) (lf 117110136316053) (lf 117110136316053)) (node (lf 134702322573477) (lf 109963377180726) (lf 134702322573477) (lf 134702322573477)) (node (lf 974919) (lf 6936642379230459625480) (lf 974919) (lf 974919)) (node (lf 8121147447) (lf 882796790993584166) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 2483134469) (lf 141304358953199) (lf 1153029265336860720) (lf 2483134469)) (node (lf 10773348921001831055364) (lf 9297915697060171284496) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 12819292335) (lf 950367283044712462) (lf 12819292335) (lf 12819292335)) (node (lf 1827023) (lf 6936741460621285212172) (lf 1827023) (lf 1827023))) (node (node (lf 9597722763) (lf 3244331) (lf 882808888037507132) (lf 9597722763)) (node (lf 1342097980609806346) (lf 927833887449874460) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 119310502109321) (lf 116009885630506) (lf 119310502109321) (lf 119310502109321)) (node (lf 7315742763) (lf 738671706507608084) (lf 7315742763) (lf 7315742763))) (node (node (lf 1140973577) (lf 3359067) (lf 1140973577) (lf 1140973577)) (node (lf 26941189333009) (lf 11275075624) (lf 26941189333009) (lf 26941189333009)) (node (lf 53331750412365) (lf 1153024867290472508) (lf 53331750412365) (lf 53331750412365)) (node (lf 17181819088) (lf 801730897383931940) (lf 17181819088) (lf 17181819088))) (node (node (lf 12282159251) (lf 9664225296) (lf 12282159251) (lf 12282159251)) (node (lf 93694038668630720082395158) (lf 116561923440716) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1630359) (lf 6936741458422261956616) (lf 1630359) (lf 1630359)) (node (lf 70926621122617) (lf 8781532975879558823974) (lf 70926621122617) (lf 70926621122617)))) (node (node (node (lf 1105927) (lf 17249050873) (lf 1071954575231483954) (lf 1105927)) (node (lf 30239724216359) (lf 9150404794865009737744) (lf 30239724216359) (lf 30239724216359)) (node (lf 46734412161093) (lf 122605479067668) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876163) (lf 9445534683447366664204) (lf 1876163) (lf 1876163))) (node (node (lf 9887797112474236461060) (lf 3309875) (lf 936856481612562500) (lf 9887797112474236461060)) (node (lf 130303739125925) (lf 927837185984806940) (lf 130303739125925) (lf 130303739125925)) (node (lf 1679437) (lf 122608163455024) (lf 1679437) (lf 1679437)) (node (lf 1639378441399517260) (lf 6936777493816350752788) (lf 1639378441399517260) (lf 1639378441399517260))) (node (node (lf 114908697059469) (lf 3178857) (lf 114908697059469) (lf 114908697059469)) (node (lf 16308936883) (lf 13691617356) (lf 16308936883) (lf 16308936883)) (node (lf 14027432137) (lf 1098994320709419076) (lf 14027432137) (lf 14027432137)) (node (lf 66528306045013) (lf 8781496945983028166692) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 972861642219094152) (lf 13087604776) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 31339772813337) (lf 17046683744) (lf 31339772813337) (lf 31339772813337)) (node (lf 14564368537) (lf 936823494652919816) (lf 14564368537) (lf 14564368537)) (node (lf 140754200461528) (lf 7231925411090868355114) (lf 140754200461528) (lf 140754200461528)))) (node (node (node (lf 1122313) (lf 3293453) (lf 9445831941913494585394) (lf 1122313)) (node (lf 1035923583082487942) (lf 10200776728) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 8412634141899923931268) (lf 116009482977316) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852564549) (lf 9445615748240659480588) (lf 7852564549) (lf 7852564549))) (node (node (lf 43432789811215) (lf 3350935) (lf 43432789811215) (lf 43432789811215)) (node (lf 61026184060971) (lf 954875276826345500) (lf 61026184060971) (lf 61026184060971)) (node (lf 130306155323589) (lf 116010422960178) (lf 130306155323589) (lf 130306155323589)) (node (lf 130307497500845) (lf 9445579723841686962196) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 7748434236364146507923) (lf 3482023) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 64324987412501) (lf 11677728814) (lf 64324987412501) (lf 64324987412501)) (node (lf 134704738771141) (lf 5239505895649074839560) (lf 134704738771141) (lf 134704738771141)) (node (lf 139104933028021) (lf 9445804912619148918820) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 33537050976269) (lf 16644595832) (lf 33537050976269) (lf 33537050976269)) (node (lf 12685041835) (lf 122604673761288) (lf 12685041835) (lf 12685041835)) (node (lf 1810635) (lf 9002893888271801679880) (lf 1810635) (lf 1810635)) (node (lf 68727732019261) (lf 882798992432857130) (lf 68727732019261) (lf 68727732019261))))) (node (node (node (node (lf 1204359) (lf 9445872513900345131196) (lf 6979780656) (lf 1204359)) (node (lf 6509813777) (lf 927820693310242832) (lf 6509813777) (lf 6509813777)) (node (lf 1423205656064065564) (lf 1098994316951322636) (lf 1423205656064065564) (lf 1423205656064065564)) (node (lf 6241820701) (lf 7674584201973245181964) (lf 6241820701) (lf 6241820701))) (node (node (lf 110512261177481) (lf 3227941) (lf 1153035862406725688) (lf 110512261177481)) (node (lf 31339370061833) (lf 138548666662936) (lf 31339370061833) (lf 31339370061833)) (node (lf 57729259970569) (lf 122606687027238) (lf 57729259970569) (lf 57729259970569)) (node (lf 1108016365720617126) (lf 1152999578522812430) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 113811198828687) (lf 3539279) (lf 113811198828687) (lf 113811198828687)) (node (lf 131403384971431) (lf 95668786282536) (lf 131403384971431) (lf 131403384971431)) (node (lf 114912858267791) (lf 130856849883192) (lf 114912858267791) (lf 114912858267791)) (node (lf 140203773485231) (lf 9002776810074652622884) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 954862087250813074) (lf 3359103) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 134702859460757) (lf 12214599734) (lf 134702859460757) (lf 134702859460757)) (node (lf 1777875) (lf 738665108900970504) (lf 1777875) (lf 1777875)) (node (lf 17114800375) (lf 1071947978161717286) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 4630814725) (lf 9445881521099733975230) (lf 1153035862406725680) (lf 4630814725)) (node (lf 95119098552453) (lf 11543904272) (lf 95119098552453) (lf 95119098552453)) (node (lf 17114325167) (lf 1071972719321268238) (lf 17114325167) (lf 17114325167)) (node (lf 8657838161) (lf 76969572433932) (lf 8657838161) (lf 8657838161))) (node (node (lf 10403045515) (lf 3457327) (lf 936852083566051388) (lf 10403045515)) (node (lf 10994736874783047434250) (lf 1134999473395925020) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 972888033719779464) (lf 950362886877184042) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 15906726091) (lf 7674584206371291693076) (lf 15906726091) (lf 15906726091))) (node (node (lf 5435957263) (lf 3375457) (lf 5435957263) (lf 5435957263)) (node (lf 167129056133136) (lf 7527172394363048755240) (lf 167129056133136) (lf 167129056133136)) (node (lf 53331750412305) (lf 950367286265937982) (lf 53331750412305) (lf 53331750412305)) (node (lf 111830139851395719213236274) (lf 8781451909986754379812) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 6715326495144419672198) (lf 13087473688) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 105015642841255) (lf 139651667968076) (lf 105015642841255) (lf 105015642841255)) (node (lf 6510288981) (lf 846751500763267080) (lf 6510288981) (lf 6510288981)) (node (lf 113643749955258445950943320) (lf 9445669805729839185958) (lf 113643749955258445950943320) (lf 113643749955258445950943320)))) (node (node (node (lf 2617434119) (lf 3252619) (lf 9002857882564526833714) (lf 2617434119)) (node (lf 88859811120682653817520134) (lf 116557896908816) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 97926681079912863791333380) (lf 950373880517230612) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990891) (lf 76972793724940) (lf 1990891) (lf 1990891))) (node (node (lf 95117487743109) (lf 3424567) (lf 9445795923012080205892) (lf 95117487743109)) (node (lf 130304812884133) (lf 918833285130780700) (lf 130304812884133) (lf 130304812884133)) (node (lf 59928820162573) (lf 129756532932656) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906726093) (lf 9002812830075578630164) (lf 15906726093) (lf 15906726093))) (node (node (lf 936828446616682632) (lf 3342697) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 16308920467) (lf 16644407416) (lf 16308920467) (lf 16308920467)) (node (lf 941365585509941392) (lf 129757338239080) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 68727329169461) (lf 855774096133701668) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 2080612379) (lf 13087653934) (lf 2080612379) (lf 2080612379)) (node (lf 66524279136281) (lf 1135019264605683788) (lf 66524279136281) (lf 66524279136281)) (node (lf 1117012018828214424) (lf 1098953083654176776) (lf 1117012018828214424) (lf 1117012018828214424)) (node (lf 8523833451) (lf 846770192461004842) (lf 8523833451) (lf 8523833451)))) (node (node (node (lf 79791760605864921497911300) (lf 3227925) (lf 103361072824376) (lf 79791760605864921497911300)) (node (lf 26940786663461) (lf 92369177608216) (lf 26940786663461) (lf 26940786663461)) (node (lf 5302198343) (lf 122606552809508) (lf 5302198343) (lf 5302198343)) (node (lf 15906676933) (lf 1098955282677825548) (lf 15906676933) (lf 15906676933))) (node (node (lf 81605370723237347941498886) (lf 3227973) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 34637904994319) (lf 11544018974) (lf 34637904994319) (lf 34637904994319)) (node (lf 130306960629957) (lf 1071979318806954034) (lf 130306960629957) (lf 130306960629957)) (node (lf 69826438324303) (lf 9445831925420820168724) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 46732801155093) (lf 3228021) (lf 46732801155093) (lf 46732801155093)) (node (lf 31339638464533) (lf 1135002771931267118) (lf 31339638464533) (lf 31339638464533)) (node (lf 134705007206549) (lf 7231754255613330292744) (lf 134705007206549) (lf 134705007206549)) (node (lf 139104664461525) (lf 9445498668943998795814) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 2080563215) (lf 927851487487967304) (lf 2080563215) (lf 2080563215)) (node (lf 16845873323) (lf 950373879711924232) (lf 16845873323) (lf 16845873323)) (node (lf 2056415) (lf 8781587002582412951560) (lf 2056415) (lf 2056415)) (node (lf 68727329366077) (lf 1071950177185366058) (lf 68727329366077) (lf 68727329366077)))))) (node (node (node (node (node (lf 90119) (lf 114852675792886373586534460) (lf 97860293378096) (lf 90119)) (node (lf 105014031999119) (lf 138551552344160) (lf 105014031999119) (lf 105014031999119)) (node (lf 16845791403) (lf 1071972718918615048) (lf 16845791403) (lf 16845791403)) (node (lf 2056395) (lf 639588116658765836) (lf 2056395) (lf 2056395))) (node (node (lf 110510650499207) (lf 3391773) (lf 104460584468536) (lf 110510650499207)) (node (lf 26940786663433) (lf 1116987275789402136) (lf 26940786663433) (lf 26940786663433)) (node (lf 13490512007) (lf 116009483436068) (lf 13490512007) (lf 13490512007)) (node (lf 1099008066820014244) (lf 6936723447322287325198) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 96216999387271) (lf 3408201) (lf 96216999387271) (lf 96216999387271)) (node (lf 34637770743823) (lf 109961766567966) (lf 34637770743823) (lf 34637770743823)) (node (lf 8707800064226900869260) (lf 122608163455032) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13503584176538450182190) (lf 747687705076613156) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 83418980840616371454885892) (lf 3424633) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 64325524299797) (lf 116560312827956) (lf 64325524299797) (lf 64325524299797)) (node (lf 9002984002601856041108) (lf 6051171642093026263048) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 9298276040563618513076) (lf 91266444820518) (lf 9298276040563618513076) (lf 9298276040563618513076)))) (node (node (node (lf 873778601320824964) (lf 2089087) (lf 103361072824368) (lf 873778601320824964)) (node (lf 303139) (lf 6420223621556246741008) (lf 303139) (lf 303139)) (node (lf 138551150149804) (lf 122605076348942) (lf 138551150149804) (lf 138551150149804)) (node (lf 16980353237) (lf 747674507715854348) (lf 16980353237) (lf 16980353237))) (node (node (lf 7379454317793297612932) (lf 3211559) (lf 1153051255569743928) (lf 7379454317793297612932)) (node (lf 92919941079177) (lf 10603446300) (lf 92919941079177) (lf 92919941079177)) (node (lf 99135754527527676485877768) (lf 116009617653798) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 108807751456828358694338600) (lf 8781496933888400261134) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 7600842271574581174406) (lf 3473749) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 131404458746023) (lf 9371729708147047514152) (lf 131404458746023) (lf 131404458746023)) (node (lf 8781650092566125297862) (lf 950367286131720252) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16040960209) (lf 855774093315014692) (lf 16040960209) (lf 16040960209))) (node (node (lf 3691192343) (lf 3506559) (lf 3691192343) (lf 3691192343)) (node (lf 1098981675319459988) (lf 113263120072776) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1728711) (lf 9445471630853560107016) (lf 1728711) (lf 1728711)) (node (lf 17114783975) (lf 7674692302657953431590) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 10000375941) (lf 70927023841401) (lf 1099009158747635760) (lf 10000375941)) (node (lf 125906229502117) (lf 9150368766067990708240) (lf 125906229502117) (lf 125906229502117)) (node (lf 140200551768223) (lf 950350790772703252) (lf 140200551768223) (lf 140200551768223)) (node (lf 876647) (lf 1098955282677366796) (lf 876647) (lf 876647))) (node (node (lf 1155085) (lf 3260721) (lf 1098981670956892220) (lf 1155085)) (node (lf 15772000427) (lf 109962706092060) (lf 15772000427) (lf 15772000427)) (node (lf 13893214411) (lf 1071972721200316458) (lf 13893214411) (lf 13893214411)) (node (lf 15772246187) (lf 9445480644649884631060) (lf 15772246187) (lf 15772246187))) (node (node (lf 3288473613) (lf 3514795) (lf 3288473613) (lf 3288473613)) (node (lf 11289920813158069854242) (lf 1116988376643207214) (lf 11289920813158069854242) (lf 11289920813158069854242)) (node (lf 12396576851988690042896) (lf 1071979319612260414) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 9224480056519836713138) (lf 936838887815708708) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3825410057) (lf 1597468) (lf 3825410057) (lf 3825410057)) (node (lf 135802505322663) (lf 139651802185806) (lf 135802505322663) (lf 135802505322663)) (node (lf 8120967257) (lf 1098953083654111240) (lf 8120967257) (lf 8120967257)) (node (lf 141303956300021) (lf 93462246850602) (lf 141303956300021) (lf 141303956300021)))) (node (node (node (lf 13355786375) (lf 3211529) (lf 936846586007912498) (lf 13355786375)) (node (lf 127005875314855) (lf 9150539902853831098384) (lf 127005875314855) (lf 127005875314855)) (node (lf 112713432342661) (lf 1071972719723921428) (lf 112713432342661) (lf 112713432342661)) (node (lf 7315726437) (lf 7674692288364302270476) (lf 7315726437) (lf 7315726437))) (node (node (lf 918813498284261508) (lf 3178813) (lf 9003083079038570184784) (lf 918813498284261508)) (node (lf 1062944631225090188) (lf 14227767324) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 100344827939109294114897932) (lf 140752454680624) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15906676941) (lf 936830091722686484) (lf 15906676941) (lf 15906676941))) (node (node (lf 1204243) (lf 3309933) (lf 1204243) (lf 1204243)) (node (lf 31339638579221) (lf 1117009267364134996) (lf 31339638579221) (lf 31339638579221)) (node (lf 1990867) (lf 140752454680680) (lf 1990867) (lf 1990867)) (node (lf 136905641320661) (lf 8781587017975575740452) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1302683) (lf 13423370312) (lf 1302683) (lf 1302683)) (node (lf 11511025036863824265240) (lf 950350789967396872) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 679963) (lf 8707709954294892953608) (lf 679963) (lf 679963)) (node (lf 17114816755) (lf 7231970447087142141994) (lf 17114816755) (lf 17114816755))))) (node (node (node (node (lf 548883) (lf 141304224719037) (lf 97863514603568) (lf 548883)) (node (lf 999903581552427150) (lf 684626314640162832) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1126004373065121946) (lf 950352989259120652) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 1810525) (lf 6936642381429482881036) (lf 1810525) (lf 1810525))) (node (node (lf 84122371432581) (lf 3408159) (lf 1062957271447273528) (lf 84122371432581)) (node (lf 57727112241161) (lf 100065759117336) (lf 57727112241161) (lf 57727112241161)) (node (lf 8486430125394151096454) (lf 1098994318561935396) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449927719) (lf 78069084061710) (lf 7449927719) (lf 7449927719))) (node (node (lf 113811198713999) (lf 3391821) (lf 113811198713999) (lf 113811198713999)) (node (lf 61027123585063) (lf 10603986974) (lf 61027123585063) (lf 61027123585063)) (node (lf 1695823) (lf 116012436029496) (lf 1695823) (lf 1695823)) (node (lf 16040943791) (lf 765702099828031524) (lf 16040943791) (lf 16040943791))) (node (node (lf 117110136283283) (lf 3187075) (lf 117110136283283) (lf 117110136283283)) (node (lf 103915996995733) (lf 139650057355316) (lf 103915996995733) (lf 103915996995733)) (node (lf 729111) (lf 7674485120582419595272) (lf 729111) (lf 729111)) (node (lf 9298276040562678857908) (lf 801731996895559718) (lf 9298276040562678857908) (lf 9298276040562678857908)))) (node (node (node (lf 2483101701) (lf 115457138711704186097745982) (lf 1098982770468175920) (lf 2483101701)) (node (lf 1351717) (lf 7600815242275805528080) (lf 1351717) (lf 1351717)) (node (lf 69823216672799) (lf 950362884998135822) (lf 69823216672799) (lf 69823216672799)) (node (lf 778319) (lf 747674510937079820) (lf 778319) (lf 778319))) (node (node (lf 1006739467) (lf 3457321) (lf 855787290273235004) (lf 1006739467)) (node (lf 11342758024) (lf 11274616860) (lf 11342758024) (lf 11342758024)) (node (lf 114912455614601) (lf 1071972720931880998) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449976939) (lf 9445795893325266255886) (lf 7449976939) (lf 7449976939))) (node (node (lf 1140973581) (lf 3408215) (lf 1140973581) (lf 1140973581)) (node (lf 1071961176664260774) (lf 112161460944936) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8781650092016033906830) (lf 1062965523153518652) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 17181819116) (lf 1071946878650023972) (lf 17181819116) (lf 17181819116))) (node (node (lf 10268893319) (lf 878288798419763216) (lf 10268893319) (lf 10268893319)) (node (lf 34638441930791) (lf 138551887888456) (lf 34638441930791) (lf 34638441930791)) (node (lf 2023647) (lf 7674593206973476683784) (lf 2023647) (lf 2023647)) (node (lf 2039929) (lf 8707718977986822127654) (lf 2039929) (lf 2039929)))) (node (node (node (lf 13221666949) (lf 141304359002361) (lf 855781789896474674) (lf 13221666949)) (node (lf 1026919682362613892) (lf 9150395787665754980368) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1630403) (lf 122605479002132) (lf 1630403) (lf 1630403)) (node (lf 1892581) (lf 7674647252368028483596) (lf 1892581) (lf 1892581))) (node (node (lf 9887797105876965343236) (lf 3195187) (lf 9445831947411052724284) (lf 9887797105876965343236)) (node (lf 1053937981860438154) (lf 819750793317302300) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 13893197963) (lf 1153014971685920810) (lf 13893197963) (lf 13893197963)) (node (lf 68726792429645) (lf 846758097833033748) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 44533509398537) (lf 3260771) (lf 44533509398537) (lf 44533509398537)) (node (lf 100617462112403) (lf 12215222326) (lf 100617462112403) (lf 100617462112403)) (node (lf 14027448521) (lf 116011630919748) (lf 14027448521) (lf 14027448521)) (node (lf 68727329415221) (lf 1153011673150717988) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 84122707067016) (lf 10603487262) (lf 84122707067016) (lf 84122707067016)) (node (lf 1107986125593821334) (lf 139652204838996) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 8120901657) (lf 846751500763332616) (lf 8120901657) (lf 8120901657)) (node (lf 1153058410315284696) (lf 1098971775351783466) (lf 1153058410315284696) (lf 1153058410315284696)))) (node (node (node (lf 11208417415) (lf 3178765) (lf 1098976173398753330) (lf 11208417415)) (node (lf 127005875298439) (lf 756688302966538264) (lf 127005875298439) (lf 127005875298439)) (node (lf 117111747289221) (lf 1004393987374891044) (lf 117111747289221) (lf 117111747289221)) (node (lf 7852630117) (lf 9445579719443640451084) (lf 7852630117) (lf 7852630117))) (node (node (lf 918828891648401540) (lf 3309885) (lf 9445831974898843418734) (lf 918828891648401540)) (node (lf 26941189349415) (lf 17046683676) (lf 26941189349415) (lf 26941189349415)) (node (lf 112713566560397) (lf 950367285460631602) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906480301) (lf 7231970434992514236436) (lf 15906480301) (lf 15906480301))) (node (node (lf 10403094675) (lf 3244399) (lf 10403094675) (lf 10403094675)) (node (lf 64325524299827) (lf 112161863598126) (lf 64325524299827) (lf 64325524299827)) (node (lf 102762974726248130400632900) (lf 1099009165123027054) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 134706483601589) (lf 1153011673151111204) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1946329101) (lf 786467) (lf 1946329101) (lf 1946329101)) (node (lf 12819341483) (lf 122604673695752) (lf 12819341483) (lf 12819341483)) (node (lf 104576584825608356753915930) (lf 7674701293364533772296) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2056427) (lf 9445579735936314867754) (lf 2056427) (lf 2056427))))) (node (node (node (node (lf 1204357) (lf 139104664527037) (lf 104457765847088) (lf 1204357)) (node (lf 6509813789) (lf 9663905808) (lf 6509813789) (lf 6509813789)) (node (lf 68723570810909) (lf 950362884863918092) (lf 68723570810909) (lf 68723570810909)) (node (lf 6510321693) (lf 6567779557548658819084) (lf 6510321693) (lf 6510321693))) (node (node (lf 110511187370117) (lf 3522847) (lf 1062963868517138488) (lf 110511187370117)) (node (lf 31338833158153) (lf 116558433779736) (lf 31338833158153) (lf 31338833158153)) (node (lf 57729259986953) (lf 122606686961702) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040911015) (lf 1152999578522746894) (lf 16040911015) (lf 16040911015))) (node (node (lf 96217938911367) (lf 3440975) (lf 96217938911367) (lf 96217938911367)) (node (lf 91277957943849737030778894) (lf 11544100904) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 100949364644900102929432590) (lf 129756532932664) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 17114718415) (lf 7674611236765148987428) (lf 17114718415) (lf 17114718415))) (node (node (lf 117110136283269) (lf 3416479) (lf 117110136283269) (lf 117110136283269)) (node (lf 134702322573461) (lf 112162400469046) (lf 134702322573461) (lf 134702322573461)) (node (lf 581655) (lf 7674512142180183867400) (lf 581655) (lf 581655)) (node (lf 8523800691) (lf 936839987327336486) (lf 8523800691) (lf 8523800691)))) (node (node (node (lf 4630618117) (lf 141304358887615) (lf 114356189265968) (lf 4630618117)) (node (lf 88255274414891845003001860) (lf 9371702673355143708688) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12819292319) (lf 1004417075643023374) (lf 12819292319) (lf 12819292319)) (node (lf 2089183) (lf 7231889365801174908940) (lf 2089183) (lf 2089183))) (node (node (lf 10403029131) (lf 3260715) (lf 8707746011679214305340) (lf 10403029131)) (node (lf 1342130966160039970) (lf 954855485616750620) (lf 1342130966160039970) (lf 1342130966160039970)) (node (lf 972891882211819716) (lf 122606955397162) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 7449960491) (lf 6936714443421567451156) (lf 7449960491) (lf 7449960491))) (node (node (lf 26939175854089) (lf 3391835) (lf 26939175854089) (lf 26939175854089)) (node (lf 1369121227842846736) (lf 136350717116456) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 44535523155985) (lf 1153037515701092412) (lf 44535523155985) (lf 44535523155985)) (node (lf 17181802704) (lf 6936777502612443775012) (lf 17181802704) (lf 17181802704))) (node (node (lf 10671546503) (lf 13087408144) (lf 10671546503) (lf 10671546503)) (node (lf 93696104730989123407855654) (lf 13690994764) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 2023575) (lf 7231889363602151653384) (lf 2023575) (lf 2023575)) (node (lf 66528306077753) (lf 9445615762534310641702) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 1006706695) (lf 141304291885304) (lf 1098976173398360114) (lf 1006706695)) (node (lf 88858040197222780681601030) (lf 109960827043856) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 55530505183301) (lf 950362885400789012) (lf 55530505183301) (lf 55530505183301)) (node (lf 1925351) (lf 846753699786588172) (lf 1925351) (lf 1925351))) (node (node (lf 95117487743115) (lf 3391797) (lf 9002947964452679057476) (lf 95117487743115)) (node (lf 130304812884139) (lf 95663954444316) (lf 130304812884139) (lf 130304812884139)) (node (lf 59928551710733) (lf 122608297689136) (lf 59928551710733) (lf 59928551710733)) (node (lf 13429788191944845590604) (lf 7010564470111323176980) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 114908697059465) (lf 3211625) (lf 114908697059465) (lf 114908697059465)) (node (lf 133602810945683) (lf 13825835086) (lf 133602810945683) (lf 133602810945683)) (node (lf 114912724066449) (lf 116012436226128) (lf 114912724066449) (lf 114912724066449)) (node (lf 66528306044981) (lf 9002857874867945439268) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 118757524684936) (lf 1597612) (lf 118757524684936) (lf 118757524684936)) (node (lf 66524279136309) (lf 138555109113976) (lf 66524279136309) (lf 66524279136309)) (node (lf 16711885001) (lf 74773770469384) (lf 16711885001) (lf 16711885001)) (node (lf 2056315) (lf 801734199140040746) (lf 2056315) (lf 2056315)))) (node (node (node (lf 40134926016521) (lf 3326221) (lf 855787287454646328) (lf 40134926016521)) (node (lf 1035927981128999046) (lf 927825091356753944) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 8412670170696942895236) (lf 122606552743972) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852564517) (lf 936825695286984716) (lf 7852564517) (lf 7852564517))) (node (node (lf 43433863553039) (lf 3547567) (lf 43433863553039) (lf 43433863553039)) (node (lf 34637904994343) (lf 113256140750876) (lf 34637904994343) (lf 34637904994343)) (node (lf 114912724033677) (lf 122607492726834) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104127393965) (lf 9445588731040941719572) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1220629) (lf 3359091) (lf 1220629) (lf 1220629)) (node (lf 33538930286629) (lf 136351119769646) (lf 33538930286629) (lf 33538930286629)) (node (lf 134704738771093) (lf 630578717843881992) (lf 134704738771093) (lf 134704738771093)) (node (lf 136905641205973) (lf 9445831934216913190948) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 85837127663780156267462668) (lf 16913031292) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12685041819) (lf 950362884595482632) (lf 12685041819) (lf 12685041819)) (node (lf 2056413) (lf 9445615746041636225032) (lf 2056413) (lf 2056413)) (node (lf 70926889558125) (lf 9445615764733333897258) (lf 70926889558125) (lf 70926889558125))))) (node (node (node (node (lf 1597575) (lf 9445872513900345000124) (lf 134148203675696) (lf 1597575)) (node (lf 1946361873) (lf 1116971880478375952) (lf 1946361873) (lf 1946361873)) (node (lf 12685058221) (lf 950340894765252622) (lf 12685058221) (lf 12685058221)) (node (lf 8389369933) (lf 738667311682322444) (lf 8389369933) (lf 8389369933))) (node (node (lf 110512261243017) (lf 3260709) (lf 130849266532408) (lf 110512261243017)) (node (lf 57728186064937) (lf 139648178307096) (lf 57728186064937) (lf 57728186064937)) (node (lf 57729796874249) (lf 950362886608748582) (lf 57729796874249) (lf 57729796874249)) (node (lf 66527500509225) (lf 7231970431693979353102) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 6420178585566483398790) (lf 3211601) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 105015105904783) (lf 7600842277067709333544) (lf 105015105904783) (lf 105015105904783)) (node (lf 131405666967695) (lf 134154579509304) (lf 131405666967695) (lf 131405666967695)) (node (lf 140203773452463) (lf 9445498667844487168036) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 7822230218758660702340) (lf 3383707) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 134702322458773) (lf 136351656640566) (lf 134702322458773) (lf 134702322458773)) (node (lf 1827033) (lf 738665109437841416) (lf 1827033) (lf 1827033)) (node (lf 16712130791) (lf 1098969576328593446) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 9463472261) (lf 9445881521099197104318) (lf 129749620686896) (lf 9463472261)) (node (lf 125905692598437) (lf 918828891647868944) (lf 125905692598437) (lf 125905692598437)) (node (lf 17114325151) (lf 1071979316391034894) (lf 17114325151) (lf 17114325151)) (node (lf 106390194929471084095537232) (lf 846753699786522636) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 11476787339) (lf 3522863) (lf 8781587031169715273788) (lf 11476787339)) (node (lf 11745468587) (lf 95669054717980) (lf 11745468587) (lf 11745468587)) (node (lf 972891882211819656) (lf 950367284923760682) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 15906726059) (lf 9002749779680795328532) (lf 15906726059) (lf 15906726059))) (node (node (lf 44533509398543) (lf 3408225) (lf 44533509398543) (lf 44533509398543)) (node (lf 167129056083984) (lf 9150503887250951602216) (lf 167129056083984) (lf 167129056083984)) (node (lf 53331750395977) (lf 1004410481794383934) (lf 53331750395977) (lf 53331750395977)) (node (lf 16577896691) (lf 9002812838871671652388) (lf 16577896691) (lf 16577896691))) (node (node (lf 1253401) (lf 900827138058944536) (lf 1253401) (lf 1253401)) (node (lf 105015642841239) (lf 116562057658446) (lf 105015642841239) (lf 105015642841239)) (node (lf 5973385289) (lf 882780298319101960) (lf 5973385289) (lf 5973385289)) (node (lf 113643749955258445950943288) (lf 1071947978162110502) (lf 113643749955258445950943288) (lf 113643749955258445950943288)))) (node (node (node (lf 4765048839) (lf 3285391) (lf 9445588747533616136242) (lf 4765048839)) (node (lf 100617059377319) (lf 9664462864) (lf 100617059377319) (lf 100617059377319)) (node (lf 97926681115941660810297348) (lf 1004417076045676564) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925315) (lf 1062926485121597452) (lf 1925315) (lf 1925315))) (node (node (lf 112709673787525) (lf 3506487) (lf 9445804930211334963268) (lf 112709673787525)) (node (lf 130303739076749) (lf 12214255644) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928551661581) (lf 129757338239024) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906726061) (lf 9445534687845413175316) (lf 15906726061) (lf 15906726061))) (node (node (lf 936828446616682632) (lf 3178861) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1089971177462849682) (lf 16912842876) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 696403) (lf 130856044576872) (lf 696403) (lf 696403)) (node (lf 112434528969722038816768052) (lf 9445588739837034741796) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1946378259) (lf 900827139535339566) (lf 1946378259) (lf 1946378259)) (node (lf 31339638497305) (lf 1144050653250650208) (lf 31339638497305) (lf 31339638497305)) (node (lf 761931) (lf 1152996279987929096) (lf 761931) (lf 761931)) (node (lf 17114833147) (lf 882798990016839722) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 79791760605869320014209030) (lf 3277077) (lf 1062952873400696888) (lf 79791760605869320014209030)) (node (lf 31338833174565) (lf 756688306724732952) (lf 31338833174565) (lf 31338833174565)) (node (lf 6912811079) (lf 950362886474530852) (lf 6912811079) (lf 6912811079)) (node (lf 15906676901) (lf 1152998479011577868) (lf 15906676901) (lf 15906676901))) (node (node (lf 87420906365067) (lf 3260741) (lf 87420906365067) (lf 87420906365067)) (node (lf 61027123601455) (lf 95668115193886) (lf 61027123601455) (lf 61027123601455)) (node (lf 130305886822541) (lf 1098994319501459506) (lf 130305886822541) (lf 130305886822541)) (node (lf 69826438324271) (lf 747687701318516772) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 46732801187861) (lf 3277173) (lf 46732801187861) (lf 46732801187861)) (node (lf 64325255864357) (lf 100067638165556) (lf 64325255864357) (lf 64325255864357)) (node (lf 134704470204565) (lf 7674476113383164837896) (lf 134704470204565) (lf 134704470204565)) (node (lf 139104664461493) (lf 91263223595046) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 4228112407) (lf 954873085252239432) (lf 4228112407) (lf 4228112407)) (node (lf 12819259563) (lf 1004417075240370184) (lf 12819259563) (lf 12819259563)) (node (lf 1826971) (lf 9002947931467330224136) (lf 1826971) (lf 1826971)) (node (lf 114852675792889672658419804) (lf 1098971775352242218) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))))) (node (node (node (node (node (lf 155655) (lf 141304224768245) (lf 846774590507466800) (lf 155655)) (node (lf 999886538786652302) (lf 684626310076760080) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 855787295240175770) (lf 1098994316682887176) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1663131) (lf 6936615359831718608908) (lf 1663131) (lf 1663131))) (node (node (lf 92919001325703) (lf 3490077) (lf 1153025966801928248) (lf 92919001325703)) (node (lf 57727649128487) (lf 95667712540696) (lf 57727649128487) (lf 57727649128487)) (node (lf 15503843527) (lf 122606553202724) (lf 15503843527) (lf 15503843527)) (node (lf 1892455) (lf 9445480641351349747726) (lf 1892455) (lf 1892455))) (node (node (lf 113809185431687) (lf 3424585) (lf 113809185431687) (lf 113809185431687)) (node (lf 61027123585067) (lf 112160789856286) (lf 61027123585067) (lf 61027123585067)) (node (lf 8707854109071898132620) (lf 116011227922488) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 13503516619794991923246) (lf 8707610890496253411364) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 83418980840616371656237060) (lf 3449251) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 64324987297813) (lf 12080382004) (lf 64324987297813) (lf 64324987297813)) (node (lf 729171) (lf 639585917098639368) (lf 729171) (lf 729171)) (node (lf 9298276040563618382004) (lf 1071947978161651750) (lf 9298276040563618382004) (lf 9298276040563618382004)))) (node (node (node (lf 1089541) (lf 70927023825007) (lf 1062952873400696880) (lf 1089541)) (node (lf 319523) (lf 92368640737296) (lf 319523) (lf 319523)) (node (lf 1564735) (lf 950357387439915022) (lf 1564735) (lf 1564735)) (node (lf 16980353229) (lf 6936723446222775697420) (lf 16980353229) (lf 16980353229))) (node (node (lf 7379454317793767399558) (lf 3227943) (lf 1153052355081388088) (lf 7379454317793767399558)) (node (lf 92919873962120) (lf 927828389891653660) (lf 92919873962120) (lf 92919873962120)) (node (lf 99135754527527676485861384) (lf 122606687420454) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 13282196222757367775272) (lf 9445579720543152078862) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 7600842271574514024582) (lf 3490133) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 131403384938639) (lf 98967321215016) (lf 131403384938639) (lf 131403384938639)) (node (lf 8191291231262545068174) (lf 950373883201585212) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 17248936145) (lf 882795691481890852) (lf 17248936145) (lf 17248936145))) (node (node (lf 3691241495) (lf 3539327) (lf 3691241495) (lf 3691241495)) (node (lf 1499191) (lf 116561655005256) (lf 1499191) (lf 1499191)) (node (lf 2023635) (lf 747672308155727880) (lf 2023635) (lf 2023635)) (node (lf 17114783927) (lf 846767996390572070) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 11074117765) (lf 70927023841377) (lf 1153052355081388080) (lf 11074117765)) (node (lf 810742502202318980) (lf 9297942718657935556624) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1144019320927797406) (lf 1004393986301149204) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 942183) (lf 1152998479011119116) (lf 942183) (lf 942183))) (node (node (lf 42333143965709) (lf 3309873) (lf 1153024867290644540) (lf 42333143965709)) (node (lf 129204227498123) (lf 112161729380380) (lf 129204227498123) (lf 129204227498123)) (node (lf 15772262603) (lf 1071979318270083114) (lf 15772262603) (lf 15772262603)) (node (lf 9224444023324234301610) (lf 9445498659048394145812) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 44533509398541) (lf 3162467) (lf 44533509398541) (lf 44533509398541)) (node (lf 92487031301390908245950482) (lf 819754099771097140) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 114912858317001) (lf 1098994320306765886) (lf 114912858317001) (lf 114912858317001)) (node (lf 2007157) (lf 90166933258276) (lf 2007157) (lf 2007157))) (node (node (lf 84628054252196339615170568) (lf 116561319460892) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 855784546461073558) (lf 14227865684) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 6510288921) (lf 1152996279987863560) (lf 6510288921) (lf 6510288921)) (node (lf 141303956283609) (lf 846770192460939306) (lf 141303956283609) (lf 141303956283609)))) (node (node (node (lf 10134610055) (lf 3227913) (lf 8781587025672157134898) (lf 10134610055)) (node (lf 127004935774343) (lf 1116971880478933008) (lf 127004935774343) (lf 127004935774343)) (node (lf 125908377215173) (lf 1098994317488193556) (lf 125908377215173) (lf 125908377215173)) (node (lf 7852597349) (lf 846753702739410956) (lf 7852597349) (lf 7852597349))) (node (node (lf 7527046280383705464964) (lf 3195197) (lf 9445831958406169002064) (lf 7527046280383705464964)) (node (lf 1062952877763674252) (lf 786460) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 114912724082885) (lf 116010422566962) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906676909) (lf 1071938082557067284) (lf 15906676909) (lf 15906676909))) (node (node (lf 1812111379) (lf 3342701) (lf 1812111379) (lf 1812111379)) (node (lf 64325255864371) (lf 98967723868206) (lf 64325255864371) (lf 64325255864371)) (node (lf 1728659) (lf 1071986467847127148) (lf 1728659) (lf 1728659)) (node (lf 136905641320629) (lf 9002947946860493013028) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1269907) (lf 13691805772) (lf 1269907) (lf 1269907)) (node (lf 11511308765289750364200) (lf 1004393985495842824) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 1007691) (lf 8781496930589865377800) (lf 1007691) (lf 1007691)) (node (lf 17114816747) (lf 7674692304856976687146) (lf 17114816747) (lf 17114816747))))) (node (node (node (node (lf 77978150488493595035746308) (lf 141304224653501) (lf 1098976173398310960) (lf 77978150488493595035746308)) (node (lf 8191210140077751713934) (lf 9150269686876188377104) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1126003272882405530) (lf 116007872364556) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 6510321749) (lf 7231790286609372577804) (lf 6510321749) (lf 6510321749))) (node (node (lf 92918464454789) (lf 3440927) (lf 1071964470836232248) (lf 92918464454789)) (node (lf 31339370061861) (lf 109961363914776) (lf 31339370061861) (lf 31339370061861)) (node (lf 1646665) (lf 1153037514090479652) (lf 1646665) (lf 1646665)) (node (lf 6912794663) (lf 846754799298150414) (lf 6912794663) (lf 6912794663))) (node (node (lf 96217938911371) (lf 3457357) (lf 96217938911371) (lf 96217938911371)) (node (lf 61026049777679) (lf 136350046027806) (lf 61026049777679) (lf 61026049777679)) (node (lf 100949364644900102929465414) (lf 122609505796152) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 17114718439) (lf 6567806592340562624548) (lf 17114718439) (lf 17114718439))) (node (node (lf 99516071190661) (lf 3219847) (lf 99516071190661) (lf 99516071190661)) (node (lf 134702859460787) (lf 9150503893848021368884) (lf 134702859460787) (lf 134702859460787)) (node (lf 974931) (lf 9002650693891923230728) (lf 974931) (lf 974931)) (node (lf 2023543) (lf 801732000116785190) (lf 2023543) (lf 2023543)))) (node (node (node (lf 4630585349) (lf 115457138711701987074490430) (lf 936856480001851440) (lf 4630585349)) (node (lf 10773132748219717271556) (lf 756683908678221840) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 69823216607263) (lf 950363984509779982) (lf 69823216607263) (lf 69823216607263)) (node (lf 1040479) (lf 8781397853597086302220) (lf 1040479) (lf 1040479))) (node (node (lf 2885787659) (lf 3162411) (lf 9445588753031174275132) (lf 2885787659)) (node (lf 11342741640) (lf 900812289282998300) (lf 11342741640) (lf 11342741640)) (node (lf 119311039013061) (lf 1098994318696153126) (lf 119311039013061) (lf 119311039013061)) (node (lf 8255283307) (lf 738671705970737172) (lf 8255283307) (lf 8255283307))) (node (node (lf 26939175854093) (lf 3424599) (lf 26939175854093) (lf 26939175854093)) (node (lf 1071952929991475342) (lf 113260972589096) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1712209) (lf 1071972722408276028) (lf 1712209) (lf 1712209)) (node (lf 15973843152) (lf 1098968476816900132) (lf 15973843152) (lf 15973843152))) (node (node (lf 12282175639) (lf 810727101253836816) (lf 12282175639) (lf 12282175639)) (node (lf 65424767508519) (lf 139651399532616) (lf 65424767508519) (lf 65424767508519)) (node (lf 1826967) (lf 747672311913824264) (lf 1826967) (lf 1826967)) (node (lf 66528440295481) (lf 9002866883166711824422) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 13221798021) (lf 17249067261) (lf 936846584397103154) (lf 13221798021)) (node (lf 1026919682631049348) (lf 9297969740255699828752) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1663171) (lf 950357387842568212) (lf 1663171) (lf 1663171)) (node (lf 1925349) (lf 801717706465624076) (lf 1925349) (lf 1925349))) (node (node (lf 9887797112474236461066) (lf 3227955) (lf 1098982770468519998) (lf 9887797112474236461066)) (node (lf 103915460059301) (lf 11677319196) (lf 103915460059301) (lf 103915460059301)) (node (lf 15772246155) (lf 14965735472) (lf 15772246155) (lf 15772246155)) (node (lf 1639378441399517284) (lf 1153002877057630228) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 5436219409) (lf 3309923) (lf 5436219409) (lf 5436219409)) (node (lf 133602945179827) (lf 1116992774689718326) (lf 133602945179827) (lf 133602945179827)) (node (lf 114912858284177) (lf 1062965523690389572) (lf 114912858284177) (lf 114912858284177)) (node (lf 68727597867093) (lf 7231970443788607258660) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 972861642219094152) (lf 10603749406) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1107989974220062870) (lf 16643981408) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 14564368585) (lf 855758700152291336) (lf 14564368585) (lf 14564368585)) (node (lf 136905708437720) (lf 1153014971685535786) (lf 136905708437720) (lf 136905708437720)))) (node (node (node (lf 13356032135) (lf 3195149) (lf 1153019369732505650) (lf 13356032135)) (node (lf 819750800968704134) (lf 94568200765464) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 8412670172896167502018) (lf 950352990869733412) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7315693637) (lf 7674728317161321299980) (lf 7315693637) (lf 7315693637))) (node (node (lf 1171471) (lf 3326269) (lf 1171471) (lf 1171471)) (node (lf 34637904994347) (lf 918844280247222300) (lf 34637904994347) (lf 34637904994347)) (node (lf 130305886871693) (lf 950373882530496562) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104127590605) (lf 8707709960891962720276) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 12013707411) (lf 3285391) (lf 12013707411) (lf 12013707411)) (node (lf 29140480991253) (lf 113261375242286) (lf 29140480991253) (lf 29140480991253)) (node (lf 102762089264516544363790356) (lf 1153052361456877678) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 139104933028069) (lf 9445795905419894161444) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 4093878293) (lf 786499) (lf 4093878293) (lf 4093878293)) (node (lf 12819341467) (lf 950357387037261832) (lf 12819341467) (lf 12819341467)) (node (lf 1827037) (lf 7674728314962298044424) (lf 1827037) (lf 1827037)) (node (lf 2072701) (lf 9002866885365735079978) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 1597573) (lf 139104664395965) (lf 107756703383600) (lf 1597573)) (node (lf 2080579601) (lf 900799095143366672) (lf 2080579601) (lf 2080579601)) (node (lf 173726931255324) (lf 950367282910494732) (lf 173726931255324) (lf 173726931255324)) (node (lf 6241820749) (lf 738667308461096972) (lf 6241820749) (lf 6241820749))) (node (node (lf 92919001391241) (lf 3178789) (lf 1071971067906097208) (lf 92919001391241)) (node (lf 57728185999397) (lf 10201333784) (lf 57728185999397) (lf 57728185999397)) (node (lf 57729796874309) (lf 950357389050527782) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577781927) (lf 846754799298215950) (lf 16577781927) (lf 16577781927))) (node (node (lf 113810124955783) (lf 3457359) (lf 113810124955783) (lf 113810124955783)) (node (lf 105015105904807) (lf 954857690277511208) (lf 105015105904807) (lf 105015105904807)) (node (lf 100949364644899552838074382) (lf 129757338239032) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 17114718383) (lf 765702103586127908) (lf 17114718383) (lf 17114718383))) (node (node (lf 810731505810817156) (lf 3441021) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 103915996881045) (lf 113261912113206) (lf 103915996881045) (lf 103915996881045)) (node (lf 974871) (lf 6125057697579801018376) (lf 974871) (lf 974871)) (node (lf 8523800631) (lf 91266444886054) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 2483200005) (lf 140204310388927) (lf 1071971067906097200) (lf 2483200005)) (node (lf 10773348927598900822020) (lf 783720902826508304) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 17114325175) (lf 122605076807694) (lf 17114325175) (lf 17114325175)) (node (lf 1826975) (lf 765688909446594572) (lf 1826975) (lf 1826975))) (node (node (lf 11476770955) (lf 3309867) (lf 8781532987974186729532) (lf 11476770955)) (node (lf 10994736874783047434250) (lf 92365419511836) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 7969930299079227113608) (lf 950357389318963242) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16040960235) (lf 7010501419716539875348) (lf 16040960235) (lf 16040960235))) (node (node (lf 44531361898505) (lf 3490139) (lf 44531361898505) (lf 44531361898505)) (node (lf 167129056133160) (lf 138549740404776) (lf 167129056133160) (lf 167129056133160)) (node (lf 53331750412361) (lf 1153024867290570812) (lf 53331750412361) (lf 53331750412361)) (node (lf 1990771) (lf 7010564478907416199204) (lf 1990771) (lf 1990771))) (node (node (lf 12282224791) (lf 878297595049787416) (lf 12282224791) (lf 12282224791)) (node (lf 93696104730989123407855638) (lf 136353133035596) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798002143725928598) (lf 7674611221371986198536) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 70926621024313) (lf 936839988938145830) (lf 70926621024313) (lf 70926621024313)))) (node (node (node (lf 2617319431) (lf 3187075) (lf 1153019369732112434) (lf 2617319431)) (node (lf 88859811120685952419553314) (lf 112159850332176) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 42336097181701) (lf 950363984912433172) (lf 42336097181701) (lf 42336097181701)) (node (lf 1990887) (lf 882782497342423052) (lf 1990887) (lf 1990887))) (node (node (lf 112709673787531) (lf 3522869) (lf 9445669822222513602628) (lf 112709673787531)) (node (lf 130303739125901) (lf 1135002771930857500) (lf 130303739125901) (lf 130303739125901)) (node (lf 59928820162629) (lf 116011630624816) (lf 59928820162629) (lf 59928820162629)) (node (lf 1639378441399468108) (lf 7231925398996240449556) (lf 1639378441399468108) (lf 1639378441399468108))) (node (node (lf 114908697043081) (lf 3228009) (lf 114908697043081) (lf 114908697043081)) (node (lf 12282388627) (lf 14228488276) (lf 12282388627) (lf 12282388627)) (node (lf 14027432081) (lf 1098994321514725456) (lf 14027432081) (lf 14027432081)) (node (lf 66528305913909) (lf 9445579732637779984420) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 118757524668552) (lf 136350985551939) (lf 118757524668552) (lf 118757524668552)) (node (lf 31339772715033) (lf 139654620758136) (lf 31339772715033) (lf 31339772715033)) (node (lf 14564270233) (lf 1062924286098341896) (lf 14564270233) (lf 14564270233)) (node (lf 8523849851) (lf 9002812842170206535722) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 40134926082057) (lf 3293455) (lf 882808885621522488) (lf 40134926082057)) (node (lf 1035927981531652230) (lf 6198817661073102192664) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8412670172895966150788) (lf 950357388916310052) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6778560549) (lf 9002947933666353479692) (lf 6778560549) (lf 6778560549))) (node (node (lf 43433863667727) (lf 3178821) (lf 43433863667727) (lf 43433863667727)) (node (lf 26941189316623) (lf 92369580261406) (lf 26941189316623) (lf 26941189316623)) (node (lf 121510062301325) (lf 1062965522482430002) (lf 121510062301325) (lf 121510062301325)) (node (lf 9298226494919463764140) (lf 9002947938064399990804) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 29139004497941) (lf 3424627) (lf 29139004497941) (lf 29139004497941)) (node (lf 33538930286613) (lf 138550143057966) (lf 33538930286613) (lf 33538930286613)) (node (lf 134705007206597) (lf 630578718380752904) (lf 134705007206597) (lf 134705007206597)) (node (lf 136905641205941) (lf 6936741474914936373286) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1302559) (lf 17047249022) (lf 1302559) (lf 1302559)) (node (lf 16845873331) (lf 950363984107126792) (lf 16845873331) (lf 16845873331)) (node (lf 1810587) (lf 936823496263729160) (lf 1810587) (lf 1810587)) (node (lf 70926889558077) (lf 936842187961401386) (lf 70926889558077) (lf 70926889558077))))) (node (node (node (node (lf 1204363) (lf 9445872513899808129212) (lf 140746078748720) (lf 1204363)) (node (lf 6509797401) (lf 1134986279256293392) (lf 6509797401) (lf 6509797401)) (node (lf 16980091061) (lf 950349690858405902) (lf 16980091061) (lf 16980091061)) (node (lf 6241755165) (lf 8781388846397831544844) (lf 6241755165) (lf 6241755165))) (node (node (lf 6198790635083801870468) (lf 3309861) (lf 134148204068920) (lf 6198790635083801870468)) (node (lf 57727649128457) (lf 9150539907251877609496) (lf 57727649128457) (lf 57727649128457)) (node (lf 99135754527527676485877828) (lf 1004406082137194534) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 13282196222757368004680) (lf 7674692289463813898254) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 7600770206283894702214) (lf 3375445) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 131404458746027) (lf 783718700582027304) (lf 131404458746027) (lf 131404458746027)) (node (lf 113813078204559) (lf 134155384815672) (lf 113813078204559) (lf 113813078204559)) (node (lf 140203773255855) (lf 801730896981262372) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 954862087049461892) (lf 3408255) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 846776247694688404) (lf 138550679928886) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1777863) (lf 6936714436824497684488) (lf 1777863) (lf 1777863)) (node (lf 16712130743) (lf 1153012772662345766) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 10000343173) (lf 9445881518900173848766) (lf 130849266532400) (lf 10000343173)) (node (lf 99517145063557) (lf 1116987275252531216) (lf 99517145063557) (lf 99517145063557)) (node (lf 105015642808479) (lf 1098994317085540366) (lf 105015642808479) (lf 105015642808479)) (node (lf 843877) (lf 882782497342357516) (lf 843877) (lf 843877))) (node (node (lf 13624270987) (lf 3178801) (lf 9445669817824467091516) (lf 13624270987)) (node (lf 96218878664843) (lf 98967589650460) (lf 96218878664843) (lf 96218878664843)) (node (lf 972891882211803272) (lf 950373881993625642) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 16846282987) (lf 9445471637450629873684) (lf 16846282987) (lf 16846282987))) (node (node (lf 1140957193) (lf 3440993) (lf 1140957193) (lf 1140957193)) (node (lf 1466419) (lf 9150539916047970631720) (lf 1466419) (lf 1466419)) (node (lf 44535388905489) (lf 950373883335802942) (lf 44535388905489) (lf 44535388905489)) (node (lf 16846332147) (lf 9445534696641506197540) (lf 16846332147) (lf 16846332147))) (node (node (lf 1677893641) (lf 107213658325020) (lf 1677893641) (lf 1677893641)) (node (lf 100617327796375) (lf 13825212494) (lf 100617327796375) (lf 100617327796375)) (node (lf 8120901717) (lf 936823494652854280) (lf 8120901717) (lf 8120901717)) (node (lf 113643749955258445950812216) (lf 1153012772662738982) (lf 113643749955258445950812216) (lf 113643749955258445950812216)))) (node (node (node (lf 9597689991) (lf 3293443) (lf 882803390479368242) (lf 9597689991)) (node (lf 96218610196615) (lf 136349106503696) (lf 96218610196615) (lf 96218610196615)) (node (lf 97926681115943859833552900) (lf 116008409694228) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990851) (lf 1098955282677432332) (lf 1990851) (lf 1990851))) (node (node (lf 112711552868493) (lf 3522871) (lf 1098992666073170000) (lf 112711552868493)) (node (lf 130304812884109) (lf 13422362652) (lf 130304812884109) (lf 130304812884109)) (node (lf 100344827939109294114947140) (lf 130856849883184) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 139104127639725) (lf 846758097833099284) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 114358941237388) (lf 3195245) (lf 114358941237388) (lf 114358941237388)) (node (lf 1482805) (lf 17047060606) (lf 1482805) (lf 1482805)) (node (lf 942163) (lf 130856849883240) (lf 942163) (lf 942163)) (node (lf 112434676543674628493180980) (lf 8781532974780047196196) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1946378251) (lf 13087703092) (lf 1946378251) (lf 1946378251)) (node (lf 66524279119913) (lf 950337595827666952) (lf 66524279119913) (lf 66524279119913)) (node (lf 1007709) (lf 7231970428395444469768) (lf 1007709) (lf 1007709)) (node (lf 16980599027) (lf 93465468141610) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 79791760605869320014209028) (lf 3408153) (lf 1071960072789655608) (lf 79791760605869320014209028)) (node (lf 22542605918217) (lf 9150341748868272947224) (lf 22542605918217) (lf 22542605918217)) (node (lf 4899528711) (lf 950363985986175012) (lf 4899528711) (lf 4899528711)) (node (lf 16443547845) (lf 9445795892225754628108) (lf 16443547845) (lf 16443547845))) (node (node (lf 96216999387275) (lf 3293509) (lf 96216999387275) (lf 96216999387275)) (node (lf 61026184060943) (lf 9297942726354516951070) (lf 61026184060943) (lf 61026184060943)) (node (lf 130306960629901) (lf 1153037515030003762) (lf 130306960629901) (lf 130306960629901)) (node (lf 69826438291535) (lf 747687701855387684) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 83417800140907063963435012) (lf 3252619) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 64325255864341) (lf 109963242962996) (lf 64325255864341) (lf 64325255864341)) (node (lf 9003002018649834406084) (lf 630578721601978376) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 139104664330421) (lf 846767993437683750) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 4228112399) (lf 1135017070347386952) (lf 4228112399) (lf 4228112399)) (node (lf 12819194011) (lf 116007604387848) (lf 12819194011) (lf 12819194011)) (node (lf 1728715) (lf 9445669789237164769288) (lf 1728715) (lf 1728715)) (node (lf 114852675792889672658288700) (lf 1153014971685994538) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))))))
set_option maxRecDepth 524288 in
private def p39849 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8a405786b309ba15ac15b845f115e263447b4a3d8d0228f456d8de107320b3c124514d80d209ca8a4c86f2287263c4604adb947a450c1688d7d0d020b4c2028adb049a0e741c98d951ba6372c0f98031045605a420b88e511ce23a442b885910b6232c4aa887b22ee0d240bf86430c8e0f5c1ed86a11bed2b6e6be8df9080a013c121804b1bde14146ca84dd03e62b6a8a1c681080a0924125839d0726009c0238d951ba6372c6be81f3045605a420b88e511d2215c42d88cb10f645dc0bf83d7162928f634084051b6e08a44398a3d0492092c1ce8399008e36546f091731af928f64398db7045236fc8c588af10ae374c45f8337053a37da4b3d143056d21ce6db8dbf226a0bc443980691b1921ce6db8dbf05d644d417982730d2a37ea202c4051479218e431896690c32634451440586be08a41158db71b9621846e98873047a0b3c6f0837706f236546fe874105860b141fe84050806465a439cdd30456372c1148db706be45346ca804b049e1a046fe83f306f23782430c2291b6e0d7c430867d05a60922430c861231e21cc6fe4a3d86be460c51e867d0492093416d804b1bc246446ca4a3d86be460c8c98def089237e44308dfd0cda28f48c788731b6e46ac1268027008e012c6be8d95015e13748a488cd057146ae8c188611bfa463c4398db7147a37e4336835f232637bc32891991afa0b646f0836d070a1fec6e58d95220a43cc4ae919d10ae22bc8c55199815e13748a182b8a327013c341824c8dab19b4224803509ba117c3ad86d4a31f21846fe835f048e012c8c78d94947b21846fe8df906be36fc35586ad0d6637ec6db887322aa091c6f78013008e0b346be85050642137451e4873859e4662430cdf906be1a04124824d004e011c027804b1afa37bc6ca88610d66464a430cdf90cde137422486d112c2259442d886111f621cc22f817d01a202bc8c9d1931b6d46a6269895d0da1229e42d88a6a34f466c35988b912a3192c4318950a307460c6e5835f234e36dc6e98df706c20d941b38de11b2a37f40258681049e0b6416d8d7d1bf202bc33286b3057222bc42b895d0da2134c26e91271bdd469e6e9835f06c20d941b38de11b2a37f416791a58096468e340824ea30b15d42be85b70972148e226806b0a461a4c246518386be36fc8c28d950096460c87a824f0ca219f434090f31bf237f48d182eb233a0b341fe80bd1bda0bec6c651a384f20cdc45f8857115e466c6db83f3233346646f0519b8d660ad28c1cdd3233636dc8c28d9504f20d7c6df91a321e61d046fe83791bc20b648c146bb8d721aec30551a3a33636dc8ce918b115e215c45f8279066e36fa8cecdb71b7e44d417783bb1bd9466e8c28d95059e378411e83fd080a100c16182c5233a1d048cd51a1866e467e451898d117d46766f0835f232e466e6fe919986f2374a8cbd0f302de012c5fd8bfd232a113c305857b033d4656330802504da198401287a903720f3a8c2d185229a36da8c9c2cf1bc246461bb8dd2a31f0dfc6e9518d8d021d04127801506b946263a08784a30b46148c48dd2a317461c15a8d7d0d660b746fc5189847a09e41af837706fe37846fe82d905b61d046be8df9015e1acc15c88af10ae254c4ae8df70cca1b3c36887ef09a613743c28def0f5a45a424786a6a30b374c1bb837f1bc246146fe5187815e0aca8c2c27906be36fc340824f008e460e6be83eb015e37b417782b3230322bc42b917f917e0cda8bec98f116145ee008801304e645e632a82cca2ef05a41a148d190ba23428bac2cd0d8637ea8b9c1f3015e105c1599171919a23928b7c98d11c145b61c98dcaa2d7233443651698896013c3418472a2cf15a42b58def22cb112c027868308e916162e88584919b263445744bf914a263c466400784560a2c1d584bf000e0d1a285c0190599141628585f30a09458e2648506a2c3175c25e515f8daa03448aec96522b724e4439515990e2455e4bf88faa2ab013c341824aa2a7011c071515192c2453e4bf889aa29b374c1bb83651bc20fcc6e5514b86421cba8a4c86d11ee03440be845e9297216c4a5864aa28f19f439751458d860b328a1c6d1115e26344ae51418d121a8251ecd7d1b1a05740978a3c94d313745db488b845201641808258824b26744454123824600640924a658e820e4c3c44a4d949a29943ad8a68a27f015c3458258a27b16742cd80bb227702fc30551398d2a1adc3905137931224264b98908a26b36b46df82ed1b6d44ce3199110a263103c897c7ed0fd61982896d101041e44ae0f18024a253120c2428276897f1a2c12d44b9897e167c25c5127889615f433f8476a24b1b0435f860aa247175c0e951218bae075288fc93d0d53265449046a78d5218fc353511d83c6030a88dc4c309c144660c981d2a22f18cc24084c50a8e149a88ac2bd0661444e3f182bd08421032888c4810a55443e3f4883ca21b1f8c410510b898a1402884c439150d441e6d38db90516370248ec5d903a9075e4498945134907360eb85a30399102647c898f1239101e2048609080d441635986cea2071a2435a8706a20306c40f0820e8de30c9c13b46df8dbe1bc433050ff83ca082287ec5b10b42027425d50fb8b9a0f6c3df50f995322e741e98b88a1ef02d405c860aa1eb193c025824ea1e705bc1ae50f1844a08ca877c04501c9) (q (ReplayFast.packedGroup 6 0x246f0838b0732372c6fe86a50f6a0ea46f68325168a1c8c3e54009830609e46df833704aa36dc0c18dd300161acc6fc86490c8208a413c8405117e2304461885710b2216c45788cb11ce255c159841922e200246fe834922d9002e8c8800b236e3782005d1970016191c31f81831bee374c12a8db7045209e4202838b072e0e646e58d951bfa05a43da83e9236a0e9c1a388cb10ae254c4bc91670d4d0fa68c88dd31bee0e646fe87b50716372c00586891bf60fa46f6832516851f2e3e585a10fa50fa60c18dd304aa36dc1148279080a0ea415a83e722de22ba005c2551b6e36fc8df8de110e637b417783e90716002c6e543e9830646446e98dbf10e637b412a8db705de37dc1148279080a2d0412e8b470752372c8c68dfd056a2afc3da88af10ae22fc4708335043a0fa2439d1bf1bc20fac6e58a39236a0e9c8cb86a584aa36dc1148405072e0e646ca8dfd02d21ce443986a4947346448df8de107d6372c202800b16820c8c1928a39008e451c127400b9bee09546db8229072e0e646ca8dfd0e72199c3528857115e251c15b800b0c951a960c18dd31bee1ed43338279080a254c4bc86a522cf1d742479166a37f46448dbd1bf238237b41dd91b5236d470e4bf8956a36b464412a8db7236a36fa8e0c2551b6e36fc17791b6a37f465c20991bd236f060c6df82551b6e08a413c91b6a37b060c120823f232209546db8dbf05e60bc46fd8d8d0d2a01a44ea9131237707a48dcc1e7004946de8c082b4a36b0bcc1788dfb1b1a46ce34a80690de145ce1149172a36308a445188af04b2001415b486f931e21ba8d6c21707c946461568182a31707cc20b517784520aca8bac2551b6e08a48c54a379166229c44549af828a0cd212ac9af1b7e45d412a8ded146e36b418b89af232128de4d78dbf146e45d605b80bd1afa05746c6812f147528de11382551bda374c0c182791b7e28dc175831d1b1a46848bb4a37935e36fc16686c31bf60be45a149e1863201a4166865504ed09564d78dbf04aa02dc05e8d7d02ba363409782fb059228da12ad17510ae228c4f08183235a26bc6e98279080a36fc16682eb04aa0cdc6d688c11186097418d885910b637dc39788e712ae2d341d48dcb07160e4c6f08dfd0832199c8b85175935e060c13c8dbf117e46c419b82eb05fa45d28d8c18304f236fc05b80bd1afa363417d91af825e0cd251ccd7d080a36fc6c6815d025e28e28d6c9af232f10145a45191859a278635e86c30e5d26be1618dbf05a235f40c18239080a26bc6c6815d025e292a4d7c9af232236b4202818304720b3c169823d04760b444f0872f00d21a5436186f1232e19841ac91ac93c335f46fc844b1bde141426e89e0a35b197c3f580252357079c205519780d21a54378843502c604728c8c18304a20ab28c7c22707560d124d7cdbf1ba6060c13c82eb135e0c6418e8dad1bda0cdc8cf8254935f0bac6df8dd305a235f40c1823905a609e42028d8d02ba04bc4d78335117e215c45191771b5a0c6c397517785d6095402c8ded22ee09628c1c22705d6095c12c83b100b237b418e8d8ca2ef1a3418f8dfa84ab0bac11383ad04ae095434680591bf60c846c651718fee37fc3918dfb1bee1ed48a04b4b92fe258258cc44b08ef13f423b4b17889219cc2b5845e947b012c1cb824e89f7173c2c144eb89f613ac305487390ae232c1a34823931a232a0c1c1831ba5206e3028506830f1ab434486cf0c9625744c68946830b206c2fa88228307060c6f08187162e35f4202818505a636dc4398229231622bc42b88e512fb07c420b497b828a03222c2c44b08ed061e58b8d7d0306378451e8dfd080a37e433687fb030a161458c844b009e061c8c9475f80de16da0c3c97d09a611dc8b485690b9e061c1c88dcb0e721d7c4bd885b11d210620c3c5691bfa1fec3368bfb1b2a160c0f980310c4a106c55d88e910b621ec4bd818707c61d824bec1831bc228f46fe8df90ff62c5c6be8405169621764b1885d12f92d2e51e8dfd030637846fc87fb0cda1b5a58cc1831bc228f46fe8df90ff619b458b8d7d1bde137458c885d12c61b5a58ccb171afa37e451e8dfd030637843fd840512fb23ac0f8841a91fb23f44b7897c962f060c6f08a3d1bfa10140c282d105ba36dc4398df904521fec8c58adba2e2106243cd14312bd16162028dbf048a37dc14e8b26830b36fc6fb829d1629060e51e8dfd1b7e2fec56d83971b2a374c0c182d922aa37bc6fb856b053a1ed458b85851631060e56d8dd30716372c1cb8d95147a37f42028d7d006245dc8aa8def089219cc2b58b4b08be134c0c184dd1bf219f435e841f0ded060e6be917722aa37bc51e8dfd0ce62b6c1cb8d95006211242b584050716372c6e98b4b08be05a439c8dbf1b6e21cc8c1885710f222fc4bc8183030a1d7406383e30669460e56d838b1b9608ac4579186969705a439c822b11ee23f442b885d119621f44be8b4b068d45de56d83971b2a0e2c6e58169147a37f439c822b080a0b3c16d8db710e637e435980af056e22cc42d88cf06912d2e3ae83db03052b6e51e8dfd080a464c6f7867315b619f46fc91771afa141426e8b4b059e36dc4398966a2ef011c16c824692cf1acc11480af09ba259a56dca3d1bfa464c6f786730892092412682cf05b20b6c013804b1b6e21cc6be8df91b2a) (ReplayFast.packedGroup 6 0x160a8ebc34b074547562b2860aa3a743dc01251cb905614dc8e551d18aa214aa8e7c6d90fc220628e6c6250b05225647a8894a397450c31e51c9930e236a8e3c93f1103261c44051c58f3a1e6433051c18e2a14928dfc7e70fca19828dec5650fca1d12184c309205146e631a87e9087a21028dbc5610c46160a8dac5610b0546c6230857ea35b15842bf4943928a250a054c4850b6d029e053801101511c7638d871d0cc146763b387770cc1465e1a58406a3230d2c205518d8e121c3c33051858bb207428c1c5d917f545c60f180fd040d237e47a88dea2df17543e84d8d9b1a24828a2c6bd0599450e49d9135933a266a893c7e31bff189c374881e9bfb1e7c0db8dfb86960f2a6fcc62f0f2e10b44154df7890212f26f7c995132537b64cb8dad0ae1248e49187ff130e265a6e5c4a71b6f24844ca890497fb17645fe4dad930e248a6d0c435036e43fa6cac9931b1b26544cf487f9242265443f4bfd835607425fdc1af03a123c62b08775224a1982471c7630ede1982449c945112522164ca888491c3250c4a2898a916306bc3d383ca915f1f5c3ff48a3835643fa44dc4cf0c1521663bc88578ba21f32119c03b04651bc631184610b01142e18d914489df1a6434b85b688ef091c1cb81cc88631fa41f3c7a710750f9633387b10d41060e34c81828567018c1394255808a03aa076c3e707ca36fc12a8ded05d603b46e580091b42374c1d4828f0566225c44c898d131e23c447191ad08610f9e07683e71b950f961f28dd2880b19fc2be878c87cb36fc17580ed1b9600246d08363051e0cd411a82b284ab095400484051b4109560768dcb0012368411282551b5a0c5c19283231b6e37ec6c682b7116625fc44d83e484ab03b46e580091b42095423b8db7001236841598857112e36344c68329116237ea23bc0ed1b960c7c6fd868d2306228c4c6889701da372c0048da107cb0954159c0091b4208941178231004e00ec01b80330ce219d46f78d951afa37e46fe84fd224d08d68a1889881db374c0048da11b7e0a3c0768ded046a36dc1f98de106ea0acc44c889b131e25fc47188e9082e11dc17a82fd05f636b46fd8d8d0d2a01a4378834b07ca06f44704477801236846df82351b6e0fcc6f082b31132263c4608dd3051e0cda11acdd31b7e03b46f680091b420a3c17782351bc20acc23b8898846b03b46f68dbf05de00246d08dd3051e08945fd8bfd07ee0fd42858235112e22644c6898f115e23048c3919b066a35f46fc812909de0b7c074450b9b7e00246d08dd3051e08945fd8bfd06be0dec1be8d951bfa21642858233112e2634457918723360ad46be8df90d5613bc16f88150cf21bda285c0091b422fec5fe917088ef263c4608336846b0acc6f08dd3001236846df828f046a142a159cdd3001236846df828f06ea11da076cdd3001236846df828f044a0ff41f58db71bc20dd423b8897131a22bc0768dfb05e61ad415a40ed9ba600246d08dbf051e37841ba8db708ee225c4c6822501da0bac19282b31b5903b66e980091b4237841ba8dbf1b6e0a3c23b8899131e255444b898d115e03b432086450d6637e46e980091b4236fc14787231bfe37dc3db86a081db00246d08db7044a0ae415a80b1226a46748b740e981d2004c07651758bb2074a8b8c6770ce237bc6fc804d09d6449a285c0091b420894118822f0cea21646fe438d8d2a1b0c2858276846b00246d08225071e0e346fe8d950cea00dc11a516f8d2a36340348276a2db16d40e94b41913625fc474897c91631ad45a042b78d6a0c2405882b687cb374c0048da106ea0e9c1f2447780123684112847690af0164180822510ae096431f8645046223fc5a34857844a228c452898d131e225c45882310c822d1a23bc23110ae08bc3388dfd08ee37e28b3c0670b6d23ae4b788eaa28f08845394b4781620c0415b4b4186061a348d84abf8baa1f3a51cc44909ba117a47fc8cd112d13fe49c88fe89df13bc27f860a92af120c25e48e183de07c46ca8d7d02de01140cb48cb890a0092439c4490ad6117242dc1f30d4921660048da1004e00ec01b8def1b2a15f40b7819e88ef19e40048da1004e00ec01b80331bde36546be844b0afa11da42bc2250cea0e0c11847d38d5a1b3a352c0ad025e0322159c8af11460ad41598645000a0962323c5cf0b6d10166df828f1ba50fa6026857d033d0f9e0048da104ab0d8c6e9418380de09d2005c04d224d00266df8183001609e48c0800b22ea0022005c255236a46746e591911b6e36fc1778ded078a0f0c1d382f11b1a0bcc6fd8183001208e411e8df71ba608a413c840517f62ff400586490d660d146fc88cb05b60b7442b8de11afa238447283e70832105c3d687b50fde07cc6fe8d95230a1e32005c255236a46746e583a70306002411c823d1bee374c6db822904f2101400582db05ba37846be80af057222bc459885710b6238447288cf07ce10641a287ad0f6a1fbc39b87851bf9002e0c19191236a098c1328255233a36dc6df82f11b1a002411c823b047a10144ef800b05b202cc8dc9130801709546db8dbf030637dc6fc8665001208e41148279080a35f405782b915b222bc42b88bf12ba0cf406386d0801310145a4800b0c8a095400491b5074e46746e586a5237900268c882551b6e002c35a8dfb0d6637e43228df71ba6))) (q (ReplayFast.packedGroup 6 0x49b600d819ca4d7131428352698baa214c3e45267a2e20092932c10924c7079421c820b8c6e082a930d1e90f7d497e01e809ea4bb06941dc457f8ac21dec2bf525b8ef61da48c652598db2479292bc5b503a1495631984810b6d2a061bf83871e8109565ac825508ee17444ea821f044208545408a3b15f606ac8b8925383a207540c591f2a2e318dc8b85251886a06dc1e54b4d8ad633825a5c75b169911de23b925116b123ee3688b4b11f5494610f8221042a2a0451d8afb249b02640d5912088ef11dc5ab4b4d8aba188420a8b4ca397249c4cc447796b2087c5408b5916a211dc5ae924d114537b60d781d2914716f43108221042a28ec4518afa969b1ffc0be8dec914706ac31b862b245e228c0f28da116be109c1038b4d0fae042c3cb91cb16a9493e3cd87d0a49b2d7442385b916bd48de6db849e84ab095491b524b81fa040c012425584aa2d62900c5590132073c8edc5b3097909562dc825492430f643c987be8b7308549178afa84ab48dc5ad8b5f0f2211dc5ae88450fae2c5412a85b90ba6175c5ab8b510e9e1a7449087ba84ab09545ac49938f2221143eb8621082a1d4490887fe9243260c4ca89211326476a12ac47710aa09545af4b438326480212acb5b08ee2d7442289d5162a088410a8a3b15f618dc0f281ab04aa36841038b43169a040c12983d904de3e7a252c53709491f863f087df0cc149262fb86091041241e4c38906a48f214c3e552458cc2238c3cc87c8a4871b8c921485f8ee6217a444c8f51111490e36c8660a48306ac04c81cea2231c64888523f8ed61df48c6499b933a18bc4cd882a84ab48e42ab8254919f25fc467523d8f3e1f4291dc7730f9509560d586370212081c0f081e323e6073c12a8158a47306ac31b810902c2081c040808d03c244aa91bd21b16b148d610a8afaa4630f643c987c08b07174c2c143e78c6e110c1f352279222240a888c6372221488606e8024a223046c888456f8aba15ba252c47b09493c262e88f08a3fb21343cd87cc90bf214c913400f801e24e442f48b1886e22c2441c7e31105160e3bf8582a39b07a4264860aa38302648d8c55902c1220e21d8882886318d4218447796b2085423b4fc3890247027cec5d70132058c0b080b301d6012402284b71f3716cc0e74927928a249a488c99d12213e363f1841f23212466215922288ef11dc57d48838c6a220a23bc47712313c262b091cc8b1b16342c583b89e0f15742df817d0eae186c2b84ec38ac246c2378c5610de13b0634e85c900ea11ec29c84a488ef2d649188476922f118c2824883909e1c5c41e44779b422d6423b9225243520462d185b50f99164631386e9103111de20f81e507d610e490d8b15169a2d0c129842716be1e5c0d5859108ee18ac31b8221040e28ec077810b24422d5223bc4271d8211dc5ad46398c4e206223bc1ab169a18dc11082071476042c081826f08ed16467608b5b03562c545a68b43169218dc1998a3b040e042c081826f102211de5a18b5f16aa1c0c07785d9162a094c5a483d10f2e185431584130c7618e446d83b9076a16442ca85151222245c4ce89731106247c4d188310bd63e347838fc31f720dcc1b881551d863c2402584769e0f2d247c688530f92169c3ce87210c9e449435b82490c4e18945a98b5702fa15bc2b881f509ba0dc47834f8d8e8e1dc48fe8b569d832d245af8849102228f61108a3a902306ac58a8b4d1686094c1e88b5f0c6e081c085810316aa09bc3818c991f3e3e347cd880d10223e74892837306e21c847608eff0c9a28f248cc919246a2bea458c34b116115fe233857ea46b48c45ac52338c6a21343cd883aa46348bc90d44fb8ac218943bf84faa45f10f431a88a2923324645af5227830a489c3e651cd8ee24732916c8530e61489631b88a2a1ff18dc87f45838ac218942c15217835618dc10381d503a203f49124919a42e2c545ac8afb12322d6a883cf850542441a913c6e30db2471248cc1e50c6e1f8c10f82211b422a0451d8b4d0bb206ac4518207084e10e407780fd02162d0c5aa8253244e24642998b532457214c6ff52298c4e207a48cc7030f2e18bc46d8918a44f27541e881d503a22d24912c18923e524661da83b9067e165420785150562246c18a88bd91ea22f246dc62f11ba236c4a289871232268428985e71061485e5af92171629488e12983b8a4431c0c417921f862648764d188bb92e622ea90bcb5915f6485c90dc21f1501485e3f181ab242d486637486271041485e0f2863710921e4431782211b4243fc1038a3b169a109c21c80ef02160f645a18b5504a61c0c41789a11346261c4b988db11760ed418a833f242b0ac420752138ac2160a908c7bf07930f244c9520fa3ea1efa906c195031a0092905c637036e07941075209898a182a903c6070a11481625685b6a4071da433043c9932a260a1e3c3c70b6a0f22900c1af23ff174c0e851fd82fa15c28fdc55d0e9e15c2218c437086147e62e991b6a3ef026489051f58d52260a8f9c08d010200926d0c6371b4147c62eb81d0a3df1574229856ca3db1f5c6fc51eb807a039a46cc99d11b11c6e38d91e4a3d344d44c051e788f624ae4ce892b0b3147963d087a50cc1478e4d191e192e6245a8efc6e90aae141a8eec5bf23b718842ae874f0ffe07bc2b851d98c6e10f487f45838326) (q (ReplayFast.packedGroup 6 0x2b0a8b6c5a122d94cae37493298aae1cd2992c477039a28f604b8a3ca46b012423851998bb2495c49b4b578c0e141a5aac0490cfe11d25a9c84b108e2d6c4c38b5e96a311ec94249378bb21f42451d23516a22d645ab860f0b76486c8cc817511462d749928b5b25522d4c3748627126e15c4354893d0c7a150c29b8a3b16aa442c026847515861a0c23b8b49812e0aba49bcb5702ea4aa45a9921b0eae2d240c4818f158624dc23b52a98c1e16ec29e8453255124de90d89d5126e14bc2a1853714762d5404b816302c2035c993c107004924de31386e90c1e16ec90d863d127624f448886a90ade11448858b5508f628f404b855702c224dc280532582ea2d445ab860f0b76491c3a3876f0ae21aa449e863d0a6e14f45aa8b530dd2189c885804d08e9228e4518b50a63711d433d85069147228c90d4115841e043e0878115004948c634e9230a3332d6490d81cd2636466490d53238fc6107c410510b8a92442a990c1f30ffd26763cd899ca57b125c24d92bca63f06ac8b8802502064a828ccc09723314c7604b81cca63728ec1108ac2909b21343ee93198f3620e298bc09703a9228e5ab88a315854c561ac87449f37167c7cd53138f2e4a8a988c6830b094c3e2eb885322de4c362da81d4a61747844a0530983560752983c4bd097216c40059268a46b486c2eb8b59158611dc04e81d5035648d2982c06305514c0e2218208a60318144104dcb88a6185c6e5856ea5ff483c2b852fd834a0f4c0e352fb809211ca8e5d1cb0ff94be631781a50f2e24c44d28828a5974b2c4d152f78d5215c297ac5b504114b162a692c4a5e706dc3d3844307954bc63028508a5df010c05052ed8f4e110c42052eb80be0282974c43d25cf1fa441d52e5a3c22242054c06701514b8e27c80e6a5c31f5c41452df8b621f4296ec043007a141296dc4c70a014b663d1834f0e894b5e2f38828a5ab1984969c4cb0e161492968c5cd07c2264a967c6ad0cca1a8c36892cd92b62552965d1e10a254b263eb8791105124b62ae84bd097211e4228892d0d5215b2963c03f014136de00f8196869b129c6db856c836706cc1a64521a24a148426852c58902149a961c7e110394b062648502a57f11ec28852bd80120aba95dc6a1126a255295cc04308e14ade263860aa56b02cc0754a8183722a0288fd11f0ad94ace04d85d524e14ac68f1850ea55f114c2b784df255b243c49252ab81de144a954c56f0d5224f431e52378c2e114c91b856ea54f06c401252a58f224a8e3eb882aa5430794103434d869a05ca94fc67f08e51e368fa856c8f0f131429246518f1a19443c3529da1e208d611a833ca537130c28852998cd643c294bc60f10961d3c31e911f0ae1486e5ac921b15854a560d88172a5271a5413b52918cd6453c8784937898203bc288400f801e24da947c0b701d54a360278683049d4a2e38a92898fba20e2943d25b10714a16261850ea5070d2c1e35253a35a493e0268472a403090411f8584a3a3227c8ad80d2a34f1e7c3e7519b890212d28ccc2551585461e37c852aa27f00fc0218580a25b01942db4fc388d646b25a3c4830cc12a060d980249473137c2878911121523c63b288f0933b21443e849958ba6494a4c7c229234d26363379198930f176492749858c6e44b24bfc5d7240124663cb891892ef0bbc8b94975870a2a024b9c54d1f8525c631991d0846719dc11947d38cca1f4a4b7c227168d25a63378a3892bf0a3489f49458452461a47ac22923350d1e1158346868b08ac1a2434984560d221a1c22b06850966113825884af089c12b42b984520ae215ac22905690aee11482ba88b7112422d445d8892117222fc44908bd08c61128230846f089411b45118c5a14422b8c55d0ae115b62ae856c8c7b18ac31e482b8c5e20aa100c631040120b6317882c905318bc41448318c5e20c228bc62d0a2d145631685148a1f18b428745138c5a144a117c225045d235e47a88d68bdb25142f64931928a24c2443c945110d21ee4bf887a90cf25fc4334935931e24d247cc98f11f1239e4c788e69133263c44c495b931e257a487c973121d22b64b988ac8e77261c39d4599930e16624a7c987130924be4ca892e921b265448648d5932a23524a4c99d129124ce4ce893291e723cc4b8493991e6256a480c8f3120121de49c887690d324e4434487d92de21f24a3c98d128d25364c689688e7725dc39d494992ea1cea325c94d0c95251e4a3864a926f253c32549359292192a2f6c9370bd924ce49985ec925f24d42f64599925e1662498c9310b3124b64968598a5031a2c12dc22704b53b0e2e786231d8549fe0d58208905f18bc41750fb8f2643ea2bfc6250afd49f62ec923ca483175c92051118a9a444258bc039162d0ade11482b694cb1a04532510f8c6a443a237c44b08dd11d622584748e8b15943a241738ace05ca2c0c5610b01134622784d088e3112c238527b816a43ba239c44b08e5149e3198526891b113424645298c6614a2292c6330a4914ae319852a8a5b18cc29648418c6a210241cc635107120f631a883ca4f306bc48e420d8c6e0832103c637040d082631b8208907718d441d483f8c6a20fa905c435241548ce3ee9232a37b1e848de51018c6e440293bc1a9039d083e31b820ea4eb120c2db527388a61282938c4810a9e12f2937c4c309bd) (ReplayFast.packedGroup 6 0x17542ec80a4837707240dd548b817a0c6416640cb806a116c8ac80caa91300b4878548780de01a429351518ce2520c8a886d0a7bf1a249ef5485815e51ea9efc66b27be520e01990f0a90345a4239947f80860abaa3ec4b122d151ee35a82f328f30ce49bf82baa8e70164a39547786420b32a3ac33922920332a39c68b12030bdc19c919f04b118fe31f86450da121ae480886aa8e302bc17682ba9da351c476883811e6551c61b583691d6551be381882ca8db11ec29b8510878716d441c883b0d2a0c941e18276a09f1d041ae4ed99db23b947a2836f209d507601e8151283951ae1bd83651e3d3b66a358ed906f63ce2a35c36306ca3aea1dec171077a0d72a23c0610392511aa34c5d10c4a1dc48d654678e22121c29254658c4613142a486e508d61402952c8452549518e2ec91a689cb16f427254618cf21f22a2fc5c30a6e18f2a2ec16d01760092a2dc5c30c2618f20c3c665030d51662a8872ea8af2a3c7618a90a8ab268c4d291e11286143c2c4863ca8a7174c0468191039d463e39c918ea8a30b44a27c04701d55136a268f471e0a0a246d1544da89a09f414a8daea89b375413f8f96a86b189431385849b4f19ec33f81849b2f369c1498287053e365a6d3d43505320a046d35435a86a366aa25c01501c94d6e361935aa8931c542ad8734a88f00fc05254458022006c0cc544385020a1c79154418042005c075543f8cfa092a707c037007600cc707543d9caa1edc736543b863609c2124c6810491235e3ab8f0702fa24a446b8388a8730dc477d5437a10e0d8c7ae48e191c21f02a1ac28d1df950ce00f819ea86343dc9f880e29db750c476d8f3d06fe3ac276dc37d06f63b6aa18d0551da20e1c799542f8cfa0922a16c045033d50ae0268024a8531894371877b1031509e41e883f0f4a46faa12c6110c79508e308853d0c7917862f08598a843045c0888024a83f0124a0ec0b301c9506e05b80e4a833156ca0bc7350a3a1cb2a0ac04b009e1602a09c08f0556011c0b1541188c24ea2a07c54927c54fbe40f93ef103950362a986e90e69502e2e7937ca8131d04a03c6790f09501636f881ea80717d42fb840ca8030af417153ff8ab212f28f4c8450fae1efc8f48828a7fb120428e84bca7f713bc13b53f9a2024fdc10789850c0e122429353f78b6606d429393f5899a0092378c5cf0de14fce2e784bca7e301140248580a5631c0c23d84c3256220c2925d3cf24954fbe3ee9259250d4fb6860849b2169492e925912ba79e083410581b522554fae8f2883ea7d303fc0828024a7cf023c0418024a727011c9c953e58166048238dc83b0e3620f29f1c7150e654f8604d8160a7bf1a8c91bc9391141241623d9237093e24149eec90d27b707b488d53d98c0a14029ebc1e504154f562d185b309754f4e24481070a4d4f4632d8788a753026c9d4538f8f224e3a9e7c1e1036208229e6c36d076d4f2e9a0845aa79315640b1529583c24a52402c8dd112608021e4c7bf079220129e3c2bd05cd4f1637a881ea78719ac94e53c18d4601ec9dfc86912b14ef60f0860aa77700f407253b98986144a955c4c325554ede375881ea76b0af420352a7836a4a9a998d3310f814ece48184a0a3cf18b48f353b18e2e1cb29d7c6eb03094b9607b92e50401139630b845309c94eb6873906906e23da29d5d14f10e14ea62ac84b8a74f1bac17441bb82d606ea9d2c6570f1149b6008926ca747004c00f819ca74301342c2539f821a05829cec82f2287450c31e539b8c2e15c29ccc60f0ae14ab630b84e3255a15c29c7c849271d4e5e1148232a72b1ba437580e69337266c31e53938cfa4e4a46fc8df12514e4e16e824ea723042c103538f8c1e4bfa9c6c7570c2e4bfa9c5c4530add293e3ab8a4ea4c31d44533c7d724c220aa511c7bf11c3238431e4a0f941e288c10c8a66a71302c41789176a70f0b5c8a25385857a10329c1c2c50cc14e0646f89a6a6ff45f4460537d8902153425e537b813a06bc8905379a6b212d29bbc83b107a1e8492c918d26eb1df40c2537390c61b429b8c717107d4dbe374910aa6db1c543c3499b933624ea0d0c6270dd214020cdc1a1002a066a9b5d30b0a294da62ea84b4a6cf155c0ae536580260282957c5bd255d4d8e05e802493c302f44f05361823614b29afc689128d4d763eb8b4aa5cb4b9428a535b816e0b329acc0430b094d5e227860aa6ab1c5c88753538e2a14929a8c45321614d3e8df88389f1b07947c6534d808e093a9a5c25d05514d2633c86b70cc14d1e3f4840aa68b456422d53438522407a9a0c90111414cfe8da91ad1032064499ec67b08e54cee0f18111040d4ce624685b689cb15b495684e4a66f185c88d92ad0ad94cd62b69333a3ea1eea998c93113154c960d391ed0f2e16644d0521b883e475a87ac6570f092d7e33f846e96bb13242844b5b8e7e1e125acc6e90dc611ca5a9c771248d2bee05980e295870f543df4a3d8fd2210251dc4810a4927560d781d4914745c44ca4477810e06b40e7425596b2486c23b85d31586095410a8afb035628f40ea45b9810e06b48ba447796b2228c9928b5316ba2b0c23b89d516b621245af85b924352756421921b13aa24dc91d87cb0f3a238c11090f5169228ea92cc6e324b14cbe2618932a65b1e643a24b539146210c5ac8b5324354c965ac921b264a)))) (q (q (ReplayFast.packedGroup 6 0x33a659a8b310e9e2cda671c6330c6e337e0088013024d33765b98b7910922dd266ccbd70e062f0266ac0b7270d334e363866092030164480495f844e257a667c34b088d331e031809e996b48dc3504cab808e50fa630c64f0495203e2d686350b3a203c6304ca18e720d22643c041049531ee6438ca118f5329e26d8ac699432fcc14c8d12993721a444f4c9584362b9a636c69504e9216e018885a98a717ec2fc870d0d8d31364e88c47842a271257fcae715d2212457645fd806602b49d5823682cb10740b285fd0bf60af420794e9072216bc2ce81d115fe30966008ae7182308645394c018422085454b4be38dba19825bdc06300be0cba57fc63715b72c34552821f14f12b5658584531609259e337896694e3018c13a485d8d660aea0b2c41d02c90c465b9821515f90c3610a8aea82cb0c340b2885d292a09e41888d1b05ea29c464d829d194d29c617e8acd198d0c460b286370c6a111a186c16529d22174a4a83111a560c341ce8adb0b5e1674538430d8c6e0c34a7485fd0bf617bc56a840f05a620845bd8aff042a2b5a56ad49510ba53a40b283111a5616bc2ce839115b629c60e881ef14e10c4613c826f00c60c42538c63715aa29c256dcc530506311a0b2cbe3074e53a4122824310ba0c34a4a827906be34ac65894bd07fa0b0c16294a7083223a4467816504da536439b8c01068a1dac56d8cfa82cb09e41398659004a05941a18ce9053a33d25f1c5ad0b5e0f3c1e683fd29792b6e319863516ee2f643818bc2959b1a54138485d99a62b34186949506be30941da8be319be336456d8cb518220b4c42e8cdc95b72b6c15b4be397c6525413c94a70d2a528c138485d90ba1f4a5f1cbe3292930de4758418985701a41374c018bf616b45f3c3530e892f8e64a8cd90516333a188cbe71abe3002186c5fd0bf60c345f1831108192f9e14f829b1a250c46615830d292a0c4405e94cb186e2f9c14d8c9a986f0a0c1428bf298570c34566cbe3292a2b3418880bd192a532c5f68289199d2f8e2d686350b5e18dc22394bd07fa0c441e64af995f232545f6827f18e92be657c827b050a2f8a57ccbe7052231b2186c30d292a3094615829d186d2b362fe85fb081929ae35686d0861b29ac2fe85fb081a29ac0778acd061a529c57c8ca105f6325257cc30b05ee3352566ca6b1962525453583b505a6358c68d8acd0bfa17ec6268d051a2e1fec57c8d1e989b17f42fd8283193e32ac57cc39308152b36a4a83b505a6334c6678af9192a33741d687fb159a338c0f9839d1899358e1da82790bfa17ec695826f0816018c1c98d631abe333c1508bec9abf0a7414f8bf29a3709e466a8d0905060a6c14e94e7194132c62fe85fb232129d65b9884716f129aea5e86370c6a111c1a594950b5a16bc2ce83cd294e29ac65881d11a5653ac14e8d5f14ea0bfc5434cb1a97a525465883b4990f346c1508295190d346e600829717c5339601f80a299631fbc2d686350b3a33941ce8c618f9e2152535d4bd0c6e18d4223834b0b5e16b41e694a71a3652545358c61076929ae6828a6b05fe333a630cd0507220e74a768d1f0ff6345a535c5af0c6e167462981d103de29ac56acad5154529ae5358a7094eb07046304a6b8c6618dc53a80f714d532ae65587fb1961358e6ad87fb1ac553b62fe85fb05a6103aa75c6330b5e18dc2ce81d1189a07040f78a7514d603dc53854e9876a5252a73c26f00c63002a72c06304dd538e9bf833a9acb0e4c2074ce5a92a0b4c6958ce529c60a746ad87f91ac934ae6698d05053a34aaa71cd170ff23482672cce50ff23372a70c391081d537e8228899118235160a2833c987b050419e4c318256015403c430d987a30c417e830c986330c466a4c3d987a351417d8cdea9bb170c5d354958b5e1674a4a94dd29be2b9c10c821b14e64c5c50a54df8b5e167410a82130422297498b8a96a9bb16bc31b859d154a2c3410f822114f24c5c51053aba7560322a6dc5fd0bf618d431b8447057a103aa6cc273003a1982a6bc21515ed535613683cca05b08545e74311863240b2186c2eb06220c34612902d192930c617582ff05f230c48168ca0a9a71a5413943a987520d12a68c3ad04ad533e1108b0ca99b015c12d549d8c6618dc059949ca99718cc31b94c980be049aa63c6b5057552760a8949ca98b1ad415a54c38d121a8aa60c12901c952fe2be93a0a97b18d431b94a3088d52ee031802495ab086456a54b9914e0962a5bd181056952d63468258a9672f4ca58c21515d91b863708660a95f2bdc599821b144d52b65058a2104222852a55c157055d529e3198635294d52a609c9472a94f1b0c34a8720a94717f42fd94a2a94b1de4a3154a38696103aa50cb33165e14cc596549f927222aaa4ec05f023d526e2998a2a982332d457cc2d1182129de57c821f14ed29f6536821514f952660e08a6ca92f02c41789478a92b18dca49cb3315ee524610a8aaca1a31a548a650cf828a5212822c033045d40b631986372059331e17586330c6e0bbc17d8cc7187a40b605e8069024d0ed61da8d13199e0a4c63d500386ee0dec7aa43b5876a336414b8c74876b0a3c14e8c86860f0ed48168fcd060e41127f7cf4b213e0a4c80e4f5b9eb60df486743b5876a43441798fee876b0bbc17e900287670ed42cb83b2a91f0a4c14c8db8a91b) (q (ReplayFast.packedGroup 6 0x2cc0b1560b8ca218142fa8b5b08d6582ab06c6050bea3b0c2308b5b2c1719e4280560991e62282b03c6131447171451155e5abca10c2ae2c7172b89581630e88010bce137ab01c5590e6902a69e480a92a7d44ce2ac8715226612040808107096e11a40125601857a0b92affd2572a5557f604c95fbaa7e058aafcd53f27914a6e299929aabef1c8c51e55f58e2a578aaf6d5b32bd901fe0b4807eabe7114caf655f197260f6459555ef94960f5452855ed8b7e185c2b655eb813a4df2af4c7a924e9579e168956ea7eb02249fa55e590aa1c9caf1c7a7086e28f2af0c67b08dd577e8f981ccabbb027489155db835e2e6aaecc77d0ed6198299ac5bf2669575e38c8528ab9745a4ae58472abab1b1426855d3a25e182aae8c907093d4d5621d9354ab9f164c94255cd848a0b8a465c44d1195572e33d82e2ab930f841ed8b7caa8f0974aa346df8fc21b7aae3c67b096921964378864ab8b1e9c2208840ab871e9c2209370ab831c6439755bf8f4e20e2491c17b124556f63a787feab77097c1554ccf881e333c20655b9909e10c2adbc77b0dc620829dbc7dd109e4eda36fc81f103a1da436f55b5813612f2ad9d1e11249559638a9564ab63011cab350f58c9a43d2ad7d08107023d2a768ced11e82412c1b78edeab5b0b943948162ab571a5415655a989de09d2ad3c6590cbe1eac57a50858cb209ca29fc0750a7e1a746e54f5b9eb6421297fc5bf25fd4f2604c93c8a623013c988547f88e245a4a3f55a58e4a20e26d3cda708dd568e025824cab4303bc899559f84720e92aced30501160abaacdc73d0f0a19343d5559984de09c403684eeab2f2a042db559586ae4652ac9c23905c15646809836b2009563e2d085a3079956362df91faab1719f412655898b42168c1e5555d8b461684aae83ccab0f121404584baab0b017c04f557f8fae55faac1c67f00921612ac0c7a7107d55fea7f92a4aafb1674305557b8e825532abcc4c30a661c0ca2a882eaaef1c0c07a93b8aaeb121425e55738a665092ab8c67d049d55be05b80e6a64f0404993556d821a057aab5c2c3081955a68c984b8aacf1a0412652618f224982ab2c5510a51558e38c810d0a51558631984810c8d557e15e832c8f1b1a7430b84530f1955761318024823304640125305a60a0abaaadc5c50c221d5c88f555992d61c1a982d30501415126a24872caaaf1d3c88f55558e2a1f7441c9259103d554e3eb899aaaa3120494b4ac38f262b0aaa7c0630145447e29e8453223e18f2aa6c6810f094f4632793d0aa971d5c2b85549a27e073aaa3c433250555163c987911741550e11c82a695eb11342b185b695e32bd42998af0aa8318d42b086250fba43daa9fc0d501b6009293bc5d3031649da900d201055d2bd6298853d15e91e362df878ca07b4104394903caa7b424485284dd1cc154ee1a89536aa73166c2d481ceaa6f06a40b955358b3616a40e852578b42495aa99c1ad00e154c69c982aea73f15449cf50d988a61a7486c5501835e54040ea552f82be1c9c198552d80be00f4051552b88761c5c51e49c78fba1c5c42788388f87271c01241fb8f2224440fd95208c97064c98e407f8ea61d241a488d10c9501f603e800100fd1ef63de858b0f8554a641791e327711e363c687c2a62f06bc98b5527835a02240e75525887243fa481c631098611ec24f8903122224ac0fdc1fb0a21548e30e8453241d4f862ac93e0aa4318bc89a892b2a3f178ca8a551d8c0e081aa8dc617271551ce1439472a3d31e448f4538f8b8a4e3a987c09d261d372e2de8dcaaa3321444c3548f852e523a8c7c367231d545e0d88206a0070dfc801494990a648ea2afc55f12911cee2af873aa337183c8cd4d2b8cfe34aaa1dc69528750f0e03683c2837701840dd5451816e5142981c1b726053e3621a8f8c92e718d44b94233844a08ca4b4c03512d10e3618d838ca34b0e748d2457f8b9e15fa1a9c353237954563c8882aaa2714ac294848927e954463d287a1237e463441e46478ac2191a907c74f241e15b2a87c53708f6143a290c60b017e1482908c791242222baa86c0650956123251cc4c31471542e0f286370fc6189c3055509835607548b891f2aa0f130ca36550593ea212c4f94e55a0fa395426e9076aa071dcc0c255018b420f32491c75b124615c2a7fc99f1bde1ff2a7ec99f1bde22baa5ec555297953ee225865f0ca6174c2c091ad03261e12a7cc1c90b6d53de76d8ee906c63af2a7ac609103d53ce2ed85b6a9e31564a5e53d5a7aa4482a77c215135553b62ab81a0a9d70ffc30554e982f63ba2a73c6350ac6113482cc7a720b1532e8108e9d05e23f92500c549034127ee50085330a7a27ea500ca010a6e27e20d0c44b089e0682a5ec44b089a02642eb84b6a94f1544a4a54a393e621244fb53518a624d42a4ac44f089a4d4aa3bc6eb08460612a1fc44b089a4da29d5c5d90ac611343cf9059835e16da829c9bb043e27127a9d0531ea63d241b4907e9ea70d8c1b08f52a0a73cec829837520b14e1e4f3845313d54a5e08084cd0a4d472e4289318a33716ec31e51918c32472c2b84d978a9a466a6b1cd972899357e37c872c9a5715f423a4d1f88764b9a68dc5c5252d345e05e86c328ed2c66024867b163105960b282549a2729745da8d058a7e2ea267dc21b141533d6389870d0cc1) (ReplayFast.packedGroup 6 0x210438a8ae30a6e437aa91c557138a1d3c30c86312a462b740d387932aca1a745568097263a058c0b082ad2c6e062406b8069004955962df855d0f764cd44c0898b1256250c248863caa4716fc3a786190aba18c4a7d88b115da1e443dd93351302262c89a8943254a18f40fe9640a9f7155c4e2869d155a025cb1b931d262e058c157818901ae0e44aae53b58152155c612846b01324ed41648adca76b175c2df874f0c3218c4608446b984a11ac908cbc724030854572446b81521eb4318855708d6480490886212c1a17249da94fb170e2e6c3a8841507aa264c0d3879315862f4c4c089831bde1ffc2f1892b08f211ec9b6d36d177d53ee10a9210a76b11ac908964d0c96064c10a8b3317364ed4b2a87931302236489a922323da2dccaff8bd2a4231eb40548557240211ac31194fb0ac22b9c56e85c50c261e4c56f921115b21d441ea8ac31446260429b913515c6548c31984c50e2a1fa430595650f0e07a40f3806b0b66514c012521195ba1e4c309864b2c9e2ab44c0898b07b2236489a89432446548ca2f8acf15c60434b0b52018de206440c9920088d702a42ab87ad0c4653ec2e981f7168606bc98b94532bf6188490096570b92596cb2e8b87166610541ef921117a611ac12a565d842a57eab2dc751042a2e1ab2cc6ed05d1595eafd960d842a2ea2afdc1af28a6174c98b8b430152155c3d6862329f615845738ad9155a184c3a8920115be587c4c5894328be2b8caebc633098a5194a33912f0c164f4c8dd52018ba6188c2b086f108c20264b06818b096e16ac46590f709924802aabc99f0d5237bc8ee552395ba47b4576516d87be264a6f9c0c52791128623d8531094114ae94b81012bae519c2d8827306960f32164c1af23ed02a605482c9178e16fc3a78ae70c422ed4b268a970c6214ac5cd81a70f2637cc2ac80990bae24b26f9c793178e16fc3a7855d176a2ea422995230ada4cd41ea83d9123e2e1c599892b263a025c24a82af28fe0e746f9452bac9a2a5c0d7852b226747dc5d4452b8b7e1d3c573862103b6593454b87ad08a615b448f89290d5244d444489830a562e1c0be8b4b082a587c0fa87d7166603145e980972bca058a295c8b106962f4c952842f084e45b45b942c9815230942958579042a184c2e2863115ca0b2456e874f0ab202642eb8c11834e1e4c496452b984a02a42958579842a2b82295c1af23ee0854164c6130b8a2b94aab8ade81530b242bc8b870ea22b9c20a86212c9a2a5c2e989f10ac218c48998b9b034e1e4c1ea8c111302260c46c91351bde47b43ff8bd304aa178c31a95fb1666025c93b852b125617245d4855901524702295c9f108f214ac5df847b27fe2ea2295c5510e2a14ac0b19653820e54faafdcb9b04f2488c5b9843b0e2e54ac15e87a5065a0cc4afcc06904e930463a885d313e22b0c60885c916662ea44bf80970ab24f240c58f9d097a1214a9f51338ea22b9c20a86212c9a2a5c2e98561035e4c5c5998c111302260c4888def115e1ffc5e985e70c6a1e9c21b952b0b6e28f45b984790df21c545df80f70a2d30463a885d313e2587c5d48559013212f493b84852bf115e6164821518222b8456c87510ba6271430985c50af22b743c98ac307aa288c4c0853d0a6644d456f8ae323da02648998aec8af3271430985c5035e514c2bc898b128618f4297853d0a662b7c57191c10132120494b81072a4f49dc01245798ba64c5c55683df035e514c3a889c50ac21efcb0f879115be2bb42ac809912fe18d425e84b924ee120c46584670af246fc87b93c885935934b298c01042a174c3258b43032627c49da8b3317361e4ca9d82c9130248c4a938ba885932e6c59989f111b244d48f68bd30592488e0d384292445549e2ac80992a4e57ec7ce55f9abf20952b2ad23112fe2ea2b29d64d15ce29cc57089c50b8a184c2e98b432c9e2b744c0898b226a250c8f6863d15da14f42998adf15c60264899d277226502a6ada80a8aca31d4456153b5952e2e6c32583d9166545b69da825485932dcca95871708761e948b6808123e609d4164832cac9f192c5a18193155a2b74918897f15bd115e06f8254801f115c007564d8432084457355b58b621684ada564b842a2b62b24c69d2921591e10a8adeac8b069c100520f8aba1d4430985c50c62483ab21c09702c5587e1ef961ea41f1e4c1ea81a71586288c90789812c831244495563f8a7a2e9a6c6d2a51b1a5632b1ec94328bd4e2e23685029247186449152018aaa11842815167813648049d4478d80d6459a23ec76d25b101fe30b85bf0aba069c3c986310d3a1e3491893311302260c23e88d9226a1aa41db951527161f6c03f563b80be0092918c5c9246158e62ab8162aa77079ca9d531ba636140ab1bc0932c6b063c0e6563389ea48d2630c047016e0b4463082ccac630204a9f815eac5f155c282562d8eda1d12b15c55702bd58a6262854b0a0d589e3358236ac4b16cc0ea4a6f94de08e4536562388664ed2b10c06902394ed620e93b4abdb114caf68b5088d34fc4072405188d244fc9f8941500a12d462988b50ab1b1864ac6561f8d3a1ef2b0ed26d258d586e2d2860a88d7155c31186ed01be141c0af850502c6131c26484c500be11ac09391e52a55586623084b8ac2f1314ab2561581be058ab09d19305c958468dd860aac1f))) (q (ReplayFast.packedGroup 6 0x37e40d383d5158620bc1dc85eb0bce1f6c3ec87550d1a08040fd8935061e55628fdc5c50c22201429e863d23b6309405490d9127e08543ee894f0ba6189424785c515ba2b0c3a3884f267d476e03f964aa30f593c56e50d98af2184461288050152174c98b807f21b2592ca5887910a7a461c1ef9490a30f171431e893f129e59243e050d98ba61e9ca7387dd0ba618942478ccf909e4a1c99f480580fe30944028ccf176a2ea45e98b8715ce02642eb879102b62f1c2df817d271a0f54aed81d482b7333c6128ba9013227c405485610c4a49dc02887e30bae02642ac81d50b5e056a0ebc1d70401333e66796469beb2b945768ad90eae4e3a6e5c7471585333e61289ef8ab202642eb91db03a9271e3089578900b01fc4028bb517522e1c573920f17361e4c1ea89c7178e27b62df817d2719271e61280a90c4a014404c92770bae27c48fd81d482b706b40ad4805984a201404c9646900b15e4054884f0b8a1f74612930d138e20e437c8715100a24c62eb855923b647da402c61116d62e9407b8533277214ae985863c893f1f74427942924b6124e8de918c80ff3094054835f0b062014249893113da27bc5da8bc717a6127c04b8b330a562e6c21683d900fd14ae612809716661a7404080730152160c5e389f1035e333c0ba81891b9647cc2978531177e13342954ccf984a02a42c18bc70c2e114c5e98791012e2ccc34e93350e8e486a484d3b523e5127e4988ae703b6124c5e98791184a02a42c18bc70aba2ed440285c9093e2e6c0d3842d26622ccc98e81752a36247c253c125226a5484100882f08f211ec07786f912e22efa24fc49312622f4c3c88805176a30940548583178e114c4f885c9091e07dc4ea81cd0b3e05d40c4818f2a3611c448f89250d5244d448489831bea127c59982ad04ba2dcc21795150faa333a24fc5c90d3a1f0424f84a708f60a6c5df8551205d37d64f8852f0a622efc9cf929716e600942178107230e20ba498c8050af230940548931042a1724308853d0c7a24fc483809700e6160c57284532b42129a498cc250152160c0e682151261124e0548c25100a58342c18bc7176a123c4278493011a025c23890d91665124e054884f184a2014b0696550f26069c5da8583178e114c2ae85c9091e18c49988b33263a51fc0ba8df52a36247c495847b09262efc2a890d6a6631e4c0d385c90c621a7491883d913024cc446c847b24462efc9cf8b72acab22c45cd560d842a20142e48c250152160c498931d2c1a2b8429e9425127e253cb27d231155958364588adcab431a74556493182ea2b849548ae4900b309405485830c622014ad080990bae27544988bd3173610b40d38bc70b7e02642eb89d5173627c460885591f3a2dcca8f91671665547e1ec89192c9e547a498c2151261201649888052b4130460d48189039d201661280990bae275405487dd03b6160c4278559182258344e392e71072109c37c87152caa08545df8b9b16662dcc0d383d901ee201491156558b2e164c3c98b9b172a2e5c5b4853325c958362eb85b109795686b06893181523094b2685bf12622bb49da89c515c22b9c56f8f9d0132175c2ac8acf13aa2b740d395a112765094299937d15c556862178791024a44d441795150df21c0c2f58ae32b420802498c0a9184a59342df855d0b0618c456f88b1110602642eb855915ba2b3c60881a70f262ab41ec922311ba24c4b27c479097959362c18ae4ac831f744278dfea47f1f74427830d247e20e2b14c1790ae125060628940ac471f7442794292a2111ae04d846aac2f166449f5511aa2220eaaffc53d16d557f633d8584abf757ec53d83df151157ee1f083e3164d55762e984770b0211b401242a7aa020a9caa3c16f0096067aaa0d53f02b154ee0268d2a999f107c667536d8c4e4db2a8fc79111ba472449889a12a3d333e9da9637012e4c5c1a595472aba07a466780bd016e0562986c5a1261944562c0929f23692be6219911483f7172423d81fa84db1ea4245826d15f216daa91c62701be1bd4b14536d8dd24c8a8d8c5d701324f849e493ff0166232a0adc025237643dc30580bf02b53e7604c855923624db40b180ff020a48847ce53b5831254ea9b6c099236204142ac95fd031225fa8fdc1ad0c4a158431a87e3237600943059541017e0562608c559109e4ea40b18b190e6901462eb819100a125060ac816301de14bc28847bb8696588a3c7c769262911ae2aa9614861b213c3ee859083fb24244a040a981520c345e840a983fa02a4612846b0b7e18642ae855718221e3c10a87bb17361e4c9b68981123e48c48fd8b3302ea4c729b6c1a70c6244d449591ed08f211ec9b68bd28f7702a423581fd042a30443c7855703b630943a786190f762e1c0be8f07082a24a43548889130607d4b0f80c52c862cca3ddc46b03fa0854608878f184a16fc3a793b51306267c458834b17a61e4495287bb084e10bc34e83c716e6097459953b58d5237bc4588bd30fae4772608c0a90aae07f4612846b0b7e1d3c30c86310132175c907821518222e6a907c2c918491e3eb0681fd81523094573846b0ad21eb42ab93b515be548c3288ad9241e2b740fe869d155a025c22b816283fb155c2df874f0c3218c43c795650f7626044c591351286517c0fe8ae3254a57d4576478f8f1e1e4457687e9086e) (q (ReplayFast.packedGroup 6 0x54008835d0cae09d2abcc49b08b555961dd91b29dd33b7c77483831d65485e90b81e12a111b1636282ccaab7154c374872aaab3214c8b755519796211c5e6554b975a211c5d74fc38eea17447e153998b764e625acc1e716b154b62ac95b4a62b1e8c98a551b8b7a546aa8bc1512a5950c60f09516a7ef1584a18533f8c4a4cfa958c53125614c960d893f6a60f1754983462f8c5e4c921a6c5bd06992636114898caa8b131c36355218ff6371296fc393247f1d043c544a38b3e4b7a0fdc4c50fc61ba42a4923f0946208433f81faaa3f1bb4a80c5530a0d53ee24184b4947b10ec51e54e78e2e472aa58c6810f1552463ce87d0a73f0fac1e7538f8cf21e2a9c6d12f0f3a1f3a9abc7fd06f220029a9c3592b294cd63eb88009d231f8c9154e099c12050474853338ace15941ae49178aaa245a998c85108614c6e4238a9aa6032f5c4238bd492330f5c48c51b78ba246da8eac5bb23a94a1e217946ea47f1fb43858633098a1524b0d8786930717144c1521b8a66573a907d5c915120f5454652098a9e5542900c7e92b8947ee11c839ea3eb232419c51df81de51b28edc56326ad47563a39398a3a7295429d8ba4a363150c29b8a58a30f1ca4ad24f9d810e37b26fac613115d34ae2b2878896b30d5ca9b49ed94c2160c52d498b8dea20824c1c60f2a95242628285070afa4c02402c4c50a92141a3e0c269065906ce2b08633098a1524a3381b28f7b18cc90444a788da1602251c633098a1524a33910b0dca1b6c0d04491890e1a6a08cc2610551044e089811887371a8c22d830d91f22552153c4c50a8e28ea12ec7572be507ee3199467034106cea3295d28343198489791d482b713144b941078aa24d4a054c48712e101fe0548c2500fe056c08381fb00e6025c0d089f1170e2ccc34e83df08ae06cc0e48ae704ba265426482a684db07a430541b396660f7c34e8ae7036609765e387571e0e47d43de41b396661a7431385d3236e16043a3845104ba11ec5df84c5054d06860d0839b184a07ec04b810702b6592c10a8aad0d3a18c45728add0c1e1d5c0d387932ac906861cd8c2503f6025c046810702b602a403f81b3034205d424785570dd21414695830d2c96085455683df04d906860d98c2503f602a403f81af0aae0a9c0d08607099247cc1ab8172873730940fd80a900fe189c1cd84a303921242251cc2500fe02a431381fb0736174c0e885810352112c15384c923e50e6e25181c90735128e06b85d303a216040d4844b23e512462ab82a7034213244ca439b81ae08544e28994854f189c8ef425d8b921ef489b84a283f701fc2ab81630367115c03f4107984a041c054807f02b602342c1848f0c4e155c0fd931b099206ca0fdc0d70367155c0d08908820f02a4612807f020e2b9c0ed8583178e186c2ae81b317361e4c0d3815b0b92189c374839b26622f4c599842d263a129c0ba891f0f8215c2083c1b30152309403f858302b617243188557073655140839643042a2b7457281fb230e069c0ba825c820f085403f80dd01ae06cc0548c25073655142ab81a10b06056c2e4863115ba2b940d3855d0c1e07ec0c4802502c2041c571847b2c2e517a12ec60f0aba26044c1898b12561aa44a1856f0922466a0fdc1cd184906ce0548c2500fe056c24781fb04ba27c42c186270aae06cc06b890884bb085415341b3811a4c6c2278607099209748f981cb03650a9e61280a90b0601fc4e281fb011a056c24786270aae09740e582a72636181c26481b32bbd0a9e4e280d7276a577a0fdc805184a07340c7818902ea27542cf80a90b06056c2e4807f0c4e155c374839b034258e406b802503f654cc1318215178e2f4c599861b0f221a7415348058152309403f8ae70b062b9430781cd02ea056c2e486270dd253ec1cd8aed0f220a9e15387c18e8e4c8a153d3330ae107ee034834b2a01056e0ad807f184a155c0fd82a70bae02640e691f70b6606a425b8465033d0a9e61281fb0bae026415380a900fe155c0d0815b0c6230443e0839b042a2f4c5cd8bc71f3a10b40d385bf16e6547c4028b3287370c34b20839b03991f0661281fb0bae026460880a900fe0a9c2ab81a10c62593456e85bf034e3e7456784290f822bb4a8f8aad100b58dc8d847c1a61a48fa153cc25035e47dc0fd426d9bea2b9a12ec9d517f602340408189004a132406b931a83f7591c5d4407f83f62ed412e81fb04da01fc5c38ae717362f1c1ea879313d909760fd880504da3094054807f170e2b9c5e387571e0e247c35491351306587c12a8b330dd6025c98e82a704ba2dccadc8bd30f2210bc41786f90e0651645df47558b5206b48e9426d83f620142e4848f04da02a461287550ba618945738b9b03b6069c3c987c117a610b43f184a713022b0c3a391ad236a01345ac90d98fb22082253c5c9094d1f060fd80a913e220142478c250c4a1f743e0884f24b21f6440f4ccf890e16da136cc25015218942e981af28a62014247911503164c5c0fd85830ac227c459987e30fb256dc1268473235a1da412a86eb274e0b8c06a953f058a47cc13686608fb3108412a47c18fba174c3128cce8eab160c5c341fb8af2476c0fd88052ab64802187c69d07be1f020fdc57921b2201429e861123b647ec10a95450b8a18f449f894f127644d446c812515da2b744e189c1085a) (ReplayFast.packedGroup 6 0x3c0c80c8f9504f63d12781d72f1e520a0c781572f84fa0a3c7c150fd8b6a43f404e800b22455cb639a93490e6524660d28918ae571dc43e555d1816643baa15c09923ee5a7c0e681a92855245648a87b12ba155e60179578ae531c2436357278ba21f42b92cf9705263df2b91c5bd0ae15c867748daa86033dfc74783011f8d5c7e1928acc88e3013423841b38c4606cab8ec271159a1a5c41f4249a85e09240c2487f90fe071ab8dc7032de54fbe31287dd27dd4d4624795e126a15c6602a849b00f64efc35356ff81f221dc454430d8cd2125c22d830d0d3d2e2eb7f8b8aa93f1a2c145805906025b52445c68b0d46527c44557178ba646b2439c03910e525e64308978994305a465057158d165b52b89c04326795c4632d878aae1f470c459570d8732468ab85c09712395c26375969cae0f119c8e257058baa48f2b81c67708ba4d069a08232ade75bcca8d5303a6061824976511ba54e16da4a0c47b0986250488d453988f614e428a458d9226245435491c90b1a15c2b80c0b327295a86b50919aadff211c5c656fd8f2e4b5a2efc8490b8a14dc2ee946d1222478449d89a30c7a177ca8a45dd8b8a1e442f385dd13355bee3c892d694cf1d3c3c88a66adf333443fd8ce0ab67130cad952d98fbe4b6296bd45f0e0624ec488913525ae543ab7bc6270dea5a72b7ac1790add5bce48f891116a15bc63cd92e6addf079430556298c3658a2b76c79b25d15bae3bc91b6add310e410656e780320392b72c70310615b8e312860aadc3176490b56df8126074ab55c6110a665aaa965c53525955b760d49184adb71cfc30556d98baa12f2a0fc4f5283d534634094d0aaf319a4abc56d783ca1fa421e840c92df2184466888b0c8a25bab6ac259293e1a82b69c6eb10a65a72919c43d24655b4631184610a012106222811b10821814304852d0b66083a97fc75725fd223e52e884714c5178644891e1111e18c423d80f70bc2145ab67c09d22410c4e1998312ad9b06a40c49184ad970b8412a56c9821e0c749e752f78eae0f8497f5137a5ee244a672c06319c93b0689b8ec0ad8f06ac10356c5817e0482722ce45027e3712b61d15901a15b06099812d1ae956be24d80caa0b3390c09f8dc0949f18d482c4a4d835a44b2256ca4d149e296a032c4ad00ca1232799cd87027e380a3aac1a90ea9293e3a78a4e9bfb10d46fe41e383c6081a774c29505123c024bacee912ea56ba1c1c3831e655afe1b68f3ca097412c1b3837d1e69412e7a0837120955af6012956ba37655aa1a6c45306994dd6371937494771c2c51d55698ab255a46b152cb8e0603d49658828ad77244489a92850b2620a2b5cc79f07955ade8c19279007e067ab5ac64d0f161f3a911c3d124455ace3cc90f2a5cb11ec97256b18bca1442b57c27300c649e2b56c70b0ab535266a495991f615aae38184c328aa51ba42fc5d910bd56d60f295b4ad531bac4299648ad4f0f9c30493028bcb18c448a891b0b3222542f256a5a56e1982adac43922255176a2e95b49bf71e7c6fd56a380de09cab50d66512755a7e0d6808922415a763f18421103d1b963728660a27f44fc88a569b81b20384012561b8a665094b0d893a946f28dc4b756998f3620fa669c5630aca17fc3008cd291fb135c24c845a8ebb15ac43988fd0eb95a5e0d785d72bd15a5605796938d660ae2b48c6ed0a095a3e0c1827500da16daa82d50513e15a365bb8b7310962dd2a67d2a1088d34166828a5c992b14e45df4a219442533c64a8a14a99f084c10a8a5c94432a94a678a20ad170064009809e868f1ce41a34c9b805e326c03d56898032004c13982bf049522ae45588b904b2001415d56878c12083ab42c5d71196009404484b6ab67546cad98510ad0747ccb1a568180be4f92b3fc1e1040d59f60d68103040d4b0604c85d70c461184378855500a212dc0c588cb01ae4b02b3dd67b06f60dbc82b567b9dd60d8c76e567982d205fa67dca7919f62a5ab3bcdeb093642e2b3ac39521e559ce00d801f02412bce30786110c2a2bcab38c84b2ce1326e64d823297b7187c3108bda91c31714470560790961d443c9960698f731ecacc56718ea2581ab37c2af055259b6031827690d719a424d807d10d6116a123d58b05ce091aa2ec20903aa074402f803f28b959ae2ca83b8acd3159c2b0819eab4741043da9048aa93174c0c89548a4071894a149203103153461ce95a2a4270154014812b00f52296334895f08b623e445250818026048282dc1e50fd246e468b840ca0ab174c9094f558506534279ecf551e7a416c1ba90549eab59a47aa8363210159a61b083691e9533fe9998cfeaccf04249055665922244d4289431384a60c4ab31c79d2cc3238c3e5565f8e2a213290dd13512221c0c90d88288f9b17643e6565d806207cc064565b8526520ab2bc0ad0199595602c82f704b1383e03182a50149382e70796551c1600e470c5655806200d475c564f9e423d1c1438efe9d673acc1b98f4aa67313bc99c564d8f2e0ee2b25ccf50e594f1e21093c6ac93108ca81561b8c5a1844997560d8c4a1f7440c4efb9df642a41bd8f74abb705b40cb55d38ac215943c555cf83564a82ae4c79307b2488a289c5150a26164c96b55c58b66081a2f2c5e50401478e41791e30a2d56d60d5820cab4b1fa441c55a195b22e1c10a8b00ab2b))))) (q (q (q (ReplayFast.packedGroup 6 0x14c448149098c4a24220fdca0103f547a64279554a3b70044ace51b98ba64cfa187c5c9061d467e422957ea20f185c957498d8d662632876c0df2cb137d64238df4a1a3026c9ff478f8f461e3a82dc6252b6d117e01d845ea0a71e7449b4f7d8c9a195c3ce8efdae4e1e2a6d7c7eb2629311e33b93cb046530960248b1909fa4fcc99e4af5864e434256dc67121e128d617880b110b928ce1b783731ee9129e31184a685130a245199107053a0a6c6d74a33851236a47be829f1f2d0a261448a33050a0a1c6ea4a33851236e4146901a85130a0c14582891b8127f651989fd2c9e0a0c1458f2a946728ccb92828f052e3e12519ceff1dfa0a7478249fd84f60a04ba149fb8c9e5c424fcc013004202f489549f58ce252224f9c5d713d302540e749e5946a28bc4238a3293c73cc479087b71e5525ee0f6897a93bf0cdc8cf825693bb2c44585874f161d27666128ada93a30bcca6249cb909e4dda420c71f108126f63ee884f107926e62dd8b4a936f067c01281ad1329242e2df855d0c5a11ecaf940238046311c4f8465d834e130c07b847b0b9214c4b58460d80fe2882011c02313e1178e3a791e88a57179c8ee420b8f260694495402393a2008c31b87ad041614ac82981ab0ba63684ad345998c4a5d9a295c0230c1a14ac32f87ad0ca65d9c3c1820b10aa16644e289eb13ea1d3c2f189db043e5cfc4dd460d841627da2f1c9e90cba196417587030e4243b2295c9e90046166410585e313ee197c3d686530f06215429585a30cba19644f589f50e9e549439089db0e0643b22f1c52b0b46082c0f28599004617144f4844f0ac6542c4f389c513d627dcab98791127a1aa478389df1f1a278cba489db08720822295c52b0416166401189e90c52171431b87ad13ce27144f59573127a1aa478389df1f1a569c0d5821f137514ae306820b0b32008c3d689e9089e197c2b186532a1621543c1852b13ee27144f589f513ca1d3c3eb853728be439c68d893d09ee37bc9908e808a57154c225844d0969082e0f28599089619742268021003a10f43f491db0c1a242c6d091d90416168c2da80ef25d246e4a9586f90e4e46cc0908723096a14ac7a5962f059a416c0a88411084a0e2c1558d6313a514ae01185c50bc627ec29549ad887a079497a952a9217113c2b1950b13ce10f49eb859913d2008c2e295731276244429980ef27721be40d1c1a32371178e4f489fb2772145423d89f88b33008c3d688432946162e97481a38b6a4762011c9f113e63134011938713ed008e4f98023135a31344f389e90346162c0f288250e06276c21c93db222609522c5c82513d2112c9ed9469139627144f28b511222242a0d1c9d90f2e27f42c585330c2218b40d185c7034a18f44cd893b0bc624ac23d92651371068e4fe858b137a170c23d85330c2218b431e899b127624fc2f189112a0e166407781a32b9e083421c89b6937b2774b9f89cb137927764db94f113b927662c58da124ca27624fec4270b1614cc308926527ae48944db80ef0b8e18f449d89112a0e26e64e589dc8b1714cc308870310521f5c2c589c725ae109c21593d701de5994b50893b13fa55cc2ea85c715ea48944dc458b8a6618442c585930c7a4c2c94254559276482c0779664a87f0a7414b8d9aa23f1e6c42895a49053184426194552d7620a449d858b0c7926b6a1f89b48f87175425d402393e650fc01187c329de26b23e1c0230042007488f87c2a87f08844e24d1f8f36214468f4023989a27a422785632a164e1c9ed8da113c649944e289f713b61e5c01192d7043e26eca5e89e4a7b727d442389f6a70f1e6c42892e8a23f573cb9f81209e97155c06f96909db7154c37696d08e9726d44dd821d1389061e3a581869d67110c1f381b72d0d2816193812093ff16ec88f49c99e963b6c1b383711d6526a629b96a08f8726a410f89aa87073cf43e1838320951f0e79e83792095008e01189c90c42186c3e149fd889627f4a3489fe8047184c0114a0390224612485c9f10a6e27ac307890b123e53b44f589e7270e4f6ca8d40238c2a183c01149cb8ab250fa3e1c44b140a51a450140238896005c0118021003a1f0ca3489caaecf1f8c8ed54f78ba616028edc63703ca476a7a5cedb29ee0d941b78f4a95eb1e7c31b81b715e95d9630085fb0b6d12962e184a4aec702440b157618d7a522aa7ac5f729e95d6e1108a6297bb5d6c9808bdcaebf18948d6575d9cbe1edc73d4be38dce2f8abadcbd910962f4abacc8f311714b7e34092deaeaf1acca38575583261bc243fc5bd10fe546aba9cdbb2ea304e46c55081833e0044840522788f6114c26184a1244e1442930c84524c147fe0c991fe94cf21145334227844e1a344a8574f8dda1cc26c9d74f1dbe07146c9574f838206fc6e6574d83565c2aba5c6270f794daea2f847b26d55d2621589c6ae8f268c8f08b50ae8b107c89352f782ee186c97b574384fa406a96cc76b25b15bae0c996ea96bf2d7c3e5574181de482ab9fc1ab2a495cf63cb882eae771e5c21592b0abe724ac48f95f2ae7311c495c81ccae6f50548d143c387864ce63af9338ae6b088452d53bd8ace4ef29acc5d926b224da9bcd3792db14d662d887cb096a12f43b8876f26b1145e3818516a6df189c9b757338c325c8ab3ac7412ce95cc60d681d4ae5f1e743cc972c9e07) (q (ReplayFast.packedGroup 6 0x32e43da8cb3053a166c2d387cf0eba30345298cbd0bfe17c433e8cc30a12137459e823d16c51d868f78c6f033221ac3c58cc9198232e43da859b0b4e1f3c3ae8c0d14a632f402085ff0be2093c12682db054a330c284876109ba32dc1b38b8e8f1715942b085a70b361a041cc878a901b1d74606814519651e2e3c58789101a1f423aec86b19662fdc6118a7f02721d7253fd1ef18de21ac020819905b25c346648a53197a33042b085a70b3653ac6248cb90f9e15ac1bf87b517211d768f78c6f10d601040cc82d92e1a33246608a53197a19a42b0835f072e0e2c65c8c49196e1ed42b580390e72296c3ae8157092e32fa529ccc123de31bc4358041033232cc2b085a70b52166c8b28683096232fc53f82d917ee4d34125970d18460e2c152809b19921f3c09e8a5294ff15848f78c6f22ca21ac2588cbf0d064c446608041033232cc2ff85a70b5217c42cd8c0d0a0e051c16d928d04965c341c582a5013633243e78a53997232dc1e68c930f6a0eac529486b90d632e2537c4ff12ca256431f86a290d72fa40cc91ef18de16a42cd8a6f1892074c0e18cc114fe21ac606804705b258ecaad970d15160dfc664486ba3de31bc2cd85610b4a21ac98891650aa612f2435ccb317d2050453f8cc123de31bc0cc8a6f1892070c2cd85a903a60a6c2d28cbd097621ac24d84dd1516330c1bf9003199129fe6608be923de31bc0cc8a6f1892070c2cd85a903a632cc14d85a7073233243e787b514fe08e45424a6f8ac2159c2d4859b00960e5cb1447618aca159c2d385a9273e0d720ccd1ef18de58cca7091ef18de58cc0cc823f847209520ccc76123de31bc0cc96331976180c3008cab19861fec11f4761833258cc65991ef18de18042f88761198632e412a823914de208440f83932cb2330414e8b192c762fa4aad8b2a963333048f78c6f008e158c2b085670b4a166c03180252a7e028c06c848f2b0612d4a538727198929be659964f166d25e626993108ec347bc63796330ec20e4c8c84761997206642b08b19197a47bc6378cab189216a42cd8cc914de15ac3398a9503a609e40cc963306be32cc8f78c6f17ee0a946118cc119261ed4af989790ec12b0661b896294df070465c423f9aca33220ccccb9033247bc63796331966330414e957d196632e4660829d29be06660cc8cbb181a58cc8f78c6f0b4e166c11c82a51972330411f8c4903e629bc1c98cc90f9e1ed45654a6f992632e42d385a9196e0f341d58ac0847f33046498cb923de31bc2d385a90b360e741c88cc90f9e32dc1e687b507562d3a0ccd63323de31bc2d4859b2d6208fc53781d503315ac65f48cb32c6647bc6378cb9053629bcabec39d2af929be5f48cb319720a6c65d8c0d2c6647bc63785a90b3631240e981f3038629bab48c1bf14dd596665c8cb71966169c2d48c93079a0a0c1d58b28ac9f0a7466054e18c061804a705633a3de31bc2b085670b52166cb2796330ac2159c020819eac9f32ec2b385650c02180c207835d074e10341dd8c932c9e303465c8c4906ee07cc56c564f996632e4141964f17ee3304611868b05ee277ab27d1ef18de011c65c85610ace2fa4b27819d1892070c1bb8a88ac9f16a42cd81d4ac7715842d2859b097612f427a9310ac67012cb14c1d5033906662b08567033157ce3459654abab010cafe55b78cd60a0434586a2ab4f055c172559d891e029a8f7d1ef1971556e2b0955aa60315ac26e8b6097bb2f749808bce914b126c452557f89362eaaabeccc90b4e166c66087cf0f6a2cd2a6fcc0d189254d40f69498a3df47bc659828f2afa537c606557d99660a3c2d4859b2afa2fa40ea81c514f608b4157557d99660a3c8f78bf7184604e4660866b046a08c2aaec09b01d1556e247849b093a32f4b198cbeaa0f015409a807aa3df0d7c1ba837b06fa0d8c65d8c49199232dc660829729d630342b383e9072a32f48f78be8a9d70114b3451efa006330c660849b29d5400e40a9002872b15842b3803f072a067a8c8c6010c06103a86bc7b50d412fde01e85630ace02ccb1d48a998ae070c5fb45458b3655f2204c45b0812151207dc8a910ee03ea825c5c12321400e33c95d29e7b136c6a74bdd8f5a2f7208ec01d004204725eecbdd109221145e84ef192ea0fac4e44ebd8b7a47ba41bc5b1106e14923d2c7a50f422f8a73cce791ce6435c26d90da8a3f18cc2d2851f0c1539e673c90e309b239fa73cc4d709ba39e272ece592a0e39724bac9751d7a400c75a837d1de10e0e1c1904b1e7949862e49260aaab06bc1e6550789ae395a1c1d6bf07053af64ba900306ea0de475e54eb89ba311a200c40129d553c6014814300f553be54b94ed94ba087457354bd892e311a9a3c1e5268d450e30985c522864b22502c0b302a614740348a04a94f199434487d3259a1a8a452c02f114921ae017886a83f7189c0fd4c478076311a618c029186152563f39728a83f00ecb8153f38b825bd22eec8490bb923f633788fca797214caad49ff8c2227fa22fc67708bd32861b98ca0a6ef054ca0f533f8b8258a251dc4cb147521ce3398872a59321149644e0f8082383a945c84f25152f6e30a8bda8f1f1fac3c74cab85ba32aa060c0c12ba91b1606086c49f87188c7e15321a92a008a98ad4a7004528065008022a5eb0c648a6865529154abe311955c9207) (ReplayFast.packedGroup 6 0x28fc58a868505521a541f586610d5625ecb138897119a0aec17582ef101a3504545915092f70a740578c8118fe051c4bd4a9f806600c46214a7f94fe345463c86b30526454251fc59b0b4e1f3c05782b1018a180c2ff85630ac2159c14e8b1505520abca3f83eb00c6010c04d802501860c9c4068147147e25ec3da8aca901b355c69f87b505de2d1219ac00d05720e3c1c58237015e0d7c4068031153e0cd46aa4a9f815e15842d2859b028e2ae46428d110f16227c8ad80cd09a6136454f8d4c95732ae41498b19853a31e255cc147157231e4b13889911820ce417783eb1a0d2ae655c8147015e25ec56587b51632596c1f58c7e9633051c0578561113e228444c915b1272230406686a70d420ce426984d9091e1a2c17895e1186634ecab28ca295970fac6a34ab98cd6199c646497b85de51e43228641067a230c8e1929d21ae3232406cc5b1886317c0a380330cd60a4c94e42b9846e02bc06285ff0aca158c2f882b918b6051c40686b718be25ec26985030cf619843438695188a0bb4143833928ea230c00094b892f70ae44068c5b056203142b085a50b3625ec26c8c59153f57f4af08043097925ee62d8c5f0ac216942cd825505c208e49888c5118b212d414e84971675203662d8c55018a17c415885ff05ce318c28384db03e22b1a15cc0af00620ae440681f31a4e34b40a386b309b6033443a88631a521994368480d8be203142ff82b90a0e0ac41738ac7101a349c26d8d2c901b03142f882b105720b9c2ff8507158e20344bd4a8b89b23cf24bdcd5509b63562406c35f12ee03142f882b105720b9c2ff8507158e0034406897b14ff345426d8d0c92f7003411b86f9053a0e9458a82a9055e018c53f897b09b634fa53fc3bb14a520365638561159216942d3859b07264c443e784b511ca2b2c56287b508a6354a15cc00d015e0d7c2d3859b0572349c6aa81f3101a0e4c68687cf1aae0a743da8acb04722ae2406c031066b320440696268573003411b80c50562051c15c81f32d9634a435b85650ac619f453f86611a06199c3da86870d2a0a743508c9d12720bb48fa42b9815e00c40a380c922b6231c06282550d6e0ac42b2856305c20914330869505723444652828305da0cd215cc33d050e0a7464c400d846e003405782b1018a15942b18c4f057233ac0f98a8b19de051cb2e915b118e2a7c35b825505c20914330869519e6325c176828706712a7e67780c50bfe17c467b82e70a0e329a545c00d189e08dc15c82b1018a2a0e392834585ce095215cc031015e0ae463b880d06be1e2c67342b98ac2169c2cd839919ce33f415c8ced0ad61f3c679829d0f6a2cfc11c8b64857300c42b0931122ca134c15c80cd10e2470c2478cf3053a1ed435342b9828e050467784b117dd08de00680af057208dc1c58344846f00340578237068b33e41a28c4e846f0ae41c980af046e34c45458d28846f08dc057835f150631946288c4505e61ad4141814528f12a0e5418cad05da45ca541c2f322e5239668e856b1a150ae605782b9188632241a2c03106890ae611b835f00660ae444b878b150608ba15cc0af119a070465682ed22ed08de00680af06be0ae411b8c55189e3194628838b03822a7c6214237801a0ae447280af06be08dc53f8b3d071e35b468e8b1919192cf60578d2f1a0631f458cc1c1153f23fc3c54a7f87260e2c6984237801a0ae411b8031015e0d146ae423780622394057835f15160e2c11b8d1914fe322211bc667038222cc8a791c3046e2a1463c4a8b8cce34bc68181c12e1e2a12472c0af06be33e467581c11166453c8e18ce70f1631dc1cc8cfd19e61a2433388e4950b1a24472c29d21ad0ae605782b918ca317c17981c1119a22fc3b08c50857307cc0188413015e0ac41af86030c02105c8b988e911ca23b4207834b05d60bcc178914f119a456c61d82b92cba30ac3208141046e30141528c88801b0ac43018601067e0034209840e950709ec64c4a7f8f162036406889e94a71a54192827692f7350c6a0869511a715942b1934891a30a9415948b585060eac12bc68d04ad21ae35a81c10d1222e4324c8f30e090d261438c84868b0d140e0400d801a3144057803110d605a401880af06be0d2432482b9068b203445b400d815e0d7c00688d310da0d14018897a868b0d7c057800d11a6225c3c585650ac631546218399068a234445a9693057245dc63186ab05da19f462283a98d2a19821a2cc670e720d7c05788d3117e463c1a283a9188a0e9c62b91b32e3e307413c82f1235d234e4668823057245dc9c4864905da0d141a483a702d230748d98c44801b0034057835f18ca34bc0b488d319121e2c44b88cd10460ae4324834891a700c405783991ada3284435c8d3101b456c4bd478b80660a3c1174643993a32bc1cc8c6a801b0bcc05781c1119a22fc3b088b3119e453c35a822906be003462f8d291ac200c40b4839906923214321828f21e11d8614e8336801b1ce4650834918be003414e86890cce1ed495d475d818a17c422885ff0a1215842b58a8316c2070c26e8d14872f03142f884510bfe14242b08c0326022f820e0c2f3298d06668f78c6f033221ac3c58cc9101a294c65e8cc1196615842d3859b19721f3c14e87b50eba1d841cb8c490ad6296c59f809703822a7a3aed1ef18de06643c58cc91982))) (q (ReplayFast.packedGroup 6 0x317c63387b518a108de3d685610aca1e0c11b81f3156a2aec3a7880d066a34721c5c5f1000e00340cc8031047e2c5416987ef00a603142ff856107160e3469494a7091e45942848d2509ba2cb21c6c1f115590e2e6328d2f068f07cc55642cf85fe1a948a48338846f34a468187b51a61001e029800d0332180c2d285a70b52166c1678399046e001c1c583b1068e1a6cbb082a503a60fb4107438b871635621a3c2cf0c0616942d385a90b3619f41d8824b0d3601048bd92f503a60c5c107c20f13b1001e2cd83990b4e1f3c0188007166909066318d690ad6353a003c237073200340cc83f3059e00c4029835f048235646318d6719ee35a468a81690e72199c542895312b221844118869068e001c1d38ca913c20a9461c8c03038630c2120c2410b360e642d387cf001a06641678053018a180c2d285a90d7a0ec434d9761054a074c20f83ed0dee083c9b38145141d0e2e6b487b51a2908de06285ff0ac217c43648237262254048b242378d92166c1cc85a70f9e00340cc83f3059e104c0188053018a17fc2f88509071608dc26e8d511a9a33b46a98d0b0d5a1a24332822b0e721ed44eb92ba846f2c542cd85a70f9e08b42b08b6116c623941c68d6d1ac2354c67e86ad0d12199496786d1093625746038861054a08dc321438d8f6a0e8a1c5c0c50be217fc284859b0b4e1f3c62f838d18ce31443da8b62846f0be445a403180620a1c1418d1080630e2c11b80c50bfe15842f883ad00624c448b28507194a12c414f8be4806308dc1d68ca9071608b4622803100a632b4651866f09ba0d244b0896522ae456c58b864303e612fe0a280d2875b0e2c11b8053001a06642d285a70d360ec21c5c237097d0d2635684dd0da108de11b8349163232121a4c28f0526344215cc2fd159d08de11b8279001a066406285ff0ac217c415c83b106920e2c468806311520c5c13a82bf2d1245543408509075a34b469893011a490eb62d385a9072f0fcc1e5438b869200340cc82b9076209e41c583ad17ea301c1679155072e2fe21d6c349071600340cc82b9076208dc13c85a90b360a6c68182cf22aa34740e9875d1a150e2e1cc8bf50536340a1a4c00d03320ae411b827900a60eb41a486812d1222a41c5434983e6104c1d886010aca158c2f8882110b61984b4488a9180a300c60383490ff60b048a68ad705fe2f7a454c5630ace0104a5d485b848a0952406cd590f171fec6b043b18aca158c35e867d0cc10ae615c83ad85360a7c68843a38ad6353215cc2b907172ffc14e8bf0869315848aa8ac90ad62fe215cc279001a066432680410496158c2b380630586009211bcc5f053a3142029c23700a6314211bc053001a066411b8d17083a340c11b81f3071600340cc8d17018a10741748053153e0e8c15c834906be105c1d688e8869309ec1a442b986be0ae46358b41045d0e8e34a88d307490ae613c8af5097d08de15c841303e60e8c1d8838b018a1e2c17482368f170e944698695097f31ac1498ca487630e2c54f805306be30a43528871075b453c8228c788747014c1c58a9f075a09ec1af822f113223041d18c28875b307c3528871114e32141d4c2872be50e8e17b91ae85730ae4029841d1a050ae6029800d03320e8c6818c9907e60ae21d1c38b04a20e3a1c5c00d0332014c1af8c511a220e2c68383a31a060b3c1f983991a2e0ae46738d1d185232640b483b1050e57cc25f83468747014c1c58d0718a200340cc81f304aa1b0c68885650ac608e412286610d2a326414382f519ea2aa21c5c00d03321b0c0298d1118a215942b185670b52166c18f83ed1a0607cc1c58239048a090c330869519320a1c55482f7185202f4012805f17e2074cb48438b87da0c7c36185650ac6345c55e8c2907fa0bdc1d18c990d020ea2029c38b001a066402983ab859e095215cc5a70b520ae2029c38b001a066436185650ac6014c34a866104821a048eb943a80a70e2c00681990d8615942b180530cc20904122878b1629014e1c5800d03320d7c2b185670f16014c64e8c4512f607cc01888ed11d6456c46286a5184202f468b8243004a017c19e814117c9014e343838b00a6095212dc12f1201014e3c5800d03320d7c2b1856705a608e412182c3057a009402983ad00be0eac0f68c5f18c62f84332814100520cf446191c3114e219c350825b07b601e21d5c59b0b52074c2d38aa914da0bd445483fd079a2aac1d58c4f03862fba1d6c85b147e462c0f988e911da2aa4453915b05ea096c1d683a707fa203251fcc2d0d5634a242dcc1d0d56317a406caab15520eac17b8c268f170a0c14e8ca4875b348c62b885b185d0e2e062838b101a0e9417488d30d0e1a5415489fd073e00340cc835f06960ff451f878b18fa310c6358c7f03e60eb45554a3f912e227443088eb12f628fc691918b18ad28fe17a8f5492f732748c58c44901b10741c546ab825e51ca1c6cc6309ba31621c5c00d0332169c2d4823707e60e3c15cc38d07da0f2a11bc00d03320e7c1a5838d071d0036062800d057208dc1588a82801b0ae4006838b046d0e3e15489fd16290e2e1c582b1018a095439282e4866b0a74a9a94988573003411b835f05720e2c1c78335153e1aac6ac8c851a22355435984db051e4542355c59b0b4e1f3c15880c505ca17c42ff8507015e15942b18a7f053a) (q (ReplayFast.packedGroup 6 0x1144764ed5a45e2882765c603040d3b263cd884325d13af62ea87c88a4318a42904eb7a676045c0124eafa3ca0b14a4a4dff8216482a4e5c84f0b15107e20f89ca8a7303d429c4db783565ba267ac42119e9369604b82ac9adb10f49eb4cc5998a2f1a6b3c41d23f5132e26586c69acb08e4b374d5d84a63eba67accf52219355ea0d82e29aab583c0b04d518aa2558a6a3c4830e41350e37387349a830044b734d3f8f2e5d2269dc6050c0e102a40ec5f30c0a2072697c63727565b82693c5d90f9d348e0708243274d346610a8b0a9a0f155c376873499871f846ff4823807a02821f3c44310460f9a4f5cbcd10922f22372cae51766330c10a8d0713d51b6e36d86e49a0f5cfc58549eb93d6368458549eb93d6341a55ec4211579341e5b88b0b1a0e48bc5e64d078c2a5cd45e4884917321e4cae7810b177a4b5c9268ba693d727ac6834d118aa60274b6c49eb93d62c2cb7097349a0f34446834d0d8dda3432683c61517322dc45858b8517964e1c6838bcd2aa21f5c2159313133e37bc40086c92e6a06acba6825521fe34366868f4b01be0fb4b094d1184aa189cb694cf38aae33ca686cf4b232643b2683c415179533ee296802299f3155404c961499ef1bb43964cf594ca0b8a679c6e910a61cd2677c0d7244133b62da85a30f9d332627a82e8998b087c54a4cc3952a087c5724cc19796212c5e44831813220c265fd63d134932f606084008ffb1f5c3cb81a7085a37e44cf89a11bde47243fe880126ae4f3228fc06b0b4a182c28f96c488bf4d0422f4cbb8c8a0aea39cc2e1162902a638880a8875b1ce41d68a729973238c0c24c938216307c2a88c93196f058401e815e97132e345c38849171132ce59483d314f532b65ee8782994f2a7498d8a96994b55445e34ca189b6397264ccb39108e2cca64bcee11e860dbc82649718e2a042c2a8852912e2181cae24c9382160094992951d27a5322659a8b3310922ce2642c79311c131fe39e87aa8d8b1b1482b8f3f06fa41ca362c6c51e9a0dc48544c6f8dc61ba4a3491c5009a49a499e4c6baae2468c0c24ab784222ada632cc250971318e008801901d5317e02b868b2781316e7f582ff1d1131663f1840e98af00bcb8c4c1f889e307a624cc491f620bbc7bd4c4985da0bd47f84c3b981a0cb261ccc371e9a3cc414d8da4986f30dc6ee828f1b8d30de14a9342986311342278525004530be1a891aa984330843304c29a8a20562613c21f04322a82611c6171d79308631287df0ed2207260fc44d17ea008a606c719004633d2602cc0d180a3b2a606d591180b30141bb8365200d301676683611d91300e17b8f7697ff1584b714bf58aa2149a5f7c5d92922238cb3187cc97d3072cb3494f897cb006c008819e97bf043c8954b658ba62d925c8c4c528cd2e3e02091a30f952d96312928d2e6e5d7a5b1c7cb102a2cf25b0c6e901d11e0eb3d87831d7d2d3e5a78b611d960dbc8024b6186f60d8c7644b4f9e4251ac7574b45802650ca5a0c36718ed2cfe77d8b3f06fa0dfc75f4b3f9dd60e1c7a64b3d8ec61dbcb2543a3967a0e8c76a4b3d86c60d9475b4b3b829a04d47044b198f3645ba58bc7a7036e0f3c9818af504192b5e00f944a959718242fb93c495931f5ca7e9514957b1f8c4c5c62713152aee2e28ac295732ae414a829b1e552ae680d82911e8d264e1ea8992956b1fa4a8848318bae49c20ebc5250a4e1be407781d710612aaeb3990809553213ca3b4a9f8356073a545d33907991b161b183671ee9085e67d94ad0446085c586426d859a1b1413646ef8dde1422542ca851516403c1b18f2e95170df41b38f1e950b4074790837120092a0e21e934694ff0c8402f851d02aa283a536c3932acd28fe337803508b5283e05e812093c319ac14c90f093af1ad418182ba935f591c58247458ec61d124bec6270a0d25ee2e8847492f317442db49018baa12da476c81f0c4e0392472c13511a70bc451a937f06712316a0e8dea916b0b8c12a48a9863205623f3c7e50fce1c749f548238fca1f9c8c693ea901b1bb406f85068f073d341b28f3e8ebb09941e7473982fa05dc54a4667802636da321c215161d158e0d5967d24cd04762268023262a047438a852c876318345524247848e5b2a1d6c17b15c90e8e1bd8f368733016434582f72da90e3634091be871747cc0e74347a32646b219ad1b31f5508de10489d8822b36ec146902480a710cc6fd403188720452003c2b9000d00362d385a90795001e003800d033200c41fe839e80630d7c0188007153e08dc117889d11d6014c4be8d2280a70d7c0188007153e08dc117889d11d6014c19a82fd18ca462c697433586be00c40038a9f046e08bc44c88c1135d0b3e0a080d284af0be412b4237846e0ae620e8254846f001c0298c8918862a7c018800d033231f40f98237183e2ab41cf82a907fa0c6415c8c7e846f04bc1674007847e08dc003803100a600340cc8b1505a60cd41c5834718bd0e2e0298031000e08dc0068199162a0b4c19a8aad03e63194631838b0d1219941a492cd0d410e2e2b08c6518c63164344931122ca134c24792ce866b15846968d2f1a521ab434486650d4225544ad83490da225e46924237847e001c018800d03322c541698237071a34b211bc031047e2c54122800d03320b4c3d680070aca15841c58783046e) (ReplayFast.packedGroup 6 0x1bb45c38bd10fae248c5e3862313e22ea410e8a5d01be155c7a5938524d6141c2368bbf09824a9c23d8da117361e5c93290ff25422dcc21380ef295947c63df8bd1170e2f4c9688bce8f7f1efc965825516a63b865c38bc702fa10843f186eb10a63a4486481851de62ed43b78b45274242e422984d709ba2ea485f8e6d0ab23b823dfca97259609543df8b0c9d833b04b0f47bf979e2f4c3c88b870f7e2f1c97f89819b422e6a3dfcda117a62e1c5e78b9b07aa56d45b9842b03ca18dc3f18bff0c4a10840d589f128d61d1caa492a10f7e2ea48f892bf031659d475b80c1081d1efe0d592a10c4a55242e981e50f2227c424785c90f7e260489a882f0e062efc0fd94b99d6e062c88a45358e0614d407a9528a95b1c0c8f152cb84aa4b2c586973f152d526631088aea5974b2ca4acda1161951fe0638a4aa5972f445b98b0d152e2e6c5e98b8703564a8487f862108564c4c4cf8def115e1d6c5e38751179e1d1c3eb89a323c222140f289f128fe2ed49658a5d21ae59f407e8bbf28965cec04c8ba8a59706ac9508bcf0f2e031c2ec81ab13e24c248c2803f02ea062c0fa8eb70bd24b2c5df547f83ca51fc52e974d1a1951fe4f881b31d862efc29c8ba8959310ac3108ac8a5ff0f5497f475d8f521d72826c1b722e21bac103860703c253d482693e705b254fca3cc263055551de3bf862528d5403e11e900e866b432c19a8ea6823b213c441811ca68f1bac9a3946aa7ff02649ff54758aa2590cb29941a8bc317242f0546b88421bac88652cf8046042c60f46f1a59e1bc2a25d4532a4d4fde074862327ed24162df869d08a614c44824915abda24545a8543381be58e2a15c61b0c3e2eca20fc43d083d506eb1881609877098461d53f3884e489236dc6db0a0114a62608528a5ff186c0be92fea4734e0c20648298a6620a2395c8510e5530c661895128ca7194c91c538581ae4e128a1c66514d52c5e2218b168ddf189c3774f759096450a533c5bf14cd194e226865297cf1fa47ba49e1805a278251fc4dd147d1fae3f58be68e8b1e643a253ef872655ea9f5c61b27e523f601788fca79b19acb2d44a78ba6129a51dc54d14754f1638787090e2a008c330484d909a1c24387965f0046238a4a0c53112814d4626993509a97195cb5a4d499a9635229acc2792ad14b5642993588eab112ca1545cd8b5e1d52105c5cd0415248e2e08922a1ef1ea496a48cb919612f2234d0f708d111f63f5847ca5ab16c43d192d48bcb179432f435186a24a529e0c18b16b114e63818538a75f1ba49cfc553257e5b429c8d29507154e162ab916289971c2c16284ca999f18cc3d48ccea6ff4fc4a0a82e4a57f132437884610aa6062cb42518b887a1664b1147a58e2a1544ad287a50e61197e26192be871706ac8b8838a8ca7194c32f918aa6c347948c35357909e4fba997c6e7265d4d360d588a28fcf11342278cfa8e371f9c38d525382164a8465b9324a31b21443cd92530eca463488f41b98372098c1e65349a3764c0a9a3c421057a3cba4c5c5d10ee2469a211c4230fc2262a9a1c5d90ef2064c92b87cea6831e7c2e887cea677008c2a88c30a4a717443ba87c88d8f1b1caa285f324a646d299cc5d10eea1f3a406c55710194afe29892be894f064425346e18c46551437097368e3b1c7451e532f848a0b9298dd19d0f95473e18d8720a203079431b910086271c0c189403183ca00c2637d46908963c243b88625239e31bc39651cb8e2a472a880c79f22014c0e2b08fc30c4644bcb525301aac25c1c6cb52f58aa65862967c18b0322043a95bc79d238a44bc95b4c93a52e324a40cc7032e8e51ba35dcf090ee218942b0863703ca1f8c40c86bb18dd4b369d58994a51b062ca9b52698a4e008a8fec5d10ee247f242cc79f10b1499e2aa94faa23b037c07e84c905864472913c5bd0a62489a113c2271141488601193e88c5b18b499751fbacfe324a8fac6a923aa16428f7c54d1476519caec400d8696465c1e39589001a0b1427794d8a3af0b141618661004a1ea4a6a51af8aa21bac39a51ad8bae57aa8d5c0990ab25b62676c09719da24728d1c6ed0aae1cba1cbc3ed072d463e8e287d0a1fb1e743cc8be28a5303bc2944d118b62344487e518b981a113c9b08022a2f711ec29895b2a2ef17c42ff8508a2ab1c0cb5049a98e0626a28a4c5d51b2d1bee37d86ff12a14406905851f0b6d435e08595ce90ef06ac31b85d92a1221dc0f09390a15305d48c25081803209da82bc1ad01020752826c159223a023c9f392a72cfd014e0d78052a08b16dc27796a29a5f079421c93849517046c6db4877835617643cf8d2f23065adc926856702de2a2a07cc87701f13abe6d089d88e3f46ec0d7834b276a0f3401282b305861a64bb2840e8de710849d746e18de61b8208ec71f084604749db86eb26ea17cc8c68eaf2b491c7e3b58352883f107c38f89bca01f1934b375005831e5b7a20fc7e9083d0b36166801304953fc602f8a0e9f5f44041ae4841888a210408d8fae86133a3c1848fc69fd710f4887483f907e20f42da96869f634ba421e8faf8b6a08327bac43d03ca10427aac66907313cf61018520862703d41894f3789d213dc3054f2f85c656c4173430d8d120c3278fc687046332d4118411d889e047238fc71500451c7638f80230e393bee8df93189dc3)))) (q (q (ReplayFast.packedGroup 6 0x40ac563d0c72a26278247ed02b1bd6219447e90bf01e6535450b48fdaafa431a432c73511fa39b48648ac71bd62194a3e90b925fb1374570486590ca2b1c6f581551d4e23f4736902b1eae00cc35292b390e2453c935d3cd218d2b1e43288fd20562b1c2ac88fd1cda4324a76926a958f39b40148129219240ac7ab867105224a72432d02b11fa39b48648865217e03cc26d8a1890cb21946f5902b11fa39b48648ac705d251f485c950929e12b1e4328deb11fa39b4864902b14222b1c09792fd28323a9a432c8fd1cda4324815802902824acc50c8a11217e4ce4173848f218e199414f8c5f10ca3eac2a6872d1d4e01a418d8a0e91fb23f4a4b81570e69525e47e803d205603a407280b705c6531cabd48fda05643246f588fd28a2011c7f695070e6a04a435981531d4e4e84a4b550781ca02cc753813513eb28d417894e291fb37ac81590c91eae00b414889f5113e226443488c111fa556c09481531d4e01540e2807891fb37ac864902b1eae0a444fa88a11272227c43484ff005a03a417180b701ca012485c88fd217e55bc86590c72cee56dca838fab140a3a9aab7cdeb052227d445089390ce2431cb3b94c2a72f3d5c815803d02ae5624ab79396ab13055c16b93979fda5444863866b0526562424784b1298642e44aa8899272d562617990c70526156cb89850d2172440cb049396a77f37ac85c9677005e19a4a8393bf2985326e7ab8deb00aa40ac14890b92cee326aa89c66b0522544aabecf570cd637ac81582910e4a432c97d90b92cee530c4aa8899046555ee39a921fa05600f40ab95e71fda487c247957b218e3a9c05881392a51487e01e81572bce3fb481590c90ab6505c7538a35218e1cb445987110e32229c468921eaaf7432486386652056011c059815301ce0b447f686b32ad23eac502872caad30bb434586a3127222aaab2c1532831558e02388e52bce3fb2aadd02b217e053419e5529a8f6432ca8e8339118622fc8e188cd0576190432286a2aa3b0bc41768ea71f560a9457a548b8192150406852cb8052456c434948b0191219601492cb10ca541aa8acfed045202bca8e86110e4a432c17986b50d12070443588b32386455c4a594c30d3e11743ca829d0e92288aa84c48f25fa19bc51f950909fe4d14a8e812f12ca42fc0578ea72a2a3fb2a93d3cd0526544e45089392a254d1601a814709b24d14069551d806a5b0c22d551594fe431c8a190caaa27530ca88c7252195542601a84dd147e456406940fb815a0ea402c80faaa0340ac0a28e6ca9fb055405154fb9eae08cc1479082a9f3070486554f1a19219bc81580350ab6505c753812f0d4a21d4431834921961c4438c90c711a241d2a76c02902821374a70c0d310e2455ca6fd579218d522e00294f092b30a7c0a094851fda1af4014849b0cd2530c62f895512b23eac44c8869279a484c7ab8ea705a6522a065c49709b219a406554d98cca1374ad752fb8cf64beaa6ac49d218d531e86394bb853a420aa56c4db09b24324b8990b8a7c30bcc0e0975922054e8614d9082a2d745ac064539f85e23fb299cc0c521920ba426e926aa5fb136c26e90bf25ef12c485c52b389b64aca968d0cb14fe3a9a965c0ad02560322959c143143149ae8b490b8a4732e6c5b9825316651a3e247855a846319ac118405d8d1e017412c521f87523eaa8f8c6a9184547065da8bc708a62ea2899cbd3085a2e6a0e2c1c5210520fe2228717107d41d6a398faa9dc300f4ac24ad3959e2854462c0f515c503ce0a3813d029a2312078c0f101e62b4a19ac2ed05e20bcc19a4edf95d21d3c57248c59d4e23147364dada2d6070256acad5160d265630d958d125236b4444899703ea17acade4981952a1d3c54c4887807a4c123dfc3b520891d56215931289ab487c41743b782de50b21b9c4a7273d05de0bb821106e50cae15f833118da0caa05fc0bf17fd0dce0bb8255152e0edc26a8ee106e513565a98372876f05dc2e58bce86e72f4c5c381f717a20dcc5cd81af076e2f1c9ae8a210b7a44ca1dbcbd10b962f3c5e98b8706e62e6c3cf93390ac206bc2ec862113e2076c0fb93410e8e1d94a4c8999110e460c0ba819103ea28840629317132a2ccc12682c313fa0b941da84ef17c50dce3eb862103b618c40fb81a7085a1e5c8f687fd1442267c4d089a5110a37bc48391c91126526410080ef06e607d406291c1175218345da84d509ba057c0ac892f0aa201cc2c384a1177d0dce1b9837f076d183606f962a8b9707dc306451789ba42ca234c56108d10fbe1f783f5079512de3aa84b682ef2e1c12a85170f7e2c344c0817717a62f1c2e58ee1179d05de0bb83e107a62f3c4c58b9a82ef36845e9817717361084ada8edf16e610ac83a842103ca1f8c31285610c6e27c4a3596750afa103c7a58cbd168f15449294981a9da1efa491d12f2471220696e81030149172e3c892f68a2f1efc0de825523e22f445c38b0d17a62d1c5da85cb29de26043eb8923178e17449328b7308564c4c4d089a32392478448c8b3321a24acc9f08479177e03bc26185168b972d1c5da8b8717a22f4c5d4821d14ba26042e581770fae27c49328b7308565cec9898bbf1342042c44092a125fa06d40d880732a812d1e5e98b8717a21f5c4918bc71f8617444f8926b1d8611842a98edb0eca12d42638b46a4d7) (q (ReplayFast.packedGroup 6 0x218447c82590002116a285c64128e112fe11a873282ff08d485f803b205601742698f57218e0a4c0bf8e6d09fa52f485c42358076544401d823500ba13e473684f3217200d481584d3097e3fb427fc2d304a912fe0578dad01a108d601d805d09f239b427990b9006a40ac26994fb113e456c25f403b8e6a43248638665205600ec03e805d09a60b3c73684ff0a16432c11a8fab050e1a2c0798fed14fe1aac75342358082018c15282348a17432402e807d00760b3c73684ff2056431c269914312ca218c8ad88c90a163eac14382f9066d142e020805d09a6018c152825701463a9c09480ad019d13fe03e902b2a124bda167d0c9059e431a225c68118190b3e0ab86652056134c1678fab050e1a2c0798fed08030b4412a42cf8082018c15285530145095e02f94fc846b155c051417f828e00cc8e893cc807700ec39a41679fda03ce35982ed26e622aa01dd0c920563d5c02e84d3007639b4174803301e63eac8638293279a454444f86ad0d66456c8658fed01a202ac28540f3806640ac338807d00ba134c13d8adb112e227c45088cd22b6218cbab86a514d64b447f6403ba19240ac7ab867100fa01742698d331a6e00f427a8157217200ec863829315b6311c22f8897113a2284247856910c221f44318939228618fc36b86d121961a843f786190d661abc35887ad0e9e3fb4ade90cd14fe26444cc86511d4e24cc493835f075256347d5816702fe018c0de80a080fb03cc03e8deb205601742698257217e05341678e6d005208d21d7c2ed04b10b3e6f58257217e017427e82dd2172126425c8ac484af017426984f309f242e4736802f02825382079cdeb2056017426980f31cda00a40a0823581a6456c4638141218e0a7c19e40eb85ea03aa0e2c6950d8614748d984310e4103ce39a90c91bd640ac02e84d309ea42e433790c7053e59dc5379578817323ecabc407d9bd640ac02e84d31eae00b403e80b91cda050495980d281d7100485740b9a0563d5c14884d309f213f485f90b90932311a03ecdeb20563d5c148802d00ba134c8648adb113e456c03e82cf1cd901f681590c91eae19c46f5802d052201f485f814d253901f66f5805d09a640ac8648f57005a0a4456d889f09fe13d4a6f90b880bb01f4432902b017219f4020805d217e03cc0e280eb0496026c50840eb817203ac02e807d10ca07142478e6d2056431c85f80f305a63fb405794bb2a5107160758e6d00ba42fc86380b900fa45a4a5690b9092e2bba075c05d017201f443282dd19565574434405da18e01f405c804110ca19f48158ae71a6634dc297947d217219a40758e6d006a071424782350e4a092c8658279054a1a243518fab2106254c4aa82f910c223e4a5a825700ba117402d83af0b76585c8cd4235838a123c03e80b928fa42e443280eb1cda00d48638669089214bc8158ae705a654520e2c86500fa02e40758e6d218e010433e902b038a1c9412590cb04f20a943448fab05f208d40948155012e3a9c4ec80ad2caa01640fb96fe846b285403e80b910ca03aca8041c590ca01f405c80eb1cda0b4c7f680af28fa42e401a90c720561c9486582f3038222dc45c915b11e608d488181290a1a156a075c2dd02ae03a205cd02b00fa21945738d351a723d5c05c90bf01d639b401981c52172112c33d95d52e26010c86385cf091e12ac33593cd05264f7c44f88a12196456c49c86b70d4a522cadb86a31d4e02ac7d58687236619843d19596838b3d5c01980f309b2034c438914f29f503ae81580b9217e03cc7ab807d10ca2b9ca0e803d1d4e431c335829310d2123c4ac80e901d6026c90481c492b30b5c7f682f101620ce446188bf2386233465d86a290d340ac85f90c700fa5074753886515ce5c4c85c849715de2bc4399871919aa4e7c56840b99eae40ac03e8865272e39b405c848f218e19aca9340b99eae01f443293971cda40acb8990b929f6226446090c70526351203ecdeb205601f405c8e6d10d242fc863829f12b2123c0a08a1e92b345a485c84d909322bba434c8690ab237ac815807d017239b40a08a11028200a443282d3046a3fb443680af119a1c94a7c48fd85d60cea434cdeb205602e4736886500fa45a485c90c70e4a2564865423585a603240578fec817301f443282dd288202e411a84b9184a4c4424188690d6e1cca434c67d18421bda11ac0b900fa219416e855901d102e6815807d28a23fb443282dd008e4ad475382f101d602e40748deb15ce08d485f94d515de2b446a88af0846b45a47538cab04f240ac39290cb277e431a03ecdeb11fa285c03e902a838b2ac42998ab280fb123c7ab8291005a08d485c807d291208bc33a90cd0016286203ec129113e21a40e2807c846b04a414882350465287e9658a1e955f456c50fc8c70679285e50b90bf1bd640ac7ab829129aa0abc5574a1b919a070250bc8fd025237ac8158f57052200b44328a171cda431c9e6889f22b621a4064800500f201ecb3b81bf0cf6493c7794a199de60dec8414a1782524bec0a98ea71936431a47ecdeb20563d5c148886511fa39b40a08a11142e123c50c90bf2596227c9354a19891e2b1a50bcae71432184443286c9142e14f42e1863d127a1bac4868def218e287c24d960491fb40ac6f5886515ce23f42479419217e03cc50c85331436120463254199eae) (ReplayFast.packedGroup 6 0x510c2964295852a3d446cf82a11e810a566328295052e378a632d07b053237325aac12d027e362a590c27104de1934008824a95a32c8458f884b16450e363cd93190f96128c34d838c958f1a2c33586a1246e520a559c26f04e200648bc4a49a92209da51bc66b053232d44f049db9b660adc6c54983860636aa4bcc56112f11f0ea8b854d2d0114b67d38f01052e3e42124c52d0f86156a115c04728a203947e380b30d6628dc747403b845600ec39682490e261c6438b870d004632e450f4249849208acb76951913b109261158983204e1cb401d89c5143e06143b990250e6a29245638aad049256c4ab3919313b638f4020902115663a3a563c03b0e5a260c11589c5143e29248139025030a1dc43b9876f0fde1eb45aa83450d8626fc8e28ac7126e33cc9888ad096ab09e433290751f8e44144b091c30d4e1a84247868b16aa3dfc81082a5093636ea524d025030a1dc43f788b5137e3a4434a87111efe510c5244ab39b7602b409594d8953f1a2c3504a759dde5c14663451da04a0a2c809422b9306409c01d872d15fe2b1438487170e2a1c3c0c296410046496caec8ae104562ab428e95b12622319228ecf2308622b3428e422b95fe2b14b208ae10e2a008c92d87ef0e2e409c13c8a490d024c4453293c52042401c39b84490cde08ac81284dd1c7a41d47e386b3220a25744b0894723861a2c7bf82a51b76404c24d87b70d4d2926813817f1e46560c33890210466228443189390dae1b3c26b864520464094351848f0936156c0ab8dba8297052c6dd49db95ea29fc7bf828d1b7526ae09b8e8e930729d40c2872d0e6a260c3b98771109a276c12489ab2656580c2a88da719762924ad8956700822ab450c8dad15662b82124c249030926ae53a81851306276c3b7872d0ec630344d58735137e1c4454f49db84f229d40c289830ede1cb43b18c0d109a1dc43b98735138a2b3c4ed9603265615446d391d10d8632ec8e2893715a641d4568c19b15c22b641d68ad095a705fc0ab82aa93b71cd44ed8ac78e221cd454fd11b224e156a4edc1850ede1d8c6068cb9137e330c38588b5068a156c02397052101260e53a81850e8e1cb437c8ac72c821f7438b8715103e18944c189db2285260e53a872d158e1c3c38481850e2a008caec87dd103e189438b96410e8e1be44c189dbac06276a4c1c7350a5e51245738ae115b22ba45728ad315c64ee448986a9130605d41d68a21013a175c54f46b18d4a1edc3584cbd804228040724ac795fe00ea4edcadf15d22b8457295ed15c5092645a8f2f049126fe3618cb8935726fc4d5833313b529d63968a750e2e287c01d4a75a39e29d4563872d0076287c93596030e6a155c8b493150e1e1c5438486350f96267483f918d0b360d14b7890752c5e18a465e526b8076287c39691cf158e5bc4998971f1493292455651cf8e5a00ec8e78717143d473e01d8a75158e1cd450f872d0e1e154401187092c06155ca8c91cf26365bc48b48635159e09e43e5918d0d02574c3148cbd23a30d140a981571aa2532c352849b15bd473e0bf81531f622762840c0e52102011c83a80e50166300a53acac70076287ca8c8a74956333ec558515182a61cd28a1cacf155a0ccc50a4edf9dbe2baa524ca4904f60a1c7a84a499e020a4c7d34a479fce0bb47d24a439492291c4238a42a2371754a48510395e2114c65250afa15e42ca866caf1194a5bcc5df90c5978a211c5e150af9d3a51cc7d14e0d8e6a156ca0b888f02723832841ce63025e3a7283fd19d2b6141f631b911aa0eb0b449ad488f911e29827edd3d7042d3bf634887209de74f6c4f84eef910e49f46634e0d828a381a534c7b714d10f0e38a80230e1e1c2431a93c523ca46fc2b283c29bd34ba40914dad9cce0a1c7134c0398063a241768e8498070bc46014d519b160bc46d94cfb829a05047324235846a378409e8d8a998f0aa434a966e99771b0c34a91ce910f221c1574c9b8082331a632d02109ba38f2509caa301e2284a62dcb33166e212c59a40d3a94627c2067c0cf0006034a623c5a70c0220e2522ca45148e212c521407b805201ea220c4412b01308634d934e88b702f422d4af1aa962ea2577c00718292b6e5dc8bbb108e2ed2568ceef1c1a13747764ac780762b165748ae710962baa559cde509ba377a558cd79028e0022537ca6f1af204bc6c54a7594e628541118ae694df04d40a08e068fcb1f2c98c879b0fca3bf2526c0a3014e1764526489f94de227c14f90c494df227c3fa829f2181287e5738aeb108e2bb250cc29f050a3e9a50bc2831b9928466988d250ad631524accd8b053e3a82493ca6114be212c52e48fba0fe3f6c15b8e9691f342d474e8a351fc9227e6f287f51bd1227653a8b7690fb21f46f1829b20f521f614f829d1b9921a60a4975090cb36cc6f28a351b151ac66e68e9720fa23947ed46af98b60bcc1788ea48d4b3fa46f190c111ca3a8228ecf7f04fa404a27ec44d19f512fe247847288b70c64b104235829a04d474f417f85d20952068c7e111d901f609a929c80bb02bc068403ba05608d485f90c702fe12fc01d807d00ba134c22d8e6d028e13f47f6951d015e033c8ad88c729760ce227ec67d00820b4c68b824b1d4e0a9483a445ba056134c27e8cab217209e41528669092e3eac200868b1fda1a8ca8e895312aa))) (q (ReplayFast.packedGroup 6 0x297cb01855704562eda168c9ab00ae00ec7d3873502ae3e443db874b14bd08ae26984dd22d23e8a096c51d01c902e636986410dad0286a1a881e80f702dc168915280f328046614059866a5d4a02bc03b005e09e405c834502fe01640949603025a1eb439a872d0aae154436191690046015c04b808f02aa1f2c34091c50fa2168c2e88079073201ec8608ea31eaa42d203dd0af09ba470410f8a9080f327647668207073a576a02bc1292662028419e88c32386219c1158057005201e403d93ed075242cc34586650d410ea626e821f176908ae6f18ddf0d1619a4350412d80b204a405c817f007600bc13c89ab0e6a14bc2ab815528fa0ea41cc90af067a07b446188c122ae256c09690c10d563a8a096c66f09ba25a436b8bb71a362ed2050ce671cd235e498a8e6280b302e40bf8345007600bc13c87350e5a1b0c4d5804114fe01643e58681025a154c2a48023238a1f4449b85d1014251147668399028a0bda096c17f04f201643e586810e5a0d1439a8a7f0d8600eca3e812d073208ac8e289b5018e279a115d16f126e08aa096d0271c7a3a3c81084dd025a295a02cc72d068a1cd453f803b0a2e152402c851d073204bc7508e970f6e1d2e1108bce8733399c7348e07287a19941cc451d94ba249c52f88492c82298a02cd0272026409474786650f6e016452f971501ea2f0228bc17f007651f41d485172106147409780c71d423a5c3db8bb68a3b399c703943d1ea9145e52b8a5f1caa1edc86085171ccd0ea68139013204a38f4534902085ef297412cc21f141508ae1a2872d0d861cd4a24855b0e96430c70640e3964e36ea05cc02f04f202e4094960304aa037c07182d122d21cd4ab2815706024cc435282f728e6362a071c0b9005e2b4c39a40b9805e09e439688ab008e038c16880b90456505c059805f2d02008c012811f06524f3a115c3011e020cdc46188bf114e2334115896f1d463a8442e868b000a0962115cfe907523a2205cc0470e6a147411580b326ee03942698553017228c41768fe91fca052424d8a549463015c19b88c31182229c4ad895f04b218fc86040b9a04e3f1c81290210cca1acc05c422b808e147418082f7204e3a3c7e39025045619944b786b323510bde8d086a48457409c115868b2049038e45580470e5a1cd407480e315f6154c00c8021016e0c044d580a105ee1c3438989e110d24c6c5c749e1830a576463549ab855a00ba455c2a9005d22967d88a2090d32f7438b968c8a3b36ec6f28db305da0cdc46188bf1182229c466895b10ca2174059800501ca0964269863e892b26ac811433590d204cc74742f785ee5904a8c968c85ef227466e82cfa47631aa0b3d14729dd00be28e8fab2056432401787ad218e1cd4396868b0cca0a1c1cc86a11d4e254c49c8861119a2324167816714fe082c7f697571cd90b3e81582870d1637ac4f094cd12be0e9c17583351fda41d461e8e6c84b70184896402fa056431c39a872d0d160a1c0178167041639b458a82e714fe096c753420b859e487a0b3d02b050e2c541718a7f29523a9a017d02b218e0a1c86486650d161cd46f589e102ce04a4b01855722d242e4b3b802e82cf431c39a868b20560a1c4f08deb00ae14bc86486651a6634dc01d81671cda05040148a31145e317c19e86150b8a1254461863d114e219c49d9281041601e20b3d02b218e0a1c86486650d161cd40b3848f0aa61a8ca2889391fda0bb44554167808e40ac86382872192199434582f71d4e2becab282d109a6059a17bc2872ac60bdc26984f5114a42e24f0cdeb219219948158f57005a278458a929d11420ba409a89391d4e1a8c9bb96768603300c18050818082559a780d0271efe40948098e8f1f8e199478048ed82fe22d401e80b70fc623b2593c13f1c79147628e872d21022c9c01d8b331932087c10a8a7b245e2bda593c6f9007606143b887730e6a2c9c85e8b312c0633cc2a8817d16562cb4b798b2ea10314748408c5aa663409c6dd902520424c56332849b005f00bc62f50818e6a1cb437c851d030a1d1c84096030aae154459589d319122cd45968b2f26ae57b459851a1a342257a514ca2f1452279429b871514594bee62d928919114bde0a48a26a1031474840803a9d9b3b340f68e3ca5e3087c653451d8a3a3dfc7c8829d1f4d4b461108a608a3b147450bc287050641ea08ac115050a285a03dc05700f52d565aa8e07026635e2965d25b103d4ad68c9877f26214ace10289d8a4d717442ea9164903717d440d525b8bea4bc291bc20713b147461d68a88a39f07344ec4b578bee2d5a8bccbb9176a212c5db512797762ed44248bb6a1871c4465c4b2594be298c4248a5c96472c7c5918847164937de653821d111d351e2ea96d91bee351a85ecaad21032ccc1108a26a00f10c4a1d4ee9a0a6367e3e885d5014d09fe7d28fe7060642f213ec27d2e423e4213ec27d04fe3ba47a0427d9b3e09f46e648ab8d6622aa507c069141d3cd63e58bdc9e3f3264b4c8c5a9bcf128cb6c4c6598ca32562a18c9498cb2e9429d8ba8930736cc4c18de68a5b14b4632907b04fa3d42780c7b7293d3bbe86182b71d41276e4ed8de69d6b3ad4859849d1bbd3b4e8598fa3051641da75ac4970932378a64ccc99166d3a4633587ad06be3c7c8ce4365996a3cd41b28eb4996b0d8c1bd8ed298cb) (q (ReplayFast.packedGroup 6 0x9fe16e8b60845700b403c867d04fa08ac99d8494845709fc13e802d00f20504a82873304aa19f437686dd23ca08ac41c851b237e120c2ad427f84fa1f9c13f45178c760b8224ac25508971b74222d1e52b490f160a48d788693011cb80432d8a4a20dc243934e85c32ea42988bbe84ff00b4180832f05225a3213ec02d00762f72115d1e51841052e0a7814a81430284b654079855201e20e2c6790f9501e603c852d0e72071458d822b0601071658d830104fa071413f87c325ee260a168cc8923ca4bea148d259251109f67bf8fc7060640a20a0c03b005901e619780790e720504115c1530e65050603c832d0282326422294ae838b14bc399414180f21ce401680a18dd21bac074407984aa0b8413e832f005a1bb4a0e403b8dd60952017c8e3258500b6017803b045600b4815807904f20a946f5872d063641d47368141067a230c460886710de071475380a104a9071618d81c50e690286014902b0282484cb2b848f05a101e6017822b005a00ec03c407d8cde0bfc097834910f20cea03cd02b0e5a1a5457a831b11a241d46f58a6f01424e84513402d80fa00ec7ab822b005e0954174872d063609e4864902b0ce21cd40e28ea7005a0c6c05b869500c600f40ab827701ca10c403c407d807608ac03e802e805b00b46f5407d9eae4324338902b0e5a1a5457a831b1d4e0acc6f58291005b00b403e430980060702115c03b005e0c2413c88b5054a37ac12a822b05ce3a9c3968a050e690c2601d8fed219200bc815872d15ea3a9c1788a35119a22fca638336846f1abc18441bfa2de221a096c6972bf1034643e902520260a846dd40a195ea401c0ae8551197501e62a48cba807700bc3968735092a01e438b803b0aae02840e280d1054a30a2068c4950e6a00eca55817e81431cd401d85572c0604a4396849504f200bc45a8345054a45a4502807b0d4a1ac431f833d118622fc8e188cd0d4e126c47c407b9b763a3c8099021204a1edc62b403b8e5a01e438b8735005e00ec0e288a480771cb403c8717092a1cd40178695007622d41a282a5008e28145108eb304ee006402c812d2a320bda03cc4950e6a00bc3968695037e01e42a896030aae32ec45a8345054a011c8b48a0500f62f7444e8adb0f96532c88187790ba248f43e88277261a006c65381971b2501ee03c8735005e1cb42a88cbb068a2814b018557116a011c24a82a5037e1a5439086bf0cb6193c011818529ea207c2f785f10c4a01eca818c6b014249f482689d8814309dc00d806d033e533c8ba823680f70a943c48239073a318c98e8277091a0f144ec4079837e125439a872d005e01e40e280a117ba223c06882a500f62d52068ca7502fd028639a802f0e5a01e40df81c5092a1a5405082a500f62d544da85168143125447682ae80f3125439a872d005e22d41a282a5140a1b5c01787350e5a0d145028495116a011c15281bf04f21a540c28cbd0d0201e406887e1014203a46a0881f047209dc3128b45089632e4b8296ac889722d466e8b8927a22994a658c050e421a943588d510a9a55fa0dfc4950e6a1cb437c802f06361c3438c88b500460a9428e96030aae45a43698bdd15b61f2c340844b0eca471488190cd126e377c0df8ca68da71cb4017832506360d1445a80470e32008c386869529ea444c4f0451d805e1254396831b116a0a9419386d7005e1254396831b116a0a9438c8023064e061459e805916491256017872d092a1a5438b843104e11256017872d15ea1cd434a8495068a0c6c65d82b304e615445aa801d111e145e4df8b24892b1cd4017872d0d2a125418d8cbb04e615242a88d40892b00bc3968af50e6a1a5445a80470a2e1544b01855702ae45a424a827304e21c84036864f049a14745ee889d15b6216488194ca8a3b22d40c294f529a2081c8e744958a2e580c45a87350aae45a4017872d15ea307c0ab8129008e0bac192912b092a1a040c28c9915e21474369829f12b2227c85681ff16211b4e810849b20491256396870d005e2bd428b8c1f116a011c24a4517916a011c017872d15ea1cd434a86d3056609cc00c801d1a821524390864f01a2145c44e8d511b751b4e017872d15ea1a543698681030a2f743a58063193649f413a474b830a1b5e02c888e8da71cb438c80230e1a011c01784958d2a0934606849517ba41fc3e544958ed6061211ac235092a36ea355c0412a9d0f160db8209039a0f14a79451780f2154c64c8517111d18fe6dd8d510a3b36eca7188648a2f01d457844e9886246ca1d4cbe50b710e6693e8d9e841701040318c9b2d2e028a075d48d0fa1015e93e905304ed00be02b8fab219200bc13c90c70cca40ac1058e6d0d56095475382e905ce0cd469c8d351bd60504014833d18be230c2479677093a229c8b29169217e257c31184e701d5082e02b802f04f226ac455820b0e690cd639a8a7f0e590b462699338845740ac86488e51fd9015e16887ad00ae3ea47bf802f04f20cd40bf8e271f4e3514332822a866b26ac01e82d100ae3ea464f8c9d005e09e439a872d02ae22ac03d83350f96505c059805f283a1a040119681004a047c27484f7181a0784b6d422b918623048e1895b0d4e1a84247822b0c7d0cd67bf8f771d0a0c048c08a3485a3015c7bf8fa913560b441a2817f1c4e3e9c39a872d1f2229fc3db8e85025e) (ReplayFast.packedGroup 6 0x148e36c96608a3b145c3f3807b00d600b437586ed17ba326456d90fd22de24dc06887d11c1e5c4c2e891030a3a4082115c22b02b10b3635e82d30cfa0b3227dc18d09f5147685982931e9d093e19d88bf119a093c14e88fa8a2f01ec035802d0d2a307c392815d00c60acc38b831b2d9619f402086d704961bac5ee42e185c214f42998ba480f701ec12a4445a38221f413fcbaf10922eaa08ac27f1cc501ee08a8c1f04f204a4035802d0dce1b74376807b054a026cb89873302ae0e3422284a38dda1bac5ee8adb21fa5c9c881438d9cc63d3c859838d204101ee016811500f60b74157407b8dda0abc169827902525b2c0ae855922d201ec19e88c3117e470c43388cd0a3a276c127827f0cd2126ca6192131d4909fe85b94851fc9093e7778fe8822b093c1578097022a1c5c6638eb313b109b675082f11fd10456016872500d61a5435b8c1f04fe44e40a08bdd26361f2c0e291c509461f4449b826d2e5a1d043b28bf5252e168c1578607022a4f9a1c6c033278509fe016872500d61a5435b8c1f05d6097c18d8325028221a498d81c5238a1f4449b85a304da0abcb65803d130a2762136c2a527260572127c02d00d61c9415281608297071477d4115833605ca07dc59f0b62518203cd403005d01ae07d80790e2a1c5c08a826d106e00b4392838d27ca01ac61284b9016600449ca82ad049e14b466a8b1b0da6052c514426d80f200b4127852d01f61c5c08a8cd5071a1c54392830104da289458f8b1d0a76408c74f90bb29523e92136c2a9049f03ec03c8717005a045466a838d0e4a4c8438787150d6e32ac9c9827f055a4c6c41b830110d104561c680fb00f21c5438b8115049e5b2c7f88079005a093c296872506420aa4323424f805a01e407d8715071a1c5c39293210cfa093c35b91e51bd1093e01680790e4a0c8407d867d278a15943879321237e0454020838d0e2e18d435b85171482093c180931b04da25644934115871a03ec01680790e4a4c8438a87170d6e146c08a852305565b2c3238de91a2e1b9c8f2464781f601e41c68715145a28bc016872504aa1bb4a4d88aa8a4700b403c872501f61c5c35b93210cfa47941c687151bd200b433e8079022a1c9428d838d01f61c5c35b82ad144a0c0416982cc8a2f0b4c3a5438d81f601e438b802d0a2e23e41c68cab19aa0544296830116350e3647c80fb00f21c5438b88e500be0e3429196ca871b00b433e851711f2010412586ed0dd603ec03c87252642239402f86d705a621a43698c5b0c762ed455a86b723ca1c3c38a8635071a0b8426c80991da64c44a8692b30c8d256639293210dc6204c55a83fd092523e628b80fb00f21c5438b802d0e4a045447c8cd516361b4c12a86ed2941145e07d80790e2e00b43928517055a054404d825519aa0c0409486ed12be22aa28bc0fb00f21c5438b88e50a2e0aacb6580830a4702f42c581268a2f239407d802d00f21c94990870f0d6e19f48f291bf278a159447c809b012e020c04785230a2e55c498d89d901fa4f9c83e83552c5a176a28bc02d00f203ec38a87250dd61bb4169895910d245e428b86d292b301e4016867d0dda0b4c37580fb278a15943929321156a1c3c8df86b723ca1c5438b86350f9621e496f8f3d12b1257e5b695ff16e5256609380bb081d23e6016807911db1c940b148e5805a01e4392815e9157408c74f90bb28e63e92452c5a3246d20de0a896808e970c0452046d3948e408a357c43d13b11466020816289fb44cc58641678e96059a24ad0bb1bc2126c85843218da620dc27e40fb805a01e439280fb0642095437586e70dda2f74779889d15b6125402f851905ba0b4c36b90fd22de1f44a4085d10d5e440c7d182ed1fc912563758725022a326415582dd092a058c447432181f600b403c832906421c6401182550dd61b9c5ee88a5181a43f443c87cb25be101a452c0fb114a01e401682550dda0c84a0e96ca914b00b412a86eb022a0ab464c46af8d5e38f244fcddf21661274858487da24e114c4f591c081f700b403c87250d6e113428c867d04aa0b7437582d30dda2f741808adb238a22746068879262245bc07d91031d3903ee6528af122064d448108e631f4642cc84180fa90f317443b287c8889b113422792688da71b4c70343c58076326203cc02d04aa1b9c1e28079063b0c7443c911f2a0921e635e844490cb4d548a244fd9d1e04c4811431d85221bac4de8021089e13f418e91448da738f409e8e64878b146403c84ff0059038e07186d30789217600c93648a330aa40a0852d1931030628c80c0906f051c0978e9e903f5cfc510451b8a36207c8118cfb1bc1207e0a181471b751b4e0a280e28a3738f467d8d78871b36b471e422b8f3603ac11c87e481d70104075407980f2146c11586d3103e4cec1c6481fa63218140209519071a2c6497584fc8da701e428d8141045600b4369881f02aa1cca40fcef30082207c87e916f126e4baa40fc7cb234a4664358474b844653ba39cc2dd01664b8a36bc0410cfa092ca4690fd0fa1146e0a0822b00f20454156851a8da70c04197889c8d6337dc50f451b9932274c1c642cf8dd60b3a08ac1150a363dfa357d02109b2408a352d23b272519c65778cd08c7f011c16e8afa8a37045428d451d9cd638cc15b8e068a3728646d54495956236ec71e81432045)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x195435c95bf04ed016633e86dd0455015e03c806b005e01a402c82a500ae06fc2ea80e702a2221a073c02d00d600bc02c87cb00d201e40df80e70ba217542d08057054a09e4b6586bd2ec21bb4aea811525d64b1c22d801725d208dc85990771e9e3bb4748837b111e329c1118b86822b00bc035802d2d965d8409481550e6613a41c68ef30945039e15286e90dd620244099761227a5b2c03d91ea80b300bc01682af00b2039c39982350229039e02c82af005e00b431f814a80b3039c15787cb005a0714017806b00b2054c9c987330ece1a549e28ef32e5906fe91e8a48822b0164035802f00d201e402b811482970164157802f00d600b439291b30a36379c91e8a5524d63ad424a4059805a01ac01782af0492039c0e2807904f201a409480e90e664cec2ab8559290201640df814b0dee174432a923d04ed09261699760829707140df86f70caa052c11bd10315b506fe0e282390fca128a074c8ed0059039e3e582af00d600bc034807900ae00b437486d90d4a0b3c074880910261a54a48859b01ce045607182f71429039e3998ce30026154466f84d12ddd01e6017806b005a0c64193832304c201e408a82a52d9600f405981bf0e664e5427c8bdd2a0a039c373871a837f5a640df8733272a1e6427c8ef317c6039a08ac02f00d60c8c08a82af005a19f40a08bdd2a0a2ad208ac2af00f200bc0358327005a1ccc08a8235808e1ce208ac02d00d60984074802f064e0c8cb4c807901c6223a074c523002e0b3a03cc06b005e0c6403d810d00460c8c01680790e3619f4157407980d600bc18c807b00f209f203dc151054a5b2a03cc06b005e0c8c1939699021a008c0848129063209e401682af0f961ccc2ab855902a645a402c84a3234a46644ec4059822a4082017c14100b201e4035807b29ca00bc2188bdc805f01ac02c807900f60acc34b94e5005e0e6203dc14100b201e4035807b01d22f7421882a52cde1a5cad240e980f6016403582a5028201e401780e9046e5b2c44e879b037d03a6016806b005e01e402c814100f61f9c0318057038a1af416891c525de21743e891450ba256943768ca5113a2bc456d84531d3a42dc17f902080f7016403582a5028201e4017802d198e1c9403d89272d1a2f7419087151d66335410b809d18ca408c7f382f11d3d01ee016872500d6016403c82a5198e05040178a75064210c4447405980f603a402c814100f200b411a8b5519aa32ac11b829515a108d60178141124e01ee074802d005e01e40a08059223e08d45aa8cd5046e01ec591423593ca290c11b82cd052903a60a0802f005a08d4035807900b22b34017927d04be3acc10b4059828201e4017802d04923354127823701d2016452240e9805a0924127814104da4c6435c873309f203a4157426d80f200b41248cd5049e08dc0a0889c849f00b40a0802f049e08d63928235124d093e0358695005a1adc1248725089a4c6ca984249828200bc5aa89270492447c5aa8141049d092612a814116aa00bc493825f0f3600b4392844d00d61a5435b8be310f20abc0168141005e1bb422680791482249c169931105a20924a6592bd14a9097e0168725089a01ac34a86b7028201e46a3825515e200b437690fd17c62b6c43c91032bc2227a124c26d204901e603c814126aa2f72115c7e926c103a633e82dd0ded01e6035807901d208ac031825e845701ac017807901d208ac12486b085a307148e2916e845708ac03196990f360c5c07596cb126e497a124c06b005e01e407480630492497c12fd27d20a609d2124c02d00d600bc03c80e9049208ac3f396cb0d7a0714b3091c51dd10926020923b2b1508ae031831b18da49f492f8c9b2d9503a603c8059005e0344513407b96aa32ac14a4079805e01ac0168079054a01ec3f38733045613e40df90fd01d106fe49b81be845700b4035802f00f201ec3f381c5054a5b2c35e8317238a24dc7ed407b8f960a9412f872506361134b9796cb126e45bc411407980d60984017802d00f21ccc11584f904920164016802f00f6093a124c7e729ce3bec302867b01f60922127c02f111d08ae016806b005e098403c807b16aa08acb4c888e84572d54016806b005e098403c807b0fce0c5cb65867d1df6223a03dc7330fce1b8c37486d918de093c922859f0baa5784124407980d60984017802d0e4a1c5c18d8325089a08d444786b70dc601e2017c02d00f608ac655802f05a2335411b873302ae0a5458d42d1a6aa00bc016807b045632ac3998157052a0f12017c02d00f601ac34a8725005e0acc0b0424f91c62072017c2eb005e0504434402f80d61c5c016807b045632ac0178c99052a018c6369667041f49f44ec402f80d60c9401686950d6e307c3719245005e168c2ec85f7041d092e03195a88457145c3f3807b00d600b411587330aae1474148824b049e5b2c2188ab2849f19f459086f70d7256fa125c5170a3a00b43f386e7089508ae28b87e700f601ac016851d0522570c115824f156a0c5cb65824b0022010413a93670caa1bda127c64d0cfa09d4b65801910c908ae28b806b005a1b9c3f3851d0dba479441c91bf0e6615641358605156a0c5c30480c32d960a44175807b025208ac16880d11c1e01048f9958b049e2b140c48ecc8a3b147412a4647805a19f4a17824b0082034464489491931) (q (ReplayFast.packedGroup 6 0x2a3c2ac887f152234fc4148a8722121be4084952506621cbc2d982bd0596571c37b487fa5ea3b0c230808501221d9443f934892b32a746d08a8d0f2e185496b892991f22a1a492c0df043e2a2248bc847178924062e289928c8f154432385b30362324a323c10b22e247ea2b6c74728ad148e3cb842b2dc9037e10f80de8a3b211c5d040df81be210c12a851d122a2a644258a9b0dd62aa442e876b278a1cb228ec0df04aa3b24b548ca681bf087c12c851d083e037c54c851d1f1a2a3412a95b5150e51dc54e856d198914764dd82550a3a10f415c924b0b16068c12180db0e460ba228eca9b153a148c06f8a990f221f5c2e289bb04aa185447c8eaf150e2a3421592a51336269429789430a3a494c5478a930a662a442308f4a8a47037c6628a9911f23abc5438a8d0a4610ac0f78d8c81bf252412c8dfd151a26ec47c8a8701be4e1c54e89010ef2191a06fc8f9150e2a6c6fe8a8d1376095415c8615152a16ec9c38a9d0f2e1f5c21592a313362694297894324a614745498a8f0a6617542748a91223a1bb48d180df0c1a3d2ca19891705ce1b0c08184ab238a00942b3907c922b2a644248a9c921f4b3c4da456d9376079430a82590ada24065488d3f168e2a4a2b6c42b0f22171415c86270dd207ec9918a930e8e1c0c96b882f151e267c4d086a9129e15b44908451275229ea47dcb7708562e7a47cd26504b123b6566872c91cb07c471447b59cc21ed4740461785721c8cae68c0c869b185c1a642f78a620bda140c281158d129e14394a88523213c148444f889e129a3a5ca010e95217e15c885e889b113499248ad889a4fe212fc53104bd03a61ed80e882cf04a40b3437586ea32d2455c2b902ed1fb633294c289971fb4265489f8bae4ffa444c2b92b3d220615c959290ff1754933487d8632283a43cc79910f121ae1528c9a90d3054477048678b062d92432c2b9232d217615c93748fbf0ae465843a585720e921d0c2b907410e7e15c839e884b0ae421247458fbe1d12411c2b920051c7e15c94ea8dc31eec38f441d8caa1b82006c41d001920764db8196902706dc8804809aece4c7a3f3c5a7256d1f0e4298b628d8f193c36344a7894e4afa3a5c4a7275d1ce60d792cc8e3700fc5f446e390a62fba36cc79d1a950c4e21583128d77166435d451f8b56147a36bc2b91a451b4e179886a82373df487a410f8236008c0874017802e40aa35ec843002d1ae629e8a548d632f144248bc08d4b06aca2e46478ba215840f286370c463f0c95b87ce8c7f1bb4a19860d0aae22022f4c1af1bf501eeb1a802480d71f5c42392251b42109c03d82350442267c574806b15c916865d585371781148e539898115322a1c5648a8c89d3036c274451da8be14f45498a910216183203dc07b14bd146e34a87328a2f0ca439744e98ab25d8a251c5f7240d12569f9931288cb16eca6e445bac7e1b92225c5610ba24112220c77926810f9e2e783e685470f64918869d00ea262445682a287cf026c86891292a85071e0e391c70c7909660b3825914290f162ab974e87330854588438d8a8615045d14349a5ba058a195c5cb16190c863c992fe863b19349d2426d9c8e09b482142f788a616f423d891484bf114c30b825e85a7063c4f442d1a4163eba167c9251252243c44484e10bd207d2166c79714a109f60ba8f09075909b626e903284c315a40bc91d084bf11ec51c424f8f3e555211ad2a526262e720ebc47903ad08ae1958024841f4fa4a0d420b957e002c9ea41c5a41e43e20dfcda115b9052e23c850e8287050cb608f328287052409c81451ae5050603b887e822b04540a281491aed04b66ed8149203904566dc813f1c7501ae6f7806a81d74f3c5ef40e98f264972073c4651201038e1ad841081a704f40a38d728143050c701407b94c2296c3eb92a51b2a01aa03cccc515c901ae30c95bc80b333645ba405796122c4c3818afc805f1acc368402d82c6288200bc06b005e00b402b8af5002e016461580790e6605543e196cb01c6283c93e854d014d01e68a686970c9a01a46158af50082321c075958b02ca1bac5ee8c470e6605541054059802e01ac017805700d200b418c832300b25b2ca4e803d016605445fb8ee12a2e175c03c939517ba570c9b885b52b5101e60a88ee124fa054477090532bf10166035802f00ae005c191802d00b201e4ae1812d26e101e633e8c870dba01040348bdd1de652348c7405980ae00b400b867d0dd6321a00bc06b005e015c57a8017229a1a5c32c864d185601641f380d1041e4bea02cc14100ae034464c4017805a00bc0358323002e015c6558af502820a5478f4017805e0164035805715ea110418c96cb04d2005c191805700d600bc57a8078802f00b403d8017059e034a03dc057005a1bac92192d9285d0166017806b0646015c57a805900f3034478f4059805e01ac18c96cb00ae00b433e95f90cb20c8c38d8057005a1bac323405780d600bc016807900ae016415280e32d9601ec41b80a117ba503ca0e405980b20aba071d7610dd61b9c5ee84e90639016602b807900d600bc034802d00b2011c07183490e724f949f18bdc81c702cc03481530e6646cc0718bdd2d4e1c5409340e385ba1ba4a27405980ae050402c80e3124d01660a0806b005a19f402b8079005e01a45ee950501d21ccc2ab80590dee) (ReplayFast.packedGroup 6 0xb4c04c84df19e601ea26fc559260d12563138555279644946a342cd846a037c30a8495168a2f9426f8a552e7e2964520812125ae482c16644df80f608d424a817501be18542b6973f0a46137c9548cf316da2ec4b7e8b9489bf33cc2a244958046037c30a82d314b629645258a5502fa517c49e86a927321d1cb9f8a4128c60b3496b42d38bb206acba695cf244a4e441c581cf07d60ff400a8151048d08d603d87ef01be06ac15c82351f1a4ed416990d7121e297c4f68a51092a295426f818f28424a8226fc4810bae4ed40d5854d13e6508425e93f5258912563c885c501be435c5458a41085626c44d981e50fde18540fd8a5713fe14f422987490ea6466c9ce85dd127a1c0437e890d1296137c4b086ce85a7037c9da807b1f1a08d40d58023092a175c9268a5f14a229642888a4105a600c2288c7910b8a10ac3818d3f105e295c4d0936d129e1d1c49096cf144d125601180df276a3e340f286150db6113c24a8791031e158c52c8a5525ae290224ac0df276a3e3430a844f0f2212542a2851125ae517c5b6893b2b9e130c48891de8a23008c288454596d62e945d18d3f1725125630a8f8d089e1e443f180df0c4e12542a292d728be29045b4893f129e4c749188b1a8a8b008c9da8511835629648b895de892b1e4401193b503ca29545b58ba51726573c1c5842b0e064c740778545105e57c459584c11342094c8f191c92cd5113e5ce8bc117565bf45ba423580f6037c48089b510bd01ee110806b81be01ac03d89f703eb4d34531407b81be5cfc03581f510aa2f7406f890f046a4d3452f8a61148217142278a5900f6292c4c98da114a101ee52080df0ba615840d586370572064caee8a2700f62944acc82531f5607bc762407b8ba615840d5920b086a333c03d444f8fae037c31b87031052295cbaa844e846b243c06f806b03ea2f7430a81e5269a297c5308a4114aa17143c887d725ae29640d98a570a7a4fcc4cd407ba29a4a0a035c0df2e7e07d45ee80df0356243c0358bd714c62f340f291711b4259f45d08321171a4ed48f9807a80d7037c288806b01be148c11a924d14c108d606f8235133e1aa46f784948a47368449444958fae125406f451181be1444035d0d714c2037c86b8a5f14b6037c035922503de109c6c645118c2a14445ea8b77175a5bec5e1451181be1f5c11a89a50a22250c5d3845b28b508d69128da1084e08d2288c99f134a1aa46f78943233647742d04495a3ba21da212d0d714c50f2649b8d110f9507d60fa975b079212545c581f517b2105435e842527b6037c30a974d0ada573c91290d72e7e4d346868c99174203bc21390c5113a554456d83d104a605f43ad853309864e642c6891f0a2223642ca8593077107d61e4884725a20f24423849517164f6c06f974d0ada573c86b973f269a326447d8b9f01de431444e863b2aa205f42dd87030f2e094c1e880df0c2a236c1d9964d0b2a145448991e10b1a221435489a306da15bc291845104aa17ac7a581f51be608da1e4c22101be5cfc1e446dbae7e037a1e4c49501be17640d58615121e1b6c5ec8a63171a2de4ba6856d2b9e489486b934d16720f245d080ef084e2f145e683d104a605f44dc875b0bce1634a368baf124b02649ac46db921e125406f85d90356185436d892503ca435c5258a611482296c20a81b314ae2564528879708564a8c4cf89a51bde250c99a86c904aa132c4af930114a9257e29e945a92b317640d5863724161e7c21a93c1022e04441e7802508960644b6f492581be16ec86b8a4b26ba298236dc90f092a249406f85d9035618dc30a92251b42109c4948561269a29845208a5914a21f5cb55879714ae4b5c52a82cb0db524a65b88b990dca34fc5de492581be48946d0892514c22ddc5e18b9f2e9a34fc4478bb8924b037c9128da10b764d745258b6717062df4ba68d3f1702223e6868254892b088424a470b8bb24df404a8089004a044426692c4892b037c4808615111e29845318dfd14a212544da870b2686296a385c9a51286267c35493b50bb206ac2dd919b0a5e46149508175031e3adc9cc856f0e161d1c22884b50b622afa480c5d9259e485a47ccd5f2de521fe189921d0a4521de9268a5e889f175c3a585530c461184761844f0a06582c76d93f68def1bdc52d46db8aa6188c2308ec3089e1d9436d47118f3e5562385d1b123a51bde525832114a11ba65c18321172d18e66ab82e88adb06ac8b886370e724eac43b450f8022006c40e43c98c6e30ac765959885971e7493a40df81be096213ec7110e1632e206fc27d01be210c2c540df843e09f44b8827d087a24946d08a8d05962a641908a950f2617144dd80df038a1854549918b153610543a89671079214cc92586c9152211b406e962e85974e1c13ec21f059615b448a8b53152a16ec06f8a8904fa2a7442186150c7623e43238a8715261c0c9958a9109865bcc54785590f9617543a3876f0ae2247c488850f08f24de22b6c21f0c8e0b2c54e80df151236845468a9312521e5c30a8703085634fc96b882f1522267c4d086a9129e18e454c85c506422b0c2b68a948c731ba43f1885316a609f431c91d515290b2e978821f059516ce084843906610b2e4928da1153a2a3454d890115320b2c3238a928597249454d8a9d0fae26e454a8da1151a26ec31b85d112b2))) (q (ReplayFast.packedGroup 6 0xff4173412f8dbe04bc09e8e588dbf3a640a38e048db700540bb46b18c4a06bcaa4463b8caa333c26845f7959e2bb42178aa48bd715bc19845e38fae20a22eec5610c460374b084239857208e487683e722cd16862a88719021a1cc416f815e8b3314c495887030b2e4b922cac01f0aa20404a0d459383564b3c451401d803a143a2c8c6232e2d16363b28dae8aff06cc4fe456f821a48821bac1db2c890d86768837506ee0d8475845478c4e148a078ca1301e203d455345438c4a1b7a291c7e128090d1e2e983468a2b50549f882e88a23414c13844df885614d20bdc75b02f6412a25bc6572cdd125636c966e89231d3c8cf408b811655d21add12f23760094205835b124511f6043973088e318840be875b2e450e861d2816f074111962a1945a88b71f2c144908113f90b2e2ea82ca889f00c43e54445882622aa1a3c031068d109630087e10d2641f2151c3330545071e30985c7038d107e30d8904878f1af486343b38c0e17dc28182dd0a010d4e0b8835c867f368410b43158b7e178a169c4f319910b36023824c84df09c4137865700360d7213fc4291ab9091635e8176846b24642159381262507d620a81768367539463d402180420064009956a832b065453b8aa0832b29f46138ab6822f1c9c65d948729a5039e3b68352801b0d2c1e3800d003a4212006c865058a0b0c1a5847d001a0e7c1d08195031a1e048ca400d90ca0b0c3ef8243048a2a0400640df81fe035415f952e80f716ec423935c80b3063c02c81cc80d70ae46174059808200fc1d24031a9a242040e640238902482425b4015844200c400a80df022e008c0734031844201ec421801501be00c421287151fd500c606f922f01be005401881b300b201ec4218bcd00d62e3453186b11e0e573c48f80ef12224cac5dd929b0cbe11e444f8bae836748bc5eb407b802a037c03d8221022f06ac8ec842480f7088401180df00f60054073c1ab23b207d203dc0df245e01ec018801517ae2f345c683211b422e8203dc22100b3005402c80df083e06ac4fb8a6303ca4ed48b896830ac5016606f81ab23b201ea018c221006101463bb83a48063005406f805103ca00c4a348f090b3248cc026818b0ac6298a028c0df002a00c491989f714c610945e695cf2dc22e340be805100b22eba028c0ef178a214c088917b177500c606f81ab23b201aa00ac0df104a00c402880150442210c35d8b2529464d3200ac22100290146412807a802b00c441280df0356014408b80df0356549406f8825062a00c4028805914b62524525817d136a039c26985d7108606ac52085450e8e1dbc0d98a591b2e1c2c00a8584836716ec9cd891f122214cc38192ab2541039e018882501be06ac0738117a3ee2c92073c3150062210c41280df00b2503452b405983ca18dcb9f8099248246ac26f85a50929014606f88250062212430a805109a6039c592827f17921114ae7973f21ae14f407780590d624ee4b7993dd1225039e028846501be00c418a8843035618dc30a85d91292039c4da8a5514b6292c229817d0ade247c9508da12a4a2444077865f14b2045c12a84212da61bac379827d0be2132c3b788e327f6471424840e7904a0b32028c465062a037c41280310fc6212442186150dca0144592827f176e573cb9f90d70b225d1407780590d621d1c5c4853708f605f489b851480a3209402882cd14ad014618a8235006308840d9856101be039c2eb81ab0c6e185418a87e30b32160c312857f00620bac02884d3067e11a45a98a5f0b8a0b4c52c95610a9a46b487b8a272b322944af782531c4a3e5426d82550dd63e62169cd3f2ae614cc381945514a101463a5833f14ad00c631280510b0616642eb803105a649345a9818b2782290452f91b522221e44af7874714b214cc511433f8c4a014404c9277101100c60f281ab0ac600c452042d38b324d345208a570de236da0d9c22105a5039e110882501be06ac19f890f00f6039c95080df03ca06cc31285d303565524a5c433f862a1f8c01181e5104a037c31b861501ce2d4c5ff934d14be130452a8a590f22517c96b893b148224448ef8db6862b209403542d3904a039a166c0df120201ec07390d700460b4c0ba9225084e573c077973f0ada5d340f2823508e20b343728b99177a2e9c22d8b71170a2cc432f87970e06236c1e8825312360ecc45e833f0fb20c541588c58859b037c91284272e9a15b4b9f95cf185603bc86b88430c2a0b3422785110e06148c2c696f30a6e11ec59685470a291636227884317462cac31d93b90a8f0f44129858d0e8e151637982548a472dfcb798b808a232e0c5d28bb1165e114c1e882531f25113e5b78b6b22f62db2166cb9717262da4b8d8b94846b210c088d6f704a9039e06f823501ce0b3486b8110859b297c6d086f68223037c92680df0c2a573c9128da12e7e03bc2138523089e1ba42ef8b7f06422e4a073c23500f6037c0f287e3059a435c4878a5b14961444073854d25a9039e24086270a8e445c3de81170222159c012809501cd14460be80df21ae1f8c0f28a552552295c31387bd10a64dbc2c8953b18d10b3603d823501be0b34288973f14b2296c52087030a8a295c2998d3f2d425d04528454594b229043818a5b149605f43f1871114a21e5c215882f133e214c8fa4511859a008c03d80df046a) (q (ReplayFast.packedGroup 6 0x1e7440685ff152a08ec9358a448d7f03f408186c10d7e2c8a4d4cae515ce2b7c5678ae313522bb2248cae915d612445764b2783124c72592c39d25be4a52591c637277a0094507804f0a052c8635e8d34873719a424b868907352c7e4218bdd27625a3258ecb070af22ed258cc215160d25c650f880997a200541cc45dd8c4651942a884c527a6519c319898512e217749c5443f887e03aa12ac80904a9145628a82548b2b165412a45438a86095252aca5504a92c5667c82548a8f151c12a40df81be09522d0c5a104a908e611c825495f7547c12a435b86b6095257cd00f04a90ece1d9825494a3294412a480d901a095231cc63904a90b4e16982548043008412a4a4994920952006c00d04a913a627482548c7f18fc12a46178c2e09521e2c3c504a90f9e1f38254841f083c12a422b84560952265c4cb04a918363068254947328e412a4aefa8660952569ccf704a92b46a358254959b4d1c12a488991120952565cd6704a928be517825495935c2412a4ac7a65e095255ed60104a92ade9bf82548847108c12a4a29945209523d2c7a504a92ad66b282548dc31b8412a488191020952559d1af04a9047608e82549433286412a4ab19a5e0952554d1a304a92a9e67a825495433cbc12a4a9f9a86095236bc6d704a92a7668382549537548c12a4a99ab4e09524f8c9f104a92a567a5825495275a7412a4a91a78e0952547d55f04a92a36b248254951343b412a4a87a8020952540caf904a911ae23582548f771eec12a4a7fa76e095253ed5cb04a929dead6825494eb550c12a49b7936e0952537d4db04a929a69d3825485b70b6c12a42dd85ba095211dc23b04a9090e121825485bf0b7c12a42d985b2095216bc2d704a90386070825485ab0b5412a42c185820952162c2c504a90afe15f8254858f0b1c12a40d981b2095236ec6dd04a91bb6376825485cb0b9412a423d847a0952373c6e704a90af615e825481ab035412a40db81b60952531c1b72bd1148e291825494bf06ac80281d108fa062408781e383c60092432ca010f9d1bce4328f0f1e360d9c78840b5816a5b1a101c6f30405177637985dc8b2b1bcc2ca45438de6150a291c6f30a45295637993828a8f1bcc2a3435b8de60d6a089c6f302251096379842494a31bccb4d4a4b8de65082385c6f30e15292637996bc84fb1bcc13e46a58de61a92075c6f301d5083e379820e84571bcc115432d8de60cb2148c6f30521291e3799426948b1bcc83e4a438de63bea520c6f3231d28e6379947494671bcca2543738de60dca518c6f321ed28be379941a883b1bcc20e4a2d8de64d22211c6f308450e2e379838a94531bccaa047a58de61e92513c6f323191b8637986e0944b1bcc8f74a198de643f23f3c6f30fcd284e3799302941f1bcc6774a0b8de632e2249c6f309251b8e37986e294031bcc8e247c38de61f0a4fbc6f3156927ce379972e903b1bcc40e49f18de62f8a4f6c6f327cd27a6379972c93cf1bcc9ab49e58de64c9a4f0c6f32bb1276e37992a693a71bccb6445cd8de617324e2c6f32c9526fe3799202937b1bcc9c641a18de606824ddc6f3255d127e379849e93731bcc8f449b78de654fa4dac6f3150126ce37991ba93631bcc92547e18de61f824d5c6f32339266e37991f291c71bcc47149938de64832478c6f311e1262637991e4930b1bcc89749838de626124c0c6f3226119863798660804b1bcc01249718de6155c31185612bad124630c849092b306a448e492983520752491c1a907d11bd637a825492430f441ef8b9c923732cc1e883dd15190b0e1618254921f1bcc2d785a900ce46ec89d8024920b217c6d0904e84b30964a7746798cf248fa47dd4930aff09e42bf48dbabf62cd246cc147290922f655683d115b922ae798901f06c64042451c6db1559227e44f8c791a3a0dc4673489f913e2d04646489f86c60df467e48859a4232441b18d0090ef3da41be90e690cf219c72f83711c91219e1b1837d1ca1215e66b8b4d18951f3642b87cd033521964328fe106c63f5a432c37d06e23f4242fd3cf07d64a52404c6f329222f8a314c57b0c511f7e687837b18b91ef66408c830c151e0679c8f6706ce3d123b6c7d918b11d4e254848c8e972b2c12a4365946650e475f436186c20d923a4cabd04a9137e3cb84de8e2317d49ec47018de64d8a37ecb87002a5682287c081039a1bcc00c850e8def56d412a46f393e2271400a8c4c8de3170ca1146eb9b6a0bcc6f846e985ae4a3a2b7c56f02b11b7e29e92728ac7184caa942038ac6080c92546b1895612cc2db465985162a7a210cb8707be2cca1c7d02d15d10b8e17181af0ba6160c3128561071e13bc1328347076a108458a438f85c606bc174c7a905cf0f3c1f583cc85c706bc2e9856105c6219c1c787a904d209943df8b1485c71894375910d0dd61ea432c86570c9a1ac40d7858305c60f341328f2f2782475a171c2e30bf6196432a864d0d620b9c1dd802126a50b9e3d481af079e0b8c37586370b060ff479782ad012e2882171c6b10ac2174c0d787a90b6e122c375865905ce0ba417180b727820092173c5610ba606bc3d485b7091613bc32c85830c4a0d1c156809705ce1b7c0c5969b0fc611a236fc1af0ac2174c3d485b7091657a432c86b10c4a44549e0969a85cf174c0d7856109de1ea41e6875d0dd6) (ReplayFast.packedGroup 6 0x2efa09ecb0d108e2c4a09bc13d026235d2095c13702550286704814d014112364ec864510460b7c15c86bf16b228840d786ed0076058c0af93c92306020404689e521ea501c328848d0e7a174c89f85ef0b6d1afe35f802d05b60734a7286e593fa524a35fc2df2c862882322c2db1392177a2f5c72914ee057c07e89ec8b6701a49fd43878bbe0ae41c38cfe8a173cc4824837120210f962859482870f323c1b88d7086ff2ae452b82991e41076639e940683771b945e3402d8dda00b20d0c363213505c684b836320cd00b615c802d034216cc394803b0dce462450c8741181a27c491f81d905b6177c1f58a8f0d7e1a64879835d02e225e43ef8c82834300b40ec82db0bbe0ae40d087290e460dfc0dd90f307d61afa0ddc1bb05aa06843918b7b0bbe0b6c0ec872906fe00fc15c802d02de009437386dd00761d0c48b86671a4e21521bfc3871d763d9c1bf8f44870f0e1c77b837d1dc90e1e1bd8387213106862ef82db03b200ec15c802d03421b7437383e517ba191439281bb167e00fc0b787f505aa0fac2f58a208d2f20e45ee464590ee426a2d9c6e7007648fc3a0918909a3174412a41bb805a1b9c01d87f505b60ae415781bb0e521c8c2688855143225c4411923f0e821f1c15c89f1005a0fac54786bf2b2a060c13590f306ba12f40b891150bde56a2268c7230dce1b7448b41bb8dce1b740dd83e58e2e245a0ddc2db055e00ec15c802d03422f7461c87f529250686373803b14321f443e585d1247d00b60d0802d0e520b6c2ef81bb0f050c8e4c488390fca2d6a0ddc02d0e4a1b9c36e803b0fea245c0dd41a1805a1ca439286e70dba00ec16d85df0342245c52c88ab17ba0ad650c893683772f7450c89d917ba1ca449b41a18fea288401681a10e4a1b9c36e803b122e1ca43fa82eb05aa0b6c16f81290ab2493c4ec82b502aa0f940dd8d630672326446188bf229e23341198ff5128a39ca0ddc2b5020a03fc15c86e70dba245c01d82db064606ec93e86bf035e36bc519865087cb276416d8b48837706ec13a42b58dce1b7448b803b05aa0b6c16f8a81065e056404b8a710377177c15c865720a61e1448941a185721c9437386dd0076245c39487f505d60b5416d81a1007e2decb348a2102aa2a0419781bb13b2025c0e58a712b52414c5ee8c9083431b9c5108559249e00ec394872505aa0b6c16f81290ab20684a71820f928a0ad435a8e1e8343366478e8f171e26126c578402d87ca16cc16f82db03b21fd401d86290dce1b7415c85df005a00fc4ec8a21041e057c00f81e7031604349c784d10cae1cfc3de81a119e20d8c687402d8fea0b7c01645b385b6076476c85de87cb177c16d81d905d60b5416f86970b663d9c70d8f151e523d8c057814528f60ce47b288c3117e1c8c8e188cd275a0aec32283e48d2f177c16d81d90f020b6c0ec8f030e3a1b9c01d869713e209e44c28daf265a29c45ee8855186d1a5e38e803b0fea1c4c34b873310aa25c669389d88e3b1b9c36e91bd13121c722d9ca9d12e216cc81c4a9d9cee0dc472649718066051419c88c3229e43c49e6897094b31fd44ec46b99fe652fc7fe436586ca3cfc35c907294af0a7c55c4a3da4ca09624b8c67521bd1fd693181090fe9244e5ee86c48d730e1c76e45b386e2402a0ecc5b31226076468285410d71076648981d90b661b9c36e852f12e228f45738917088928f62a0853314b2444451049138b661bb45da8a57071a14ec5d8911104362c1a2d9c5b303b214bc15c841300761b7437389710e6628f44288912947b245c42a497190861cca2d9c2d503b216cc29782df12e214ccab689738f922b8a4b8c6ed0af1245e4c48a3c9007005458c41d98e321c5c376803b0d6e0b5436482b908261c4c37389f10e4626140ec8803122705dc57348038572104c401853315c21b6c2bc48038572104c57186db0f93085458441d997ba287c56d8a0110f20b8465285d50aba1f243a3874112e20764299891683b3187c2098bbf17a61f5c40189910c5a07640ed841108722c32406cb03154a0c84587438f80fe0e3a2bcc579160d1fd6b9f82588fcf1c5c19847c190a648f21d4c3a904ed153e0c58024804702642ec854f0045177e15c85df170d1b064b9860523951afe16a87c113e118fe30c88ae84bf2d4412f89130fea47c22efc2b90c7e177c00a8ad88c7f07dc31f46b18986441c36488f88c7f0ae4ad045df85722c02095cb3b1c1204ac72043d394e62b641e98adc8a3331642068435209d0e2e2ec838a88d7276c10340e381c618321a8ca0112f1038e37680e30c462a548b2846b01fa040c54a804f004a038c31191650d06115c31385f523260ae4592834506a2146421e806a8a33155c42a873486b71b0c3904351957e2aa43618a0081c718dc071835b0ace07840d886ed101a2a5430291930d060ae403593b506a210f431f839d15de208454e86b10fce21521adc5570206283c07e85190049038e37685570e5e08fc2ab86ed01fa040c40685ff0476009407187350d261c3c3488a45279e210c54a86ed101a1814360810b01de109c235885522ca15cc41084130db62b9c5748adf15c6177c57640e38dda155c4068607047a08ec30287350aae1afc330810902161c8407e8103004a20d41ad83ab01c51b06376810b021203f42ab87350e5e214435f87210d26)))) (q (q (ReplayFast.packedGroup 6 0x1a1cb0e926d044e0abc139417184f60b2c37682d505be177c0058303032a0684394872306121eb43e38171046604a41e1836306e21a9451043c38f5a1bb4005866b005a0b7c15c83c307ca1a1c34c86a1146e12d44aa80a71132520c6bd43e593e209cc3b2926c87871bb4005802d05aa0f0cb57827087871eb43438699146e12d46728b1b0dd636f21b8c5df05be0b5416586ed00160c0c0d08723061209ec39487ad02e208cc09487c710a20654411802d05b60abc1b181c906e209942778637088d0dc616d82b903b200b4b37925114410d8e16d82af007e1bb400582b9260a12d42418494846708cc1b1908f1cae3f74a429016846740248308e4b290a3f4a0b8c66b0466228449c86a70d42125c344817086130684391819505720b2c411803b005a0b6c87a88550c6a0ebc112c2af2bc659b20d0c19506060ae40ec82cb0dda002c13d866b044a1b9c01d82d505be06841b88897114224e41f2940716b61cdc184883917ba3f3c81990470d6a11249af4309857200ec33582df0dda002c1b888a112720f9432885750ad21b9c3928309283e1a9c81987b7202d0c2624783c317ba40cc24b903a8343065418182cb0dda002c13d866b00760b5416f82b909a2068434390f50d2a1eb4350895312aa233444c948321e238d41848e7083430ae40ec89f103421d94246c2cb0572085e49b819a83430ae44f8873f09a2065418181d905961bb4005882304f619ac37386dd007600b416a82db05be177c32885750c8a12341d786490e4a06845ee83c30972026c04e966d25e6085a324c69721b9191637c883917ba3fd473980af290623fc0e044d186060ae40ec827b0cd60894373803b05aa177c2248233114224e426886f90d1245043d6940716b61cdc41c895117ba1ad47ec83631fc5134618181950572076416586ed00161b9c01d82df0bbe19243d68b5b0ca215a42ba941f09a2123c3224649860608cc4508939032a0ae40ec82cb0dda002c13d866b0dce00ec16f85df0d421a9c343848f13e21cfc1f286510aea1344322c72507862f740d044d18bbe20e45ee907106c6429a246c6350c662f743908d6e87cb0ae40ec848c875f0be4139419586060ae40ec82cb0dda002c13d866b05aa0b7c1d781950f5a1a841f291410d16089c246c93709a1089e39487231f7238bc2468fb2832b191415c803b280e1cdc16d827b05520c0c62d86510dce2d6c0ec82cb0dda002c335802d05aa0b7c2ef88ab03421c948c38649032a246c7cf90911fc6429c22482330d6a089a0cac2db05520f340db81948c93316c58d8c490c92555422346498572104c36d85932285191616d82a900760c0c16a885517ce524a2f5c4971ba50ebe335895312aa218444c8233290643c41b88e2b1c6a000434583ae89a31eb415c86a10d0e12564f8876503350f9635086a70d121a2c7c38f810e4a125c7c143718466520c71f430385720b2c411827b005a0b6c4fe8279076a523c17c825484f70b2c01682db057209ec181827906e2208c1da82f904aa2ae46ea837d851e370212ac6ed00161b9c36e803b007e0acc32b90f50d324e3ca46835104aa511c39484b486e3177c1be8fef06e24142181c5df07ca0df41818371213d0c0e1f282cb0dce1bb401d82d505be41b4727900d1faa19d401980af21e2225c46681c120d61c8c392849320de0c0c5ee924f14323af21bec36306fa41b21f2c2cb0dda0b5416f85df00160f941b18e4f20be40347ea8303015e08cc3928897143641aa1f2d01b2116396c7ef8233015e123444b9093119a1c940e0909c86074194727905f091a40320ecc03b1432076217cc03b00da018c15782f909de411439e89f085f3006c00885750ca206762ec819c83430be40d0906885f30be41b18e53091a418a17cd091091a398213dc5df04f640341b1901a84f7177c13d8f8f06c63e5a13dc2f905961b9c37682d50bbe09ec1818147091a12541768339118622fc8a788cd07c912567ea83710d7112360a380330cee4a72181c27b05aa0b7c71b82ed09290be616a82df0606390c17c8e2c860700ec01682d50d92123481a8f851f961c9481e80af207e0c0c34686b513ae227445c88250c91123616a848d05f309ec17c8495805a0b6c1548b1a891b1b9c01d802d05aa3edc7bc87250e5202bc7de8fbf05e61ad40e0968d113a22e4521882511e61a1c38242f985da0be47fb87251ff5121e24b848685971afc16588512dda1232243c669268910461768b1a836727f40d981b70f7d0e2e00c806f14890b2e32282b900760b2c9c7873f0d7e286424686ed005a0b5416d81e5082210d41c585df22de1e0c11b8b5f143e32940be8ee31d720d8c76b438b90460ae420988430f8e1b6c24a857f15590b2e35f848d252a18dc32288230dce1bb436e802d05b60ae42ef84130eca17444f884d103560e2c1a884ef0596289c34984870552156c39988430db6450c5a744d185b61afc2e8802d0c8a208c246871d09a215fc2ef87291db24a5437682d505b60b7c12c86470bd65282268c6450d7e1d9426847439a7e2b8a2f1caed15d62b8457385e315c514765cf851d17351c760db84352d711afe246803b05aa0b6c2ef8be717ba21543c1448d8c8a1b9c01d82db0bbe0ae424687290d7e501c5ad873d230e32b235fc48d14321ca449b89d8827b04f458845ef8aa2) (q (ReplayFast.packedGroup 6 0xcc2ec82b913aa460c01896b700c600fc2bd83950eea0094112822704d2083a113c0630e8200cc016827318a61982112c60b09de133c33041a1a09e59d4b6e403393b254642ec847d0572288498e970b012e4c5c6d28b49034216d40d48aef00660b6411d89370ade28a451c86291086243c3ea81d983b22b3c5768ae30bee2b7c40c8ae083b3111418882150af225cc5818d3f16250686b67809d03520fa49ea411b8e362472019c5d90572214c5a987c329220ea2016c02d044e0b6c4ec8b49144100b601981a10572046c113803b281219e42e88823005a0b6c47d411b844e0ae408d803b00660684a04874113e219e42e881d9104600b416d8224844f089c01981a105722412119c85f209d089e01d803303421d0415c811b28120fdc4f886790ba207641fa88230dda00b416d96750af6089431b82d1036e204c30580fd0c7508964ec820f835e0f3c3ae81bf8f7e524a0d0c1bf02361b9c36e803b041e068442a8a1912e1068636e86e7023600ec10781a1006600b416d82250f962f74113823306b206bc3ae89f084670ae425b90f2844f2cfc2ef422593b206fe01680330572046c0d082db1b424f3c25b835c8343046c37386dd007600b4364820f0342089420982b90db62b3c5768aeb15ce184c99a8991226a1d540df42258dba1b9c08d820f0076210c79a41a185721b74373811b041e00cc01d802d05aa0b6c2ef949313fa0ed413783c106b20efc4f88695034217dc1128b7917b20c1c3ad8751179a112c5eb42258bbe06841da89fd0622177c183842f16222c3403d87511616112c587420f9312083a10bc5d32e2e493c8da420fabee27da0d0cf5b03420a7414b8f2483433d0c1499014828f123c052411b87d600ce0a382df05b60b54016803b0066068408d830305961b9c36e82b9041e089c428821710460be487a822504e5085e16f82db05aa00cc016803b0dba1b9c08d8147041e089c4218851046620942ef86f3237a085c34389f0846708cc7a34217842e0bcc35a870512d645f40e080af1c2a0d9c7104217842e3cea113c5df05721f9419186f30d8a5a341798f3b1e92085e1b38f70841f051c16f82db05aa00b401d80330342046c18182cb0dce0ae4391849313ee208c17c843114a5051e16f82db05aa00b401d80330342046c18182cb0572089c10787230d2a27c42b2825505f20ae40d08227041e1a544f8872300760b7c16d803302361c9401686dd0e42143416586ed04aa002c0a38bdd10f21b9c13b8a31042d051e7b68e231ed23d840a38497006a19a417442558bbe3cd4362422785be0b6c16a802d007600cc0d0811b06060b2c2ef82b904f2295c13d803f00c6539412a8227291a469a13dcda3053a3672107c03305961bb401d82d505b60b7c2ef820f1c221bcc78c800b1e2600d413d872910aa3c5478b87ad09b20c3213dc2b90bbe0b6c16a820f0de6076401982cb00760c2478e420f80660b2c01d82db0bbe0ae41078f3b1e920d9c7b881d904f63dcc184cbdd0fa215d4246427b85b60b7c019820f1c3e0b2c3768f3b0bbe3d241b38f7100163d7c08d82d50572104c42187291eca3dac13d84d90db62c64222420f823600cc16586ed007600b416d82df0bbe0bcc44e83091c46385c70a885506ce38743d68e210d12002c70c86690d42254c466820e8613433c08d43038c6a18cc60583b518e244e464582f311b22274641872919210ba626c840884f7121c0a38f13290a3d7a08dc03305961bb416d82df0bbe384c08d8f310e521c8c7948f2b1e5a3c84542800b1e4e00d426c839b07be0c3208dc03305be0b6c7098c7518e6068416586ed007600b42ef82b91086046c39286951e522a1417c800b04ee3c9c26c843115b5046e01982cb0dda0b6c2ef8a8500163c9c13d844905b60b547868f2d0d6a210c114803b05723cac4f186890cd24aec08d873713e109ee2ef82db150a00cc790884318ea31cc0d082cb0dce1b7401d802d057209e41ee8323075e2f748298ca68343068401982d505b60b7c7958f051c3a3c5c1768145128a233445f89fd0671068613d81a114325554757427b834200cc01d82d505b60b7c15c89fd0552316c119827b035e236a13dc3cd05d21e8c4f841a1806600ec16a82db05be177c15c841313fa06841548c5b0466524c45e8be70db508ce01d8f111e9a3c8470b872310aa02bc7a488250da5068616d89fd006600b416a85df03421764154891b1e223c842088efe834328643e882db0572104c42188510552228ca4941958246050a0b8c63714c500ce0b8827b0cd60b6c16f85df150a219c1498033032a04a494e41958bbe0b6c0b882d50de62a1416f8867015e09ec33582932906225c46681c1059600ec01682b9032a068434389f1237a089e42a891283430b2c16d827b03420abc01f82a905720b7c01681710bbe2a1443382d50de602bc33582932906225c46681c1032a228449c803b0d46123c98281c90396089c3628145124d089e16d85df113e00ec407885509de46f44f841a185720b7c16d802d059609ec0b885df150a219c16a86f3015e19ac1499483112e23340e08195114224e4376803b18b62ccc36287290e4621548de89f10d0e1a8c0d090e520ce0d9c84b41a1828e14f451541958cd60a4ca4188a112721b9c37687ad14321f2c3e78d27157e0a0435085d1249e) (ReplayFast.packedGroup 6 0x124628789b6891b175c2e7819a8897147c103444595d20f84539443395d20f5456e4411806a19bc26e915e87630ec457443df87be2bda204c38f10190fde5998aad0536535a1f7cadd04a62b3a095c0db02550fa64ee8b0707cb2c1458589ff16190f7605e80b305c90f3e3bd876905c619821e6d15712d1006e00d856702d656a20c2c7d903090e861088a96873f1d1c4444113822630c21c6c261073e0e8a1c0c2e30f110de6245953286ef0f6412a436f8bb229021b4c921166a0f545944361871a344a16dc7910c1e2124511429b85b62cca130c3611da107ce0f98261189e0e0463b426186d60da462142418d861adc45a41f399d631f41b78c5483871d9c4f841998eb618fa09bca07026e282410a8a0c826f283400a8a06826b017c0124131885e1662061c6c30e5901e60438024800f001c03c85612622159c528963b01120f3203cc561000e4c442ff85f115f5001e3018601079e01e415c8007073a0e4409b80c30262335cb7c8bb909ba070c6074131879e01e415c8007073a0e4409b80c3026a1b2430185f1033207cc14e813083e7066409b80c300f208fc0038391073a0ae41e786030c022cb413081c38802103a0ccc3cf00f20ae4003839d072208fc09b80c3026a0664200919083332ee459b829d1a9a137460c41359a06342c68e87fb026a06642008c1309ba2ee209bc6010c0601e4003839105720e742f881371041030e03c823f000e0e742b085a70186066427f8d6919b6345455f8ce9053a3562061c079000e0e44300860305724852003c07901860e4c15c86030c02001c09bc4ff081d001e003807905720f3c668813703320de46258cd719b6303c0f992fc826f01e415c80c3072604d630186012429001e03c80c307260ae43018601081e01e4003837918260ddc6048079047e306414e81ef155903e61788a35026a015407c88b6818704dc6708079047e319c2d480c3180e448c68e829b038629ea061c13701860de40cc8ce105ba35a45fb8c3f05e228d446688bf1ac21d8468e4137818601e409b88570572334430085610be20b744108cdb0ff62f2a09bc0c306f206640238079057218042f881371a4a0b7411f88211a9e19b43fd910512ba233451a8c330ace2fdc16a8bf907ba328a09bc0c300f20ae4247813718aa21cc47b88cd06f2066403c82b90b4a166c16e8d2d146a30b45fb84ba826f19cc06183790332011c03c82b90c0217c416e823f026e2084120856b0ff61acc1d083e517ee307451a88b910c61b3a1f2c56717c2298409a8c1d05aa31141eec285166d0e862b385a50b360e8425d4379879e514209bc0c300f20ae4247856705ba100442d837917ee0e841ee81372a6a21aa09bc1990b4a169c09b869b19a504de30085f1104215942b093c50e4e32946b5813718810f762d2859b09690e8604289b6818701e41d083dd10ae030c0038c1a87bb158457243a180f20ddc15c856107d2030c11f8b310742303c0f98c4a8743001c609829d18310dde15c86708187215c00380c284c3098426e8d530ff63492130cc150ff6306a061cc090ad6305a03cc3dd06f201042d2859b096a01e41d580c3074254d412c40c38c0617fc2b3808502aa030c012407986f201e4840809d0136096203cc3dd07420de402083cf0ac20f94ac5809d013601e4508837715b22e04130947f18110f961ee83790082159c1a283e501120b0c01243e998ce306c0f98d3087cb0de430185a50b3612d402085a907ca276410381552b090f961ee83450c06166c1bc80410ace16a4ac38701246d0de62cd85a509750dde1bc8c6706ee34721bcc379070a31421eed4eb0b4a166c25d85a50b3612d40ab83dd013a09621eec5a50b3612d40ab83cf008e0394a9a968a826f1acc30185f1146a22e443186cf026e04c4143888a879f154c2ff85f10a020b7428143cd8c0618042ff85a90be209644ec855522e2081c0818b228743012cb344383874a0e840b783830745089e1138a2085430a84a1f43a5874a25d41d143c3a1fe27e44ed40718b3e168c03843c1878239ec72d87b31cf90f063da87b12eb90efe74181331b350ed601e804503990ebe38a8290875300545c343a38dfa2b621cdc53324dd0e5e32a839685f30be44c243978cb6148a1cac03b10a61cb207dd1cb0c0a214438a872b01f61492196d1cb0c0a214438a8551020e1cac07dc0fb06590dc6423856281e304a407843678dba132a1b1c7410cc10d763ee884f093e50a43a093c486b30a1cab4432d865a291a19cc7c513e50c8eaf09311246a05fa186c98511361982184d5ab0e410c1e4628ace8607038409542f98cae193461d41f586be07d2174ca9522ca2a2213dc0e3151104de6548caf0ff63272098c6010bfe09ec3c58d28825f2b8420a8bb881a704bc71d8e8d02624062050c05f0e010026050800901a604dc6c3412b847605fa050c12b01410b9e2488ae485bf1bd428242db802a2ab216ac0b300d20092168c9b3081d034e0698b3b00110b2e5748bcf044a190a13dcd5b1ab2182a13bd6c71441034e59d80d284df27ac5e3426987aa09565cd801515b9089e52e8015142908965e7801515d1083e2188b02837f0e8c64b4031857200cc2ec81af041e1e7c17389d5230600c401f83cb2cd210cc0df420fa9a242040e9403187ee0fac1ab87410f3e06bc1f782e7072e))) (q (ReplayFast.packedGroup 6 0x486c3aa8ae31bfe2b721efc02d01be4ca21d6c33908260ae457383df02ed0ce600d82590062116c00a80df0672148c5d44339889e00c422d8015178e037c19c8bd1005a1cd439685570aa21be456d825f177d0ce6227801b0062153c22d8015178e177c1d68cf30671148e016960288b7006c12c80310c8e2b8c2278ae5143e177c00d83ad01be00b4679960315c223e456f444f889e0ae420980310db6006c0cd80df08b60f4c775445b9b4200c2227c01b075a177a1efc0df0ba248f40188255005a1cd400d83df143e005451e825917a62f445b985570c8e580c3cb87d708562ed45df92b117510f7e06f972a8673210c5da802d043a089c170c73511f217ba167c2cb08420a6600a95a1042a0f7c58740c381860d12119c7eb0cc106ce55683d915b900c64ec801b8c1a06cc018860d0572068400d41b38c1a006c15c81b32cea08ca0d9c0df24f905ce9028a4c80674544172401b8036037c4c3401b853200cc06f801b0a2205cc1d583ed244a1b920b9c17301be00cc15c844f0a1d05ce0198299003606cc170860d0bb20ae4ad889b70ace15fca4993092b9e435c41b401b83665cfc14c82e10c1a00cc2ec82b901be00b43ec9493067242040468099157a12444d980c508ae06a494681730036287c5788adb194a16845ed82ce8037037c2ef8885003627f219cc0330572037c22781b3005a0b842ec8abd125226da170c5d920ad0a660d9860d0ada00c2127c0df0a46177a0d9c81f0bb2037ca48860d006606cc138914d241600c20d9c60d006606cc0e694d1049e28842ef829b04aa140c1e88eff1b520a64a2641b3903e06cc8c281ab144106ce2ec80df292200cc15982b90c1a42040e482e122de5a7c22d83390a9a52bc950802d03650b8615c803f0392176406f949100660acc051805f2542116ca5742cf85c20b3a216caed15ba10b4552430d90062ed2167c5df082605f422982cf2a3500ce06f830d14060c345fe80328af7170c1b8430d8b524c3418685a901be414c04987cb0b5a169c15c80df0ee2205c4718815033e05b4892872c861b16a43cc82b90f3e16b42d380df20a6180c049808713661834019973f2cde52c4340857b061a0662306c0df0f95180e98685a981be24da290c01515d513663b4877b0cc112b63cb83708877563c5fd43dd9f8e1fec7e643498722551a0ccc1910ba611f2071ce5d09b2328484640df81c6037c4ec413780960b92071c0df0572104c42181370db600b451e819904b23684323834115c2155c57780e325ba223c4d8434184aa2b3c3a18aec8333104c15c86db15cd038e55480e3198d04de09b856101be10f48ec8da127ae068c9e785a30b6a06d438b8727236609644d889b702c6504c0208198826f10f43f481e510a218dc06f87d9057247646d093d703464f3c2d481b5038a1c5439187170e4e04dc4d889b70692148209bc5df057204849d181670ca204dc25694e914b506ce1ee8120833306cc14d40df8572104c421819901be07660d591d90db5037e3ec81990572177c20988431442037c42a81770bb2180c30a821516062c44589807b0f2e2c2c21d94990e8e33b4a4983d103b21be439392e1134a250c1a08b05013213a493b851f9aaa232a1a0ca2128be257c4b985dd163907662ef87d90572210c2098177042a2c445898b030f2e10eca4c87590c2a4cd41a087d7139a273c5108129005a2aa4a2c872f163a25cc2ac8d3f10521bfc37d81d9131e232415e833b1f8910ee510802d1322266489a894325c21be4554872f163a15643788b0486831e5c3eb85df08260d043a6873b132e526206fca211086037c5868851071d037e510802d01be1c54a2c40df8332085458487d9162228842ef884310a22c3c3a8860d1616147c21d82bd2a561f9c06f9257020a0642306c5df082605f44ca8d1b018a14dc9e48b048a3f17145848a21005a177c2b085d30a3e2c7426185332ae624ec49f8911129e2b0c58195e3149e052e37c814a8a3f18345778623270a53221dcc71928b10ec626680248333210c0cc83b9245e0ec21dcc85103332b9c3ec884310aa147c55281990436089a0cccaed10861f6442a851f154a180c56e842d15d62b9c20987d71bf2267c6f78df50e8e177c0cc8ae5134247243cb81a7005a0ae43078acf0c522ab445e83b904a218d44928ade8c6b177c576841315d61f5c5528add1bf2267c6f7819915ca26944a18ae728b614dc29e89730bba2b82314c2bd0bb22d24693823d0f3254b44de8865181a1b1a307c41310861f5c6fc899f1bde37d43a389a123921e5c2ef922319da2ab2301c03128c5147e5758aed0fae2b9c15c851f2e7e489486b974d111e2b3c2138ae32d562b8228fc1ab1b42549412a81ab03ca18dc5768ae715d6177c2098acf0eaa267c4d28def128606646fa8ae50e8e1594b6383eb07e24a34996851f15c2257c69f8adf0e162b8a28fca130c463f0c32a851f06a116966ea948f1b39127e24f80b88b334844585457985722764aed866708d515be1f585648ad70c4455145659442489412c4443a526110c0db89828ac7283c0af454f94e6005454b45258ac234aa291d43720b9143e01682e48a070a6c91c801507dd06460c8854e89a333045e344cf802a3462265c915152d12ee33784dd096f1b4424fd15d019d12560b695db08fa2942249c16d2859) (q (ReplayFast.packedGroup 6 0x82415c942d026e067a065c0310412037c2ef82b908261b6c3f496a7019608941348eeb026a109c41d87a121e62f9a09ac5df0062037c15c84130db65a9c065822504d210f484340cb8062037c15c84132dda1b6a018c03101962a9406585cb15d1032e165832b0596032c16c80370002037c2ef84130c2a171410a81630a5e18f449e893f1bde253c3ec8b110ea222bcb28820f162503ce5618b02819b4c2c37840cb8002037c61c82af292502d64ed92a080bb065c2c8819e806f089c00080df006e051409f8dc6806f00dc00080df1b060524723405b86ba583201bc2590036037c15c803700b628842b286370356162c6d0973f03ca0fc402e871f0fb21944acd85d30c460eb202ec01b00020ae40e785d30195016e01b82590036000415c87d90ca2174c51081ab03ca5b1cae881ce806f016c01b856f05b2096406f85df06ca49ecae8827680b70fc42b2403785b2096406f85df144218dc0d590ff1b4207941f58227070e3cdc9d6814f0a1500be7d891b31fd5000602e825900ba00dc02d80df0bbe072c000802f0d89000602e8a210002033405980b4819b000401b82b90396016c02e803d21de03340f08495004a018c4fe829a819b00dc15c801b2d8e017c0c880cb8fb2194202ec001006e016c01e80df0bbe0ae40a8845701aa20740b6816f28621b144ec8b1d0e8e006c04c928d071e0f9201bc0df0bbe016c3c1805d1e9a3bac01b802d01be429480f805b1e9a08247f183eb210e0bbc47a90a111660a4c948405d805a016c06f85df00ba3dbc1bd8ef880bb037c2ef805b0f06082402e8f1d1e620fac7ae82ef11ea3db4466829d22fd017606f85df06f63b3c14782091d8e016c3c183eb1dea0bbc8c088f480b70b64000c0010412037c15c8e391cc200140208e471cfa0a740168e7f00b638c4152956707821f2c59a405b8d660a7417694b6806b00f40598134805f28841f586a48003000406280058412143a000c0c501be0ae4020802d00020934ab391930cc60014057802f00ba04a401a86b3019a12ec0798e7902aa016a01ac129015e410c87490db019600d487180c902aa456c75688c705e20cea066c0df0bbe412481984110eb615b202ec02f000a02bc02082b90002093433191932ace00b406f85df00ba410c87490eb21b6033401a84870192438c438886d22ae0764247845d0c1a1d5c50e41d9aa9e095c7e08ead050e25ba02ec02f000a02bc15c800123260104ab380c5005a037c2ef86b303b241241369033006a104417a805c83b3051411340f38d6612da017c02f044e0ae4209816703b22882066c145208500be15c80012326031401680df0e6a155c017826d061900be06f82b9005a00048c9873502aa04a4002802f21b6016e4fa8ea8805f04a400280410572000412686630c9a464c062802d01be00d401784dd1cf205540f68ef90af2006c16780f2805f02bc066887522b6218c463833b05d60bb4159802f1f81001602082b90002093432691930412037c7ff8fcf000a3fd401a805b06b2089c0aa8e8b094e595c7bd915b11a2231c47e43598412037c0a28fce85eb21c43ad83cc80b7037c01687348003031401680730412037c2ef8279054a03cc17a8fff199633348008fcf00023dea002c20901be00b480084d309b613747fc947d1fe90006332868b028a0cf446188c12386229c43786a10d460f543dc87af25020004002805b08fe033449584db09ba4eca17ac0c501e60a9413c802d01be177c1d590411f16410c34586b305ea19941ac86d112ba25844b2836910c2470c8ad86a10d460f5424792812a76000476781ed00b90eae1d582ed005a02bc06280f304f2037c2ef83ed21d2460415d86410d160cdc4ef88c307aa470c32c43ed87560bb413c91812ead0eae01682a504f2037c7df8fc10cca1acc17a83590da2218c4648d4486d3037c1b443598d66134c26d916928fa123c8708fbb06b240ea1b4c96110c6470c4648d452082568c32c8f8a85eb037c13c82a5131a40cc7da975705da4602079c20901be0ae480f8fe3005a0b948528041214203cc12691930c9a42444b382ed05d60acc7cf40f3a14a19943598279054a3e7c345835901e6123c26991692a7908263ec8208849f189489f420981be177c1d583f308b61e0c15c83fb07da112c32882f50aea0fe41048da10b6a093a17ac9d907da0bd41b482b907f6112c32882c30322368400e8a2086d30fcc1d580df0bbe116c3c142f585720fb422583fb0ca2174c87a85a118fe093e22d82b907f60fb422586510ac243d415e83f30756037c2ef824f11562214b37857f06d25a3c58d82f51f3d168615c83fb07da112c32885d30ac20af41d580df25ce443c2da8cc70afe4764a49445b87da112c06f8bdd0862443c1f6844b057a0eac663845a8adb00d44b49159019107fe17d81ff15f9113e4248b1287f70fb422583ab07f509765708ae904ba2b921fdc44f01be0fec21885238fb22f72225c0df2de20ce21fdc44b01be113c3ec82bd07da0fec22d8bdd198e20f222dc0df0fb20af41f68c5b17ba5c744fe444f81be177c1f986c48897037c19c83ed2de10f7e2d5869311e10eb622585b68673006c12c83390062037c20983ad002a2bb435d8a1f15d600b4309960315be0f7c57086f1127624f46f788af0e8e113c56788112a49113e89a87d7002a) (ReplayFast.packedGroup 6 0x15fe15a82bd081e1f2a2bcce951d560a1c74342b5856a29622b7c9370adb0be44ec44bb85520c6c01b42f988720af417c84ba8acb26749c385d913b1151e36e80c28a8728640618a008a5b2b8400a8bb48a474f4442989fa8a3306b43af429f94424c744ec428d90062b82142c28d050a0a7c7db428da06a0a347c144dda112425426e8e5c86f30c741bc819084c3066c13045158f961f443ce89aa8003000496543dd80020f72061c001018504ae000812a878f00041e341f3800207ca1c1c00107050e36000838c84830004120430380020c0a174c00105d10c8e0008322872f00041cb427b800209ea168c00105a1143e000874a8a17000491444d180022c8225dc001156112de0008a68894f000453f449580021452243c0010a8511fe000854688bb000490c40178002005a22dc0010c710b4e00082d280430004010444b80022922122c001048909f6000827c8887000450b40d18002034214ac001052910860009248882700043704411800234ea207c001154110360008a0a8817000460242478002091a203c00115050fee00094f48603000418043f98002279a1fac00122190fce000890883f700040fd43f180022a1a1f6c0012c810986000826087d700046d343e5800229f21f1c00120b50f3600089b8879700047a943c1800229ba1d6c00124550eae0008980875300047d343a580023d421d0c0011f410e660009076871f000485c4387800240821c0c00121610dfe0008e9e86f70004865437780023d5a1b9c0011e810da60008cd086cb0004855435d800234ca1acc00108190d16000840a8673000485d432b8002378a186c00120490bd6000907a85e300047bf42ed80023c8a172c00120450b660008f90859f000483c42bb800238f215cc0011b750ace0008ea08537000420742778002101a13ac0011fd909ce000901284e300046e6426d80023a3a134c0011cd9095e00090be844b00047d54209800237aa0f6c0011d4d07865d4801515bd076600a8bbe83970004b6584f91169071600096ca837b0004b6b419588ae09620bfcae907c629ca0b6c64d0cae0e0209fc0010fc6079428c41378002109c203413587522b6207cc6f5006d037e1128377053501e6000852c80b721443964045a76a01e201bc001116900ce247953a8063000435e402da862276200ec0010749006e000817e800b0d14000c02d01be00042c5803101f200060028b0d15ce000400d83a0800300140198bcf0002007401b8bc6803b00744ec403781be1cb402d8030803b2b9c00e822d0bbe0ae420988d71442025c2104001800a2c345e78ae703b6037c00e872d0df21cd4297822d0002177c2098bdd163e579438a821117362efc54b83d5034e10a407b88d704024b94022889117520dcc8f093b922f1001606f80330e5a00dc38a87090e1e1fa44ec801b0df21cd40008a210132155c58e8005158a2ba45718adf137e0bdc2cc400593b200cc510809701be0ae400e872d006e1c2438787e9003606f411680010bbe104c10a80050532212c46b8b11137e2c2a01bc9d9003600c2019c0330036276407c80338fb200c406f858b01be1cd401895e500022c7c562872d0e2a4ec400e82d9026a15642ab9179006600da09ac195044d00de5878211006d032e21e89f6808b13440004037800200145624033800200cc425839880672c345cd8bbf17521e4c214865c80532f1c5de85331765001658782150009007601980cb005a000410482b901be04fc014833919121cd439689fd05ca2a6434a804501aa007440e827504e605bc1928036805300a409f8135019600b400080df0fb204da09fc0cb005200b400080df0bbe1f64778844b17ba04de62d93b1086223b44fe413581be0ae43cd87cc81970abc06f80290f9600b400082090e5a0b941548735007a28140318a991442148c41f844281630dfc2d240298fb200a201bc9b52cce276498683ca805300cc014802d0412037c39a8a99055e000415c8bdd21ea316c9d8843104e227f2019c0331daa0962019c0290063148c000402b9bae374426e8d7680530ce4225801b0d5d00165e7801b152d000600080cb02ea073400282d9019600c40fb802d006e04a4000820901be0ae4014844b00665a9c0e2901f214a37747f18e61210e1acc01580b1015e0bbc74d82bb021222dc5b9915b002a0322019c0290896001416c8031005a00dc09480010412037c2ef82b908261b6c22290a51bba04fc7f14029806210d400282d9019600b401b81290002082406f82b9006607148528ddd1fc639840f68028806700c421e8338800b00c401b800501aa036c4ed80cb02ea00b410480df0bbe1e0c1fa8033040d03e606f80f8819700c406f80cb01f35bb419c40cb826e037c065802d006e04a400082090bbe03e422290a51bba3f8c09a82d9027f00a47304135806200dc06f81f704123f8c01690a50002377405880331d3503e601880df01f25a9c065802d006e000409a41378062037c07c96a7019600b401b8001026e04d6b33924d0b26073409a943101de042c4d441378196177c22280df203d03e606585df086600b406f8137027e03e4852413f8bbe10cc00080df1bb904de06585df0866082406f8fe281f300dc09480290bbe10cc06f80f91cc100a6057802922d65a5207cc00101be0b641578c39155902c605880f8826b))))) (q (q (q (ReplayFast.packedGroup 6 0x27645108b0d154a0164ad0800f00aa210c01183f701da07842e186f1127e253c0798b0b0ba6189498b8b0310a60b2c56187470fc60f8c10b40f382fa4aa2076ca2113b2016402a83f7154a06840078023108656849bd85d7012e4c3c2ac90d1101a35542428f9b03222c2a02cca2113b227bc02c40e59096202202ccaa5161a28844ec81a103c214f407282cb00b20fdc04b931d0c964c340ba8b0b2552346c421884910122c4c358928b1611039607289490aca04f2072c9d926862b54585973903422c340f08aa5255207bc4a48023056901665528b0d13b20b2c02c85831012212c072405983c20b2c34e81a1161a14f45528a211616107c5848059255207bc2a8833880b32b5416581a1161a078429e8aa51442210c425855110120fac8694055954a2c3451089d90342003c0118aa5001e210c13c861510a6213c165829916261e4402a88e10d3a27bc0f040558a6614f402a4023944227640d088431012008c02c83f701ca175c04c855901da3044274851e81db276451080990bae0fdc58682cb0b8a568414c897f082a1d440ba80ed2ae649c458440ed927a23541c4822d052903961658b0d13b206840f083e912be24fc4a7923116062d0cad087512c3d016658682cb0b8a28844ec81a100b207841f4895f0c96174c49f95a1262e253c3a880f280b328844ec80971261008e51089d90046078404c930d041625fa011c80913b2159458987d70bb22c3451081a10c3e210c4af80ed127a37bca4c88010e8e1b2467683f70046039458496cd00b220a482b802500ae26dc15f800481cb56843a681a10d9a1b2c3a38a2110862c344af893b1222159458987d70252273c4e6827900462c24414921b0cbe015c37f86fb01ca252c4a388c91172464c4b088f706760adc1c386d507ba514415d40239442068458689d90aca008c0f0853d0c6615442ca81ed26861ce4ad08b0307a20b3a0f6c32315aa0e02076c41503de0e8c95493431615008e0d0809924f2210c0768ae715da2a9456e8023054634fc2ac8653159d03b642180ed161a2404429818384ea07d409a40ed834209e404c9279108600545898b0300462c242998d3f0ab246ac2b580ed03060a120eecaed002a2f4a0d0c28d1769003e0d081dd03de003c0f681e100762b2431282e1178d07760d081ef001e005410a81dd03db15640efc03b0e6907760f081dd00762b243128b0b11f22c240e087a5089e0b2a0eec1e125520da458541a1801e187c26983a30062077400a821503be2c4c0f681e10342174c10482cb28d21dc4784804d267a0612104c0310de224fc4a7893d121a24ec488853d04ae1e4418783f7012e4c5c1048b030aa20f545848c85093625020f6c0310ab2095c29988311611077e01884d107461fa40ef85d707f215942ac8b0b04ae102429981af0f4e495458441df89a607842e186f1127e253c0d095b9237247f4581874715860b2a0d0c1a1161507760188245245e01f658685cb00f71594165401781320782007c3a310121054018800f048a159416585cb04d62c32007c3a3101210540188015042a003c58985650596171400b95730de20156584883103c1005e3a8893f129e2b0c107400f842a005420a80310c3e01ec3eb8b0b002e003c0f0855904ae14cca058b08801f105410487d7002a273c4e6835d0c3e14f42e186f104ae24ec49e8551122224346f78b0910021ffcb0d8b510cbe250436586cd0e9a077c0ee86ff00aa003a00bc03100e602640f0853d0b861bc412b893b127a24fc2a8815502ae24446f78907161207b4134801710022d4403e84a084cb08fc154826514aa0cc21dac4b903c10e3e421803b07f50e0e3e28a010d060e0a1bdc09d03c10d2e29b936a83af1f5c0d3862f0f2e075a1a2c1e5086a0d2c1a2437797ba210c1b4c62515910d5e4fe83f6866308fc4f8803683fb07f425242d784aa0f6c2a742b9ad9a009215ac031071d0a8e0ec8ae284eb14845e8426b84ea09aa140c3f70a060a8a13ac43d0b16068c4d880db0e4e1c8c020816284d7079421e927f04b1092e1ab812b0206112a0f0cba903c226ba112c23f055d07062a88853007609f491641a1891e134c22983eb071d05ee5b98015159d05cea9082b8808300f4020801a814f01d4247863703420da415c817b014e06dc3cf85d904e605cc14b804105d90686247828705260a741b980d10d560b620bdc63706d20ae405385d9035609cc145824b05e104be245826b0d350396097800310a60af40e280370dce1c8c36e80e516f6507401e89b315020cc421c8a2102f60e0c3e381c10db227640d0928c83830d8c1d540e5857a00dc00187230e52071409780e5066210e40b08a2081cb02cc52c83b5039a247407281a9103905ee3948723196e05840af86e916f626da097c6ed07e1000e140803b0aca070450f80030dda1b241d1812f15ce2bac576861102f649f456e87fd0fea2a920bdc56503822bb4140803b15d61f5c50f8a190d920e8c539817b2e4e2b920e0c28100760e8c00184151011000e14086ed03820ad43d68017078e00c41bb8293044a09d4001837b0e321c94a50825685030ad41f841c1856a0fc450c86e70add000e335914112a6255446688990382000c94c42258cd60b5c13493cd050222841128939063645041bd42b5856a1cb4386857f047a280449b823d0ad9) (q (ReplayFast.packedGroup 6 0x2e6a065c231108601dc218935503862be4065423183ee08c4510423992160782118c13d108601dc2188bd1173600c4165879304be069c9aa968d08521e945df82310df22b1407b8793034e10a420a8375074608e42f081e0846304f403b884326aa5a3407b95a52a5a07842e48231078a45e212fc13d108601dc2188b9b26aa5a342148c5b0596572446e889304be089c3d28bbf01ee0dd4562425f83ee08de0948a208467175c0f041c3827a2c440e18b0e846311ec2f241c390962c3209ec56500ed02961b3866080ef070c03b851d10862f7493e833e80ef04f411983a70386089c09e8077113a2f743d6803110860d7c0528ca5046e0ccc5e88bd319321fdc2158ab5047e1a1c829911b110e476c1578cc703c2006c0e292c700e64bbc39986ed159614bc56d91c107fa0d341188f58846f04f45e980a5194a0e9c0e18227027a01dc44e8bdd0062210c11b8a1f17a21fc413f8c9924720a5443f8ca7177e414c288836704bd09fe0e1807717ba210c55a905304b1097e4d58f88846f04f414b8030838704f411b8bdd1086287c0e1879f1bfa2c341088937194d070e12f823700ee210c0e18ab5047e146c15441c380ee227409e8bd30a3a10ac5e880310fee1fe411b80a5194a2f744218c9924720a546538901161a111c82985111f5a070c13f4295a67e237c48c40a597ba210c052425f846e04f403b889d17ba00c442185570aa2156456d81e1177e2f445e9825f0fe23294b9d88591735097e09e8077113a2f445e98bbf0e06097a11bc13d046700c41d18bd1082a287a09ec233027a005450f4233842a287a03bc84317ba04bc03b8ca6825f000c2ec87cb0a2a1ddc11b4077852a210c5ee8003057a04bc56d807703c2050411b911b046508de32d86dd1389050642d86e7006d04be15e800315a61bb43868713006e216c119407797a2134c247884317ba04bc11b8323194a0a6400180310ff21fdc03b873321aa1c4c3b389e8825f000c052c7790f9501de269848f10862f7400187bb0a3a0af41af82eb006215a42728323018a22040e28ac70a8e00142a18c99048608cc1b78725025e329c0528077034a0f5c0a091731b690a664218bdd000614bc39a87330dba1b9c3898232852f1fdc5e84233935628041194295843e287a149c2c1006d0a3e15783f7016302c41508ab906fa368a016c02d136d0a36210846b13b10a2e1548356850f172c1654285842a008a0cac2151735056608382ca81270d045704045812601120a1d02f093640d2068c54f14f102ce2a981e080f3056403c40a791520c6403cc143044d01060538195051e0fdc02080b3051a05440ab80810276034439794d300f2318418042738df21cba09dc1ab03c503461888ace81670a3c1f883f701a2029c14783b90802035422b83f7008206544218157013202044cd86530e5e07841f280b32b6204ec165807f0d3a2c245868537067104eea318c6d050902ce38b870d0e26185cb66818906aa2154a9b89e10841029e0ca8a2103560a3401e83f7044e0a3c05993bb014e545c2a9813b0672053c186413baa2e154c3978af5050e09ca053c1ab07ee089c0f1808903c204ec14580a704db1a74165413b82760a4c172413b829e04ec136428d81a20fda059c0190166078a0cac25907ee06540ab80d0832b065414a945107ee01044ec80d101aa276c43481e3010a018c0f083e5050b0a14221828d050e0ea214ac3f70082035414a807913b221a403189db03c501061478041008e0a52145c30d02720aca143c29d05160bc2139c2f504e60a1c16c429382720dfa147c293051e0fda149ccab05da0c341fb829704e50a3e1478cab074a0a741b9428f87ee0a3c14982f4851b0e64167849705e90a16172830d092e0e1a13ac55903c1078ea1881e284d3126c0f0424b89020782106c00b0afa54ec22b8aab091a4ff20ffccbb155221f20ddc4370fd206dc106840704962c5a083c1070376005410a89d900460fb4404884b0592005410a802307da20242ab89d90c2a0784afa9201086e578c4588b090df20e8c29b834b082a0b940ff836483771e9c3d681bb03c209ac55285cb10862b141f683f925124a2c0d08ae50df20bdc57141bb9b420b244ec41078b8a18ac13589d903760fb41fc802303422bcc2e5821515ba2b943c981a7020e07842ac85d7013209a43a3892c84d3213c2a2410787f22b942ae884f08a6041c48f8c230e8e1ec40c28903075e2b8a083c3f915ca157449591e708f22b8c08385f3079906ee0dd825790122baa0ddc26b13b217143d6884b00fe2c0c01184d304ae2c5449e893f03c21aa44a7965124620e8c1fb931d0c9605d44ee97330375095e425807f0c26276458a81e128be2c2408ec5dd05d100a638a83ed07f200a4783811d0745007633f801c81c7038c26e42458126116a116c2ad041f0a241fb420b9ac60aac1fb42098f221d3c30c87d729fe4b820f6c18b0c460644528916282fb17544bd40f38e6a201c42a40078ac2001c8b240ed8c0214941d695d2818703b412c885300760614076876f07f600140618543066a22943e840c38076214c4a481c10aca000c079839501860c22079c03b07ee214c061872d05121a5420640ed8076214c06186e280b332fca3740558a9e0e9c12c8015127e253c87d874704d61f8c3fa845d0a5a191c1a040238342) (ReplayFast.packedGroup 6 0xa040228245010e08fc09a8321178e174c5ff824f099a0642022d0d7044e07940fd852d018e0d8400782cb0fc600ec1b38255035600543198003044a04d41908bc70ac2174c1f1862517fe085c26c849508d211cca7b84cd09de00140cd80c106f100d641281f1023a02a486b822703560054001825703ea0e8c01a8045123a0b2a022c25500060bac1128280806b0bac0f280a921ae089c12a81ab000600d402282810596032c1034045847e011416181c4806b4ed401a94ce83e3047491280a8823b123c0f8811c845f2a6c510411d8046047451041f1815208545cd8a21085e000c412855102ba095c8f681f50b9656844d282cb2d9a224c1ba80ef145d0576001800f050d04ae5df81d90f9102a600180a913b203a613581dc8153276407482550a9e0a8c3cb842b02ba089c0548257007604ac4d0882f0df25162095c8250076154408582eb239224641fb812b02f322b422694ce8153276407482a302ba089c0858825015209542a7801505d607d411a83a3156a0fda0aec15d13b103a64ec854f13b200545cd870313b21e5c215882f1342268c8e491e112320fdc0bc8257001e0b2c10e80e9044e094413d852d16a207849d4809b0116082a0bcc9d908561c0c3cb882f134647840bc81e116a214e4296827b044d05e64ec882502f200540fa83a308561c0c3cb882f1342472448c83f705d607c4296853507ce089a0f8d41104b105e600a87d708561c0c3cb882f1342472448c83f7133e1aa40f88bc70aba17040bc93eb25f2114423c822f08f614b40f0855326d108be38196f30a6a07849d4822683e30b2c66283db062907ae2158429162503d607780f5222e0a8a0aec015043a2a5a05dc8e50741022e04585450d064c440458487005a4ad4156869500761cb2045c6832622013ca1a91690b9e001c016815d256a202c05d8957097a022c26c872f0b5626cc89240bba2d202ec0f5415d805a013c98891690d0650d405d803b03e10026004815d044d07c62e790d90fc2255c0f5c55904b102ee01680bb03990546002870100f102ee9888583009e1a0ca1a834722d2173c23e80ba817f05240a28d7e81774c440c89169005a44842d781510fc601e405d80be82a3013c341943500160b741fa402d808600b40a88683262245a4a1a8583013a0d1a0a8c03b005a010c0a8809908b50546021847325721f8c1f1402d8076010c0f881eb01aa0544117929f010a00b2117c043051907ae0f584b683e300ec0f5804308b507ae01d916926221a0c02181eb04b2026c042824d09f626da0f5d1692622010c341947d000a096404d824d09f602840af41df8bfe001c2804143897207840ef81eb028636fa0f5c497093a36f20efc4b903c240d46e084992061070e00782ca814f029c10541c195c21504573419d802a0a120cdce6f1afa39d425c8268827f133c5e3413d8006172a092c125226a20b441586f90b2e163c1008529126504ce0ba839e81b749340f040cb83565b3448e9185007e292a03bd14b0009009e0b780270f9e469cb594031877e052409c8d84805300a40a481331d2500a66c781391b89009e2e8819c801f030c429803b07f6491c3b9800f01b6035439a815702a611ac4ec89590921003e061803b248e1dcc4298003001e189c013840f2b620fdc05b93bb1871009e00786270076214c1ca873504fa156c1e48258801f214c923876f072e1b8c12c400380ee00ec03b8843001e00c40148027151a000c2b281850ec60fec3f180cb06b21db439a87c1077a054ca6740cb8382159408894510e6a1cb40ab8cbb041500c600780c300ed00a603b803b0b46009c00780771086061454683fb109a000c9958735152617d4061815702a60a3c95095b128a20ab43b683590776111a013c077001e030c421811115ae009c01d8185005204fc5104029822200ec0c287630ede030c161945114aa4eec10586950e59009e007894900ed003e03b8843022200a4893803105962bfc1bb826f0b7e04f45e981ef03be00ec1c785450e8e4e6c48f8911001e089c51082590dee5b1c66e9577282e2efa007c843006200a41bb80770a8a009c18e93d1074609bc0889127059616fc57f81ef0e8e4e6c48f81eb027a2f4c2ae942b0386003c5df84cb0336296431683e10e42209c77340278052210c018837704de01dc0889127059616fc57f81ef0a8a1d1c9cd891f03be07c40f5813d17a61574a1587ef06be10644778863004e2acc5df84c3266e18b495684590fb61b3a013c0770fde00c41af841911d2453c014884306ee09bc0889127059616fc57f81ef0a8a1d1c9cd891f12222b242f9838f03be04f45e982271442096406596c7276a3374abb8bbf144a292c0f083eb2382009c121818f0a7e08bc75c41df8a5e210c0ef80768387210c007864713b104f601482cb027a2bfa014c2cb0386041c03b95b9038609ac441884302222b9c5da8b0d17362dcc3c981a7085208c437c8715177e03dc1ba888d11221aa48f08029277108c603b83f9178e210c1488731030a15442ac874704722efa0e1c0771396288209ec849002a0396a598b12819701dc421803b030a21743b589c480ef01dc09e82cb01ca2b1203bc231161a2f444218077087a27dc3738431005e070c09e80cb18b600c43fc8b9b1f320f645e741c3827a032c62d807710864d54b46843104a6))) (q (ReplayFast.packedGroup 6 0x530210bc6ed0e5d0826376881a8407040c016810682971ccc0a581028403018c0514051a62201442c241f18306058a0f7c19b076907ae0ca816283c3042c0f141df8cfe046a0ecc0f70496040a0ddc07b0496041a094c24b0a4d028e09480a2835f04a4347409f8252027a08fc129023d04860948120834f04a4ace41238252048a0b1c163044d057e0af822682c3058411340e581ca089a048c091044d066e13a82268137026c1134085810a089a00bc017044d065622b822681bb037411341838aae089a0bbc551044d054e0a9822682ab0554113415782ae089a047c08f044d043608682268213042411340838106089a082c105044d042e085822681fb03f411340d581aa089a06bc0d7044d02060408226811b023411341018202089a07fc0ff044d045e18d811682db05b487a40018c4e00020b8c6110735056e37a83f282b317c40ef402f886200ba09fc01f062104d637a897c82631bd428540a3891e028a095c48f0bb50496247846e8237123c23a4107897a0782081c4b503c103de2a681e081eb12c40f040e988c20782072c55503c1024604881e081b712ac0f040cb8952078204dc09b03c1031e23381e08183118c0f040bb895e0782054c4b303c1021604281e0811302240f04095812a0782052c5cf03c1027624281e080ff120c0f0407b8baa0782022c65b083900d629886b0801b1eec006401f8176276405d8035008a2c2400f807b0f3e18cc04e81af12f212242e88561199e16345868a21050a514c516407b808a02ec03d8b0100fe095c04e8b0d006a2c2400f82cb2bea171410f8b1314f245b451085d3262e0fda04ec07f008a02ec03d8b0116162c342dd80351612000c00f825726ba57d4589407f80fe011405d8035045e2c2203fc04501760a14586407b8176276400f88b1008a02ec03d8b0b162601fc2cf85d9059602ec0228b0d006a2c240018a21050a152c3c386f91536095c3eb9557259101fe00f80bb008a2c3401a8b0914420a144ea8bfb20ae152c01f818913ca158a03dcb43003d011605d8a21042a01145e9800300fe01ea02ccc110049011610a801f00b206bc05d80c1013a0114a528bc70b7a07848fb8a20808b027400f805901821e7c4128215035e01143198003170e05dc20a825713162f1c2de81e10902046c8c1409d8182209410a8003013a2e1c0bb8415001e095a04ec01f00b203042178215008a076c05d94a5178e186c0078257014a247c04e874728c502963eb8631000604942a88a20813b007c060821500b206bca528bc70c3642a42b8409985c61f8c3c783e30149016605d89d8808b00d410a8bbe806b00d405d8a20806b00d4022805900fa2c3202cc01f2bc610c439181ba808b00d42b28158806b011404c8615006a0784001945f127644d4488853708f6143438185132a1e4a1407b85e7013a01642ab80a8813300d40f0800317a602ec58681db027a0b2c007825703ea1f5c1d1813101320ba45da40bb9b42007a01ac01f017600d412b800f059604f4a4a40bb802a087c10a8a79162a0a12054c2fb060a0c2c81b8fc919763e0a01ac035012f077407240358fde007c01a813f0006025c0fa83a3088221542e78561013205c42ac8a9f130a0d1204cc01f1686276204bc7d70e06000c00a82151052027496089d8806b000c00f8045006a025c2e085bb152e07d40d780992246518c1d1839d051d025e2ea87d70e06000c00f8b4b0746469c3a38097105a4a1c2138dfd161a087c2f480d0813b14b458340978c42000c4cf86a91bde15c40f7863e806b1c0c3f782cb10aa00d43649602806b2114104401f806a02ec00f80bb013a0fdc0548da504a2025a05dc035002a288204ec035002a288406380e904a600d404b801f8596041c06380e90f2600d430a80150006007c05481eb1626271c96b8b07162a078204bc0c7006a005430a80e90006007c05482eb0aca111c0f58b130f2e34fc96b8b0703c246ac8948457017500d606380e90006007c0548b0d01962f4c21580351342268c4a788bb012e0fdc1898227013a0b2c00789010305027691880da812f02a40638b0d035603a4001809d044e5d3404b92a122e20b2c0818a33178e0c841d18b272c6e080a04ec01f0006031c07480cb17a610ac01a89a323c22c3405482eb09be14e429681e10aa602748b091290559032e0638b0d245e02a2063c1db032a000c10a801f085203dc0d38201112a269c01a8bd300fb159406040358e065cf200fc03503c201f409580a9003e07dc09e80c70595007e05491ad07ee000c2eb82eb01d2094c00f844703d63524063885514422a6c01140c7890246ac510401f815246b41fb82530902153451d80030bae0bac0ee90d70f2e10ac113833301ea14b406580c705964524b6c870b0086539400f856715ae29141c18e3081eb000c15380f50df21352065c0a9235a435c11381dd002a18cc2eb80cb1b2e00b49be40cb87ee0f643d683330856094c00182eb04ae21545338bc70ac256647c5407d815200d40f0807d02b6032c917802281d3095458140cb8d82030609e82ca80fb2efc0ec80c0806b00d402280e90006032c03e411d812e089a065c035008a03a4060c21514422c24083832d059501160748bd3042a2c4a01ac12b023a095405490d7044e00543198003091e0bac0f28035001e00ec3f181fb0596) (q (ReplayFast.packedGroup 6 0x15c007862700021bd439780650c9e131c12085250a02464c019950b053d01c600a8637024603c461a40658dea000439780e1032a015c31384a709b2077c032936f0e41019639a88070e5e003c15e8acd154e059c14d827705a2124c28b8325010e01c423b405780021bd402b872f0e1a136403280772b62103c18d828a80ef01940ca86f500021cbc03b80f9063603fc105407780ca03840ca86f500021cd4403862702b2059c1bd82330b9a0ed408384ed0b56182c24981ce80cb005400783a300021bd400d803100ee002404d837b088a034a02bc6f500021cd402b872f0c4e129c39080651009015e00086270dea015c29140658dea000439780652b6203840fd936f136607940748be5053d019600a8627094e0e8c37a80f9003609041ad84d903f6100c1ff849303ca17dc0df405781d24b6a018c0010dea0b7c8c9801a800300543a4874715b200041fb80150166060c2a48003001e041416540018c4e01940c182d300ae0004a7b81668003015c04480650dea0c0c06e81110e92201c1698549030602ec0008167002a15d42b486f5003603641818627094e09e426985cd0322021c15595bb28f207fc133806f18fe00c495094cf0b6e117c2fb8d3c80af005404480650dea044439387490036152431384a701760b2c56c8747000214bc06b82a9071a4d2c1e581ff285a50c409e805681bb005456c966903e5030e93b89ba8177214c00a87490ede02243a2877100ca2b6423f905304c101960c180010802030c3a480dd0dea000420086270176142426286070bf22d7411d86810112059c04380252a6e062c18e878900ca1cf438d40ff86f6059a06ec001080202ec37a86270a121314253807903fe0ab205fc0bf20b102ee00a823b000210043a4868115b2022437a80dd0176046c78485730476100407f8167002a102c152823b080210ec0e88433035202840a281391c0903fe37a80fe817702ec07a80ff82ce03b623b81cf0352054206ec749006602ca022c2330ba6046a000c7490dea103c00a800115b203e43408045063a1f843c4873d04761d1c044852f0c4e129c06b81b905a1035e00a82cb086603b2000c0d701f21a0402280b30476046c044874510a608ec34086f5026211fc82980010f3a0364396842513b1035e06b80dd0bb2059a06ec0f9008a1a0418e87e1008a02cc2ce859b01121bd40028f370926037409540ed802a2b9c57282db15d9037607c823b039a021c1684045808a174c06e40458dea0114baf84f50009011637a8627156e158407c80890d021da4ab3877101ba03b406c84f50b02064404380ff021a005440381910dea189c55b8ad90ee203e4ab387690ac2099c13184d90866011428c813707823422086c0f901ba1bd43138ab72ace03b406c84f50b02064404382ac808b1eac419804481ff06b437a813108fe17ec27783790e5a1a443c640ed8dea001206ec16701af1bd40ca8004811302cc06e8749080603e4287860901121bd41d6872714ca001427a80d681bb1f8c3a486f501ba13d4273803301da2ffc31b801b053e464a076c7490cfe046c02782d281bb005404487490e8e000c1d181830a920eb406e85670ac217fc07693330dde0b2c1db8a5101fe0fdc082cec115c503fe7ce816681bb00540988727075a1d2437a82cb01ae299400d8f370c6e04f455240d78e82189c37a877b0b0212540b79675032e05b41e78a552a89025600a8ae281131d240448741012a1e242e980d182ce060a04ac7490222201c2ce859b0d0203e420186f51e6e006a044c7c70221014e34e81c2803f025400f400b80160732020c09b0081008e084815e803f02240124015849a007c00a80d10046084c00b91ce803f037400f86fd049a008c10a81f4803f034400a8233003e063c0c480530046043c98480890275014e06e801501a2084c00b805301ae04fa06ec2cb003e04f43fa8023802a03445868023044207aa06bc01f01fe035403c4053835a020448e401581a2007c02980d701fe041406e82cb002a04fc0fa83a2802b0374165801f00a6035c082810d01fe042400a825701a2087c30d8003042a2c24a2f893d0d5211c437e813fad9a00940c7808d0399037600f805301ae043408480ef002a095c10f861b000604f45868b0928be24ec49e89110d5237bc295946c81af007c110813e80a7007c3fa819d00a606840688b0d027a084c16581f50306057c0b086fd01ba035c04082b8833b088402981a1030605760ca815e80a7134c0ce801f049a2c3409e82cb00a6347c5e9405381a22c3409e82cb0426076c10f85bd002a095c30d855d003e000c9ae86fd00a61f5c412863100062e6c27e91ed0c5e267c23d892f177e13040bb81d6802b0054126815d161904fe1098244802b007c00a8221027e0a120f5c01703d508462f9860521b1034610880d0843f084410f80d198020342126c7f5003d087e10f8bc7003e093c9a1824c849f007c5c381f5049b0b2c09e82458fea2c320fac01f0006003c68f81f504ad087e00a82850442007c15e819502f71bb4002413f8dea0654548401f803e05ec09f4211843e084210ec10924c5084610e8211161a08c40848211161a498c11841eb81ca07aa11cc4f3097d044e38c811284632dcc00f8ae6845f04340af42278216058204ec09d04b6041a047c1630136023c25f40b7816e) (ReplayFast.packedGroup 6 0x10d4006405b93c2117201cd28d004900aeb1281068013001405e8008803f00e49da800702ca00ac00f81e901b20b0c2758004803f1a0c0278045004a06b40ea801f23fe046a01cc167005608fc0278007032a00e43768183000a0af416282c300b601b4038805f0142036c054806b0e5e276421e81b103c23bf45224071832a07c2036c23f0056065401c81830dda00140f5805b809e1a0c08d862300b601149da81930142243c0e9405b82c6017c0a34039805605940278683000e057407284f109ce00e408d860b03ca26cc4ec804f0d0601140d6911880a3101c4ec4039809e001c27884e702aa473430580b5136602044ec402b80721a0c4c2802b00fe1f8c3f4823f02ca013c00380510dda082439a872f10aa1a440be809d020e027cb668a5080a302cc015c5f5047e013c341811b07ee00ac01c807500a253443bc8573004e0b2c0ad83d91bda034a028d05502cd012e0b98dc280571a0c027811b130a1f8c3f48007047e00ac01cc19503060822015c00307ee05940d380a32dd6174c165885504b61a7485087a90245009e0158db9004e053c6e9402b804e0a3c01582dd022900ae1478dd50096009c6dc833304f2375c3328271000637743938dd90d1200e4059802b0fa625844b191c322ae23ac34f80dd06be464c6e88449147e35dc20095b11b62376c114818680571a246eb866504e21fbc3fd8ddb29a2364402d87ad0d3e254c4aa88cd12b629ac0288dc90726464cad8802a80a353446c8827106d627441d18db104861de420080510055016e356868900063774138885527de20946e4870506d625ac47380e88073375c6dc80031bba1c9c6ec86ad0d12009c19982790cca09c434e8039035e1434383896d12d621ec4ad8a6b0d9e1fbc3fd8ddb29a2364402d8bcf10aa2dd49f789ff10823724587816906d60864078405b9bae09c43fd8ddb29a236443f9895b14d61ab40018ddd004e2144001807700e2035c04b893508ca27fc3ca893b0176157c3bc836b074500e66eb86ad00063774138802709a61b444ae896112c6253443d88eb0e0a209402d835f10b6090c06e87ef0ff621546ed877929a229b408d80d71b2237246e88039044603ca02dc2711bae00040328257057a1fec2078dda809736e46ea8dd7051e0fdc11f823d0476009c0018ddd0e4e376403b80710096016c0d784bf034214340158401298236c405593e080b71ab4344866504e2134c00086d104ae25744b087fb128e470c6ed873722821eb4aa6404b80e201dc6eb8dd90d5a1a246dc8271047e1994a5387ed01ee1fbc3fd8953127202546ed894711921cdc19b954d0e06016c04b4027845a012c6bb806d019e456c463887510c609c40138db1051e13fc6eb81510ff237746dc8dd50cca29ac6ec87270012063c13c833c80db009c6d8828f09fe375c0258d7709a6136c0158dd30d06013c0ce404b804e36c4200828e804f09c40d98dd5051e01b46ed8027032a0b746eb87fb04ae061404587271ba217ac0f74027845a0ac40d9828f000a19f435b8d7700da376c6dc82710d2a198405780271b220e141d18977044a0d3cb8f8dce804f012c1c8816f06920e8c01381970596174c3a882570dea022cbaf40af80da376c0d982b104e237241b683a3044a09dc6d7971e80db0ac40d9828f17e609c45f88681015e089411d82ad0d2a06e400286b70cc20d8c39e873f1b920eac16881e7074601bc036836b0b6e36442ba819e83730a3c05782791b720b746eb81b911a636220dcc1b3051e0b746eb8195015e0ab411d82251b72054c16a83272366374c03281a105de135c6e78dd10776083494a91ce815f06e46eb81b31b7209c416e94d11aee3644057965d10da23341078af5271236220dcc1b31b720ac43648037081e53441af839307ee36446e4828902d22bd46c48277146a5c7c45983a7119e0d0a0d9cdd91b720bcca628dd905e6538a0cec4bf0335063e57a82490e5d060609e805c802b00542fe4093802a024a0bfc015038105b600a825c82b700540bf4159802a0b9a0a8c015093d04de00a83ee826b00542224131802a10b2095c0150865048e00a81b2821f0054183410d802a178a082c0151dbd040e00a83d281ff00542fb40f3802a59e2078c015030103a600a841681bb005420d40c9802a0322067c015019d035e00a8ae681a7005456e40bb802a2b92044c01514e501de00a89c280e300544e04065802a2b3a02ec0151549015e07b81ba808f05bc02e40318cae193400087350e5e4f1438986910d2621540188505003649ac027815900ae046c31185070bf213242db8a45136a111c1a98410806319343978695172200c4154864d17221cbc389869500621cd40008657278a215434986910caa0564023819501b2015c64a816700e217642db8309148a072414f4057800201ec08180e90db100c61668015032a0fdc7818ae70a762b8a000c0010dea1cbc000805700ca003c37a813504220c7416f857302b611b426485ff0d221a4c0188a45053d019600080571722003c31386f500ca01dc28080e9063a0fd203bc05700022e44032807f001e1bd410884ed063a029408140658002015c37a80e1032a19340078627094e32543a4831d0a4a03cc0b385cd0ba61cbc38986910d2601c42db40578e92000437a805700ca0b7c09a84c709b2077c027801a80cb)))) (q (q (ReplayFast.packedGroup 6 0x30408b8c951e05007601980050dea00bc1fb81670e5e000400e8237003e03e41458f8d2875007e00086f50c4e001400f83b3221620dcb63401d800200140a1801f01610016019852f004a0fdc02780270a92000c00280010b0600e2002c033000a00941fb80b300ea000c013801909f2013c07080d904ae00746e38dc1009609b200ec033000a038401283f7004e152411b8837003a4a82012c0050056038406c80330a92014c06880250746095c0e6819917ca50b40d4891d059619443a8812d005204ac090843f023d0096068800501b20384043802503521524019823703c6010c41b4053800a152407080d9006608fc0e5823f02ce08dc0298059106e04840348a7480b304ec04382ae80a7274c0758a5f02760c5c2cf80872a65013e0b380328057001400084f909ee00ac1fa811110861dfc29780330a9200e61f68065021e08c405d809522aa025a015c00509f2000411f8293001204644f086850845009e015802700020d7c3f7800509f200cc26980b300ea014c1958e01158202e2013c033000a00ac0b384f901c2036412b8549016601d401c869d059604bc025829d004d012e2ec827917da2fac02587c5051e0a24ad8851900b100e603a852f0071012601986f7046d00ae02782790056001400180e10066100405981a704020cbc393812f0af20b2c34e8139208100ae00280e10066017c05180b280330ccc032400b8efa0002002c5490032002c1fb803302ce08dc0d5806704ae012400480b30dda128c00d800524fe5b1c11f80bd0056109c1d18061123a0b2c095926103b9006601980139b4208da005c0b30a9200cc0b3823700ce012400486ed09465b1c03a827902ce08dc0d5800b0032004c051806c801701d40b382370356002c036c91d04ae14bc165869d0071019e024800900661bd4000862724b6128c8bb8b5d2e9602cc36b801b000a08fc1fb8053046e02fc01580b480c347646b680670241014611b8032809f0af40e540498066010e3fa82368073000c04a80d703fa516a019c183006500de02f80fd279e0092019c19500631bb4017c0390a09007603081ab013d004618f80368013002407a8007051d002600382d3006600c4003801d0022012402180a7001205dc00d807904161ca4093802f1b42000c04980d68013001c019801d0092010c0538009035e18cc11b801b00f2059c105867b2a7206ac0928da10ba616ca00ec009000e007425f4033800e013c0198036809f01240e2404d87860ff494a4031802600c2022c21900b900c601980070062035400d4031806600c2004c04d00660024018c00705a600c2004c007001201340198039800e006a019c67b047100c600d8037009202da015c0bd0017017c090400982ae0a3a003c00902ce0024015800700da464c019872f00160ab4018804f0d0605f40ca9311097e041c2d8806f0f9e15dc4d983de8067001c015800905ba00c60b381628017001c015800b00da002404591930d062154018918900a100c61d1813510aa0b2c12b83a30ea209e40139099203a027419e88c110de00c427f84012146397c26d80ce806306f40c0400780da022c12b83a3001214bc0188103000e0b2c06b960701a5001e003806d23260024015804f0d0605f4019800b13b218dc3e28167055a0e2c01c89db148a13bc0f087528073035407e8078806700244ec806d0062013c341817d0016464c393872910ca159400189bd05f20d9c16280d72a8a024a018c04f0d0601b40458009001600cc0be800713b206dc018863701a216dc25f80ca8067215439387e925da2762018c79f0f4e2152015c00900560344a3e402b8d0601b48c9800904f2013c0158167013612fc269819513b236840818e5900624062015c00902ce1a0c0369193009e026c25f811b0c460654376880501ae14dc04a400b800601b4004919304f2013c34181670016134c0ca802b1cc2407c018caaf019d00ae1d18103026a05f491e400b80da464c0048167009e1a0c25f819b0e6a0b740474009801201b40158077123a248c0e6400980da464c015800b001213d42798683009e01140598005023621948db82c7033100ae036808b04ae0e8c16587510016002427a84f30d06013c0229193030602cc08d807701da15f47228149028a3602004c06d2326002c341804f0056046c018800923f207b4022847c80631bb4005400980161bb4036808b0062101432893ef00da002c03b8683009e01148c9847700120364061400996ae002401c403180da002c8c9804f0d0600ac08d80330c461d942dc80312dba2942015c06d23261a0c027804506f600aa018c0310a0e131c330409da132053480e400b80da464c341804f097e0dec022930900da464c341804f097e01fc1bd930d0016349a045c001011501de0369193023a08dc341804f00da464c1bd84bf0236021c02281ab027607440c58a510e0205ea036c06d00ee01fe0c082ca80db01b40d5801f2622064c341804f097e02940e84077803e4c449a1806d803e4c44027808b00da095c006c23f07ee27640b380890006003412a806b00ca08d49c3809680e3008c08480d528620584042802480d710e4035406d803e4c44341804f097e022c003823f07ee056c052816500da000c4ec8a591b42566409b8f9e80db215407393c503462762035d52502124f3c0da822a801b) (q (ReplayFast.packedGroup 5 0x26c048801700d60192011c0d701a60b2c0958793030259c40858004803b00041d1803b001e00b409580e28023000406b8003001a0e8c00c80d3034205dc0cd80950b861bc400d893b127e03bc89a894f003a095c00782cb00222aea00ec3a32ca20b2c2b2809723da1d5402e8015a4c60192006c001002a08fc1fb8025012a090c00c80d30342000c06b801d033611ec2e186f1003624fc077894f120e01e4918807305961b7c00780bb04ae4d0c006401d8002005411f802501ae001400180950486068400c816302be03bc00d8017004600dc102801d01be140c6158f94804b05dc0b1815f00be042c0808028802b0d7c0e28025002a058c0af805f017a009c085802980ba04f44ec813f0595005e00b89d8804f0d7c0128015038a000404a815f01de058c0d0800301ae006c00b809113b20134050401b819a197a00ac001034212dc12b861d00361b2429781770336002439480950006035c70584c30b86509449d893d1222243432f8b5109c605c405680c908aa456c00a88c71e620bfc19d40258002068425b82570c3a006c364835f0032034c0ba80270a5e05dc0cd8729004a025400180d7006a130c2e19425017624ec49e819312222434044865f09c605c40d280ef08aa01e400a80730106018c7858f31038e0a0c1fb4027896e006c36481c502c6057c01f80a1031205bc0c6816b0112009c085804501ad009e00082bd017602f4077807303420254a6492270786101c00e842702b1009600081750342006c0e2817703361ca404a803501760b0c4c940199b42006403f401f82ee089a00ec001270e025c001800f0336007c02b8161012a0434084801c803f000404b8003010a02440f08071012a043400ec70300c900666d0805d01ae000c00c821901110066000879f034249e408e8081002e02348c185d902ea104c95480bb03220354161824680231d1c3a8875704ae02ec3128ad0800b0004002400b802e015a003c07b03b100160d085330129000600280310022002c00c80d901c200cc11b89db086a0004663828b15ea4a82000c019000a00cc11b86ed01c210d40f2800708021c4414d8001072259d402340018032001401982370dda1cd40b380d901c2276c00588350002461442a4011800a00cc376800b00320364070823713b60ca400880070766081a00cc0d901c201444ed90fe8017001410b4001800a1bd4000862700660074024801907ee08fc1fa876b00160094397401d800a1bd400086270e5e007411f801f07ea1dac005802584ca331a00fc23f0975007600286f50e6a1cbc1f6800100660fdc00e95c10e1a1c4c4f0805b0fc20844388885b0282) (ReplayFast.packedGroup 4 0x400c81a101a6000c06b800b012a001402e800d012e34fc10e8064801b0034002922f00b90016005809501ae001400c807d002300040fb81a10986035c308862b0006034c04b81310f2e04f4165800f04ae1f5c8f68371134626942c3858923c217b40fc929a8017000400680d70032034c0d081770022017409e82cb001e03ec0058257012e04c429e85c30959004600681ab02164a82006c9d901ae000c006801901a600440bb8153012a00546b68096802b00040d08d3f0029004600080d70006003406281a10032004400b80950216007c1359431007a044c0bc40178de224f4486893b122214f430884c316a2138c37c86c90e5d004600080d70112171c0d0861100060034062801901a6005c04a8005098655cc49e893f121a253c27186c900360b2c02a801121f60294082401b8002000c007938704e60432008c00101ae005c0d080890b8e000c04a95730032034c16b801100aa095a00bc00d0216007c0949431007a02141d840118002006406987930342035c3088003001a031404a8005098655cc511893b127a244448684e109c611443fd83b50082052a006c001001a0e8c00c80d30342035c008816302be03bc00e82570046159404b879700360254117810b01fe005c29e857a8037000404b80d70006034c0d0801b1a7e))) (q (q (ReplayFast.packedGroup 3 0x25c00782570eaa368406940178002035c00385c3034218440028237002a019400b800d012e000c16587910032095c01d801b01a610ac139939c8037000400180d703421bc449e86a901323e340b683a28033000404b82cb0f22035c0d086f1127644d403287ef25463dd442a82fd2075001e0008017000a08dc0d581a101ae0054032800d012e000c12592d3000e509449d91350032004c12b875501a5001e12580d70c6617142dd82cb0176001c06383508027004c00240198002005c1198202802b010c002400d801a0054005401782ce001200ac00503461c5421e87e900420182006c005135a08da005c237000b) (ReplayFast.packedGroup 2 0x4c06982810eaa095c0048015017605b44ff92a902660e8a00ac0030ba6160cbaf8dcb0745002e545800a801f00040bf8004800f000400680970342000c002801500ca001c04a810f0e06599449d80d7021a55cc00785c50595001e00a8005046e001c00b80198002000c06b81a10de224ec89a8065001a)) (q (ReplayFast.packedGroup 1 0x19400780110fea0172003c00502ce0004001800f000e03dc0d080d70de224fc4a7893d0d5224ec89a85c3001a025c002800b00ca086c02e80190596) (ReplayFast.packedGroup 0 0x800d012e06840018005000e025400980d309be)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39849 : (runProg 6 (evenMask 217) (s39849,get4 s39849 0) p39849).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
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
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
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
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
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
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6445 := (m.poolC false [20, 63] [40] 0 0 (by decide))
  have Z6447 := (m.poolC false [20, 63] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 54] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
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
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 39, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h22 h32 h78 h81 h88 h92 h93 h96 h112 h116 h120
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s39849 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3182,Z7629,(R u1 Z3 1)⟩,⟨Z750,Z4624,Z750,Z750⟩,⟨(R u93 Z1507 93),(R Z6012 u116 116),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u109 Z2323 109),(R Z6874 u116 116),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z172,Z3434,(R Z7739 u92 92),Z172⟩,⟨Z993,(R (R (R Z4956 u22 22) u32 32) u96 96),Z993,Z993⟩,⟨(R u107 Z1815 107),Z6326,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2557 113),Z7036,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z330,Z3641,Z330,Z330⟩,⟨Z1160,(R (R Z5237 u32 32) u96 96),Z1160,Z1160⟩,⟨Z1990,Z6532,Z1990,Z1990⟩,⟨Z2805,Z7402,Z2805,Z2805⟩⟩,⟨⟨Z482,Z3858,Z482,Z482⟩,⟨Z1324,(R (R Z5609 u32 32) u96 96),Z1324,Z1324⟩,⟨Z2203,Z6729,Z2203,Z2203⟩,⟨Z2992,(R Z7505 u88 88),Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3209,(R Z7653 u88 88),(R u65 Z30 65)⟩,⟨(R u16 Z792 16),(R (R Z4774 u32 32) u96 96),(R u16 Z792 16),(R u16 Z792 16)⟩,⟨(R u93 Z1554 93),Z6114,(R u93 Z1554 93),(R u93 Z1554 93)⟩,⟨(R u45 Z2339 45),Z6944,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z189,Z3496,(R (R Z7762 u92 92) u116 116),Z189⟩,⟨Z1009,(R Z5057 u78 78),Z1009,Z1009⟩,⟨Z1859,Z6372,Z1859,Z1859⟩,⟨(R Z2650 u56 56),(R Z7140 u116 116),(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨Z349,Z3708,Z349,Z349⟩,⟨Z1190,Z5337,Z1190,Z1190⟩,⟨Z2038,(R Z6568 u92 92),Z2038,Z2038⟩,⟨Z2839,(R (R Z7424 u88 88) u92 92),Z2839,Z2839⟩⟩,⟨⟨(R Z511 u78 78),Z3883,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R Z1355 u92 92),(R (R Z5671 u32 32) u96 96),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u107 Z2229 107),Z6787,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u107 Z3037 107),Z7531,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3263,(R (R Z7681 u88 88) u116 116),(R u65 Z64 65)⟩,⟨Z924,(R (R Z4816 u32 32) u96 96),Z924,Z924⟩,⟨Z1616,Z6166,Z1616,Z1616⟩,⟨(R u49 Z2491 49),(R Z6976 u88 88),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3546,(R Z7787 u116 116),(R u65 Z239 65)⟩,⟨Z1072,(R (R Z5090 u22 22) u78 78),Z1072,Z1072⟩,⟨Z1890,(R Z6430 u116 116),Z1890,Z1890⟩,⟨(R u113 Z2719 113),(R Z7205 u92 92),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z365,Z3761,Z365,Z365⟩,⟨Z1258,(R Z5418 u22 22),Z1258,Z1258⟩,⟨Z2064,Z6614,Z2064,Z2064⟩,⟨(R u113 Z2928 113),(R Z7444 u92 92),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u16 Z577 16),(R (R (R Z4149 u32 32) u78 78) u96 96),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1401,(R (R Z5771 u32 32) u96 96),Z1401,Z1401⟩,⟨(R u43 Z2246 43),(R (R Z6824 u88 88) u116 116),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3077,Z7563,Z3077,Z3077⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3326,Z7715,(R u65 Z116 65)⟩,⟨Z969,(R (R Z4866 u32 32) u96 96),Z969,Z969⟩,⟨Z1768,(R Z6216 u116 116),Z1768,Z1768⟩,⟨(R u113 (R Z2521 u81 81) 113),(R Z7000 u92 92),(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩⟩,⟨⟨Z292,Z3581,(R Z7836 u116 116),Z292⟩,⟨(R Z1142 u88 88),(R (R (R Z5149 u32 32) u78 78) u96 96),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1965,(R Z6486 u88 88),Z1965,Z1965⟩,⟨Z2770,(R Z7249 u92 92),Z2770,Z2770⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z3813,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1308,(R Z5482 u22 22),Z1308,Z1308⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6682 u116 116),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2972,Z7473,Z2972,Z2972⟩⟩,⟨⟨(R u109 Z657 109),Z4440,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1429,Z5962,Z1429,Z1429⟩,⟨(R u45 Z2306 45),Z6850,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u109 Z3139 109),(R Z7595 u92 92),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3189,(R Z7636 u88 88),(R u1 Z12 1)⟩,⟨(R Z773 u80 80),Z4734,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1514 93),Z6034,(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R u109 Z2327 109),Z6895,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z176,Z3458,(R Z7748 u92 92),Z176⟩,⟨Z997,(R (R Z4981 u32 32) u96 96),Z997,Z997⟩,⟨(R u107 Z1828 107),Z6338,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2576 49),Z7098,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z334,Z3656,Z334,Z334⟩,⟨Z1164,(R (R Z5270 u32 32) u96 96),Z1164,Z1164⟩,⟨Z1994,(R Z6540 u92 92),Z1994,Z1994⟩,⟨(R u120 Z2815 120),Z7408,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z488,Z3862,Z488,Z488⟩,⟨Z1333,(R (R Z5614 u32 32) u96 96),Z1333,Z1333⟩,⟨(R u43 Z2212 43),(R Z6738 u92 92),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2996,(R Z7510 u88 88),Z2996,Z2996⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3232,(R Z7657 u88 88),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4790,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1589,(R Z6130 u92 92),Z1589,Z1589⟩,⟨(R (R Z2381 u78 78) u112 112),Z6951,(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩⟩,⟨⟨Z193,Z3505,(R Z7768 u92 92),Z193⟩,⟨(R (R (R Z1037 u88 88) u92 92) u116 116),(R Z5074 u78 78),(R (R (R Z1037 u88 88) u92 92) u116 116),(R (R (R Z1037 u88 88) u92 92) u116 116)⟩,⟨Z1864,Z6386,Z1864,Z1864⟩,⟨(R Z2654 u56 56),Z7157,(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨Z353,Z3715,Z353,Z353⟩,⟨Z1194,(R (R Z5353 u32 32) u96 96),Z1194,Z1194⟩,⟨Z2046,(R Z6582 u116 116),Z2046,Z2046⟩,⟨(R u120 Z2880 120),(R Z7428 u88 88),(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨(R u107 Z542 107),Z3976,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1361,(R (R (R Z5756 u32 32) u96 96) u112 112),Z1361,Z1361⟩,⟨(R u107 Z2234 107),(R Z6796 u92 92),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u107 Z3045 107),Z7535,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3270,(R Z7687 u88 88),(R u65 Z68 65)⟩,⟨(R Z931 u81 81),Z4825,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6182,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2499 49),(R Z6982 u92 92),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R Z268 u22 22),Z3551,Z7793,(R Z268 u22 22)⟩,⟨(R u93 Z1082 93),(R (R Z5096 u22 22) u78 78),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 Z1925 109),Z6442,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2734,(R Z7227 u88 88),Z2734,Z2734⟩⟩,⟨⟨(R u16 Z370 16),Z3767,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨(R Z1279 u29 29),(R (R (R Z5433 u22 22) u32 32) u96 96),(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨(R u120 Z2078 120),Z6626,(R u120 Z2078 120),(R u120 Z2078 120)⟩,⟨Z2949,(R Z7450 u92 92),Z2949,Z2949⟩⟩,⟨⟨Z593,(R (R Z4172 u78 78) u112 112),Z593,Z593⟩,⟨(R Z1408 u92 92),(R (R Z5776 u32 32) u96 96),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u43 Z2250 43),(R Z6829 u92 92),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R Z3099 u116 116),(R Z7572 u88 88),(R Z3099 u116 116),(R Z3099 u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3357,Z7722,(R u65 Z126 65)⟩,⟨Z980,Z4901,Z980,Z980⟩,⟨Z1772,Z6230,Z1772,Z1772⟩,⟨(R u49 Z2525 49),Z7005,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z297 u78 78),Z3601,(R Z7845 u116 116),(R Z297 u78 78)⟩,⟨(R Z1147 u88 88),(R (R (R Z5154 u32 32) u78 78) u96 96),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1973,(R Z6496 u92 92),Z1973,Z1973⟩,⟨(R u120 Z2774 120),(R Z7255 u92 92),(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R u1 Z414 1),Z3818,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1312,(R (R Z5522 u32 32) u96 96),Z1312,Z1312⟩,⟨Z2155,Z6694,Z2155,Z2155⟩,⟨Z2978,Z7478,Z2978,Z2978⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4564 u32 32) u96 96),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1439 u32 32),Z5978,(R Z1439 u32 32),(R Z1439 u32 32)⟩,⟨(R u45 Z2310 45),Z6854,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7600 u116 116),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3200,(R Z7642 u88 88),(R u65 Z19 65)⟩,⟨(R u16 Z778 16),(R (R Z4753 u22 22) u78 78),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u93 Z1518 93),(R Z6056 u88 88),(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u45 Z2331 45),Z6933,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z180,Z3464,(R Z7753 u92 92),Z180⟩,⟨Z1001,(R (R Z5013 u32 32) u96 96),Z1001,Z1001⟩,⟨Z1838,Z6348,Z1838,Z1838⟩,⟨(R u113 Z2612 113),(R Z7112 u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z341,Z3680,Z341,Z341⟩,⟨Z1168,(R (R Z5275 u32 32) u96 96),Z1168,Z1168⟩,⟨Z2018,(R (R Z6550 u92 92) u116 116),Z2018,Z2018⟩,⟨(R u120 Z2819 120),(R Z7413 u92 92),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨Z500,Z3873,Z500,Z500⟩,⟨Z1341,Z5640,Z1341,Z1341⟩,⟨(R u43 Z2218 43),(R Z6754 u92 92),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u43 Z3005 43),(R Z7522 u92 92),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3237,(R (R Z7668 u88 88) u116 116),(R u1 Z40 1)⟩,⟨(R Z905 u22 22),Z4796,(R Z905 u22 22),(R Z905 u22 22)⟩,⟨(R (R Z1593 u29 29) u32 32),Z6140,(R (R Z1593 u29 29) u32 32),(R (R Z1593 u29 29) u32 32)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6958,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R u1 Z206 1),Z3519,Z7776,(R u1 Z206 1)⟩,⟨Z1042,(R Z5080 u78 78),Z1042,Z1042⟩,⟨Z1876,Z6396,Z1876,Z1876⟩,⟨(R u49 Z2687 49),Z7191,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z357,Z3722,Z357,Z357⟩,⟨(R Z1198 u88 88),(R (R Z5376 u32 32) u96 96),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2050,Z6594,Z2050,Z2050⟩,⟨(R u120 (R Z2890 u88 88) 120),(R Z7433 u88 88),(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4009 u32 32) u96 96),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1371,(R (R Z5761 u32 32) u96 96),Z1371,Z1371⟩,⟨(R u107 Z2238 107),(R Z6808 u92 92),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3063,Z7545,Z3063,Z3063⟩⟩⟩,⟨⟨⟨Z87,(R u120 Z3295 120),(R (R Z7692 u92 92) u116 116),Z87⟩,⟨Z936,(R (R Z4839 u32 32) u96 96),Z936,Z936⟩,⟨Z1731,(R Z6194 u92 92),Z1731,Z1731⟩,⟨(R u113 Z2508 113),Z6990,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z272 u22 22),Z3559,Z7815,(R Z272 u22 22)⟩,⟨Z1127,(R Z5106 u78 78),Z1127,Z1127⟩,⟨Z1939,(R Z6458 u88 88),Z1939,Z1939⟩,⟨(R (R Z2757 u22 22) u56 56),(R Z7238 u92 92),(R (R Z2757 u22 22) u56 56),(R (R Z2757 u22 22) u56 56)⟩⟩,⟨⟨Z380,Z3774,Z380,Z380⟩,⟨(R u93 Z1286 93),(R (R (R Z5464 u22 22) u32 32) u96 96),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u120 Z2085 120),Z6642,(R u120 Z2085 120),(R u120 Z2085 120)⟩,⟨Z2959,(R Z7456 u116 116),Z2959,Z2959⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R (R Z4216 u32 32) u96 96),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨Z1415,(R (R (R Z5781 u32 32) u96 96) u112 112),Z1415,Z1415⟩,⟨(R u107 Z2271 107),(R Z6841 u92 92),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R (R Z3103 u92 92) u116 116),(R Z7578 u92 92),(R (R Z3103 u92 92) u116 116),(R (R Z3103 u92 92) u116 116)⟩⟩⟩,⟨⟨⟨Z139,Z3375,Z7731,Z139⟩,⟨(R Z984 u81 81),(R Z4907 u78 78),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1779,Z6300,Z1779,Z1779⟩,⟨(R u49 Z2529 49),Z7019,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z308,Z3606,Z308,Z308⟩,⟨Z1151,(R Z5158 u78 78),Z1151,Z1151⟩,⟨Z1980,Z6512,Z1980,Z1980⟩,⟨Z2778,Z7263,Z2778,Z2778⟩⟩,⟨⟨(R u65 Z446 65),Z3825,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1316,(R (R Z5545 u32 32) u96 96),Z1316,Z1316⟩,⟨Z2178,Z6710,Z2178,Z2178⟩,⟨Z2984,Z7486,Z2984,Z2984⟩⟩,⟨⟨(R u16 Z685 16),(R (R (R Z4572 u32 32) u96 96) u112 112),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨(R u93 Z1496 93),(R Z5990 u92 92),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2314 109),Z6866,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3162,Z7611,Z3162,Z3162⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3205,(R (R Z7646 u88 88) u92 92),(R u65 Z24 65)⟩,⟨(R u16 Z784 16),(R Z4760 u78 78),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R (R (R Z1541 u22 22) u29 29) u32 32),(R Z6082 u116 116),(R (R (R Z1541 u22 22) u29 29) u32 32),(R (R (R Z1541 u22 22) u29 29) u32 32)⟩,⟨(R u45 Z2335 45),Z6939,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z185,Z3489,(R Z7757 u92 92),Z185⟩,⟨Z1005,(R (R Z5018 u32 32) u96 96),Z1005,Z1005⟩,⟨Z1850,(R Z6362 u92 92),Z1850,Z1850⟩,⟨(R u113 Z2617 113),(R Z7131 u92 92),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z345,Z3686,Z345,Z345⟩,⟨Z1186,(R Z5324 u22 22),Z1186,Z1186⟩,⟨Z2026,(R Z6558 u92 92),Z2026,Z2026⟩,⟨(R u120 Z2823 120),Z7420,(R u120 Z2823 120),(R u120 Z2823 120)⟩⟩,⟨⟨(R Z507 u78 78),Z3878,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1351,(R (R Z5666 u32 32) u96 96),Z1351,Z1351⟩,⟨(R u43 Z2225 43),Z6780,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u107 Z3028 107),(R Z7527 u92 92),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3258,(R Z7676 u88 88),(R u1 Z44 1)⟩,⟨Z920,(R Z4800 u22 22),Z920,Z920⟩,⟨(R u93 Z1612 93),Z6154,(R u93 Z1612 93),(R u93 Z1612 93)⟩,⟨(R u16 Z2454 16),Z6970,(R u16 Z2454 16),(R u16 Z2454 16)⟩⟩,⟨⟨(R u65 Z227 65),Z3525,Z7781,(R u65 Z227 65)⟩,⟨(R (R Z1067 u22 22) u29 29),(R Z5085 u78 78),(R (R Z1067 u22 22) u29 29),(R (R Z1067 u22 22) u29 29)⟩,⟨(R Z1886 u116 116),(R Z6410 u92 92),(R Z1886 u116 116),(R Z1886 u116 116)⟩,⟨(R u113 Z2712 113),Z7195,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u16 Z361 16),Z3756,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨(R (R Z1224 u22 22) u56 56),(R (R Z5381 u32 32) u96 96),(R (R Z1224 u22 22) u56 56),(R (R Z1224 u22 22) u56 56)⟩,⟨Z2056,Z6600,Z2056,Z2056⟩,⟨(R u49 Z2902 49),Z7438,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u107 Z558 107),Z4076,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1385,(R (R Z5766 u32 32) u96 96),Z1385,Z1385⟩,⟨Z2242,(R (R Z6819 u88 88) u92 92),Z2242,Z2242⟩,⟨Z3072,Z7554,Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3320,Z7702,(R u1 Z100 1)⟩,⟨Z959,(R (R Z4861 u32 32) u96 96),Z959,Z959⟩,⟨Z1748,Z6206,Z1748,Z1748⟩,⟨(R u113 Z2513 113),(R Z6995 u92 92),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z283,Z3572,(R Z7826 u116 116),Z283⟩,⟨Z1138,(R (R (R Z5117 u32 32) u78 78) u96 96),Z1138,Z1138⟩,⟨Z1956,(R (R Z6476 u88 88) u116 116),Z1956,Z1956⟩,⟨(R u120 Z2762 120),Z7242,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z3799,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u93 Z1293 93),(R (R (R (R Z5468 u22 22) u32 32) u96 96) u112 112),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u120 Z2094 120),(R Z6674 u116 116),(R u120 Z2094 120),(R u120 Z2094 120)⟩,⟨Z2964,Z7461,Z2964,Z2964⟩⟩,⟨⟨Z618,Z4376,Z618,Z618⟩,⟨Z1422,(R (R Z5788 u32 32) u96 96),Z1422,Z1422⟩,⟨(R u107 Z2278 107),(R Z6845 u92 92),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u45 Z3117 45),Z7587,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩⟩,⟨⟨⟨Z162,Z3412,(R Z7735 u92 92),Z162⟩,⟨Z989,(R (R Z4927 u32 32) u96 96),Z989,Z989⟩,⟨Z1784,(R Z6310 u92 92),Z1784,Z1784⟩,⟨(R u113 Z2553 113),Z7026,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z321,Z3633,Z321,Z321⟩,⟨Z1155,(R Z5203 u112 112),Z1155,Z1155⟩,⟨Z1985,Z6522,Z1985,Z1985⟩,⟨Z2787,Z7289,Z2787,Z2787⟩⟩,⟨⟨Z472,Z3842,Z472,Z472⟩,⟨Z1320,(R (R Z5550 u32 32) u96 96),Z1320,Z1320⟩,⟨Z2199,Z6722,Z2199,Z2199⟩,⟨Z2988,(R Z7496 u116 116),Z2988,Z2988⟩⟩,⟨⟨(R u16 Z726 16),Z4592,(R u16 Z726 16),(R u16 Z726 16)⟩,⟨(R u93 Z1500 93),Z6002,(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨(R u109 Z2319 109),Z6870,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3173,Z7622,Z3173,Z3173⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3183,Z7630,(R u1 Z4 1)⟩,⟨Z764,(R Z4676 u112 112),Z764,Z764⟩,⟨(R u93 Z1509 93),Z6014,(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R u109 Z2324 109),(R Z6889 u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z173,Z3451,(R Z7740 u92 92),Z173⟩,⟨Z994,(R Z4960 u22 22),Z994,Z994⟩,⟨(R u107 Z1818 107),Z6328,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2558 113),(R Z7070 u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z331,Z3652,Z331,Z331⟩,⟨Z1161,(R (R Z5248 u32 32) u96 96),Z1161,Z1161⟩,⟨Z1991,(R Z6534 u92 92),Z1991,Z1991⟩,⟨Z2807,Z7405,Z2807,Z2807⟩⟩,⟨⟨Z483,Z3859,Z483,Z483⟩,⟨Z1325,(R (R Z5610 u32 32) u96 96),Z1325,Z1325⟩,⟨Z2204,Z6730,Z2204,Z2204⟩,⟨Z2993,(R Z7506 u88 88),Z2993,Z2993⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3210,(R Z7654 u88 88),(R u65 Z32 65)⟩,⟨(R u16 Z795 16),Z4781,(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z1563,Z6118,Z1563,Z1563⟩,⟨(R u109 Z2360 109),Z6945,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z190,Z3498,(R Z7764 u92 92),Z190⟩,⟨Z1014,(R Z5059 u78 78),Z1014,Z1014⟩,⟨Z1861,Z6374,Z1861,Z1861⟩,⟨(R Z2651 u56 56),Z7141,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z350,Z3710,Z350,Z350⟩,⟨Z1191,Z5338,Z1191,Z1191⟩,⟨Z2041,Z6570,Z2041,Z2041⟩,⟨(R u120 Z2868 120),(R Z7425 u88 88),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z512,Z3884,Z512,Z512⟩,⟨(R Z1356 u92 92),(R (R Z5753 u32 32) u96 96),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u107 Z2230 107),(R Z6788 u116 116),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u107 Z3041 107),Z7532,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3264,(R Z7684 u88 88),(R u65 Z65 65)⟩,⟨Z926,(R Z4821 u112 112),Z926,Z926⟩,⟨Z1617,Z6174,Z1617,Z1617⟩,⟨(R u49 Z2492 49),(R (R Z6977 u88 88) u116 116),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z244,Z3547,(R Z7788 u116 116),Z244⟩,⟨(R u93 Z1076 93),(R (R (R (R Z5092 u22 22) u32 32) u78 78) u96 96),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u45 Z1892 45),Z6434,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2720 113),Z7212,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z366,Z3762,Z366,Z366⟩,⟨(R Z1275 u29 29),(R (R (R Z5421 u22 22) u32 32) u96 96),(R Z1275 u29 29),(R Z1275 u29 29)⟩,⟨Z2067,Z6618,Z2067,Z2067⟩,⟨(R u113 Z2934 113),(R Z7445 u92 92),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z579,(R (R (R Z4151 u32 32) u78 78) u96 96),Z579,Z579⟩,⟨Z1403,(R (R Z5772 u32 32) u96 96),Z1403,Z1403⟩,⟨(R u43 Z2247 43),(R Z6825 u88 88),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3078,Z7564,Z3078,Z3078⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3328,Z7717,(R u65 Z117 65)⟩,⟨Z970,(R (R Z4867 u32 32) u96 96),Z970,Z970⟩,⟨Z1769,Z6218,Z1769,Z1769⟩,⟨Z2522,Z7002,Z2522,Z2522⟩⟩,⟨⟨(R Z294 u78 78),Z3582,Z7839,(R Z294 u78 78)⟩,⟨(R Z1143 u88 88),(R (R (R Z5150 u32 32) u78 78) u96 96),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1967,(R Z6488 u88 88),Z1967,Z1967⟩,⟨(R u120 Z2771 120),(R Z7250 u92 92),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z3814,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1309,(R Z5485 u22 22),Z1309,Z1309⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6684 u116 116),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2973,(R Z7474 u116 116),Z2973,Z2973⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4476 u32 32) u96 96),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1433,Z5972,Z1433,Z1433⟩,⟨(R u45 Z2307 45),(R Z6851 u116 116),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7596 u92 92),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3195,(R Z7637 u88 88),(R u1 Z14 1)⟩,⟨(R Z774 u80 80),(R (R Z4741 u32 32) u96 96),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1515 93),Z6044,(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R u109 Z2328 109),Z6902,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z177,Z3460,(R (R Z7749 u92 92) u116 116),Z177⟩,⟨Z998,Z4982,Z998,Z998⟩,⟨(R u107 Z1830 107),Z6340,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2579 49),Z7106,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z335,Z3671,Z335,Z335⟩,⟨Z1165,(R (R Z5271 u32 32) u96 96),Z1165,Z1165⟩,⟨Z1995,(R Z6542 u92 92),Z1995,Z1995⟩,⟨(R u120 Z2816 120),Z7410,(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨Z489,Z3863,Z489,Z489⟩,⟨Z1338,(R (R Z5615 u32 32) u96 96),Z1338,Z1338⟩,⟨(R u43 Z2213 43),Z6739,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2997,(R Z7511 u88 88),Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3234,(R Z7659 u88 88),(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4791,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1590,(R Z6132 u92 92),Z1590,Z1590⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6952,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z194,Z3506,Z7770,Z194⟩,⟨(R (R Z1038 u88 88) u116 116),(R Z5076 u78 78),(R (R Z1038 u88 88) u116 116),(R (R Z1038 u88 88) u116 116)⟩,⟨Z1867,Z6388,Z1867,Z1867⟩,⟨Z2681,(R Z7166 u116 116),Z2681,Z2681⟩⟩,⟨⟨Z354,Z3716,Z354,Z354⟩,⟨(R Z1195 u88 88),(R (R Z5373 u32 32) u96 96),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2047,(R Z6584 u116 116),Z2047,Z2047⟩,⟨(R u120 (R Z2887 u116 116) 120),(R (R Z7429 u88 88) u116 116),(R u120 (R Z2887 u116 116) 120),(R u120 (R Z2887 u116 116) 120)⟩⟩,⟨⟨(R u107 Z545 107),(R Z3980 u78 78),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1362,(R (R Z5758 u32 32) u96 96),Z1362,Z1362⟩,⟨(R u107 Z2235 107),Z6797,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3047,Z7538,Z3047,Z3047⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3276,(R Z7688 u92 92),(R u65 Z69 65)⟩,⟨(R Z932 u81 81),(R (R Z4828 u32 32) u96 96),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6186 u88 88),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2505 49),Z6985,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z269,Z3553,Z7795,Z269⟩,⟨(R u93 Z1083 93),(R (R Z5099 u22 22) u78 78),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z1930 109),Z6445,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2742,(R (R Z7228 u88 88) u92 92),Z2742,Z2742⟩⟩,⟨⟨(R u16 Z371 16),Z3769,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R u93 Z1281 93),(R Z5435 u22 22),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2079,Z6628,Z2079,Z2079⟩,⟨Z2950,(R Z7451 u92 92),Z2950,Z2950⟩⟩,⟨⟨Z606,(R Z4184 u78 78),Z606,Z606⟩,⟨(R Z1409 u92 92),(R (R Z5777 u32 32) u96 96),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u43 Z2251 43),Z6833,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R (R Z3100 u92 92) u116 116),(R (R Z7573 u88 88) u116 116),(R (R Z3100 u92 92) u116 116),(R (R Z3100 u92 92) u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3359,(R Z7724 u116 116),(R u65 Z127 65)⟩,⟨Z981,(R Z4904 u78 78),Z981,Z981⟩,⟨Z1774,Z6294,Z1774,Z1774⟩,⟨(R u49 Z2526 49),Z7006,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z298 u78 78),Z3602,Z7851,(R Z298 u78 78)⟩,⟨Z1148,(R (R (R Z5155 u32 32) u78 78) u96 96),Z1148,Z1148⟩,⟨Z1975,Z6498,Z1975,Z1975⟩,⟨(R u120 Z2775 120),(R Z7256 u92 92),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R u65 Z434 65),Z3820,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1313,(R (R Z5542 u32 32) u96 96),Z1313,Z1313⟩,⟨Z2175,Z6698,Z2175,Z2175⟩,⟨Z2979,(R Z7480 u116 116),Z2979,Z2979⟩⟩,⟨⟨(R u16 Z674 16),(R (R Z4568 u32 32) u96 96),(R u16 Z674 16),(R u16 Z674 16)⟩,⟨(R u93 Z1493 93),(R Z5982 u88 88),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2311 45),Z6855,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7602,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3201,(R (R Z7643 u88 88) u92 92),(R u65 Z20 65)⟩,⟨(R u16 Z779 16),(R Z4754 u78 78),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1519,(R Z6062 u92 92),Z1519,Z1519⟩,⟨(R u45 Z2332 45),(R Z6934 u88 88),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z181,Z3465,(R (R Z7754 u92 92) u116 116),Z181⟩,⟨Z1002,(R (R Z5014 u32 32) u96 96),Z1002,Z1002⟩,⟨Z1844,Z6350,Z1844,Z1844⟩,⟨(R u113 Z2613 113),(R Z7116 u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z342,Z3682,Z342,Z342⟩,⟨Z1173,(R (R Z5276 u32 32) u96 96),Z1173,Z1173⟩,⟨Z2020,(R (R Z6552 u92 92) u116 116),Z2020,Z2020⟩,⟨(R u120 Z2820 120),Z7416,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z501,Z3874,Z501,Z501⟩,⟨Z1342,(R (R Z5663 u32 32) u96 96),Z1342,Z1342⟩,⟨(R u43 Z2222 43),Z6755,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u43 Z3009 43),(R Z7524 u92 92),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3242,(R Z7672 u88 88),(R u1 Z41 1)⟩,⟨(R Z906 u22 22),Z4797,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u93 Z1609 93),Z6142,(R u93 Z1609 93),(R u93 Z1609 93)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6962,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3521,(R Z7777 u116 116),(R u65 Z221 65)⟩,⟨(R (R Z1063 u22 22) u29 29),(R Z5081 u78 78),(R (R Z1063 u22 22) u29 29),(R (R Z1063 u22 22) u29 29)⟩,⟨Z1878,(R Z6402 u88 88),Z1878,Z1878⟩,⟨(R u49 Z2688 49),(R Z7192 u92 92),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u16 Z358 16),Z3733,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1207,(R (R (R Z5377 u32 32) u96 96) u112 112),Z1207,Z1207⟩,⟨Z2051,Z6597,Z2051,Z2051⟩,⟨(R u120 (R (R Z2891 u88 88) u116 116) 120),(R Z7434 u92 92),(R u120 (R (R Z2891 u88 88) u116 116) 120),(R u120 (R (R Z2891 u88 88) u116 116) 120)⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4011 u32 32) u96 96),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1381,(R (R Z5762 u32 32) u96 96),Z1381,Z1381⟩,⟨(R u107 Z2239 107),Z6809,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3065,Z7549,Z3065,Z3065⟩⟩⟩,⟨⟨⟨Z88,(R u120 Z3301 120),(R Z7694 u92 92),Z88⟩,⟨Z941,Z4846,Z941,Z941⟩,⟨Z1742,(R Z6196 u92 92),Z1742,Z1742⟩,⟨(R u113 Z2509 113),Z6991,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z273 u22 22),Z3560,(R Z7818 u116 116),(R Z273 u22 22)⟩,⟨Z1128,(R Z5108 u78 78),Z1128,Z1128⟩,⟨Z1943,(R Z6460 u88 88),Z1943,Z1943⟩,⟨(R (R Z2758 u22 22) u56 56),Z7239,(R (R Z2758 u22 22) u56 56),(R (R Z2758 u22 22) u56 56)⟩⟩,⟨⟨Z383,Z3793,Z383,Z383⟩,⟨(R u93 Z1287 93),(R (R (R Z5465 u22 22) u32 32) u96 96),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u120 Z2087 120),Z6646,(R u120 Z2087 120),(R u120 Z2087 120)⟩,⟨Z2960,Z7458,Z2960,Z2960⟩⟩,⟨⟨(R Z615 u92 92),(R (R Z4276 u32 32) u96 96),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1416,(R (R (R Z5782 u32 32) u96 96) u112 112),Z1416,Z1416⟩,⟨(R u107 Z2272 107),(R Z6842 u92 92),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R (R Z3104 u92 92) u116 116),Z7581,(R (R Z3104 u92 92) u116 116),(R (R Z3104 u92 92) u116 116)⟩⟩⟩,⟨⟨⟨Z141,Z3378,Z7732,Z141⟩,⟨(R Z985 u81 81),(R (R (R Z4911 u32 32) u78 78) u96 96),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1780,(R Z6302 u88 88),Z1780,Z1780⟩,⟨(R u49 Z2530 49),Z7021,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z309,Z3613,Z309,Z309⟩,⟨Z1152,(R Z5166 u78 78),Z1152,Z1152⟩,⟨Z1981,(R Z6514 u116 116),Z1981,Z1981⟩,⟨Z2779,Z7264,Z2779,Z2779⟩⟩,⟨⟨Z455,Z3830,Z455,Z455⟩,⟨Z1317,(R (R (R Z5546 u32 32) u96 96) u112 112),Z1317,Z1317⟩,⟨Z2195,Z6713,Z2195,Z2195⟩,⟨Z2985,Z7487,Z2985,Z2985⟩⟩,⟨⟨Z688,(R (R Z4580 u32 32) u96 96),Z688,Z688⟩,⟨(R u93 Z1497 93),(R Z5992 u92 92),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2315 109),Z6867,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3167,(R Z7613 u116 116),Z3167,Z3167⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3206,(R (R (R Z7647 u88 88) u92 92) u116 116),(R u65 Z25 65)⟩,⟨(R u16 Z786 16),(R Z4761 u78 78),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R (R Z1545 u22 22) u32 32),Z6094,(R (R Z1545 u22 22) u32 32),(R (R Z1545 u22 22) u32 32)⟩,⟨(R u45 Z2336 45),Z6940,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z186,Z3491,(R Z7758 u92 92),Z186⟩,⟨Z1006,(R (R Z5019 u32 32) u96 96),Z1006,Z1006⟩,⟨Z1853,(R Z6364 u92 92),Z1853,Z1853⟩,⟨(R Z2626 u116 116),(R Z7136 u92 92),(R Z2626 u116 116),(R Z2626 u116 116)⟩⟩,⟨⟨Z346,Z3688,Z346,Z346⟩,⟨Z1187,(R (R Z5330 u32 32) u96 96),Z1187,Z1187⟩,⟨Z2029,(R Z6560 u92 92),Z2029,Z2029⟩,⟨Z2828,Z7421,Z2828,Z2828⟩⟩,⟨⟨(R Z508 u78 78),Z3880,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1352,(R (R (R Z5667 u32 32) u96 96) u112 112),Z1352,Z1352⟩,⟨(R u107 Z2226 107),(R Z6781 u88 88),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u107 Z3031 107),(R Z7528 u92 92),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3260,(R Z7677 u88 88),(R u1 Z45 1)⟩,⟨Z921,(R (R (R Z4803 u22 22) u32 32) u96 96),Z921,Z921⟩,⟨(R u93 Z1613 93),Z6158,(R u93 Z1613 93),(R u93 Z1613 93)⟩,⟨(R u16 Z2455 16),(R (R Z6972 u88 88) u92 92),(R u16 Z2455 16),(R u16 Z2455 16)⟩⟩,⟨⟨(R u65 Z231 65),Z3540,(R Z7782 u116 116),(R u65 Z231 65)⟩,⟨(R Z1068 u29 29),(R Z5086 u78 78),(R Z1068 u29 29),(R Z1068 u29 29)⟩,⟨(R Z1887 u116 116),Z6414,(R Z1887 u116 116),(R Z1887 u116 116)⟩,⟨(R u113 Z2713 113),Z7196,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u16 Z362 16),Z3758,(R u16 Z362 16),(R u16 Z362 16)⟩,⟨(R (R (R Z1225 u22 22) u32 32) u56 56),Z5382,(R (R (R Z1225 u22 22) u32 32) u56 56),(R (R (R Z1225 u22 22) u32 32) u56 56)⟩,⟨Z2058,Z6602,Z2058,Z2058⟩,⟨Z2916,Z7441,Z2916,Z2916⟩⟩,⟨⟨Z559,(R (R Z4084 u32 32) u96 96),Z559,Z559⟩,⟨Z1397,(R (R Z5767 u32 32) u96 96),Z1397,Z1397⟩,⟨(R u43 Z2243 43),(R Z6820 u88 88),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3073,Z7556,Z3073,Z3073⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3322,Z7703,(R u1 Z102 1)⟩,⟨Z960,(R (R Z4862 u32 32) u96 96),Z960,Z960⟩,⟨Z1754,Z6210,Z1754,Z1754⟩,⟨(R u113 Z2515 113),(R (R Z6996 u92 92) u116 116),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z285,Z3575,Z7829,Z285⟩,⟨Z1139,(R Z5119 u78 78),Z1139,Z1139⟩,⟨Z1959,(R Z6478 u88 88),Z1959,Z1959⟩,⟨(R u120 Z2763 120),Z7246,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R Z401 u80 80),Z3800,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u93 Z1299 93),(R (R (R Z5470 u22 22) u32 32) u96 96),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2097 u112 112),(R Z6676 u116 116),(R Z2097 u112 112),(R Z2097 u112 112)⟩,⟨Z2965,(R Z7463 u116 116),Z2965,Z2965⟩⟩,⟨⟨(R u45 Z622 45),(R (R Z4384 u32 32) u96 96),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1423,(R Z5830 u112 112),Z1423,Z1423⟩,⟨(R Z2294 u112 112),(R Z6846 u92 92),(R Z2294 u112 112),(R Z2294 u112 112)⟩,⟨(R u45 Z3119 45),(R Z7588 u92 92),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩⟩,⟨⟨⟨Z164,Z3415,(R (R Z7736 u92 92) u116 116),Z164⟩,⟨Z990,(R (R Z4942 u32 32) u96 96),Z990,Z990⟩,⟨(R u43 Z1789 43),(R Z6312 u92 92),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2554 113),(R Z7029 u116 116),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z323,Z3635,Z323,Z323⟩,⟨Z1156,(R (R (R Z5212 u22 22) u32 32) u96 96),Z1156,Z1156⟩,⟨Z1986,Z6524,Z1986,Z1986⟩,⟨Z2801,Z7292,Z2801,Z2801⟩⟩,⟨⟨Z475,Z3845,Z475,Z475⟩,⟨Z1321,(R Z5579 u112 112),Z1321,Z1321⟩,⟨Z2200,Z6724,Z2200,Z2200⟩,⟨Z2989,Z7500,Z2989,Z2989⟩⟩,⟨⟨(R u16 Z729 16),Z4596,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u93 Z1501 93),Z6006,(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R u109 Z2320 109),Z6871,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3176,(R Z7624 u116 116),Z3176,Z3176⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3184,(R (R Z7633 u88 88) u92 92),(R u1 Z8 1)⟩,⟨Z767,(R Z4704 u112 112),Z767,Z767⟩,⟨(R u93 Z1510 93),Z6018,(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u109 Z2325 109),(R Z6891 u92 92),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z174,Z3452,(R (R Z7743 u92 92) u116 116),Z174⟩,⟨Z995,(R Z4963 u22 22),Z995,Z995⟩,⟨(R u107 Z1819 107),(R Z6330 u116 116),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R Z2574 u116 116),Z7086,(R Z2574 u116 116),(R Z2574 u116 116)⟩⟩,⟨⟨Z332,Z3653,Z332,Z332⟩,⟨Z1162,(R (R Z5268 u32 32) u96 96),Z1162,Z1162⟩,⟨Z1992,(R Z6536 u92 92),Z1992,Z1992⟩,⟨(R Z2809 u56 56),(R Z7406 u116 116),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨Z484,Z3860,Z484,Z484⟩,⟨Z1326,(R (R Z5611 u32 32) u96 96),Z1326,Z1326⟩,⟨Z2205,Z6733,Z2205,Z2205⟩,⟨Z2994,(R (R Z7507 u88 88) u116 116),Z2994,Z2994⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3211,(R (R Z7655 u88 88) u116 116),(R (R u65 Z34 65) u81 81)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4785,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1571 u78 78) u96 96),(R Z6124 u88 88),(R (R Z1571 u78 78) u96 96),(R (R Z1571 u78 78) u96 96)⟩,⟨(R u109 Z2361 109),(R Z6949 u92 92),(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z191,Z3500,(R Z7765 u92 92),Z191⟩,⟨Z1018,(R (R (R Z5063 u32 32) u78 78) u96 96),Z1018,Z1018⟩,⟨Z1862,(R Z6382 u116 116),Z1862,Z1862⟩,⟨Z2652,Z7142,Z2652,Z2652⟩⟩,⟨⟨Z351,Z3712,Z351,Z351⟩,⟨Z1192,Z5339,Z1192,Z1192⟩,⟨Z2043,Z6574,Z2043,Z2043⟩,⟨(R u120 Z2869 120),(R Z7426 u88 88),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R u43 Z522 43),Z3885,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R Z1359 u92 92),(R (R Z5754 u32 32) u96 96),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u107 Z2232 107),Z6792,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u107 Z3042 107),Z7533,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3265,(R Z7685 u88 88),(R u65 Z66 65)⟩,⟨Z927,Z4823,Z927,Z927⟩,⟨Z1618,Z6178,Z1618,Z1618⟩,⟨(R u49 Z2495 49),(R Z6980 u88 88),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z247,Z3548,(R Z7789 u116 116),Z247⟩,⟨(R u93 Z1077 93),(R (R Z5093 u22 22) u78 78),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 Z1918 109),Z6438,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2726 113),Z7214,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u16 Z367 16),Z3763,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨(R Z1276 u29 29),(R Z5428 u22 22),(R Z1276 u29 29),(R Z1276 u29 29)⟩,⟨(R Z2072 u56 56),Z6620,(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨Z2942,(R Z7447 u92 92),Z2942,Z2942⟩⟩,⟨⟨(R u16 Z582 16),(R (R (R Z4152 u32 32) u78 78) u96 96),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1404,(R (R Z5773 u32 32) u96 96),Z1404,Z1404⟩,⟨(R u43 Z2248 43),(R Z6827 u88 88),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3079,(R (R Z7568 u88 88) u92 92),Z3079,Z3079⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3352,(R Z7718 u116 116),(R u65 Z118 65)⟩,⟨Z971,Z4891,Z971,Z971⟩,⟨Z1770,Z6222,Z1770,Z1770⟩,⟨(R u49 Z2523 49),Z7003,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z295 u78 78),Z3598,Z7840,(R Z295 u78 78)⟩,⟨(R Z1144 u88 88),(R (R (R Z5151 u32 32) u78 78) u96 96),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1969,(R Z6492 u88 88),Z1969,Z1969⟩,⟨(R u120 Z2772 120),(R Z7251 u92 92),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z406,Z3816,Z406,Z406⟩,⟨Z1310,(R Z5496 u22 22),Z1310,Z1310⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6688 u116 116),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2975,Z7476,Z2975,Z2975⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4556 u32 32) u96 96),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1434 u32 32),Z5974,(R Z1434 u32 32),(R Z1434 u32 32)⟩,⟨(R u45 Z2308 45),Z6852,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u109 Z3143 109),Z7598,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3197,(R (R Z7638 u88 88) u116 116),(R u1 Z16 1)⟩,⟨(R Z775 u80 80),(R Z4746 u112 112),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u93 Z1516 93),Z6050,(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨Z2329,Z6908,Z2329,Z2329⟩⟩,⟨⟨Z178,Z3462,(R Z7750 u92 92),Z178⟩,⟨Z999,(R (R Z4992 u32 32) u96 96),Z999,Z999⟩,⟨Z1833,Z6342,Z1833,Z1833⟩,⟨(R u49 Z2588 49),(R (R Z7108 u88 88) u92 92),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z336,Z3672,Z336,Z336⟩,⟨Z1166,(R (R (R Z5272 u32 32) u96 96) u112 112),Z1166,Z1166⟩,⟨Z1996,(R Z6546 u92 92),Z1996,Z1996⟩,⟨(R u120 Z2817 120),(R Z7411 u88 88),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z495,Z3866,Z495,Z495⟩,⟨Z1339,(R (R Z5616 u32 32) u96 96),Z1339,Z1339⟩,⟨(R u43 Z2214 43),Z6742,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2998,(R Z7512 u92 92),Z2998,Z2998⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3235,(R Z7665 u88 88),(R u1 Z38 1)⟩,⟨Z883,Z4792,Z883,Z883⟩,⟨Z1591,Z6134,Z1591,Z1591⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6954 u116 116),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3512,(R Z7771 u116 116),(R u1 Z195 1)⟩,⟨(R (R (R Z1040 u88 88) u92 92) u116 116),(R (R (R Z5078 u32 32) u78 78) u96 96),(R (R (R Z1040 u88 88) u92 92) u116 116),(R (R (R Z1040 u88 88) u92 92) u116 116)⟩,⟨Z1870,Z6390,Z1870,Z1870⟩,⟨(R u49 Z2682 49),Z7169,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u16 Z355 16),Z3718,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨(R Z1196 u88 88),(R (R Z5374 u32 32) u96 96),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2048,Z6586,Z2048,Z2048⟩,⟨(R u120 (R (R Z2888 u88 88) u116 116) 120),(R Z7431 u88 88),(R u120 (R (R Z2888 u88 88) u116 116) 120),(R u120 (R (R Z2888 u88 88) u116 116) 120)⟩⟩,⟨⟨(R u107 Z547 107),Z3984,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1365,(R (R Z5759 u32 32) u96 96),Z1365,Z1365⟩,⟨(R u107 Z2236 107),Z6800,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3052,Z7542,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3291,(R Z7689 u92 92),(R u65 Z70 65)⟩,⟨(R Z933 u81 81),Z4835,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6188 u88 88),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2506 113),Z6986,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z270 u22 22),Z3555,Z7796,(R Z270 u22 22)⟩,⟨(R Z1091 u81 81),(R Z5103 u78 78),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R u109 Z1931 109),Z6447,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2751,(R Z7229 u88 88),Z2751,Z2751⟩⟩,⟨⟨Z372,Z3771,Z372,Z372⟩,⟨Z1283,(R (R (R Z5444 u22 22) u32 32) u96 96),Z1283,Z1283⟩,⟨(R u120 Z2081 120),(R Z6634 u116 116),(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨Z2953,(R Z7452 u92 92),Z2953,Z2953⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R (R Z4213 u32 32) u96 96),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R Z1410 u92 92),(R (R Z5778 u32 32) u96 96),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u43 Z2252 43),(R Z6839 u92 92),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R Z3101 u92 92),(R Z7576 u88 88),(R Z3101 u92 92),(R Z3101 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3372,(R Z7725 u116 116),(R u65 Z128 65)⟩,⟨Z982,(R Z4905 u78 78),Z982,Z982⟩,⟨Z1775,Z6296,Z1775,Z1775⟩,⟨(R u49 Z2527 49),Z7008,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z299 u78 78),Z3603,Z7852,(R Z299 u78 78)⟩,⟨Z1149,(R (R (R Z5156 u32 32) u78 78) u96 96),Z1149,Z1149⟩,⟨Z1976,Z6506,Z1976,Z1976⟩,⟨(R u120 Z2776 120),Z7258,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R u65 Z437 65),Z3821,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1314,(R (R Z5543 u32 32) u96 96),Z1314,Z1314⟩,⟨Z2176,Z6702,Z2176,Z2176⟩,⟨Z2982,(R Z7482 u116 116),Z2982,Z2982⟩⟩,⟨⟨(R u16 Z682 16),(R (R (R Z4569 u32 32) u96 96) u112 112),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u93 Z1494 93),(R Z5984 u88 88),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2312 45),Z6857,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7604,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3202,(R (R Z7644 u88 88) u92 92),(R u65 Z21 65)⟩,⟨(R u16 Z781 16),(R (R (R Z4758 u32 32) u78 78) u96 96),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1538,Z6066,Z1538,Z1538⟩,⟨(R u45 Z2333 45),Z6935,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z182,Z3467,(R Z7755 u92 92),Z182⟩,⟨Z1003,(R (R Z5015 u32 32) u96 96),Z1003,Z1003⟩,⟨Z1847,(R Z6356 u88 88),Z1847,Z1847⟩,⟨(R u113 Z2614 113),(R Z7117 u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z343,Z3683,Z343,Z343⟩,⟨Z1174,(R (R (R Z5317 u22 22) u32 32) u96 96),Z1174,Z1174⟩,⟨Z2021,(R Z6554 u92 92),Z2021,Z2021⟩,⟨(R u120 Z2821 120),Z7417,(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨Z505,Z3875,Z505,Z505⟩,⟨Z1343,(R (R Z5664 u32 32) u96 96),Z1343,Z1343⟩,⟨(R u43 Z2223 43),Z6758,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u43 Z3011 43),(R Z7525 u92 92),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3246,(R (R Z7673 u88 88) u116 116),(R u1 Z42 1)⟩,⟨Z907,Z4798,Z907,Z907⟩,⟨(R u93 Z1610 93),Z6148,(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6964,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨(R u65 Z225 65),Z3522,Z7778,(R u65 Z225 65)⟩,⟨(R (R Z1064 u22 22) u29 29),(R Z5082 u78 78),(R (R Z1064 u22 22) u29 29),(R (R Z1064 u22 22) u29 29)⟩,⟨(R Z1884 u116 116),(R Z6404 u88 88),(R Z1884 u116 116),(R Z1884 u116 116)⟩,⟨(R u49 Z2694 49),Z7193,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z359,Z3735,Z359,Z359⟩,⟨(R (R Z1222 u22 22) u32 32),(R (R Z5379 u32 32) u96 96),(R (R Z1222 u22 22) u32 32),(R (R Z1222 u22 22) u32 32)⟩,⟨Z2053,Z6598,Z2053,Z2053⟩,⟨(R u120 (R (R Z2892 u88 88) u116 116) 120),Z7435,(R u120 (R (R Z2892 u88 88) u116 116) 120),(R u120 (R (R Z2892 u88 88) u116 116) 120)⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4012 u32 32) u96 96),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1382,(R (R (R Z5763 u32 32) u96 96) u112 112),Z1382,Z1382⟩,⟨(R u107 Z2240 107),Z6811,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3067,Z7551,Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z3313 u96 96) u112 112),(R Z7695 u92 92),(R u1 Z89 1)⟩,⟨Z957,(R (R Z4859 u32 32) u96 96),Z957,Z957⟩,⟨Z1743,Z6198,Z1743,Z1743⟩,⟨(R u113 Z2511 113),(R Z6992 u92 92),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z276,Z3564,Z7821,Z276⟩,⟨Z1130,(R (R Z5110 u78 78) u112 112),Z1130,Z1130⟩,⟨Z1953,(R Z6464 u88 88),Z1953,Z1953⟩,⟨(R Z2759 u22 22),Z7240,(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨Z386,Z3794,Z386,Z386⟩,⟨Z1290,(R (R (R Z5466 u22 22) u32 32) u96 96),Z1290,Z1290⟩,⟨Z2088,(R Z6654 u116 116),Z2088,Z2088⟩,⟨Z2961,Z7459,Z2961,Z2961⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R (R (R Z4332 u22 22) u32 32) u96 96),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨Z1417,(R (R Z5786 u32 32) u96 96),Z1417,Z1417⟩,⟨(R u107 Z2276 107),(R (R Z6843 u92 92) u116 116),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3105,(R Z7583 u116 116),Z3105,Z3105⟩⟩⟩,⟨⟨⟨Z160,Z3380,(R Z7733 u92 92),Z160⟩,⟨(R Z986 u81 81),(R Z4914 u78 78),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1781,(R Z6304 u88 88),Z1781,Z1781⟩,⟨(R u49 Z2531 49),(R Z7022 u116 116),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z310,Z3620,Z310,Z310⟩,⟨Z1153,(R (R Z5173 u78 78) u112 112),Z1153,Z1153⟩,⟨Z1982,(R Z6516 u116 116),Z1982,Z1982⟩,⟨Z2780,Z7271,Z2780,Z2780⟩⟩,⟨⟨Z459,Z3833,Z459,Z459⟩,⟨Z1318,(R (R Z5548 u32 32) u96 96),Z1318,Z1318⟩,⟨Z2197,(R Z6719 u88 88),Z2197,Z2197⟩,⟨Z2986,Z7488,Z2986,Z2986⟩⟩,⟨⟨Z696,(R (R Z4584 u32 32) u96 96),Z696,Z696⟩,⟨(R u93 Z1498 93),Z5994,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2316 109),Z6868,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3169,Z7617,Z3169,Z3169⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3207,(R (R Z7650 u88 88) u92 92),(R u65 Z27 65)⟩,⟨(R u16 Z788 16),(R Z4765 u78 78),(R u16 Z788 16),(R u16 Z788 16)⟩,⟨(R u93 Z1550 93),Z6102,(R u93 Z1550 93),(R u93 Z1550 93)⟩,⟨(R u45 Z2337 45),(R Z6941 u116 116),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z187,Z3493,(R (R Z7760 u92 92) u116 116),Z187⟩,⟨Z1007,(R (R Z5020 u32 32) u96 96),Z1007,Z1007⟩,⟨Z1856,Z6366,Z1856,Z1856⟩,⟨Z2648,Z7138,Z2648,Z2648⟩⟩,⟨⟨Z347,Z3690,Z347,Z347⟩,⟨Z1188,Z5333,Z1188,Z1188⟩,⟨Z2032,(R Z6562 u92 92),Z2032,Z2032⟩,⟨Z2831,Z7422,Z2831,Z2831⟩⟩,⟨⟨Z509,Z3881,Z509,Z509⟩,⟨Z1353,(R (R Z5669 u32 32) u96 96),Z1353,Z1353⟩,⟨(R u107 Z2227 107),(R Z6783 u92 92),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u107 Z3033 107),(R Z7529 u92 92),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3261,(R (R Z7678 u88 88) u116 116),(R u65 Z62 65)⟩,⟨Z922,(R Z4805 u22 22),Z922,Z922⟩,⟨(R u93 Z1614 93),Z6160,(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨Z2456,(R Z6973 u88 88),Z2456,Z2456⟩⟩,⟨⟨(R u65 Z232 65),Z3543,Z7784,(R u65 Z232 65)⟩,⟨(R u93 Z1070 93),(R (R Z5088 u22 22) u78 78),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1888 u116 116),Z6422,(R Z1888 u116 116),(R Z1888 u116 116)⟩,⟨(R u113 Z2714 113),Z7200,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z363,Z3759,Z363,Z363⟩,⟨(R (R (R Z1227 u22 22) u32 32) u56 56),Z5394,(R (R (R Z1227 u22 22) u32 32) u56 56),(R (R (R Z1227 u22 22) u32 32) u56 56)⟩,⟨Z2060,Z6604,Z2060,Z2060⟩,⟨(R u113 Z2921 113),Z7442,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z565,Z4088,Z565,Z565⟩,⟨Z1398,(R (R Z5768 u32 32) u96 96),Z1398,Z1398⟩,⟨(R u43 Z2244 43),(R Z6822 u88 88),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3074,(R Z7558 u116 116),Z3074,Z3074⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3324,Z7711,(R u1 Z104 1)⟩,⟨Z967,(R (R (R Z4863 u32 32) u96 96) u112 112),Z967,Z967⟩,⟨Z1755,Z6212,Z1755,Z1755⟩,⟨(R u113 Z2516 113),(R Z6997 u92 92),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z286,Z3578,Z7831,Z286⟩,⟨Z1140,(R (R (R Z5128 u32 32) u78 78) u96 96),Z1140,Z1140⟩,⟨Z1962,(R Z6480 u88 88),Z1962,Z1962⟩,⟨(R u120 Z2764 120),Z7247,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R Z402 u88 88),Z3810,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R Z1304 u81 81),(R (R (R Z5471 u22 22) u32 32) u96 96),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6678 u116 116),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2970,Z7467,Z2970,Z2970⟩⟩,⟨⟨(R u45 Z625 45),Z4388,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1427,(R Z5867 u112 112),Z1427,Z1427⟩,⟨(R u45 Z2299 45),(R Z6847 u92 92),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u109 Z3134 109),(R Z7590 u92 92),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩⟩,⟨⟨⟨Z166,Z3417,(R Z7737 u92 92),Z166⟩,⟨Z991,(R Z4947 u112 112),Z991,Z991⟩,⟨(R u43 Z1792 43),Z6314,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2555 113),(R Z7030 u116 116),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z328,Z3637,Z328,Z328⟩,⟨Z1157,(R (R Z5225 u32 32) u96 96),Z1157,Z1157⟩,⟨Z1988,Z6526,Z1988,Z1988⟩,⟨Z2802,(R Z7399 u88 88),Z2802,Z2802⟩⟩,⟨⟨Z478,Z3847,Z478,Z478⟩,⟨Z1322,(R (R Z5588 u32 32) u96 96),Z1322,Z1322⟩,⟨Z2201,Z6725,Z2201,Z2201⟩,⟨Z2990,(R (R Z7502 u88 88) u92 92),Z2990,Z2990⟩⟩,⟨⟨(R u16 Z730 16),Z4600,(R u16 Z730 16),(R u16 Z730 16)⟩,⟨(R u93 Z1503 93),Z6008,(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u109 Z2321 109),Z6872,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3179,(R Z7625 u116 116),Z3179,Z3179⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3185,(R Z7634 u88 88),(R u1 Z9 1)⟩,⟨(R Z772 u80 80),(R Z4733 u78 78),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1513 93),Z6022,(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R u109 Z2326 109),Z6892,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z175,Z3456,(R Z7747 u92 92),Z175⟩,⟨Z996,(R (R Z4969 u32 32) u96 96),Z996,Z996⟩,⟨(R u107 Z1827 107),(R Z6332 u116 116),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2575,Z7094,Z2575,Z2575⟩⟩,⟨⟨Z333,Z3654,Z333,Z333⟩,⟨Z1163,(R (R Z5269 u32 32) u96 96),Z1163,Z1163⟩,⟨Z1993,(R Z6538 u92 92),Z1993,Z1993⟩,⟨(R Z2810 u56 56),Z7407,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z485,Z3861,Z485,Z485⟩,⟨Z1327,(R (R (R Z5612 u32 32) u96 96) u112 112),Z1327,Z1327⟩,⟨(R u43 Z2210 43),(R Z6736 u88 88),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2995,(R Z7509 u88 88),Z2995,Z2995⟩⟩⟩,⟨⟨⟨Z35,Z3213,(R Z7656 u88 88),Z35⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4789 u32 32) u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1572,Z6126,Z1572,Z1572⟩,⟨(R u109 Z2363 109),Z6950,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z192,Z3501,(R Z7767 u92 92),Z192⟩,⟨(R (R Z1036 u88 88) u92 92),(R Z5066 u78 78),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1863,(R Z6384 u116 116),Z1863,Z1863⟩,⟨(R Z2653 u56 56),Z7144,(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨Z352,Z3713,Z352,Z352⟩,⟨Z1193,(R (R Z5342 u32 32) u96 96),Z1193,Z1193⟩,⟨Z2044,Z6578,Z2044,Z2044⟩,⟨(R u120 Z2874 120),(R Z7427 u88 88),(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨(R u43 Z531 43),Z3886,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1360,(R (R Z5755 u32 32) u96 96),Z1360,Z1360⟩,⟨(R u107 Z2233 107),(R Z6794 u88 88),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u107 Z3044 107),(R Z7534 u116 116),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3267,(R Z7686 u88 88),(R u65 Z67 65)⟩,⟨(R Z930 u81 81),Z4824,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R Z1623 u96 96),Z6180,(R Z1623 u96 96),(R Z1623 u96 96)⟩,⟨(R u49 Z2496 49),(R Z6981 u88 88),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z262,Z3550,(R Z7790 u116 116),Z262⟩,⟨Z1078,(R (R Z5094 u22 22) u78 78),Z1078,Z1078⟩,⟨(R u109 Z1924 109),Z6440,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2731,Z7226,Z2731,Z2731⟩⟩,⟨⟨Z369,Z3765,Z369,Z369⟩,⟨Z1278,(R Z5431 u22 22),Z1278,Z1278⟩,⟨Z2076,Z6622,Z2076,Z2076⟩,⟨Z2946,(R (R Z7448 u92 92) u116 116),Z2946,Z2946⟩⟩,⟨⟨Z589,(R Z4168 u78 78),Z589,Z589⟩,⟨(R Z1407 u92 92),(R (R (R Z5774 u32 32) u96 96) u112 112),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u43 Z2249 43),(R Z6828 u88 88),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3090,(R Z7569 u88 88),Z3090,Z3090⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3353,Z7720,(R u65 Z125 65)⟩,⟨Z972,(R Z4895 u112 112),Z972,Z972⟩,⟨Z1771,Z6226,Z1771,Z1771⟩,⟨(R u49 Z2524 49),(R Z7004 u116 116),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z296,Z3599,Z7842,Z296⟩,⟨(R Z1145 u88 88),(R (R (R (R Z5152 u32 32) u78 78) u96 96) u112 112),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1970,(R Z6494 u92 92),Z1970,Z1970⟩,⟨(R u120 Z2773 120),(R Z7254 u92 92),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u1 Z411 1),Z3817,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1311,(R (R Z5511 u32 32) u96 96),Z1311,Z1311⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6690,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2976,Z7477,Z2976,Z2976⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4560 u32 32) u96 96),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1435 u32 32),Z5976,(R Z1435 u32 32),(R Z1435 u32 32)⟩,⟨(R u45 Z2309 45),Z6853,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u109 Z3145 109),Z7599,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3199,(R Z7641 u88 88),(R u1 Z18 1)⟩,⟨Z776,Z4748,Z776,Z776⟩,⟨(R u93 Z1517 93),(R Z6054 u88 88),(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R u45 Z2330 45),Z6910,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z179,Z3463,(R Z7751 u92 92),Z179⟩,⟨Z1000,(R (R Z5012 u32 32) u96 96),Z1000,Z1000⟩,⟨Z1837,Z6346,Z1837,Z1837⟩,⟨(R u49 Z2591 49),(R Z7109 u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z340,Z3675,Z340,Z340⟩,⟨Z1167,(R (R Z5274 u32 32) u96 96),Z1167,Z1167⟩,⟨Z2017,(R Z6548 u92 92),Z2017,Z2017⟩,⟨(R u120 Z2818 120),Z7412,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z499,Z3868,Z499,Z499⟩,⟨Z1340,Z5629,Z1340,Z1340⟩,⟨(R u43 Z2217 43),Z6746,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2999,(R Z7517 u116 116),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3236,(R Z7667 u88 88),(R u1 Z39 1)⟩,⟨(R Z904 u22 22),(R Z4794 u112 112),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1592,Z6138,Z1592,Z1592⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6956,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨(R u1 Z200 1),Z3517,Z7775,(R u1 Z200 1)⟩,⟨(R (R (R Z1041 u88 88) u92 92) u116 116),(R Z5079 u78 78),(R (R (R Z1041 u88 88) u92 92) u116 116),(R (R (R Z1041 u88 88) u92 92) u116 116)⟩,⟨Z1874,Z6394,Z1874,Z1874⟩,⟨(R u49 Z2686 49),(R Z7190 u88 88),(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨Z356,Z3719,Z356,Z356⟩,⟨(R Z1197 u88 88),(R (R Z5375 u32 32) u96 96),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2049,Z6590,Z2049,Z2049⟩,⟨(R u120 (R (R Z2889 u88 88) u116 116) 120),(R Z7432 u88 88),(R u120 (R (R Z2889 u88 88) u116 116) 120),(R u120 (R (R Z2889 u88 88) u116 116) 120)⟩⟩,⟨⟨(R u107 Z548 107),Z3997,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1369,(R (R Z5760 u32 32) u96 96),Z1369,Z1369⟩,⟨(R u107 Z2237 107),(R Z6801 u116 116),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3061,Z7544,Z3061,Z3061⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u120 Z3292 120),(R Z7691 u92 92),(R u65 Z71 65)⟩,⟨(R Z934 u81 81),Z4836,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6190,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2507 113),(R Z6987 u116 116),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z271 u22 22),Z3557,(R Z7810 u116 116),(R Z271 u22 22)⟩,⟨Z1126,(R (R (R Z5105 u32 32) u78 78) u96 96),Z1126,Z1126⟩,⟨(R u109 Z1936 109),(R (R Z6456 u88 88) u92 92),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R (R Z2756 u22 22) u56 56),(R Z7237 u88 88),(R (R Z2756 u22 22) u56 56),(R (R Z2756 u22 22) u56 56)⟩⟩,⟨⟨(R u16 Z373 16),Z3773,(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1284,(R Z5451 u22 22),Z1284,Z1284⟩,⟨Z2082,Z6638,Z2082,Z2082⟩,⟨Z2958,Z7454,Z2958,Z2958⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z4215 u32 32) u96 96),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R Z1411 u92 92),(R (R (R Z5780 u32 32) u96 96) u112 112),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u107 Z2270 107),(R Z6840 u92 92),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R (R Z3102 u92 92) u116 116),(R Z7577 u88 88),(R (R Z3102 u92 92) u116 116),(R (R Z3102 u92 92) u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3373,(R Z7726 u116 116),(R u65 Z130 65)⟩,⟨(R Z983 u81 81),(R (R Z4906 u22 22) u78 78),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1778,Z6298,Z1778,Z1778⟩,⟨(R u49 Z2528 49),Z7016,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z300,Z3604,Z300,Z300⟩,⟨Z1150,(R Z5157 u78 78),Z1150,Z1150⟩,⟨Z1979,Z6510,Z1979,Z1979⟩,⟨Z2777,Z7261,Z2777,Z2777⟩⟩,⟨⟨(R u65 Z440 65),Z3823,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1315,(R (R Z5544 u32 32) u96 96),Z1315,Z1315⟩,⟨Z2177,Z6708,Z2177,Z2177⟩,⟨Z2983,Z7485,Z2983,Z2983⟩⟩,⟨⟨(R u16 Z683 16),(R (R (R Z4571 u32 32) u96 96) u112 112),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨(R u93 Z1495 93),Z5986,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2313 109),Z6863,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3158,Z7610,Z3158,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3203,(R (R Z7645 u88 88) u92 92),(R u65 Z23 65)⟩,⟨(R u16 Z782 16),(R Z4759 u78 78),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R (R (R Z1540 u22 22) u29 29) u32 32),Z6074,(R (R (R Z1540 u22 22) u29 29) u32 32),(R (R (R Z1540 u22 22) u29 29) u32 32)⟩,⟨(R u45 Z2334 45),(R Z6936 u92 92),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z184,Z3488,(R Z7756 u92 92),Z184⟩,⟨Z1004,(R (R (R Z5016 u32 32) u96 96) u112 112),Z1004,Z1004⟩,⟨Z1849,Z6358,Z1849,Z1849⟩,⟨(R u113 Z2616 113),(R Z7128 u92 92),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z344,Z3684,Z344,Z344⟩,⟨Z1185,(R Z5321 u22 22),Z1185,Z1185⟩,⟨Z2022,(R Z6556 u92 92),Z2022,Z2022⟩,⟨(R u120 Z2822 120),(R Z7418 u116 116),(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨(R Z506 u78 78),Z3876,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1350,(R (R Z5665 u32 32) u96 96),Z1350,Z1350⟩,⟨(R u43 Z2224 43),Z6779,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u43 Z3018 43),(R (R Z7526 u92 92) u116 116),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3255,(R Z7675 u88 88),(R u1 Z43 1)⟩,⟨(R Z908 u22 22),(R Z4799 u22 22),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R u93 Z1611 93),(R Z6152 u116 116),(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6966 u116 116),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3524,Z7779,(R u65 Z226 65)⟩,⟨(R Z1065 u22 22),(R (R Z5083 u78 78) u112 112),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1885,Z6406,Z1885,Z1885⟩,⟨(R u113 Z2708 113),Z7194,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z360,Z3739,Z360,Z360⟩,⟨(R (R (R Z1223 u22 22) u32 32) u56 56),(R (R Z5380 u32 32) u96 96),(R (R (R Z1223 u22 22) u32 32) u56 56),(R (R (R Z1223 u22 22) u32 32) u56 56)⟩,⟨Z2054,Z6599,Z2054,Z2054⟩,⟨Z2893,Z7436,Z2893,Z2893⟩⟩,⟨⟨(R u107 Z557 107),Z4068,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1383,(R (R Z5765 u32 32) u96 96),Z1383,Z1383⟩,⟨(R u107 Z2241 107),Z6812,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3070,(R Z7552 u116 116),Z3070,Z3070⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3318,(R Z7696 u92 92),(R u1 Z91 1)⟩,⟨Z958,(R (R Z4860 u32 32) u96 96),Z958,Z958⟩,⟨Z1744,Z6202,Z1744,Z1744⟩,⟨(R u113 Z2512 113),(R Z6994 u92 92),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z277,Z3570,Z7822,Z277⟩,⟨Z1131,(R Z5113 u78 78),Z1131,Z1131⟩,⟨Z1955,(R Z6466 u88 88),Z1955,Z1955⟩,⟨(R (R Z2760 u22 22) u56 56),Z7241,(R (R Z2760 u22 22) u56 56),(R (R Z2760 u22 22) u56 56)⟩⟩,⟨⟨Z392,Z3795,Z392,Z392⟩,⟨(R u93 Z1292 93),(R (R (R Z5467 u22 22) u32 32) u96 96),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u120 Z2091 120),Z6666,(R u120 Z2091 120),(R u120 Z2091 120)⟩,⟨Z2962,Z7460,Z2962,Z2962⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R Z4359 u22 22),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨Z1421,(R (R Z5787 u32 32) u96 96),Z1421,Z1421⟩,⟨(R u107 Z2277 107),(R Z6844 u92 92),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u45 Z3108 45),Z7586,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨Z161,Z3388,(R Z7734 u92 92),Z161⟩,⟨(R Z988 u81 81),Z4921,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1782,Z6306,Z1782,Z1782⟩,⟨(R u49 Z2532 49),Z7025,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z320,Z3632,Z320,Z320⟩,⟨Z1154,(R (R Z5198 u32 32) u96 96),Z1154,Z1154⟩,⟨Z1984,Z6518,Z1984,Z1984⟩,⟨Z2785,Z7281,Z2785,Z2785⟩⟩,⟨⟨Z471,Z3837,Z471,Z471⟩,⟨Z1319,(R (R Z5549 u32 32) u96 96),Z1319,Z1319⟩,⟨Z2198,(R Z6721 u92 92),Z2198,Z2198⟩,⟨Z2987,Z7492,Z2987,Z2987⟩⟩,⟨⟨Z724,(R (R Z4588 u32 32) u96 96),Z724,Z724⟩,⟨(R u93 Z1499 93),Z5998,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2317 109),(R Z6869 u116 116),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3171,(R Z7618 u116 116),Z3171,Z3171⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3208,(R (R Z7651 u88 88) u92 92),(R u65 Z28 65)⟩,⟨(R u16 Z790 16),(R Z4766 u78 78),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u93 Z1552 93),Z6110,(R u93 Z1552 93),(R u93 Z1552 93)⟩,⟨(R u45 Z2338 45),Z6943,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z188,Z3495,(R (R Z7761 u92 92) u116 116),Z188⟩,⟨Z1008,Z5044,Z1008,Z1008⟩,⟨Z1858,Z6368,Z1858,Z1858⟩,⟨(R Z2649 u56 56),Z7139,(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨Z348,Z3707,Z348,Z348⟩,⟨Z1189,(R Z5335 u112 112),Z1189,Z1189⟩,⟨Z2035,(R Z6564 u92 92),Z2035,Z2035⟩,⟨Z2833,(R Z7423 u88 88),Z2833,Z2833⟩⟩,⟨⟨(R Z510 u78 78),Z3882,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R Z1354 u92 92),(R (R Z5670 u32 32) u96 96),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u107 Z2228 107),Z6784,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u107 Z3035 107),(R Z7530 u92 92),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3262,(R (R Z7679 u88 88) u116 116),(R u65 Z63 65)⟩,⟨Z923,(R Z4810 u22 22),Z923,Z923⟩,⟨Z1615,Z6162,Z1615,Z1615⟩,⟨(R u49 Z2490 49),(R Z6975 u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3545,Z7786,(R u65 Z233 65)⟩,⟨Z1071,(R (R Z5089 u22 22) u78 78),Z1071,Z1071⟩,⟨(R Z1889 u116 116),Z6426,(R Z1889 u116 116),(R Z1889 u116 116)⟩,⟨(R u113 Z2718 113),Z7201,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u16 Z364 16),Z3760,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1254,Z5405,Z1254,Z1254⟩,⟨Z2062,Z6606,Z2062,Z2062⟩,⟨(R u113 Z2924 113),Z7443,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u16 Z576 16),(R Z4128 u78 78),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1400,(R (R (R Z5769 u32 32) u96 96) u112 112),Z1400,Z1400⟩,⟨(R u43 Z2245 43),(R Z6823 u88 88),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3075,(R Z7560 u116 116),Z3075,Z3075⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3325,(R Z7713 u116 116),(R u65 Z115 65)⟩,⟨Z968,(R (R Z4865 u32 32) u96 96),Z968,Z968⟩,⟨Z1756,(R Z6214 u116 116),Z1756,Z1756⟩,⟨(R u113 Z2518 113),(R Z6999 u92 92),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z289,Z3579,(R Z7835 u116 116),Z289⟩,⟨Z1141,(R (R (R Z5148 u32 32) u78 78) u96 96),Z1141,Z1141⟩,⟨Z1964,(R Z6484 u88 88),Z1964,Z1964⟩,⟨Z2769,(R Z7248 u92 92),Z2769,Z2769⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z3811,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1307,(R (R (R Z5472 u22 22) u32 32) u96 96),Z1307,Z1307⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z6680 u116 116),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2971,Z7471,Z2971,Z2971⟩⟩,⟨⟨(R u45 Z627 45),(R (R Z4432 u32 32) u96 96),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1428,Z5958,Z1428,Z1428⟩,⟨(R u45 Z2300 45),Z6849,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u109 Z3137 109),(R (R Z7592 u92 92) u116 116),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨Z167,Z3433,(R Z7738 u92 92),Z167⟩,⟨Z992,Z4949,Z992,Z992⟩,⟨(R u43 Z1793 43),Z6318,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2556 113),Z7033,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z329,Z3639,Z329,Z329⟩,⟨Z1158,Z5233,Z1158,Z1158⟩,⟨Z1989,Z6530,Z1989,Z1989⟩,⟨Z2804,(R Z7401 u92 92),Z2804,Z2804⟩⟩,⟨⟨Z480,Z3854,Z480,Z480⟩,⟨Z1323,(R (R Z5608 u32 32) u96 96),Z1323,Z1323⟩,⟨Z2202,(R Z6726 u116 116),Z2202,Z2202⟩,⟨Z2991,(R Z7503 u88 88),Z2991,Z2991⟩⟩,⟨⟨(R u16 Z732 16),Z4616,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u93 Z1506 93),(R Z6010 u116 116),(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u109 Z2322 109),Z6873,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3181,(R Z7626 u116 116),Z3181,Z3181⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39849 ok39849)
