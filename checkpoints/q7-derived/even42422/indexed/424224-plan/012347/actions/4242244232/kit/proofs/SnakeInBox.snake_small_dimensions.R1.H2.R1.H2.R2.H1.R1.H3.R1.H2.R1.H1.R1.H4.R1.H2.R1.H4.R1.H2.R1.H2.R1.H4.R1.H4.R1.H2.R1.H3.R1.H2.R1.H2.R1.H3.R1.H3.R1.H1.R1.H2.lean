import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s31536 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 65919677) (lf 3589) (lf 3589)) (node (lf 15482395) (lf 12389920552984) (lf 15482395) (lf 15482395)) (node (lf 8201194005) (lf 15349713500174) (lf 8201194005) (lf 8201194005)) (node (lf 30253882057) (lf 12113699424270) (lf 30253882057) (lf 30253882057))) (node (node (lf 4757210232804084740) (lf 202021) (lf 4757210232804084740) (lf 4757210232804084740)) (node (lf 5299825134215644166) (lf 22590017566) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 25145726619) (lf 15348110221354) (lf 25145726619) (lf 25145726619)) (node (lf 38427) (lf 31717382180) (lf 38427) (lf 38427))) (node (node (lf 10611335695) (lf 216399) (lf 10611335695) (lf 10611335695)) (node (lf 14641550861) (lf 6556273498151980) (lf 14641550861) (lf 14641550861)) (node (lf 100933) (lf 8383657005292552) (lf 100933) (lf 100933)) (node (lf 27576869) (lf 13078996995108) (lf 27576869) (lf 27576869))) (node (node (lf 13380115) (lf 30112564790) (lf 13380115) (lf 13380115)) (node (lf 32128196267) (lf 58815546) (lf 32128196267) (lf 32128196267)) (node (lf 10891859525) (lf 6695219986180108) (lf 10891859525) (lf 10891859525)) (node (lf 56911) (lf 8597104265027626) (lf 56911) (lf 56911)))) (node (node (node (lf 75399) (lf 199939) (lf 75399) (lf 75399)) (node (lf 19657937923086) (lf 15417630288920) (lf 19657937923086) (lf 19657937923086)) (node (lf 10915272581735462) (lf 16247765915668) (lf 10915272581735462) (lf 10915272581735462)) (node (lf 6128983214411523140) (lf 12116141563924) (lf 6128983214411523140) (lf 6128983214411523140))) (node (node (lf 7048439728771718) (lf 219437) (lf 7048439728771718) (lf 7048439728771718)) (node (lf 14103629349) (lf 13219145479198) (lf 14103629349) (lf 14103629349)) (node (lf 21723555584028) (lf 15348380230704) (lf 21723555584028) (lf 21723555584028)) (node (lf 8811378329097370) (lf 12942120613930) (lf 8811378329097370) (lf 8811378329097370))) (node (node (lf 27829026447) (lf 217435) (lf 27829026447) (lf 27829026447)) (node (lf 25412589197) (lf 6556823522405422) (lf 25412589197) (lf 25412589197)) (node (lf 101959) (lf 16789062871048) (lf 101959) (lf 101959)) (node (lf 27577895) (lf 13492657610788) (lf 27577895) (lf 27577895))) (node (node (lf 4974933053049678340) (lf 7258445358575632) (lf 4974933053049678340) (lf 4974933053049678340)) (node (lf 12869161) (lf 28507678796) (lf 12869161) (lf 12869161)) (node (lf 28105345677) (lf 12938067855372) (lf 28105345677) (lf 28105345677)) (node (lf 56937) (lf 8315767530480688) (lf 56937) (lf 56937)))) (node (node (node (lf 18094597) (lf 197903) (lf 18094597) (lf 18094597)) (node (lf 30241275537) (lf 25811237916) (lf 30241275537) (lf 30241275537)) (node (lf 48065177) (lf 31733923948) (lf 48065177) (lf 48065177)) (node (lf 36375) (lf 16787446974484) (lf 36375) (lf 36375))) (node (node (lf 7118946179815563) (lf 219447) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 31319216777) (lf 7048854174194728) (lf 31319216777) (lf 31319216777)) (node (lf 8470158879) (lf 15350799304764) (lf 8470158879) (lf 8470158879)) (node (lf 15491736383696) (lf 12943194355762) (lf 15491736383696) (lf 15491736383696))) (node (node (lf 10884489741) (lf 199029) (lf 10884489741) (lf 10884489741)) (node (lf 14911036971) (lf 24474840116) (lf 14911036971) (lf 14911036971)) (node (lf 5912387943877872708) (lf 6696731277808648) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 31333140680) (lf 16243326221348) (lf 31333140680) (lf 31333140680))) (node (node (lf 40185491) (lf 7259544870211600) (lf 40185491) (lf 40185491)) (node (lf 13217941772456) (lf 15352396292104) (lf 13217941772456) (lf 13217941772456)) (node (lf 11757088458443790) (lf 8315212942824460) (lf 11757088458443790) (lf 11757088458443790)) (node (lf 12955422593949744) (lf 8316454993688626) (lf 12955422593949744) (lf 12955422593949744)))) (node (node (node (lf 37556871) (lf 218393) (lf 37556871) (lf 37556871)) (node (lf 85667) (lf 48788508) (lf 85667) (lf 85667)) (node (lf 8471737899) (lf 31197024292) (lf 8471737899) (lf 8471737899)) (node (lf 8670640303869078) (lf 8597925945964564) (lf 8670640303869078) (lf 8670640303869078))) (node (node (lf 27552717451) (lf 204101) (lf 27552717451) (lf 27552717451)) (node (lf 31590276779) (lf 15418171356200) (lf 31590276779) (lf 31590276779)) (node (lf 13219823967390) (lf 5216926054750216) (lf 13219823967390) (lf 13219823967390)) (node (lf 117443) (lf 16380778830910) (lf 117443) (lf 117443))) (node (node (lf 23794621065) (lf 12803740038168) (lf 23794621065) (lf 23794621065)) (node (lf 14914706959) (lf 50424886) (lf 14914706959) (lf 14914706959)) (node (lf 8177645701663940) (lf 8175849306094600) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 62772907) (lf 6697972254930982) (lf 62772907) (lf 62772907))) (node (node (lf 19253271209992) (lf 14044580845584) (lf 19253271209992) (lf 19253271209992)) (node (lf 32664021683) (lf 14525079255052) (lf 32664021683) (lf 32664021683)) (node (lf 10892384841) (lf 8316449893414924) (lf 10892384841) (lf 10892384841)) (node (lf 64342709) (lf 8390124689217604) (lf 64342709) (lf 64342709))))) (node (node (node (node (lf 5639) (lf 62241469) (lf 5639) (lf 5639)) (node (lf 49100435) (lf 15414409051160) (lf 49100435) (lf 49100435)) (node (lf 10840916898629652) (lf 16247764342798) (lf 10840916898629652) (lf 10840916898629652)) (node (lf 15421268400328) (lf 6626363338413070) (lf 15421268400328) (lf 15421268400328))) (node (node (lf 27015844487) (lf 197927) (lf 27015844487) (lf 27015844487)) (node (lf 31050257063) (lf 6556134180149278) (lf 31050257063) (lf 31050257063)) (node (lf 8809175004832922) (lf 14525355555882) (lf 8809175004832922) (lf 8809175004832922)) (node (lf 113355) (lf 12116950016038) (lf 113355) (lf 113355))) (node (node (lf 4866635143709463558) (lf 214357) (lf 4866635143709463558) (lf 4866635143709463558)) (node (lf 8200149517) (lf 24204306476) (lf 8200149517) (lf 8200149517)) (node (lf 5840189336398889988) (lf 8172963088050184) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 30722629) (lf 12117457523748) (lf 30722629) (lf 30722629))) (node (node (lf 47001235) (lf 98339) (lf 47001235) (lf 47001235)) (node (lf 32123997839) (lf 30120443988) (lf 32123997839) (lf 32123997839)) (node (lf 14651005453) (lf 11703822603276) (lf 14651005453) (lf 14651005453)) (node (lf 32139746991) (lf 6697972791801898) (lf 32139746991) (lf 32139746991)))) (node (node (node (lf 83595) (lf 204035) (lf 83595) (lf 83595)) (node (lf 10066995192540174) (lf 15418167161880) (lf 10066995192540174) (lf 10066995192540174)) (node (lf 48064167) (lf 29974151206) (lf 48064167) (lf 48064167)) (node (lf 32940337813) (lf 14315164835860) (lf 32940337813) (lf 32940337813))) (node (node (lf 11278859) (lf 201009) (lf 11278859) (lf 11278859)) (node (lf 6587435529) (lf 14594340333598) (lf 6587435529) (lf 6587435529)) (node (lf 49641141) (lf 15349990849584) (lf 49641141) (lf 49641141)) (node (lf 24418845) (lf 15965777612842) (lf 24418845) (lf 24418845))) (node (node (lf 7259959083474570) (lf 220075) (lf 7259959083474570) (lf 7259959083474570)) (node (lf 31859237549) (lf 13219149673518) (lf 31859237549) (lf 31859237549)) (node (lf 52792967) (lf 12937530984456) (lf 52792967) (lf 52792967)) (node (lf 64869095) (lf 16378886643748) (lf 64869095) (lf 64869095))) (node (node (lf 12389946041476) (lf 11564209944592) (lf 12389946041476) (lf 12389946041476)) (node (lf 12868113) (lf 58828884) (lf 12868113) (lf 12868113)) (node (lf 29715958413) (lf 15961736366092) (lf 29715958413) (lf 29715958413)) (node (lf 56881) (lf 8316454725253168) (lf 56881) (lf 56881)))) (node (node (node (lf 37032581) (lf 213265) (lf 37032581) (lf 37032581)) (node (lf 30249665177) (lf 13766462820380) (lf 30249665177) (lf 30249665177)) (node (lf 50686633) (lf 32807665780) (lf 50686633) (lf 50686633)) (node (lf 114393) (lf 8315214016566292) (lf 114393) (lf 114393))) (node (node (lf 10342373899) (lf 215355) (lf 10342373899) (lf 10342373899)) (node (lf 7931189803) (lf 23397948456) (lf 7931189803) (lf 7931189803)) (node (lf 25954186935) (lf 16383604743228) (lf 25954186935) (lf 25954186935)) (node (lf 15491735330976) (lf 16241729263666) (lf 15491735330976) (lf 15491735330976))) (node (node (lf 9575653213215752) (lf 215971) (lf 9575653213215752) (lf 9575653213215752)) (node (lf 8468585999) (lf 30115194932) (lf 8468585999) (lf 8468585999)) (node (lf 31325523653) (lf 6626774849970184) (lf 31325523653) (lf 31325523653)) (node (lf 31333126312) (lf 16386402865188) (lf 31333126312) (lf 31333126312))) (node (node (lf 41758355) (lf 13217262753808) (lf 41758355) (lf 41758355)) (node (lf 13217941246096) (lf 15343538936844) (lf 13217941246096) (lf 13217941246096)) (node (lf 28105873039) (lf 6626775386841100) (lf 28105873039) (lf 28105873039)) (node (lf 65924851) (lf 8175856285416508) (lf 65924851) (lf 65924851)))) (node (node (node (lf 39657095) (lf 215325) (lf 39657095) (lf 39657095)) (node (lf 6050564613) (lf 53516316) (lf 6050564613) (lf 6050564613)) (node (lf 5660817894048289818) (lf 32807643172) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 23368217) (lf 8177087867297812) (lf 23368217) (lf 23368217))) (node (node (lf 27560059533) (lf 213321) (lf 27560059533) (lf 27560059533)) (node (lf 8245948021818506) (lf 50417704) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 25954187953) (lf 7327988395808776) (lf 25954187953) (lf 25954187953)) (node (lf 118467) (lf 16793901000772) (lf 118467) (lf 118467))) (node (node (lf 28097979021) (lf 25007256604) (lf 28097979021) (lf 28097979021)) (node (lf 23802500751) (lf 15420859391030) (lf 23802500751) (lf 23802500751)) (node (lf 8177645701663880) (lf 8317823746088968) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 121453) (lf 8386822127777830) (lf 121453) (lf 121453))) (node (node (lf 40185481) (lf 7472850127589392) (lf 40185481) (lf 40185481)) (node (lf 6556824359486610) (lf 15350786721804) (lf 6556824359486610) (lf 6556824359486610)) (node (lf 10892382737) (lf 8390117173024780) (lf 10892382737) (lf 10892382737)) (lf 64874167)))) (node (node (node (node (lf 34323) (lf 33616410812) (lf 34323) (lf 34323)) (node (lf 8194894349) (lf 15415751233560) (lf 8194894349) (lf 8194894349)) (node (lf 64318131) (lf 29972572180) (lf 64318131) (lf 64318131)) (node (lf 15421267873936) (lf 7331287736023054) (lf 15421267873936) (lf 15421267873936))) (node (node (lf 22722978441) (lf 208167) (lf 22722978441) (lf 22722978441)) (node (lf 6415535501558918) (lf 13217534860318) (lf 6415535501558918) (lf 6415535501558918)) (node (lf 96829) (lf 15352405205034) (lf 96829) (lf 96829)) (node (lf 128735) (lf 13491339560998) (lf 128735) (lf 128735))) (node (node (lf 23526186631) (lf 210263) (lf 23526186631) (lf 23526186631)) (node (lf 14645746213) (lf 26888671276) (lf 14645746213) (lf 14645746213)) (node (lf 28641168005) (lf 12116138418184) (lf 28641168005) (lf 28641168005)) (node (lf 64344805) (lf 14316489167908) (lf 64344805) (lf 64344805))) (node (node (lf 7121154581) (lf 52528712) (lf 7121154581) (lf 7121154581)) (node (lf 8385998717799566) (lf 15420595673160) (lf 8385998717799566) (lf 8385998717799566)) (node (lf 5984585725245949964) (lf 14315162738700) (lf 5984585725245949964) (lf 5984585725245949964)) (node (lf 16455422287022) (lf 8386822664648746) (lf 16455422287022) (lf 16455422287022)))) (node (node (node (lf 6836920372497540) (lf 209815) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 7821947101064334) (lf 7472851201331224) (lf 7821947101064334) (lf 7821947101064334)) (node (lf 50163351) (lf 29976772656) (lf 50163351) (lf 50163351)) (node (lf 7755433910044820) (lf 16789066016788) (lf 7755433910044820) (lf 7755433910044820))) (node (node (lf 40704651) (lf 202035) (lf 40704651) (lf 40704651)) (node (lf 46486183) (lf 27421874206) (lf 46486183) (lf 46486183)) (node (lf 50690733) (lf 16247773255728) (lf 50690733) (lf 50690733)) (node (lf 58043085) (lf 12255731147824) (lf 58043085) (lf 58043085))) (node (node (lf 2285640201) (lf 207203) (lf 2285640201) (lf 2285640201)) (node (lf 16243075668650) (lf 26889195566) (lf 16243075668650) (lf 16243075668650)) (node (lf 8106588688450694) (lf 16373517928456) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 62770887) (lf 16791473513508) (lf 62770887) (lf 62770887))) (node (node (lf 14592727393412) (lf 37763088) (lf 14592727393412) (lf 14592727393412)) (node (lf 25950510765) (lf 29966223368) (lf 25950510765) (lf 25950510765)) (node (lf 7754883078391948) (lf 6203875723856908) (lf 7754883078391948) (lf 7754883078391948)) (node (lf 28627505) (lf 8316592164207664) (lf 28627505) (lf 28627505)))) (node (node (node (lf 51714693) (lf 198933) (lf 51714693) (lf 51714693)) (node (lf 15418974878872) (lf 14591636559900) (lf 15418974878872) (lf 15418974878872)) (node (lf 13218614431896) (lf 28366102564) (lf 13218614431896) (lf 13218614431896)) (node (lf 108231) (lf 8174888844025876) (lf 108231) (lf 108231))) (node (node (lf 10342375949) (lf 198973) (lf 10342375949) (lf 10342375949)) (node (lf 5372024290913567754) (lf 15417366046760) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 25954184863) (lf 16247776925758) (lf 25954184863) (lf 25954184863)) (node (lf 51779) (lf 14318926078012) (lf 51779) (lf 51779))) (node (node (lf 23794622093) (lf 210303) (lf 23794622093) (lf 23794622093)) (node (lf 6319525391) (lf 27427641396) (lf 6319525391) (lf 6319525391)) (node (lf 28104297097) (lf 8315624722817032) (lf 28104297097) (lf 28104297097)) (node (lf 28628523) (lf 6626366559638566) (lf 28628523) (lf 28628523))) (node (node (lf 48049799) (lf 23391656976) (lf 48049799) (lf 48049799)) (node (lf 7933290003) (lf 29972568076) (lf 7933290003) (lf 7933290003)) (node (lf 32132404879) (lf 8174887770284044) (lf 32132404879) (lf 32132404879)) (node (lf 125557) (lf 8317006091683900) (lf 125557) (lf 125557)))) (node (node (node (lf 52252295) (lf 210207) (lf 52252295) (lf 52252295)) (node (lf 5262036981152760836) (lf 6133646834028574) (lf 5262036981152760836) (lf 5262036981152760836)) (node (lf 25416263323) (lf 15349719791654) (lf 25416263323) (lf 25416263323)) (node (lf 59093705) (lf 22858978340) (lf 59093705) (lf 59093705))) (node (node (lf 7189451020506244) (lf 211277) (lf 7189451020506244) (lf 7189451020506244)) (node (lf 8200149547) (lf 15420587284520) (lf 8200149547) (lf 8200149547)) (node (lf 50690737) (lf 11014210853896) (lf 50690737) (lf 50690737)) (node (lf 120483) (lf 16248977021032) (lf 120483) (lf 120483))) (node (node (lf 28097987217) (lf 51199006) (lf 28097987217) (lf 28097987217)) (node (lf 32124526247) (lf 13769713946682) (lf 32124526247) (lf 32124526247)) (node (lf 54368971) (lf 8389841758244872) (lf 54368971) (lf 54368971)) (node (lf 62248621) (lf 8319477040074790) (lf 62248621) (lf 62248621))) (node (node (lf 56963733) (lf 15420580993040) (lf 56963733) (lf 56963733)) (node (lf 8527424342803602) (lf 16797519636492) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 21273105) (lf 11703823127566) (lf 21273105) (lf 21273105)) (lf 63035)))) (node (node (node (node (lf 75397) (lf 56895) (lf 75397) (lf 75397)) (node (lf 9998691925767180) (lf 15416556543000) (lf 9998691925767180) (lf 9998691925767180)) (node (lf 64318101) (lf 14522665423892) (lf 64318101) (lf 64318101)) (node (lf 124627) (lf 8388193296097294) (lf 124627) (lf 124627))) (node (node (lf 5921439234722948) (lf 204075) (lf 5921439234722948) (lf 5921439234722948)) (node (lf 8104935922943110) (lf 13218608606238) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 8201198109) (lf 16247771682858) (lf 8201198109) (lf 8201198109)) (node (lf 108187) (lf 16377557605414) (lf 108187) (lf 108187))) (node (node (lf 23529856651) (lf 218455) (lf 23529856651) (lf 23529856651)) (node (lf 5408123594653059084) (lf 58808364) (lf 5408123594653059084) (lf 5408123594653059084)) (node (lf 7473132551373956) (lf 14315161690120) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 64342725) (lf 16790399767588) (lf 64342725) (lf 64342725))) (node (node (lf 4973805503337735172) (lf 114851) (lf 4973805503337735172) (lf 4973805503337735172)) (node (lf 90673) (lf 28506630216) (lf 90673) (lf 90673)) (node (lf 31863445189) (lf 16789063919628) (lf 31863445189) (lf 31863445189)) (node (lf 29153897) (lf 8390121199556650) (lf 29153897) (lf 29153897)))) (node (node (node (lf 9703941) (lf 198925) (lf 9703941) (lf 9703941)) (node (lf 7824008685366414) (lf 28494047256) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 25683650215) (lf 29980442686) (lf 25683650215) (lf 25683650215)) (node (lf 61017) (lf 12939141597204) (lf 61017) (lf 61017))) (node (node (lf 44899979) (lf 219445) (lf 44899979) (lf 44899979)) (node (lf 61166247) (lf 23129511976) (lf 61166247) (lf 61166247)) (node (lf 8471211551) (lf 15349991373874) (lf 8471211551) (lf 8471211551)) (node (lf 114383) (lf 15966582919216) (lf 114383) (lf 114383))) (node (node (lf 10876100105) (lf 209261) (lf 10876100105) (lf 10876100105)) (node (lf 89647) (lf 15420857293870) (lf 89647) (lf 89647)) (node (lf 14114132549) (lf 8174200038640648) (lf 14114132549) (lf 14114132549)) (node (lf 8671741968485542) (lf 16243057784868) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 14430743) (lf 6133644954980368) (lf 14430743) (lf 14430743)) (node (lf 25950509737) (lf 15348101308424) (lf 25950509737) (lf 25950509737)) (node (lf 8318658068973708) (lf 6626363069977612) (lf 8318658068973708) (lf 8318658068973708)) (node (lf 53841) (lf 8319478382252080) (lf 53841) (lf 53841)))) (node (node (node (lf 3936775) (lf 211225) (lf 3936775) (lf 3936775)) (node (lf 18979) (lf 13768073439260) (lf 18979) (lf 18979)) (node (lf 25817600152) (lf 28369254436) (lf 25817600152) (lf 25817600152)) (node (lf 114327) (lf 6697282644239380) (lf 114327) (lf 114327))) (node (node (lf 4830535838627795972) (lf 222127) (lf 4830535838627795972) (lf 4830535838627795972)) (node (lf 31587130027) (lf 24471694376) (lf 31587130027) (lf 31587130027)) (node (lf 25684696735) (lf 16248993536104) (lf 25684696735) (lf 25684696735)) (node (lf 6381115388755739682) (lf 16792827258940) (lf 6381115388755739682) (lf 6381115388755739682))) (node (node (lf 23798817423) (lf 219519) (lf 23798817423) (lf 23798817423)) (node (lf 14910510607) (lf 13219151770678) (lf 14910510607) (lf 14910510607)) (node (lf 31329723081) (lf 8175711867140104) (lf 31329723081) (lf 31329723081)) (node (lf 62248651) (lf 7330466323521574) (lf 62248651) (lf 62248651))) (node (node (lf 9857674860046344) (lf 15417628191760) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 5516420680164066322) (lf 14522663326732) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 8389164252632206) (lf 6626912825795596) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 13096641922902068) (lf 8319479992864828) (lf 13096641922902068) (lf 13096641922902068)))) (node (node (node (lf 5509489161) (lf 218399) (lf 5509489161) (lf 5509489161)) (node (lf 5263726381305709572) (lf 7048440515153950) (lf 5263726381305709572) (lf 5263726381305709572)) (node (lf 25684698795) (lf 16247770634278) (lf 25684698795) (lf 25684698795)) (node (lf 47691) (lf 25543343140) (lf 47691) (lf 47691))) (node (node (lf 73231) (lf 221517) (lf 73231) (lf 73231)) (node (lf 6051088909) (lf 28498241576) (lf 6051088909) (lf 6051088909)) (node (lf 35395) (lf 6202225919532040) (lf 35395) (lf 35395)) (node (lf 8530729332999330) (lf 16799538145390) (lf 8530729332999330) (lf 8530729332999330))) (node (node (lf 7330465535302796) (lf 47212579) (lf 7330465535302796) (lf 7330465535302796)) (node (lf 25681548967) (lf 26892341306) (lf 25681548967) (lf 25681548967)) (node (lf 54367883) (lf 11015017211916) (lf 54367883) (lf 54367883)) (node (lf 62233261) (lf 6697148158074922) (lf 62233261) (lf 62233261))) (node (node (lf 7610840062175368) (lf 28491950096) (lf 7610840062175368) (lf 7610840062175368)) (node (lf 15719492147) (lf 14522663851022) (lf 15719492147) (lf 15719492147)) (node (lf 28105874065) (lf 13078212672526) (lf 28105874065) (lf 28105874065)) (lf 65922747))))) (node (node (node (node (node (lf 5637) (lf 64346845) (lf 5637) (lf 5637)) (node (lf 41760403) (lf 12527360030744) (lf 41760403) (lf 41760403)) (node (lf 15719492133) (lf 15349981936654) (lf 15719492133) (lf 15719492133)) (node (lf 28105347729) (lf 12938336290830) (lf 28105347729) (lf 28105347729))) (node (node (lf 4758337232222555140) (lf 204069) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 5299825683971458054) (lf 6133921711937566) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 33737762475) (lf 14523744937002) (lf 33737762475) (lf 33737762475)) (node (lf 12182188888462362) (lf 31985818660) (lf 12182188888462362) (lf 12182188888462362))) (node (node (lf 10615529999) (lf 221519) (lf 10615529999) (lf 10615529999)) (node (lf 8200149541) (lf 7189592200469548) (lf 8200149541) (lf 8200149541)) (node (lf 11428729413) (lf 11015016163336) (lf 11428729413) (lf 11428729413)) (node (lf 30726757) (lf 14315952294948) (lf 30726757) (lf 30726757))) (node (node (lf 39660179) (lf 26222883898) (lf 39660179) (lf 39660179)) (node (lf 32123999887) (lf 52527176) (lf 32123999887) (lf 32123999887)) (node (lf 14649955909) (lf 6906326220285964) (lf 14649955909) (lf 14649955909)) (node (lf 56879) (lf 6626916852327466) (lf 56879) (lf 56879)))) (node (node (node (lf 83591) (lf 201607) (lf 83591) (lf 83591)) (node (lf 19662099985430) (lf 24467500056) (lf 19662099985430) (lf 19662099985430)) (node (lf 10915272581735446) (lf 55394340) (lf 10915272581735446) (lf 10915272581735446)) (node (lf 6128138514200037396) (lf 12253580518420) (lf 6128138514200037396) (lf 6128138514200037396))) (node (node (lf 7048439728771716) (lf 220461) (lf 7048439728771716) (lf 7048439728771716)) (node (lf 6587436553) (lf 7471889933956126) (lf 6587436553) (lf 6587436553)) (node (lf 25953662637) (lf 14525088692272) (lf 25953662637) (lf 25953662637)) (node (lf 113245) (lf 13079559568426) (lf 113245) (lf 113245))) (node (node (lf 6132957785691270) (lf 218459) (lf 6132957785691270) (lf 6132957785691270)) (node (lf 31859235499) (lf 13218612800558) (lf 31859235499) (lf 31859235499)) (node (lf 20746823) (lf 11425696729096) (lf 20746823) (lf 20746823)) (node (lf 29150759) (lf 14317294477348) (lf 29150759) (lf 29150759))) (node (node (lf 28628560531) (lf 7469551592681488) (lf 28628560531) (lf 28628560531)) (node (lf 12869137) (lf 58824780) (lf 12869137) (lf 12869137)) (node (lf 31867642573) (lf 13075507333132) (lf 31867642573) (lf 31867642573)) (node (lf 29151825) (lf 6697973597108272) (lf 29151825) (lf 29151825)))) (node (node (node (lf 9710085) (lf 200975) (lf 9710085) (lf 9710085)) (node (lf 30249665183) (lf 41434140) (lf 30249665183) (lf 30249665183)) (node (lf 50687657) (lf 31985818707) (lf 50687657) (lf 50687657)) (node (lf 60951) (lf 6203876797598740) (lf 60951) (lf 60951))) (node (node (lf 72205) (lf 220471) (lf 72205) (lf 72205)) (node (lf 61166217) (lf 7259960408300584) (lf 61166217) (lf 61166217)) (node (lf 16543279) (lf 15971287879740) (lf 16543279) (lf 16543279)) (node (lf 7931769028452512) (lf 13080633310258) (lf 7931769028452512) (lf 7931769028452512))) (node (node (lf 10884489737) (lf 205173) (lf 10884489737) (lf 10884489737)) (node (lf 8468586023) (lf 13219151246388) (lf 8468586023) (lf 8468586023)) (node (lf 5911824443228325896) (lf 7330049980126216) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 31333140648) (lf 15970863194148) (lf 31333140648) (lf 31333140648))) (node (node (lf 41759383) (lf 7470651104317456) (lf 41759383) (lf 41759383)) (node (lf 12186746441872) (lf 15972884860936) (lf 12186746441872) (lf 12186746441872)) (node (lf 11759150178276366) (lf 8385581687526412) (lf 11759150178276366) (lf 11759150178276366)) (node (lf 124531) (lf 8597929972496434) (lf 124531) (lf 124531)))) (node (node (node (lf 39654023) (lf 220441) (lf 39654023) (lf 39654023)) (node (lf 87715) (lf 58818588) (lf 87715) (lf 87715)) (node (lf 8202774059) (lf 31733897252) (lf 8202774059) (lf 8202774059)) (node (lf 111193) (lf 8386957150813204) (lf 111193) (lf 111193))) (node (node (lf 27560057483) (lf 206149) (lf 27560057483) (lf 27560057483)) (node (lf 6556273527833738) (lf 25008567336) (lf 6556273527833738) (lf 6556273527833738)) (node (lf 13219822918814) (lf 11013942417416) (lf 13219822918814) (lf 13219822918814)) (node (lf 117411) (lf 16793095694398) (lf 117411) (lf 117411))) (node (node (lf 28089588361) (lf 39863832) (lf 28089588361) (lf 28089588361)) (node (lf 5444222897855681550) (lf 26891292726) (lf 5444222897855681550) (lf 5444222897855681550)) (node (lf 7614145052117128) (lf 8386955540200456) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 65918635) (lf 7331290957248550) (lf 65918635) (lf 65918635))) (node (node (lf 20574972553) (lf 50405392) (lf 20574972553) (lf 20574972553)) (node (lf 25146779283) (lf 15349712975884) (lf 25146779283) (lf 25146779283)) (node (lf 21274189) (lf 8386818638116876) (lf 21274189) (lf 21274189)) (node (lf 64334517) (lf 8390129521055848) (lf 64334517) (lf 64334517))))) (node (node (node (node (lf 9735) (lf 33618516188) (lf 9735) (lf 9735)) (node (lf 49100427) (lf 21246262296) (lf 49100427) (lf 49100427)) (node (lf 10844766129644564) (lf 16385203297294) (lf 10844766129644564) (lf 10844766129644564)) (node (lf 14390073069712) (lf 6626775655276558) (lf 14390073069712) (lf 14390073069712))) (node (node (lf 27017941639) (lf 200999) (lf 27017941639) (lf 27017941639)) (node (lf 24606232199) (lf 23126890526) (lf 24606232199) (lf 24606232199)) (node (lf 8809175004828826) (lf 15349989276714) (lf 8809175004828826) (lf 8809175004828826)) (node (lf 128733) (lf 12254388970534) (lf 128733) (lf 128733))) (node (node (lf 21378702987) (lf 217429) (lf 21378702987) (lf 21378702987)) (node (lf 14645748269) (lf 24472742956) (lf 14645748269) (lf 14645748269)) (node (lf 5840189336935760900) (lf 21510506504) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 30722597) (lf 12254897001508) (lf 30722597) (lf 30722597))) (node (node (lf 47003283) (lf 98467) (lf 47003283) (lf 47003283)) (node (lf 32128196239) (lf 55672916) (lf 32128196239) (lf 32128196239)) (node (lf 14649952781) (lf 12116139466764) (lf 14649952781) (lf 14649952781)) (node (lf 32138698415) (lf 7331291494119466) (lf 32138698415) (lf 32138698415)))) (node (node (node (lf 99979) (lf 206083) (lf 99979) (lf 99979)) (node (lf 21650814607) (lf 25004373016) (lf 21650814607) (lf 21650814607)) (node (lf 48064151) (lf 28364587050) (lf 48064151) (lf 48064151)) (node (lf 29718055573) (lf 15964432289812) (lf 29718055573) (lf 29718055573))) (node (node (lf 19667467) (lf 203057) (lf 19667467) (lf 19667467)) (node (lf 14105727525) (lf 30115183646) (lf 14105727525) (lf 14105727525)) (node (lf 49641133) (lf 14526162438192) (lf 49641133) (lf 49641133)) (node (lf 59095765) (lf 16240655521834) (lf 59095765) (lf 59095765))) (node (node (lf 7259959083474566) (lf 197987) (lf 7259959083474566) (lf 7259959083474566)) (node (lf 31856089741) (lf 25010140206) (lf 31856089741) (lf 31856089741)) (node (lf 60661447) (lf 14311925762056) (lf 60661447) (lf 60661447)) (node (lf 61198023) (lf 16791205077028) (lf 61198023) (lf 61198023))) (node (node (lf 14588969297028) (lf 12388846811152) (lf 14588969297028) (lf 14588969297028)) (node (lf 12866065) (lf 9639002118152) (lf 12866065) (lf 12866065)) (node (lf 31863442061) (lf 16236615321612) (lf 31863442061) (lf 31863442061)) (node (lf 29139505) (lf 8386823469955120) (lf 29139505) (lf 29139505)))) (node (node (node (lf 39129733) (lf 215313) (lf 39129733) (lf 39129733)) (node (lf 30249665169) (lf 14041341775900) (lf 30249665169) (lf 30249665169)) (node (lf 50686617) (lf 29974088740) (lf 50686617) (lf 50686617)) (node (lf 111303) (lf 8596688995374100) (lf 111303) (lf 111303))) (node (node (lf 10346568203) (lf 217403) (lf 10346568203) (lf 10346568203)) (node (lf 5370334616419582986) (lf 6556685278144552) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 25954186927) (lf 16385215355964) (lf 25954186927) (lf 25954186927)) (node (lf 52837) (lf 16379168218162) (lf 52837) (lf 52837))) (node (node (lf 9575653213214728) (lf 199555) (lf 9575653213214728) (lf 9575653213214728)) (node (lf 14914708015) (lf 50423860) (lf 14914708015) (lf 14914708015)) (node (lf 31327621831) (lf 6697143594672136) (lf 31327621831) (lf 31327621831)) (node (lf 31332602024) (lf 16386939738148) (lf 31332602024) (lf 31332602024))) (node (node (lf 48049811) (lf 23123220496) (lf 48049811) (lf 48049811)) (node (lf 91699) (lf 14519710525452) (lf 91699) (lf 91699)) (node (lf 32132931271) (lf 6697144131543052) (lf 32132931271) (lf 32132931271)) (node (lf 64874163) (lf 8316593774820412) (lf 64874163) (lf 64874163)))) (node (node (node (lf 43851399) (lf 217373) (lf 43851399) (lf 43851399)) (node (lf 13567808037) (lf 54041628) (lf 13567808037) (lf 13567808037)) (node (lf 25685227187) (lf 14522670142502) (lf 25685227187) (lf 25685227187)) (node (lf 59093717) (lf 8388194101403668) (lf 59093717) (lf 59093717))) (node (node (lf 27560057477) (lf 214345) (lf 27560057477) (lf 27560057477)) (node (lf 8245948290253962) (lf 7472853348814888) (lf 8245948290253962) (lf 8245948290253962)) (node (lf 50691761) (lf 8172413332232200) (lf 50691761) (lf 50691761)) (node (lf 118435) (lf 16245755795536) (lf 118435) (lf 118435))) (node (node (lf 23798817417) (lf 58803740) (lf 23798817417) (lf 23798817417)) (node (lf 32124526251) (lf 27696602166) (lf 32124526251) (lf 32124526251)) (node (lf 8177645701662856) (lf 8388192490790920) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 28613165) (lf 8386959566732326) (lf 28613165) (lf 28613165))) (node (node (lf 21649238665) (lf 15420044120080) (lf 21649238665) (lf 21649238665)) (node (lf 8527424343074466) (lf 15972885909516) (lf 8527424343074466) (lf 8527424343074466)) (node (lf 21274129) (lf 11015017736206) (lf 21274129) (lf 21274129)) (lf 64868023)))) (node (node (node (node (lf 4650039322884967428) (lf 17212680288444) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 9996488740972556) (lf 22588444696) (lf 9996488740972556) (lf 9996488740972556)) (node (lf 32930883221) (lf 28358756372) (lf 32930883221) (lf 32930883221)) (node (lf 43603) (lf 8175712672446478) (lf 43603) (lf 43603))) (node (node (lf 27017945737) (lf 197931) (lf 27017945737) (lf 27017945737)) (node (lf 8104935923207842) (lf 23395327006) (lf 8104935923207842) (lf 8104935923207842)) (node (lf 8202775085) (lf 15971283161130) (lf 8202775085) (lf 8202775085)) (node (lf 114331) (lf 14315973287974) (lf 114331) (lf 114331))) (node (node (lf 23529857679) (lf 213335) (lf 23529857679) (lf 23529857679)) (node (lf 14641547789) (lf 27425544236) (lf 14641547789) (lf 14641547789)) (node (lf 28642216581) (lf 12253577372680) (lf 28642216581) (lf 28642216581)) (node (lf 61196997) (lf 15965762901028) (lf 61196997) (lf 61196997))) (node (node (lf 11416121877) (lf 53577292) (lf 11416121877) (lf 11416121877)) (node (lf 8386960926004366) (lf 27432884296) (lf 8386960926004366) (lf 8386960926004366)) (node (lf 5984586550283113484) (lf 15964430192652) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 32139484334) (lf 8316591358901290) (lf 32139484334) (lf 32139484334)))) (node (node (node (lf 68101) (lf 222127) (lf 68101) (lf 68101)) (node (lf 7824008820896918) (lf 26883428376) (lf 7824008820896918) (lf 7824008820896918)) (node (lf 64847543) (lf 28366684210) (lf 64847543) (lf 64847543)) (node (lf 8600134121530516) (lf 11702186297364) (lf 8600134121530516) (lf 8600134121530516))) (node (node (lf 44898955) (lf 205107) (lf 44898955) (lf 44898955)) (node (lf 23800925833) (lf 27690310686) (lf 23800925833) (lf 23800925833)) (node (lf 49638061) (lf 16385212210224) (lf 49638061) (lf 49638061)) (node (lf 113365) (lf 12942925920304) (lf 113365) (lf 113365))) (node (node (lf 6581132813) (lf 209251) (lf 6581132813) (lf 6581132813)) (node (lf 16241464267916) (lf 15420588857390) (lf 16241464267916) (lf 16241464267916)) (node (lf 102985) (lf 6203875186985992) (lf 102985) (lf 102985)) (node (lf 62770855) (lf 13081949796388) (lf 62770855) (lf 62770855))) (node (node (lf 14592728181380) (lf 5921851526102032) (lf 14592728181380) (lf 14592728181380)) (node (lf 23802501777) (lf 15346759126024) (lf 23802501777) (lf 23802501777)) (node (lf 8317833031813260) (lf 6626088192068620) (lf 8317833031813260) (lf 8317833031813260)) (node (lf 55889) (lf 8386960908909616) (lf 55889) (lf 55889)))) (node (node (node (lf 51718789) (lf 202005) (lf 51718789) (lf 51718789)) (node (lf 15418974878864) (lf 45111324) (lf 15418974878864) (lf 15418974878864)) (node (lf 25817606312) (lf 29976715300) (lf 25817606312) (lf 25817606312)) (node (lf 108183) (lf 8315626333429780) (lf 108183) (lf 108183))) (node (node (lf 10346570253) (lf 203069) (lf 10346570253) (lf 10346570253)) (node (lf 5372024291182003210) (lf 24203257896) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 25954180767) (lf 16385215880254) (lf 25954180767) (lf 25954180767)) (node (lf 54887) (lf 15968193531964) (lf 54887) (lf 54887))) (node (node (lf 28089589389) (lf 211867) (lf 28089589389) (lf 28089589389)) (node (lf 14910510631) (lf 27696077876) (lf 14910510631) (lf 14910510631)) (node (lf 31329718981) (lf 7330599735944200) (lf 31329718981) (lf 31329718981)) (node (lf 29152843) (lf 6274935152992294) (lf 29152843) (lf 29152843))) (node (node (lf 6414433838244998) (lf 15417359755280) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 15450533427) (lf 28356659212) (lf 15450533427) (lf 15450533427)) (node (lf 32132402831) (lf 8315625259687948) (lf 32132402831) (lf 32132402831)) (node (lf 15733664309) (lf 8177093236006972) (lf 15733664309) (lf 15733664309)))) (node (node (node (lf 6977933276680327) (lf 213279) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 5263726381306497570) (lf 6344753068134430) (lf 5263726381306497570) (lf 5263726381306497570)) (node (lf 33738290867) (lf 15349988228134) (lf 33738290867) (lf 33738290867)) (node (lf 59093657) (lf 23664287780) (lf 59093657) (lf 59093657))) (node (node (lf 14041896524426) (lf 212301) (lf 14041896524426) (lf 14041896524426)) (node (lf 6588487181) (lf 27424495656) (lf 6588487181) (lf 6588487181)) (node (lf 50690721) (lf 9776428751880) (lf 50690721) (lf 50690721)) (node (lf 124611) (lf 16386415975528) (lf 124611) (lf 124611))) (node (node (lf 6203464102779016) (lf 12804414010408) (lf 6203464102779016) (lf 6203464102779016)) (node (lf 25682075279) (lf 14594347673658) (lf 25682075279) (lf 25682075279)) (node (lf 61709003) (lf 8390116636153864) (lf 61709003) (lf 61709003)) (node (lf 31871310509) (lf 8389845784776742) (lf 31871310509) (lf 31871310509))) (node (node (lf 42283657) (lf 27418204176) (lf 42283657) (lf 42283657)) (node (lf 92725) (lf 29972569102) (lf 92725) (lf 92725)) (node (lf 21271057) (lf 12116139991054) (lf 21271057) (lf 21271057)) (lf 128755)))) (node (node (node (node (lf 83589) (lf 26267245665342) (lf 83589) (lf 83589)) (node (lf 5119330265992800268) (lf 23393754136) (lf 5119330265992800268) (lf 5119330265992800268)) (node (lf 16792832795796) (lf 15348104454164) (lf 16792832795796) (lf 16792832795796)) (node (lf 108179) (lf 21513652244) (lf 108179) (lf 108179))) (node (node (lf 7047339141565572) (lf 207147) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 86569) (lf 7190140077239326) (lf 86569) (lf 86569)) (node (lf 11122461266434076) (lf 16383600024618) (lf 11122461266434076) (lf 11122461266434076)) (node (lf 128715) (lf 16789874468902) (lf 128715) (lf 128715))) (node (node (lf 27824823947) (lf 221527) (lf 27824823947) (lf 27824823947)) (node (lf 25413638827) (lf 7471479764576302) (lf 25413638827) (lf 25413638827)) (node (lf 8036082504795268) (lf 15964429144072) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 16799288642244) (lf 12255702310948) (lf 16799288642244) (lf 16799288642244))) (node (node (lf 4974931403244577796) (lf 114883) (lf 4974931403244577796) (lf 4974931403244577796)) (node (lf 6589012521) (lf 58822728) (lf 6589012521) (lf 6589012521)) (node (lf 27567950477) (lf 11701112555532) (lf 27567950477) (lf 27567950477)) (node (lf 56941) (lf 6626917657633840) (lf 56941) (lf 56941)))) (node (node (node (lf 18092549) (lf 203021) (lf 18092549) (lf 18092549)) (node (lf 25946308249) (lf 58798104) (lf 25946308249) (lf 25946308249)) (node (lf 8668436843023510) (lf 29985161296) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 45591) (lf 13076581074964) (lf 45591) (lf 45591))) (node (node (lf 53288587) (lf 210231) (lf 53288587) (lf 53288587)) (node (lf 31317118601) (lf 6345166727175208) (lf 31317118601) (lf 31317118601)) (node (lf 16545335) (lf 16247773780018) (lf 16545335) (lf 16545335)) (node (lf 114335) (lf 16241460828208) (lf 114335) (lf 114335))) (node (node (lf 10884489743) (lf 205711) (lf 10884489743) (lf 10884489743)) (node (lf 6589011495) (lf 27694505006) (lf 6589011495) (lf 6589011495)) (node (lf 10890807817) (lf 8314937528044552) (lf 10890807817) (lf 10890807817)) (node (lf 27562537) (lf 16380497262628) (lf 27562537) (lf 27562537))) (node (node (lf 14429715) (lf 6555857423192080) (lf 14429715) (lf 14429715)) (node (lf 23801975441) (lf 15349711927304) (lf 23801975441) (lf 23801975441)) (node (lf 106063) (lf 6696731814679564) (lf 106063) (lf 106063)) (node (lf 53809) (lf 8389847126954032) (lf 53809) (lf 53809)))) (node (node (node (lf 10228231) (lf 213273) (lf 10228231) (lf 10228231)) (node (lf 20003) (lf 47212572) (lf 20003) (lf 20003)) (node (lf 25817075864) (lf 29979867172) (lf 25817075864) (lf 25817075864)) (node (lf 126663) (lf 8597238751192084) (lf 126663) (lf 126663))) (node (node (lf 4830535840238408708) (lf 198981) (lf 4830535840238408708) (lf 4830535840238408708)) (node (lf 25144153739) (lf 13219148100648) (lf 25144153739) (lf 25144153739)) (node (lf 25683648159) (lf 16386432490600) (lf 25683648159) (lf 25683648159)) (node (lf 118501) (lf 13494560786494) (lf 118501) (lf 118501))) (node (node (lf 28093784719) (lf 221567) (lf 28093784719) (lf 28093784719)) (node (lf 8468057615) (lf 15418175026230) (lf 8468057615) (lf 8468057615)) (node (lf 29180138121) (lf 8316449356544008) (lf 29180138121) (lf 29180138121)) (node (lf 62248619) (lf 8174891259944998) (lf 62248619) (lf 62248619))) (node (node (lf 19253271211028) (lf 24465402896) (lf 19253271211028) (lf 19253271211028)) (node (lf 5516420955041973266) (lf 15347297047564) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 8389164252630158) (lf 6697968765270028) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 64349909) (lf 8389848737566780) (lf 64349909) (lf 64349909)))) (node (node (node (lf 9804456457) (lf 220447) (lf 9804456457) (lf 9804456457)) (node (lf 7394316839) (lf 7189178004557854) (lf 7394316839) (lf 7394316839)) (node (lf 25684698779) (lf 16385209588774) (lf 25684698779) (lf 25684698779)) (node (lf 63069) (lf 26348652580) (lf 63069) (lf 63069))) (node (node (lf 4165213707) (lf 210255) (lf 4165213707) (lf 4165213707)) (node (lf 14641550885) (lf 58806312) (lf 14641550885) (lf 14641550885)) (node (lf 101059) (lf 6624438387743752) (lf 101059) (lf 101059)) (node (lf 117349) (lf 11704602217508) (lf 117349) (lf 117349))) (node (node (lf 7330465535302792) (lf 47269428) (lf 7330465535302792) (lf 7330465535302792)) (node (lf 23533014671) (lf 27429214266) (lf 23533014671) (lf 23533014671)) (node (lf 61707915) (lf 10189282486284) (lf 61707915) (lf 61707915)) (node (lf 16317982808236) (lf 7330466860392490) (lf 16317982808236) (lf 16317982808236))) (node (node (lf 79387) (lf 58794000) (lf 79387) (lf 79387)) (node (lf 7126927893) (lf 15347297571854) (lf 7126927893) (lf 7126927893)) (node (lf 30253883081) (lf 16239308625934) (lf 30253883081) (lf 30253883081)) (lf 65918651))))) (node (node (node (node (node (lf 9733) (lf 64346813) (lf 9733) (lf 9733)) (node (lf 41760395) (lf 39860248) (lf 41760395) (lf 41760395)) (node (lf 15719492117) (lf 15352397864974) (lf 15719492117) (lf 15719492117)) (node (lf 30253882001) (lf 13075775768590) (lf 30253882001) (lf 30253882001))) (node (node (lf 4758337233296296964) (lf 207141) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 5299825684776764422) (lf 6345027946043422) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 6697975103968410) (lf 14525087119402) (lf 6697975103968410) (lf 6697975103968410)) (node (lf 114397) (lf 32791128100) (lf 114397) (lf 114397))) (node (node (lf 10615537167) (lf 211285) (lf 10615537167) (lf 10615537167)) (node (lf 6588484109) (lf 7259960945171500) (lf 6588484109) (lf 6588484109)) (node (lf 11427678725) (lf 6624850704607240) (lf 11427678725) (lf 11427678725)) (node (lf 28625477) (lf 15965226028068) (lf 28625477) (lf 28625477))) (node (node (lf 40708755) (lf 30113613370) (lf 40708755) (lf 40708755)) (node (lf 25681546895) (lf 53575756) (lf 25681546895) (lf 25681546895)) (node (lf 14651005509) (lf 21511555084) (lf 14651005509) (lf 14651005509)) (node (lf 29138479) (lf 6697285597029418) (lf 29138479) (lf 29138479)))) (node (node (node (lf 99975) (lf 201987) (lf 99975) (lf 99975)) (node (lf 19662099985422) (lf 13219143906328) (lf 19662099985422) (lf 19662099985422)) (node (lf 10915272581729302) (lf 58540068) (lf 10915272581729302) (lf 10915272581729302)) (node (lf 6128983214411523092) (lf 12940775290900) (lf 6128983214411523092) (lf 6128983214411523092))) (node (node (lf 71179) (lf 216367) (lf 71179) (lf 71179)) (node (lf 14105727527) (lf 15418168734750) (lf 14105727527) (lf 14105727527)) (node (lf 50690747) (lf 15349722413104) (lf 50690747) (lf 50690747)) (node (lf 24422989) (lf 13491876431914) (lf 24422989) (lf 24422989))) (node (node (lf 7258857692533894) (lf 221531) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 31855040141) (lf 15417636056110) (lf 31855040141) (lf 31855040141)) (node (lf 54366919) (lf 11700575684616) (lf 54366919) (lf 54366919)) (node (lf 27037223) (lf 15966568210468) (lf 27037223) (lf 27037223))) (node (node (lf 28628560517) (lf 15413601644560) (lf 28628560517) (lf 28628560517)) (node (lf 6588486161) (lf 28508203086) (lf 6588486161) (lf 6588486161)) (node (lf 31864494733) (lf 13487825766412) (lf 31864494733) (lf 31864494733)) (node (lf 29151793) (lf 7331292299425840) (lf 29151793) (lf 29151793)))) (node (node (node (lf 18098693) (lf 206095) (lf 18098693) (lf 18098693)) (node (lf 25946305169) (lf 11979749609500) (lf 25946305169) (lf 25946305169)) (node (lf 50687641) (lf 32002359406) (lf 50687641) (lf 50687641)) (node (lf 12041175985327126) (lf 6204151675507732) (lf 12041175985327126) (lf 12041175985327126))) (node (node (lf 3896777227) (lf 210235) (lf 3896777227) (lf 3896777227)) (node (lf 15966585310344) (lf 7471066642406440) (lf 15966585310344) (lf 15966585310344)) (node (lf 16543263) (lf 15972898492476) (lf 16543263) (lf 16543263)) (node (lf 15491736383648) (lf 13492950173746) (lf 15491736383648) (lf 15491736383648))) (node (node (lf 9575649051678728) (lf 207221) (lf 9575649051678728) (lf 9575649051678728)) (node (lf 6589009423) (lf 25011713076) (lf 6589009423) (lf 6589009423)) (node (lf 5912387943877872648) (lf 8315212405953544) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 16042568028328) (lf 16245742149668) (lf 16042568028328) (lf 16042568028328))) (node (node (lf 40185479) (lf 15415749136400) (lf 40185479) (lf 40185479)) (node (lf 13217941772432) (lf 16247762769928) (lf 13217941772432) (lf 13217941772432)) (node (lf 11759150178274318) (lf 8596687921632268) (lf 11759150178274318) (lf 11759150178274318)) (node (lf 30729779) (lf 8316592432643122) (lf 30729779) (lf 30729779)))) (node (node (node (lf 43848327) (lf 211229) (lf 43848327) (lf 43848327)) (node (lf 91811) (lf 98332) (lf 91811) (lf 91811)) (node (lf 8471209515) (lf 32002333732) (lf 8471209515) (lf 8471209515)) (node (lf 23374409) (lf 8598063384919060) (lf 23374409) (lf 23374409))) (node (node (lf 23257750149) (lf 209221) (lf 23257750149) (lf 23257750149)) (node (lf 8245948290520738) (lf 14182026091560) (lf 8245948290520738) (lf 8245948290520738)) (node (lf 13150432353438) (lf 6202088480577544) (lf 13150432353438) (lf 13150432353438)) (node (lf 120551) (lf 16244145182788) (lf 120551) (lf 120551))) (node (node (lf 23798817421) (lf 39880216) (lf 23798817421) (lf 23798817421)) (node (lf 23802500775) (lf 15420590954550) (lf 23802500775) (lf 23802500775)) (node (lf 8177095005538440) (lf 7331836686534664) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 61707947) (lf 8175715893671974) (lf 61707947) (lf 61707947))) (node (node (lf 40185493) (lf 7191375148781584) (lf 40185493) (lf 40185493)) (node (lf 32664022707) (lf 14525347691532) (lf 32664022707) (lf 32664022707)) (node (lf 10892384785) (lf 8597924872222732) (lf 10892384785) (lf 10892384785)) (lf 16868812368052)))) (node (node (node (node (lf 9739) (lf 33618516156) (lf 9739) (lf 9739)) (node (lf 12803069781130) (lf 6133646028722200) (lf 12803069781130) (lf 12803069781130)) (node (lf 49638067) (lf 21513676308) (lf 49638067) (lf 49638067)) (node (lf 15421268400272) (lf 6697144399978510) (lf 15421268400272) (lf 15421268400272))) (node (node (lf 20573393541) (lf 202023) (lf 20573393541) (lf 20573393541)) (node (lf 31052357287) (lf 6415534129699870) (lf 31052357287) (lf 31052357287)) (node (lf 8809037429298330) (lf 14526160865322) (lf 8809037429298330) (lf 8809037429298330)) (node (lf 113307) (lf 12941583743014) (lf 113307) (lf 113307))) (node (node (lf 23526186635) (lf 218453) (lf 23526186635) (lf 23526186635)) (node (lf 14642600461) (lf 25009615916) (lf 14642600461) (lf 14642600461)) (node (lf 28642218693) (lf 11428943645704) (lf 28642218693) (lf 28642218693)) (node (lf 26511909) (lf 12942094390308) (lf 26511909) (lf 26511909))) (node (node (lf 7400970914441363) (lf 98371) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 6697148857535630) (lf 114880) (lf 6697148857535630) (lf 6697148857535630)) (node (lf 5984586550283113540) (lf 12940773193740) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 32139496654) (lf 8175716430542890) (lf 32139496654) (lf 32139496654)))) (node (node (node (lf 83603) (lf 207763) (lf 83603) (lf 83603)) (node (lf 21650812559) (lf 50409496) (lf 21650812559) (lf 21650812559)) (node (lf 64843443) (lf 29975199786) (lf 64843443) (lf 64843443)) (node (lf 32939281045) (lf 16239310198804) (lf 32939281045) (lf 32939281045))) (node (node (lf 11279883) (lf 197939) (lf 11279883) (lf 11279883)) (node (lf 14103628297) (lf 50412574) (lf 14103628297) (lf 14103628297)) (node (lf 25953659565) (lf 15350796159024) (lf 25953659565) (lf 25953659565)) (node (lf 59095757) (lf 16378094476330) (lf 59095757) (lf 59095757))) (node (node (lf 7259959083209862) (lf 200035) (lf 7259959083209862) (lf 7259959083209862)) (node (lf 31859235469) (lf 30115191854) (lf 31859235469) (lf 31859235469)) (node (lf 54365831) (lf 15961199495176) (lf 54365831) (lf 54365831)) (node (lf 61197991) (lf 12943168136228) (lf 61197991) (lf 61197991))) (node (node (lf 14592728181394) (lf 14038120544272) (lf 14592728181394) (lf 14592728181394)) (node (lf 10699422554935312) (lf 15343269451784) (lf 10699422554935312) (lf 10699422554935312)) (node (lf 31867640461) (lf 16374054799372) (lf 31867640461) (lf 31867640461)) (node (lf 55913) (lf 8597929704060976) (lf 55913) (lf 55913)))) (node (node (node (lf 51712645) (lf 216337) (lf 51712645) (lf 51712645)) (node (lf 13215790084240) (lf 14178781253660) (lf 13215790084240) (lf 13215790084240)) (node (lf 47534745) (lf 28364526628) (lf 47534745) (lf 47534745)) (node (lf 126681) (lf 6626776460582932) (lf 126681) (lf 126681))) (node (node (lf 3896777221) (lf 219451) (lf 3896777221) (lf 3896777221)) (node (lf 5372024291182269986) (lf 13218342791208) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 25954186911) (lf 16797532219452) (lf 25954186911) (lf 25954186911)) (node (lf 54885) (lf 16791485081650) (lf 54885) (lf 54885))) (node (node (lf 19499129481) (lf 201607) (lf 19499129481) (lf 19499129481)) (node (lf 14911036943) (lf 15420053557300) (lf 14911036943) (lf 14911036943)) (node (lf 31325523593) (lf 7330462296989704) (lf 31325523593) (lf 31325523593)) (node (lf 120427) (lf 6204154091426854) (lf 120427) (lf 120427))) (node (node (lf 41758343) (lf 7259957187075088) (lf 41758343) (lf 41758343)) (node (lf 7933291059) (lf 15344344246284) (lf 7933291059) (lf 7933291059)) (node (lf 32132931215) (lf 6908250365648908) (lf 32132931215) (lf 32132931215)) (node (lf 65922739) (lf 8386962519522364) (lf 65922739) (lf 65922739)))) (node (node (node (lf 52240007) (lf 218397) (lf 52240007) (lf 52240007)) (node (lf 13569905189) (lf 55617564) (lf 13569905189) (lf 13569905189)) (node (lf 25685227179) (lf 15347303863334) (lf 25685227179) (lf 25685227179)) (node (lf 56994505) (lf 8390118246766612) (lf 56994505) (lf 56994505))) (node (node (lf 11839114384516) (lf 216393) (lf 11839114384516) (lf 11839114384516)) (node (lf 88621) (lf 15420050411560) (lf 88621) (lf 88621)) (node (lf 50691745) (lf 8313150821636104) (lf 50691745) (lf 50691745)) (node (lf 124651) (lf 16383194750032) (lf 124651) (lf 124651))) (node (node (lf 28093784713) (lf 99868) (lf 28093784713) (lf 28093784713)) (node (lf 25682075303) (lf 28501911606) (lf 25682075303) (lf 25682075303)) (node (lf 104011) (lf 8599298724896776) (lf 104011) (lf 104011)) (node (lf 12814616116631596) (lf 8598065800838182) (lf 12814616116631596) (lf 12814616116631596))) (node (node (lf 42283669) (lf 26881331216) (lf 42283669) (lf 42283669)) (node (lf 8527149196461202) (lf 16247763818508) (lf 8527149196461202) (lf 8527149196461202)) (node (lf 21273161) (lf 21512079374) (lf 21273161) (lf 21273161)) (lf 33215335606)))) (node (node (node (node (lf 69253) (lf 32811104444) (lf 69253) (lf 69253)) (node (lf 9998687764228108) (lf 15416288106520) (lf 9998687764228108) (lf 9998687764228108)) (node (lf 49638037) (lf 29969369108) (lf 49638037) (lf 49638037)) (node (lf 109267) (lf 8316450161850382) (lf 109267) (lf 109267))) (node (node (lf 27022140041) (lf 199979) (lf 27022140041) (lf 27022140041)) (node (lf 8104385361822854) (lf 24200636446) (lf 8104385361822854) (lf 8104385361822854)) (node (lf 8202775069) (lf 15972893773866) (lf 8202775069) (lf 8202775069)) (node (lf 108235) (lf 15965240741926) (lf 108235) (lf 108235))) (node (node (lf 27824824975) (lf 214359) (lf 27824824975) (lf 27824824975)) (node (lf 14645746189) (lf 27693980716) (lf 14645746189) (lf 14645746189)) (node (lf 30791797381) (lf 12940772145160) (lf 30791797381) (lf 30791797381)) (node (lf 64346853) (lf 16240641856548) (lf 64346853) (lf 64346853))) (node (node (lf 11422413333) (lf 54101582) (lf 11422413333) (lf 11422413333)) (node (lf 8386960926002318) (lf 15420864109640) (lf 8386960926002318) (lf 8386960926002318)) (node (lf 5984586550283110412) (lf 16239308101644) (lf 5984586550283110412) (lf 5984586550283110412)) (node (lf 32138435758) (lf 8317828309491754) (lf 32138435758) (lf 32138435758)))) (node (node (node (lf 3412485) (lf 206089) (lf 3412485) (lf 3412485)) (node (lf 7824008820896910) (lf 27420301336) (lf 7824008820896910) (lf 7824008820896910)) (node (lf 48058007) (lf 29977296946) (lf 48058007) (lf 48058007)) (node (lf 8600133718083732) (lf 12114504730644) (lf 8600133718083732) (lf 8600133718083732))) (node (node (lf 53287563) (lf 207155) (lf 53287563) (lf 53287563)) (node (lf 31319216807) (lf 28495620126) (lf 31319216807) (lf 31319216807)) (node (lf 13219555535020) (lf 16797529073712) (lf 13219555535020) (lf 13219555535020)) (node (lf 113357) (lf 13080364874800) (lf 113357) (lf 113357))) (node (node (lf 10876100109) (lf 199021) (lf 10876100109) (lf 10876100109)) (node (lf 16243074880652) (lf 27426068526) (lf 16243074880652) (lf 16243074880652)) (node (lf 9816541705) (lf 6626087655197704) (lf 9816541705) (lf 9816541705)) (node (lf 64868007) (lf 14318905096228) (lf 64868007) (lf 64868007))) (node (node (lf 77335) (lf 6414432739015696) (lf 77335) (lf 77335)) (node (lf 25950510761) (lf 14522662278152) (lf 25950510761) (lf 25950510761)) (node (lf 8318658068976780) (lf 6204150601765900) (lf 8318658068976780) (lf 8318658068976780)) (node (lf 55857) (lf 8598067143015472) (lf 55857) (lf 55857)))) (node (node (node (lf 13488918433925) (lf 205077) (lf 13488918433925) (lf 13488918433925)) (node (lf 7894515137982608) (lf 30110407708) (lf 7894515137982608) (lf 7894515137982608)) (node (lf 25817606296) (lf 28366627876) (lf 25817606296) (lf 25817606296)) (node (lf 114375) (lf 8597101312237588) (lf 114375) (lf 114375))) (node (node (lf 10346576397) (lf 205117) (lf 10346576397) (lf 10346576397)) (node (lf 25144679083) (lf 6556822717099048) (lf 25144679083) (lf 25144679083)) (node (lf 25684700847) (lf 16247778498628) (lf 25684700847) (lf 25684700847)) (node (lf 58983) (lf 16243071440956) (lf 58983) (lf 58983))) (node (node (lf 21647138441) (lf 213375) (lf 21647138441) (lf 21647138441)) (node (lf 8468059663) (lf 28501387316) (lf 8468059663) (lf 8468059663)) (node (lf 29178038921) (lf 6697968228399112) (lf 29178038921) (lf 29178038921)) (node (lf 29152811) (lf 6626778876502054) (lf 29152811) (lf 29152811))) (node (node (lf 78361) (lf 24196966416) (lf 78361) (lf 78361)) (node (lf 5514450355327091730) (lf 29967271948) (lf 5514450355327091730) (lf 5514450355327091730)) (node (lf 8389164252632262) (lf 8385994004389900) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 15729994293) (lf 8317830725410876) (lf 15729994293) (lf 15729994293)))) (node (node (node (lf 70153) (lf 215327) (lf 70153) (lf 70153)) (node (lf 5263725831013024772) (lf 6415121812836382) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 25416259227) (lf 15352404156454) (lf 25416259227) (lf 25416259227)) (node (lf 56988313) (lf 23932724260) (lf 56988313) (lf 56988313))) (node (node (lf 14041895736452) (lf 215373) (lf 14041895736452) (lf 14041895736452)) (node (lf 14642600491) (lf 15420855721000) (lf 14642600491) (lf 14642600491)) (node (lf 50684577) (lf 5850382196022280) (lf 50684577) (lf 50684577)) (node (lf 124579) (lf 16386952846444) (lf 124579) (lf 124579))) (node (node (lf 7329364009621640) (lf 30108894760) (lf 7329364009621640) (lf 7329364009621640)) (node (lf 32128197295) (lf 30115198010) (lf 32128197295) (lf 32128197295)) (node (lf 53843595) (lf 11014211902476) (lf 53843595) (lf 53843595)) (node (lf 62245581) (lf 6274935689863210) (lf 62245581) (lf 62245581))) (node (node (lf 29167530633) (lf 15420849429520) (lf 29167530633) (lf 29167530633)) (node (lf 8201201189) (lf 29967796238) (lf 8201201189) (lf 8201201189)) (node (lf 28105874121) (lf 12253578945550) (lf 28105874121) (lf 28105874121)) (lf 128747)))) (node (node (node (node (lf 99973) (lf 197891) (lf 99973) (lf 99973)) (node (lf 9998691925764108) (lf 6556683130660888) (lf 9998691925764108) (lf 9998691925764108)) (node (lf 93751) (lf 15349715073044) (lf 93751) (lf 93751)) (node (lf 109141) (lf 11428946791444) (lf 109141) (lf 109141))) (node (node (lf 7048438653193348) (lf 208171) (lf 7048438653193348) (lf 7048438653193348)) (node (lf 6587436581) (lf 15417631861790) (lf 6587436581) (lf 6587436581)) (node (lf 21723557161004) (lf 16385210637354) (lf 21723557161004) (lf 21723557161004)) (node (lf 104091) (lf 12117486886954) (lf 104091) (lf 104091))) (node (node (lf 23529856647) (lf 210267) (lf 23529856647) (lf 23529856647)) (node (lf 23801976461) (lf 15417367619630) (lf 23801976461) (lf 23801976461)) (node (lf 8036632260609156) (lf 16239307053064) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 118375) (lf 12942899699748) (lf 118375) (lf 118375))) (node (node (lf 4974933052512019460) (lf 5921439209238544) (lf 4974933052512019460) (lf 4974933052512019460)) (node (lf 12869165) (lf 15420865158220) (lf 12869165) (lf 12869165)) (node (lf 31863445133) (lf 12113430988812) (lf 31863445133) (lf 31863445133)) (node (lf 29153873) (lf 6697286402335792) (lf 29153873) (lf 29153873)))) (node (node (node (lf 5511685) (lf 206093) (lf 5511685) (lf 5511685)) (node (lf 30241275545) (lf 11566088993820) (lf 30241275545) (lf 30241275545)) (node (lf 50687669) (lf 31197053032) (lf 50687669) (lf 50687669)) (node (lf 42567) (lf 13488899508244) (lf 42567) (lf 42567))) (node (node (lf 44906123) (lf 213303) (lf 44906123) (lf 44906123)) (node (lf 46486153) (lf 6415535471877160) (lf 46486153) (lf 46486153)) (node (lf 16545327) (lf 16797529598002) (lf 16545327) (lf 16545327)) (node (lf 30257033937) (lf 16378899782704) (lf 30257033937) (lf 30257033937))) (node (node (lf 6581131785) (lf 216433) (lf 6581131785) (lf 6581131785)) (node (lf 8468586027) (lf 28499814446) (lf 8468586027) (lf 8468586027)) (node (lf 14112033289) (lf 8385306272746504) (lf 14112033289) (lf 14112033289)) (node (lf 31333388969) (lf 16792815695908) (lf 31333388969) (lf 31333388969))) (node (node (lf 14433815) (lf 13216725880848) (lf 14433815) (lf 14433815)) (node (lf 25950509713) (lf 15349980363784) (lf 25950509713) (lf 25950509713)) (node (lf 14919441935) (lf 7330050516997132) (lf 14919441935) (lf 14919441935)) (node (lf 27566641) (lf 8390122004863024) (lf 27566641) (lf 27566641)))) (node (node (node (lf 10231303) (lf 214297) (lf 10231303) (lf 10231303)) (node (lf 22051) (lf 47737884) (lf 22051) (lf 22051)) (node (lf 95803) (lf 29980392484) (lf 95803) (lf 95803)) (node (lf 102039) (lf 6697969839011860) (lf 102039) (lf 102039))) (node (node (lf 4830535840239196676) (lf 200005) (lf 4830535840239196676) (lf 4830535840239196676)) (node (lf 31590275755) (lf 7049678807921704) (lf 31590275755) (lf 31590275755)) (node (lf 6768549873409182) (lf 16386969361516) (lf 6768549873409182) (lf 6768549873409182)) (node (lf 120549) (lf 15968461967422) (lf 120549) (lf 120549))) (node (node (lf 28097979023) (lf 12803737941008) (lf 28097979023) (lf 28097979023)) (node (lf 14914706983) (lf 25012237366) (lf 14914706983) (lf 14914706983)) (node (lf 31327621769) (lf 8386818101245960) (lf 31327621769) (lf 31327621769)) (node (lf 65920747) (lf 6626916315456550) (lf 65920747) (lf 65920747))) (node (node (lf 9857674860046344) (lf 15418165064720) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 25146780339) (lf 14523468636172) (lf 25146780339) (lf 25146780339)) (node (lf 8389164117101710) (lf 7331287467587596) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 64349877) (lf 8390123615475772) (lf 64349877) (lf 64349877)))) (node (node (node (lf 9808650761) (lf 198949) (lf 9808650761) (lf 9808650761)) (node (lf 5298136284355380230) (lf 7259546749259806) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 25684694683) (lf 16797526452262) (lf 25684694683) (lf 25684694683)) (node (lf 47643) (lf 27959271460) (lf 47643) (lf 47643))) (node (node (lf 4165213703) (lf 213327) (lf 4165213703) (lf 4165213703)) (node (lf 8199099917) (lf 6345167264046124) (lf 8199099917) (lf 8199099917)) (node (lf 102083) (lf 6694807132445704) (lf 102083) (lf 102083)) (node (lf 28627557) (lf 12116920650788) (lf 28627557) (lf 28627557))) (node (node (lf 7330465535301768) (lf 47220276) (lf 7330465535301768) (lf 7330465535301768)) (node (lf 32123999911) (lf 27697650746) (lf 32123999911) (lf 32123999911)) (node (lf 8247326714725514) (lf 6202638773266444) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 122479) (lf 8174891796815914) (lf 122479) (lf 122479))) (node (node (lf 8141339) (lf 10878086297624) (lf 8141339) (lf 8141339)) (node (lf 15717393957) (lf 15348102881294) (lf 15717393957) (lf 15717393957)) (node (lf 28105872017) (lf 16376747580430) (lf 28105872017) (lf 28105872017)) (lf 65923821))))) (node (node (node (node (node (lf 34309) (lf 64338621) (lf 34309) (lf 34309)) (node (lf 49102491) (lf 13215385795608) (lf 49102491) (lf 49102491)) (node (lf 15717386773) (lf 15972886433806) (lf 15717386773) (lf 15717386773)) (node (lf 30253879953) (lf 6626088460504078) (lf 30253879953) (lf 30253879953))) (node (node (lf 20573393543) (lf 208165) (lf 20573393543) (lf 20573393543)) (node (lf 23532490375) (lf 6415396690745374) (lf 23532490375) (lf 23532490375)) (node (lf 8809175004832938) (lf 15349720840234) (lf 8809175004832938) (lf 8809175004832938)) (node (lf 113363) (lf 11704633152550) (lf 113363) (lf 113363))) (node (node (lf 4866635141830415366) (lf 212309) (lf 4866635141830415366) (lf 4866635141830415366)) (node (lf 14642600485) (lf 13218343839788) (lf 14642600485) (lf 14642600485)) (node (lf 5840188786643076100) (lf 7328538151626760) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 28625445) (lf 16377544461348) (lf 28625445) (lf 28625445))) (node (node (lf 47000211) (lf 51213370) (lf 47000211) (lf 47000211)) (node (lf 32128196263) (lf 54100046) (lf 32128196263) (lf 32128196263)) (node (lf 10891856397) (lf 11428944694284) (lf 10891856397) (lf 10891856397)) (node (lf 29138479) (lf 8315766725174314) (lf 29138479) (lf 29138479)))) (node (node (node (lf 75403) (lf 203659) (lf 75403) (lf 75403)) (node (lf 19662099983374) (lf 7471889128649752) (lf 19662099983374) (lf 19662099983374)) (node (lf 50163379) (lf 28363538470) (lf 50163379) (lf 50163379)) (node (lf 29181184661) (lf 13078214245396) (lf 29181184661) (lf 29181184661))) (node (node (lf 3938827) (lf 198961) (lf 3938827) (lf 3938827)) (node (lf 14103629321) (lf 25005945886) (lf 14103629321) (lf 14103629321)) (node (lf 25416264365) (lf 14525357128752) (lf 25416264365) (lf 25416264365)) (node (lf 24422941) (lf 14316510158890) (lf 24422941) (lf 24422941))) (node (node (lf 7259957204161670) (lf 207763) (lf 7259957204161670) (lf 7259957204161670)) (node (lf 25413638797) (lf 24473267246) (lf 25413638797) (lf 25413638797)) (node (lf 60658375) (lf 12112894117896) (lf 60658375) (lf 60658375)) (node (lf 62771943) (lf 16241447165988) (lf 62771943) (lf 62771943))) (node (node (lf 28635902613) (lf 20438855696) (lf 28635902613) (lf 28635902613)) (node (lf 12868137) (lf 58825806) (lf 12868137) (lf 12868137)) (node (lf 31867640517) (lf 14312462632972) (lf 31867640517) (lf 31867640517)) (node (lf 56913) (lf 8175717235849264) (lf 56913) (lf 56913)))) (node (node (node (lf 18106885) (lf 211217) (lf 18106885) (lf 18106885)) (node (lf 30241272465) (lf 12392068042780) (lf 30241272465) (lf 30241272465)) (node (lf 48059033) (lf 32804520052) (lf 48059033) (lf 48059033)) (node (lf 111315) (lf 6626364143719444) (lf 111315) (lf 111315))) (node (node (lf 6047406603) (lf 212283) (lf 6047406603) (lf 6047406603)) (node (lf 87595) (lf 15416560737320) (lf 87595) (lf 87595)) (node (lf 16539167) (lf 16247776401468) (lf 16539167) (lf 16539167)) (node (lf 15491736379552) (lf 14317583900722) (lf 15491736379552) (lf 15491736379552))) (node (node (lf 9575653213215756) (lf 203659) (lf 9575653213215756) (lf 9575653213215756)) (node (lf 14911036967) (lf 14594346100788) (lf 14911036967) (lf 14911036967)) (node (lf 5912387943877871624) (lf 8385581150655496) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 16042568028328) (lf 16248963387428) (lf 16042568028328) (lf 16042568028328))) (node (node (lf 48050839) (lf 22586347536) (lf 48050839) (lf 48050839)) (node (lf 13217941770384) (lf 16385201724424) (lf 13217941770384) (lf 13217941770384)) (node (lf 32132931275) (lf 6274931663331340) (lf 32132931275) (lf 32132931275)) (node (lf 64349875) (lf 7331431348993084) (lf 64349875) (lf 64349875)))) (node (node (node (lf 52236935) (lf 212253) (lf 52236935) (lf 52236935)) (node (lf 7125357093) (lf 52465692) (lf 7125357093) (lf 7125357093)) (node (lf 5660817894048293914) (lf 32804497444) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 23374361) (lf 7331838297147412) (lf 23374361) (lf 23374361))) (node (node (lf 27552717445) (lf 211273) (lf 27552717445) (lf 27552717445)) (node (lf 8245123388097674) (lf 30115188776) (lf 8245123388097674) (lf 8245123388097674)) (node (lf 50691773) (lf 6624300948789256) (lf 50691773) (lf 50691773)) (node (lf 124647) (lf 16381584137284) (lf 124647) (lf 124647))) (node (node (lf 28093784717) (lf 51195928) (lf 28093784717) (lf 28093784717)) (node (lf 25682075307) (lf 27428165686) (lf 25682075307) (lf 25682075307)) (node (lf 8177644761352328) (lf 8177086256685064) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 8812479994762410) (lf 8316453383075878) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 21649239689) (lf 7261743893483536) (lf 21649239689) (lf 21649239689)) (node (lf 32664020627) (lf 15349981412364) (lf 32664020627) (lf 32664020627)) (node (lf 21274185) (lf 8319473550413836) (lf 21274185) (lf 21274185)) (lf 60983)))) (node (node (node (node (lf 34315) (lf 33618507964) (lf 34315) (lf 34315)) (node (lf 3899402765) (lf 7470652178059288) (lf 3899402765) (lf 3899402765)) (node (lf 47539861) (lf 28361959444) (lf 47539861) (lf 47539861)) (node (lf 15421268398224) (lf 6697969033705486) (lf 15421268398224) (lf 15421268398224))) (node (node (lf 27015844485) (lf 204071) (lf 27015844485) (lf 27015844485)) (node (lf 31050256007) (lf 6556271619103774) (lf 31050256007) (lf 31050256007)) (node (lf 8809174868251802) (lf 14527771484202) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 114379) (lf 13079022697510) (lf 114379) (lf 114379))) (node (node (lf 21378702983) (lf 221525) (lf 21378702983) (lf 21378702983)) (node (lf 8199096845) (lf 50419756) (lf 8199096845) (lf 8199096845)) (node (lf 30791799493) (lf 11703821554696) (lf 30791799493) (lf 30791799493)) (node (lf 62247653) (lf 13079533868068) (lf 62247653) (lf 62247653))) (node (node (lf 76309) (lf 100032) (lf 76309) (lf 76309)) (node (lf 8386960926004390) (lf 7262026287585352) (lf 8386960926004390) (lf 8386960926004390)) (node (lf 5984022775292528652) (lf 13490529011724) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 32139496622) (lf 8316453919946794) (lf 32139496622) (lf 32139496622)))) (node (node (node (lf 99987) (lf 208131) (lf 99987) (lf 99987)) (node (lf 25677872783) (lf 7261744967225368) (lf 25677872783) (lf 25677872783)) (node (lf 50163367) (lf 28366159920) (lf 50163367) (lf 50163367)) (node (lf 8600134121530564) (lf 16376749153300) (lf 8600134121530564) (lf 8600134121530564))) (node (node (lf 37558923) (lf 199987) (lf 37558923) (lf 37558923)) (node (lf 14105727497) (lf 26885001246) (lf 14105727497) (lf 14105727497)) (node (lf 50690741) (lf 15972895346736) (lf 50690741) (lf 50690741)) (node (lf 115421) (lf 16790411339818) (lf 115421) (lf 115421))) (node (node (lf 74257) (lf 202083) (lf 74257) (lf 74257)) (node (lf 12942929384588) (lf 50420782) (lf 12942929384588) (lf 12942929384588)) (node (lf 60657287) (lf 16236078450696) (lf 60657287) (lf 60657287)) (node (lf 64872167) (lf 16241715602468) (lf 64872167) (lf 64872167))) (node (node (lf 7471476828873860) (lf 30102534160) (lf 7471476828873860) (lf 7471476828873860)) (node (lf 23802501801) (lf 15343537888264) (lf 23802501801) (lf 23802501801)) (node (lf 8318658068976836) (lf 16786373232652) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 28627537) (lf 8175854674803760) (lf 28627537) (lf 28627537)))) (node (node (node (lf 39131781) (lf 220433) (lf 39131781) (lf 39131781)) (node (lf 15414813339792) (lf 44060700) (lf 15414813339792) (lf 15414813339792)) (node (lf 50680473) (lf 29975139364) (lf 50680473) (lf 50680473)) (node (lf 111255) (lf 7330463907602452) (lf 111255) (lf 111255))) (node (node (lf 6047408653) (lf 220475) (lf 6047408653) (lf 6047408653)) (node (lf 5372023466279846922) (lf 7049266491058216) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 25954184879) (lf 15972899016766) (lf 25954184879) (lf 25954184879)) (node (lf 58981) (lf 13494292351036) (lf 58981) (lf 58981))) (node (node (lf 21647138445) (lf 213919) (lf 21647138445) (lf 21647138445)) (node (lf 8468059687) (lf 26890768436) (lf 8468059687) (lf 8468059687)) (node (lf 31327621829) (lf 8174887233413128) (lf 31327621829) (lf 31327621829)) (node (lf 29153899) (lf 6274522836128806) (lf 29153899) (lf 29153899))) (node (node (lf 48053911) (lf 15416554445840) (lf 48053911) (lf 48053911)) (node (lf 7932765715) (lf 28361955340) (lf 7932765715) (lf 7932765715)) (node (lf 27836386959) (lf 7330462833860620) (lf 27836386959) (lf 27836386959)) (node (lf 8813030826419378) (lf 8176268602279996) (lf 8813030826419378) (lf 8813030826419378)))) (node (node (node (lf 43855495) (lf 220445) (lf 43855495) (lf 43855495)) (node (lf 13566757381) (lf 114716) (lf 13566757381) (lf 13566757381)) (node (lf 25416263339) (lf 15348109172774) (lf 25416263339) (lf 25416263339)) (node (lf 56994457) (lf 22322105380) (lf 56994457) (lf 56994457))) (node (node (lf 14038137640068) (lf 221513) (lf 14038137640068) (lf 14038137640068)) (node (lf 6588487205) (lf 26887622696) (lf 6588487205) (lf 6588487205)) (node (lf 25954181793) (lf 8383519566338056) (lf 25954181793) (lf 25954181793)) (node (lf 120515) (lf 16795511613520) (lf 120515) (lf 120515))) (node (node (lf 28097979017) (lf 26222869534) (lf 28097979017) (lf 28097979017)) (node (lf 23802498703) (lf 58813494) (lf 23802498703) (lf 23802498703)) (node (lf 20748875) (lf 8319473013542920) (lf 20748875) (lf 20748875)) (node (lf 62248653) (lf 8177090283216934) (lf 62248653) (lf 62248653))) (node (node (lf 40184457) (lf 7262018771392528) (lf 40184457) (lf 40184457)) (node (lf 8527424074368146) (lf 16385202773004) (lf 8527424074368146) (lf 8527424074368146)) (node (lf 10891858449) (lf 11428945218574) (lf 10891858449) (lf 10891858449)) (lf 128635)))) (node (node (node (node (lf 71301) (lf 60991) (lf 71301) (lf 71301)) (node (lf 9998691925767188) (lf 23125317656) (lf 9998691925767188) (lf 9998691925767188)) (node (lf 64322229) (lf 15346762271764) (lf 64322229) (lf 64322229)) (node (lf 108227) (lf 8386818906552334) (lf 108227) (lf 108227))) (node (node (lf 27022144137) (lf 203051) (lf 27022144137) (lf 27022144137)) (node (lf 8104935117636742) (lf 6556821374921758) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 8202770973) (lf 16246161070122) (lf 8202770973) (lf 8202770973)) (node (lf 128723) (lf 16240118650918) (lf 128723) (lf 128723))) (node (node (lf 27829019279) (lf 217431) (lf 27829019279) (lf 27829019279)) (node (lf 5408123594653062156) (lf 28499290156) (lf 5408123594653062156) (lf 5408123594653062156)) (node (lf 8036632798268098) (lf 13078211099656) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 62245573) (lf 16378081334308) (lf 62245573) (lf 62245573))) (node (node (lf 11422415381) (lf 55674452) (lf 11422415381) (lf 11422415381)) (node (lf 8386960790473870) (lf 27701320776) (lf 8386960790473870) (lf 8386960790473870)) (node (lf 31864494795) (lf 16376747056140) (lf 31864494795) (lf 31864494795)) (node (lf 16455422287022) (lf 8319477576945706) (lf 16455422287022) (lf 16455422287022)))) (node (node (node (lf 5509637) (lf 208137) (lf 5509637) (lf 5509637)) (node (lf 7824008820894862) (lf 27688737816) (lf 7824008820894862) (lf 7824008820894862)) (node (lf 64843431) (lf 29979918396) (lf 64843431) (lf 64843431)) (node (lf 45639) (lf 12251944208404) (lf 45639) (lf 45639))) (node (node (lf 40705675) (lf 214325) (lf 40705675) (lf 40705675)) (node (lf 44387977) (lf 58801182) (lf 44387977) (lf 44387977)) (node (lf 97855) (lf 15349722937394) (lf 97855) (lf 97855)) (node (lf 115423) (lf 13492681738288) (lf 115423) (lf 115423))) (node (node (lf 6581132809) (lf 203117) (lf 6581132809) (lf 6581132809)) (node (lf 16243075668620) (lf 7473266470984750) (lf 16243075668620) (lf 16243075668620)) (node (lf 10890808841) (lf 7329775102217224) (lf 10890808841) (lf 10890808841)) (node (lf 60657319) (lf 15968178829348) (lf 60657319) (lf 60657319))) (node (node (lf 8139287) (lf 21244165136) (lf 8139287) (lf 8139287)) (node (lf 25950510737) (lf 15347295998984) (lf 25950510737) (lf 25950510737)) (node (lf 8318657665534092) (lf 6274519346467852) (lf 8318657665534092) (lf 8318657665534092)) (node (lf 28615217) (lf 8177091625394224) (lf 28615217) (lf 28615217)))) (node (node (node (lf 69127) (lf 206101) (lf 69127) (lf 69127)) (node (lf 15418974875792) (lf 45636636) (lf 15418974875792) (lf 15418974875792)) (node (lf 24474898584) (lf 29977240612) (lf 24474898584) (lf 24474898584)) (node (lf 126687) (lf 6626913899537428) (lf 126687) (lf 126687))) (node (node (lf 4829408839209325572) (lf 209815) (lf 4829408839209325572) (lf 4829408839209325572)) (node (lf 23533541003) (lf 15417634483240) (lf 23533541003) (lf 23533541003)) (node (lf 25684700831) (lf 16385220598864) (lf 25684700831) (lf 25684700831)) (node (lf 58987) (lf 16380510395452) (lf 58987) (lf 58987))) (node (node (lf 23794622089) (lf 215423) (lf 23794622089) (lf 23794622089)) (node (lf 14914706987) (lf 58812468) (lf 14914706987) (lf 14914706987)) (node (lf 31325522569) (lf 7331286930716680) (lf 31325522569) (lf 31325522569)) (node (lf 62773995) (lf 6697147621204006) (lf 62773995) (lf 62773995))) (node (node (lf 19244814706696) (lf 6556819495873552) (lf 19244814706696) (lf 19244814706696)) (node (lf 5516420955310679586) (lf 15346760174604) (lf 5516420955310679586) (lf 5516420955310679586)) (node (lf 7825252091006094) (lf 8597100238495756) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 25579378755636) (lf 8388199470112828) (lf 25579378755636) (lf 25579378755636)))) (node (node (node (lf 9802355205) (lf 217375) (lf 9802355205) (lf 9802355205)) (node (lf 5263726380768838660) (lf 6555859302240286) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 33738290859) (lf 15972892725286) (lf 33738290859) (lf 33738290859)) (node (lf 15422343712920) (lf 25274906660) (lf 15422343712920) (lf 15422343712920))) (node (node (lf 14041896524420) (lf 216397) (lf 14041896524420) (lf 14041896524420)) (node (lf 8199099941) (lf 27692932136) (lf 8199099941) (lf 8199099941)) (node (lf 13288409751712) (lf 5991119685426184) (lf 13288409751712) (lf 13288409751712)) (node (lf 100003) (lf 16799269709932) (lf 100003) (lf 100003))) (node (node (lf 7330463521249416) (lf 12805219316782) (lf 7330463521249416) (lf 7330463521249416)) (node (lf 32124526223) (lf 50426938) (lf 32124526223) (lf 32124526223)) (node (lf 61710027) (lf 6624438924614668) (lf 61710027) (lf 61710027)) (node (lf 62245549) (lf 6626779413372970) (lf 62245549) (lf 62245549))) (node (node (lf 56963721) (lf 27686640656) (lf 56963721) (lf 56963721)) (node (lf 8201201173) (lf 15346760698894) (lf 8201201173) (lf 8201201173)) (node (lf 30253883085) (lf 12940773718030) (lf 30253883085) (lf 30253883085)) (lf 128699)))) (node (node (node (node (lf 71303) (lf 199555) (lf 71303) (lf 71303)) (node (lf 81439) (lf 24199063576) (lf 81439) (lf 81439)) (node (lf 8470160935) (lf 15349983509524) (lf 8470160935) (lf 8470160935)) (node (lf 15725791765) (lf 11703824700436) (lf 15725791765) (lf 15725791765))) (node (node (lf 7048439726935172) (lf 216365) (lf 7048439726935172) (lf 7048439726935172)) (node (lf 5513169417) (lf 24469072926) (lf 5513169417) (lf 5513169417)) (node (lf 11122461266434076) (lf 16795916888106) (lf 11122461266434076) (lf 11122461266434076)) (node (lf 128667) (lf 12254925841450) (lf 128667) (lf 128667))) (node (node (lf 27829018247) (lf 212315) (lf 27829018247) (lf 27829018247)) (node (lf 31856089771) (lf 24204830766) (lf 31856089771) (lf 31856089771)) (node (lf 8036632797480068) (lf 16376746007560) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 29151847) (lf 13080339177508) (lf 29151847) (lf 29151847))) (node (node (lf 4974933053048890372) (lf 7047339124469776) (lf 4974933053048890372) (lf 4974933053048890372)) (node (lf 6589010449) (lf 27702369356) (lf 6589010449) (lf 6589010449)) (node (lf 31864494789) (lf 12250870466572) (lf 31864494789) (lf 31864494789)) (node (lf 29153841) (lf 7330605104653360) (lf 29153841) (lf 29153841)))) (node (node (node (lf 9705989) (lf 208141) (lf 9705989) (lf 9705989)) (node (lf 25946308241) (lf 12528165338140) (lf 25946308241) (lf 25946308241)) (node (lf 48065193) (lf 31730778220) (lf 48065193) (lf 48065193)) (node (lf 60999) (lf 16237689063444) (lf 60999) (lf 60999))) (node (node (lf 53302923) (lf 214327) (lf 53302923) (lf 53302923)) (node (lf 61170345) (lf 6556272961281064) (lf 61170345) (lf 61170345)) (node (lf 16545311) (lf 15349993995324) (lf 16545311) (lf 16545311)) (node (lf 30255981217) (lf 16791216646192) (lf 30255981217) (lf 30255981217))) (node (node (lf 10876099081) (lf 218023) (lf 10876099081) (lf 10876099081)) (node (lf 6589011471) (lf 58809390) (lf 6589011471) (lf 6589011471)) (node (lf 14114132489) (lf 6626362533106696) (lf 14114132489) (lf 14114132489)) (node (lf 31332864681) (lf 15968447265828) (lf 31332864681) (lf 31332864681))) (node (node (lf 14429703) (lf 7048438636105744) (lf 14429703) (lf 14429703)) (node (lf 25950507665) (lf 14527762571272) (lf 25950507665) (lf 25950507665)) (node (lf 11759150178276422) (lf 8174475453420556) (lf 11759150178276422) (lf 11759150178276422)) (node (lf 41521) (lf 6697973865543730) (lf 41521) (lf 41521)))) (node (node (node (lf 18632199) (lf 217369) (lf 18632199) (lf 18632199)) (node (lf 26147) (lf 25818592284) (lf 26147) (lf 26147)) (node (lf 8471737907) (lf 29985120292) (lf 8471737907) (lf 8471737907)) (node (lf 126615) (lf 8386819711858708) (lf 126615) (lf 126615))) (node (node (lf 23257750155) (lf 202053) (lf 23257750155) (lf 23257750155)) (node (lf 25144678027) (lf 7260785042027560) (lf 25144678027) (lf 25144678027)) (node (lf 13219823971486) (lf 16799286225004) (lf 13219823971486) (lf 13219823971486)) (node (lf 124645) (lf 16243339876414) (lf 124645) (lf 124645))) (node (node (lf 21647137417) (lf 51191824) (lf 21647137417) (lf 21647137417)) (node (lf 14910508559) (lf 30115195958) (lf 14910508559) (lf 14910508559)) (node (lf 31329718921) (lf 7331424369671176) (lf 31329718921) (lf 31329718921)) (node (lf 62772939) (lf 6697285060158502) (lf 62772939) (lf 62772939))) (node (node (lf 19253271211016) (lf 25002275856) (lf 19253271211016) (lf 19253271211016)) (node (lf 25146254995) (lf 15348102357004) (lf 25146254995) (lf 25146254995)) (node (lf 107089) (lf 8175712404011020) (lf 107089) (lf 107089)) (node (lf 64342741) (lf 8319480261300286) (lf 64342741) (lf 64342741)))) (node (node (node (lf 9808654857) (lf 199973) (lf 9808654857) (lf 9808654857)) (node (lf 5299825684777029154) (lf 15415752806430) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 33738815147) (lf 14523476500522) (lf 33738815147) (lf 33738815147)) (node (lf 42571) (lf 31180509220) (lf 42571) (lf 42571))) (node (node (lf 6316368399) (lf 215375) (lf 6316368399) (lf 6316368399)) (node (lf 14645746219) (lf 6415536008748076) (lf 14645746219) (lf 14645746219)) (node (lf 104131) (lf 7328125834763272) (lf 104131) (lf 104131)) (node (lf 27576901) (lf 12941557517348) (lf 27576901) (lf 27576901))) (node (node (lf 75283) (lf 12806293058614) (lf 75283) (lf 75283)) (node (lf 25681548943) (lf 28502960186) (lf 25681548943) (lf 25681548943)) (node (lf 105037) (lf 6624851241478156) (lf 105037) (lf 105037)) (node (lf 56939) (lf 8315629286219818) (lf 56939) (lf 56939))) (node (node (lf 15481371) (lf 11565283686424) (lf 15481371) (lf 15481371)) (node (lf 15717393941) (lf 14525079779342) (lf 15717393941) (lf 15717393941)) (node (lf 30253883025) (lf 16789064443918) (lf 30253883025) (lf 30253883025)) (lf 65923773))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12c883a2149a6e14e84fd411c152695807e6af84b243e904616785963668ea222e88c22329fce13c9ad26ab9aa614d87e619484ca6a6855614e9ace69b8e5a214852e01087d1411d0fa695807e6af84b25df978244b904e458a17e69b904613c84e23678df63838e163808e1a14d853a6b49ada6b39aca6a686523a48e866ab8a922a98dce3758e522308cc249a9aa620f87ad49ac82221583121f6504785f9a6e44a9046445926a43e858e695807e0619abe5df97821f9a18a6b4866619a8ea23839fce14d85426b389e28659ada1fe880e8399aa66839aca868ce2622988b6215885a0f8a19b8128cc23958e8d865da6e69590fa01f8e0e7f385426b385361f9977e5e08e2222988b60e3a1966a988761fd8fd63f49a0e8688fca3169ac9865c38e3888f8e2168fca3378cc23958e85862c7e669584b28629ada8659fce36584fe20e883e6a984ca3e39fd21f589564f7619738a87e6695977e5e0853614e85426a69ace1949aae4f78e863a487ea3738dd63958e526a99fd23f28856864ccda330618b6958e162019fce6ab853a1949a9985fd0fa1639a5601f8186130a17e6b38e5a8629aa6864a19a7f385368659aca8689ad214da1ab3878e85868c9f269590fa01f9fce14d926a46d8ea22c5a0e62839ada2998e223a261971f9a196199a1a219a61a73168361868c85227888a5865ce261f98e5a1309a565df97828659ada2039a0e214852e7f480de3e5a19f8128e89866da563838e163869ad26b69aca865cf8e27d9fed864ce5a69584b2864618b85f9ace39690fa695807e12ca18a864c4f21388df6863c5363a1618b85f9ace3969a561fe9ada15ca1873888e8585fc4c243e90720549a5601f84b23809fce13c85361559a9a85d86522789ad23cc9ad639986e21e38526097885206c9aa62bf8b1685f9ac9860c0e214b617f69587f61fe9a0e6b6a17b029a03985dc7e61309a566ab93de1fa88066a99ada2148f8e7f4401f167801e36c61731058412018616f12e91124498502004859d85acf6a6b4616781f9acd858cd6628f615f3fb8919856ceaa6b561573768f1d40ed03a00961530998759853c412244614b3e39ad9851c93a6ab61431179a314a0c4b619c84fe140883e02e9abe1bf99fd40fd15a40f92823ec613f404900205a613b30e8c3e6b2a13727da1332d58a3d84bc9f23848c3e285612b2799a312d3ccda3194b332d38b3235061274a59159431c3be419d066431528b4169289848d1624a3912d845cfb22bfa11540ac70e6af501b4068d1640a611f0f688a1846c70a67f611730e8c3e28f9ac9844c0da330610f27d8a3d842ce4e3a261073938e85840c9f22858fb2470a0ff49d928583ed1264a591b583dc0d614a60f34a69151418d06249c60ef4a5911183ae0a616860e73818b163b660e36b48f6a6a660df14080ba67f60db4029ad1835d04e44660d34029ad9833c3da68c60838209a85832cea216660c73dd9acd830ceb235060bf444929645360bb3d89acd42bc8de42b60b7445a0b34a6912982bc3021ea607b1a79a8619c86ba1ada07982ae0a646850af3ad85d1416d05a42b60a74a59125828ceb63bd609f445929a4574b730b29a312d9cb723448b650d7c042294835e33a8ad1826d24e41e51bf41d928e46f60973e387dd824d28e440608f0ac9a31822ce0e02184f1821ceca05f85d1820c8de6ab607f3d29ad581ed9fe6b5817281dcec217360733558cd6361606f12e80ba1a8850181ad08e6b1d2a6438571f3939ff5095ce2e4054253094803e09553df6959aae2009a0d4f3d3ce2f98bda4f753cf5c793de2f193cd5c7cbe22f5971d6a3d3aa50f80f65a753df4f78bce4f25a8302d8e421405a0355c8e7658859fb05c8eb617559ef67e99ee68086aa6a359ef1b086ae67b59fb6a099fa1ac9ac5819ce663ab8f2d3a5ce9655751db49f91d9818da6e6a686766a1605f35b8ce23038d853a5ce765404e933a58db63a4605b35b8c2a3358cc1696c54a14e9a59815cd6e2fb8ae22eb601735ca015814c4b612c84ba77d604f059863a076595b1be9959812caa62a48cc1656cec23c85957656995633060475f297ce330604327198b980fceba3c64f933308d423e48fd93fdcff63fc8df12b5c40a0184acb2b58c962b2603b27d8c5a38c8a3d3aecebe3ae8d4180dd29e48360333538c4610aa02f484a02b4a490d1809cade2c74af32bc8bb9804cce235b8bf68048d1236060233938f1d807cd722928ae22fa8bad806cfee16a895624560172928bb5804ca4a35b8bf62eb600f35b8c023568d81802cfee4094f2b3b085d53c9cf2a3728f25801c3be800d0e24a990b14acd0f249492b1243c3fe24a88cd23ac8ea05e85d1242c90e34f89097ffc39210184717fec71214c5ff73888e817fccede3ba8df17fbcee23bb8df17fac40e1195fe71e688457f8c3720ca83b97f7c37a1115fdb6b59ad23cf9a9905ac16205a8d417f5c4ba1ab88c21665fd30c387d97f3c4b213a5fcb02781dd) (ReplayFast.packedGroup 6 0x43e815a4a5912616546936958dce3998e5a6b59ace38090ad143c8ba5df978200a804203880de035869267f8f963e387c2330850e6b660c76a68daa08489ba818c6fa49acf526b549bb21484ca26e869284c50af1329a5612c85de1a08eaa166912e4a3910213984ea1f980867f49a0d1a4c8ba21484ca695802a00f804203587da67f87e62069aae49a90fa43f91024a5929a4a3912645491a61a49a86420c67e40ac15a5394693695860623c9abe1a4959a1d69ad20978266674864a07649bb21484ca373a0c6149450f6958e1612c867e177815a165912e4a39102139880e68383e20d4421336a88526a684ca69584b242ba062143902a85f85d66a1a1463738f863e385321499ada01080ae035857238587d267f9ace1f9881a224815a1399aae43e9296449908249594e600788c26b59abe26e8f2210f8b76084614713288521f8804284cc52214c8572399a16540ac4ca3728dda14c80421f8450f6a68daa21490ae132a18a8518042035850e1f487e267f881a36f9aae49a90fa4a5912640a9a863a1a131862da9a36a8e66396a16540ac15a40a61476a68daa21484ca14ba0c715ca0c5007ceaa38f801d7feda561778852132926a43e9296449902a05699fe7fe870a6b59abe7f5ceaa7f561336b39a9a36aa07f1bea07d818c85242b84ca695803e013814a1f487e2207881a3739a0e6ab8532021860649a90fa44092964a3912641d902a6a186f605999fe6748422851502b695860612c859e5398eaa230902a6b550af132867242b803e013853237387e142bc67213290ae14c804203587e267f8dda19fa1ad42bc6723728e661759ad61a09a8536ada9a1329a6e36a86721a2a0621a3868667f9ad66af81723b088f21754dab69b9a9a1329a5612c977e5e08daa4a590fa49a9aae20690ae83884ea0198002001808e021807e6b29a0e67489f60c383520d883e20f283da315a13236f8f9a3e5816a330806229480da28d8b3635088e210687d2213846d84cc30e1329a5612c9fd21f7883a22e88de13e9a86445a0b216560e36958e168389ad942bc4ca69585da18285de18399d26a19ad205990ad838da56383a0d958dc30e0d8526b69584b224886063a69ada208926a6b48e0e13984ea4f78066023830e8699ac949ac4ca3e3926a2089a5612c977e5e08e2a41384e213a93de3868e027f49aca6b3885a27d80a6316a04a28e504f38a9a56019808e021807e6b29a0e67489f6316a1313a6c4b238588061394dab69b9a9a1329a5644491264138e9a1f9881e20688226839aae6b6860658da18a6a1a0e269584b202184e244192764a18e1636a859e36b8fad36ada5638584b2004815214099d236a8e423ec9ace30f8e1e6b280a284e618b8628ec23ad9fd9862da5612c9a9a6ab860602184e2440928e469907686d99d2108a14667f8172174a18a19b61b769584b26a6860602184e244192764a191024a3926e43f929a4548e1605985d2175864a6b49fda1c199fe02e875a140825e3698daa3b68fb22bf8c3e07780a26b26147053826606b563769584b26a68606683808613891024a391a682e504f449911269584b220e904e13e8e3a3698e4600480ba6b599fe58d859e6a18ec21c18f1d58dc4ca69585da182860617799d26ab9a8605988de1c185c53a6da6e6a684ca6958e9a1f487da3e39ada58d9a5638588ba12ca1166a188de6ab880656584e5845d126444859a1658da6004850182ec8ba24e559b22e9a5612ca0ca542da86237a1453a6d12669b9a9a1329a5612c804e00c805e0bf83160c4830e68380863a6959a1f58dbe3768f863e68f963e39ada385880e13b9102441928e49d926e42a928685f950a174a1166ab86466b48fb25df978230e8c3e6b28a3a812a0b9845da562038e1686d9ad28458ed986dda5620380865df978219299d2108833e30e8c3e86cdaca85acb3228f550b695808612c880e38584ee44192764a191264449a9a6a1a16e166859e3918012054815a6b584fa67499fe542a16a198a13a3ec616b196a169542d78257e87166af88c225c9aae583a1b2542617f69585da17785d26a1559b695959a58dc606177a081566c8ba6959a0e02184b21669a862379aae4f784e243f91024a6928e45491a61d68936097842267481da192a1693a6da560c39a0e02191264449a6e6a684b23668da613f850200480ba67f8e9a22e94e66a188de6ab93de18184ee565d1024a395774698939539c4b217785953a6cd9a3a69a560c39a0e02183120c5804e6a684ca12c97821f58dbe3738f963e39ada20384ee440928e469a17e6b496361629576565a18a6a18eaa6b587166af88c225c9aae56694e686cc9e6119617f3a68ea285fa1af1759a8558dda562038e9a5df978286b85d66a18eaa6b58f222e98cc23a0a04a3369aca30f963586bda5602184b236684ee440928e4698e9a8629a863aa85de6b585961c589766af618b174864a17686466749aae108894185fcea23a79a861c19ad5413da56)) (q (ReplayFast.packedGroup 6 0x69584b286c891627594a269ba1c643e9296449a1ca1e0878a14da1161a8a08e67f61cb69584b219c86ea8568599871c01e2bd9ace15fa1bf3878ef686ecdca3a160df6b68e1613c54a327585621b687811a4d0a6132a1ae1a44af76958e0212ca1b91a4da568379aae6a185ee007833224589d686f99d201f814a01590a622e84ca5df9a3287082b20608d122bd8ef636f8e2a38b87da6b6881e6838c6a1a4842252861c369584b21e4878a14d857e19c9ace1658e0244ba09213a61bf007a16b2dc81ed837da86007a0de6748b7207860df695807e86c9aae17b90a600784ca5df978285a8ef63768dde3ac87da350881e2088d666839ada1a4a0de528616b429833222e801e1329a5612c8dbe37d87da1f9881e13c9a0e440a0de85a61bb13c84ea85d925586cd0a6132a1af20687da862cdbe3768ef5429c332695977e5e0804e00c831642985da8629aae23788e66a185f217d99d27fe9ad1862c5da0cc9a565df978218785ee18899d26a19ad22419ffb07a959b2ce8b5a35050a7695830e68380860cc83160bf805e00c804e22e801e12c977e5e0959a6ab93de7fe9ad2837a18a6b68e2a3fb893e469928e44090a613c833e3868c3a86c618b695808612c8e1613c910285ad28e4698935837c42268c99d20b286560765ffb0c3959a4f79aae6838032013833222e801e69584b2383a08a440928e49b91a624f842268c99d20b2a04e0779a862bf9ff9566da560c39a0e02183321ef804222e801e13284b283888de23589e26a19abe18d8f962039ada4029ad2832912e4a3910213a853622952571509a6d3e5da5612c84f243e9296449a0ca16685966b48eaa05686526b599fe1bb95f91a4d77e5e08c3a30f9aca38ba16918dc6721a79a6e15885210ccc01e1329a5612c86923e592561f587d236f8de63e18f8e00c830e6b69a0e385808620384f244091064a3927649b92860cc9aae278896a18d86526a19ad23ec8ea230e8c3e3b6959a6b24333007a1a60079a561a484ca49587d63e39ada1f4830e683880e3e584b2385808613c910649d90aa0c582fe0cc88aa10883aa674a0de0ce52573e586920079a5612c884e2149abe69b9256278896a193863619499d26a19ad21a78ea20549046829859d495c85269b884e6af885a215883a3e5869200784ca695977e5e09aae86b9ada3e3a096013830e68393de02192568629ace869a165862da5612c8e02390854213ca18a4a590f9859c57e22d8fca359a16586bc84e6af8f961a4801e86b9aae69588063e8968658388c26a1863e40661b70f688b586bc01e869c9ea68c619b0278351862da5612c911244984fe84c86721ae9a863ca9ad5859ccde8668c61831cb36350525769584b236e8df638884f26b390fa39085424a5911249584fe1a79a850cccf961a484ca69584b21f587d23e382fe0c39ada6838e16021880e13c910649d90aa0cc83aa22a4f9769584ca007869236a9a8617b9aae1768f9536ac5da36a9aae3e5c9e225a4dab695861e1888daa674469300784ca695881a6ab869218785ee18899d26a18dab6b481663ad8da91a4da562089ada385881e68380862069aae1f9801e13284b213c90fa4a5911244986923e5a0c61f8883a21388526af9a6e84c9a8618e816636a85c681e8ec2851c6d26b599fe391a13b02e850984cc69e230859a1658da60048509831da5612c8e161f9808613c91024a3926e013803268c82ca81381da0779a86195a0c5837c05e00c804e5df978230e8c3e6b2a1328379a8584cc63a36aa08636e8ec628f8b5235060df30f9aca69584b2385808613c91024a3926e8378e2638b9ace3d69ad1837cc3e6b28c3a01780326958e1628fa13a831cafe6b49ffb3a88ed9566cafe28f52571329a5612c9256175804e05c87e267f883a02e8505495da5612c86721b4a0dd42bc9d61e34f97674881e683881a6ab842269584b22089ada38587e602184f2440928e46989411a4c8226b687e620786926834dab18e85d126eca5201846933e19a5612c8e1602184f244192764a18fad084cdce36f8e85007c4ca69584b25df97826a6801e14d853a1559a6e6b38852396852e00f804203782121f487e21f9881e2088dbe3768f966839ada85f808638584f24428e8e4938a6681291c66b2850f27c8c3e28442136a69a56007853a69b853621484ca1559ace396852e03599fe03780e20128042149867212c977e5e088ba08487da1f9881e20688226839aae6b68086385850e1819a8613c85c243e910237c92964a38e1e44991a65669ad1143c4b2177815a165912e4a3910213c421336f8f961f08cc222b8cea3a3401f6a684ca69584b236a885208488ba26e86728319a86177850e1a49ffa14b9aae15c881a83888e66b390ae3798f861f38f8e6b6a13243e92964499256539801e0569ad61c499fd84cda5612c977e5e084e613a880e019808e01f9a0e0189aca674816a315836142bda56177867213284b27f490ae6839ad6021871213a99fe) (ReplayFast.packedGroup 6 0x24181b681e81ba6b28b662c596061b59ad63a78ed906ed13a82041b769584ca0cc86361ee885621387c62149a6e2359ad242990fa4a5911223d99d201f84b220e9aae18891266afa1326a1910a49391c6383885a5df978216d92721ad99fe06d8c3a3e59aca27d80a6313a11201841b769584b218d883a2359aae18890a643e9296449885269b884e6af911284c9a860cc85aa16d84ca00787ba1f188f667491024a3907655d81b62bf8b166b289f60298a3e28c8062389835d06dda5601f84b206d81ba004825e833850614d878d833ce426b3a0c315f878d49cda5612c863620e88d66ab9ad218890a643e9296449885269b884e6af911284c9a860cc89061ee87c623d99d201f910a49391c6440928e41d926e383927255da0826b28b1606d80123b6a08f3698509820c0a60d85273695807e6b48e0e30e8f966b2913b3168c5640950a769586360cc87c61ee90a601f88f667450a72359aae695862238386360cc87ca1ee84b25df978213c84ea2bd880614d9ace6b68e228688c533f28e863a48c523958ac53e5c9f22c58a1523dc09e8338351239c09e85a48d718d885269b884e6af83321f187ca21688561ee88ba00784ca69584b25df978283888de23988e22789a861a788d623d9ad23a8a0ca44b913a4a391ae44092723e599d219390a6820809e07a83623598169820da5612c977e5e09a0e021a08a20384ea6b685426b39287388a165429cafe3b64f9769584b26af9a6e1a7a0ca44e91ae49c9136493907a44b928e44091264a58ea2278977e5e0807e05490463e584ea86585426b69ace203a0e66839aca87089f6029a04a389825e28d8afe06c48f72789a5612c977e5e0865223d90a6674807e823859644b91364a3924e440907a13a85426b38e1e870825e06c8afe3bd901283050a756688a123dda56683900a0219ada2038f95235c3322379a8600788e22399a565df9782176a1ae17d99d26b4959a84f8b7207948a3027869384f81e918dc33269586926b4863618885f682046371a49ad269590a683a9ada385833222e801e13284b223d99d201f92866ab881a23788d62789a866af8ea205486361688f9644b880e4a39a0e44084ea14da0ce228528769588f6674807e429a0ea6b68e160cc88ba13284b285284f244091064a39276469928624f842255d9a0e30e881e7f48f863ec48f71a49ad269590a683a9ada385833222e801e13284b223d864e18e9aae6a1a14a3a8a16213c90fa44092964a3912649ba0ca1688eda19c8636052815a2bf9abe67f82a2077802a8508245858c6926b4801e23d863a6a18ea2429864e6aba14a695833222e84b200185a2449a11f4a591a224e48f71a490a683a83321329a565df978223d806602380866b29a0e27d881e7f48dbe3e6a11e4098d6a858611f20788e20d88d66542cd4205aa11d23dd0a683a9ada1329a565df978223d950a1f9880e1f69a0e3e6809e0d883520f88d66350816a317a11f2cd81e9542da56429a0ea6b68e160cc88ba12c84f2440928e469950a43e929644986926b49a560cc88ba00784ca12c8ea283285a219c86360569abe67f89d60a8878923dc6926b49a56429a0ea6b68e160cc88ba00784ca12c88e224088f66ab9a866afa14a3a8863613c859a41ce0a643e469369590a683a9ada385833222e801e13284b241c869210588e2240840e23d9aae6a19abe85285ee18da11e13c90fa4a591267f585966b5815205699d267f86560a886ee076802a091611f6958066023807e6b299d22d5865607a60eb13288223e387d918dc6aa1a7863667f80d669b50733fb83311a4d0a60cc88ba00784ca69584b25df97821a48afe2cc959a6b299d2386808e823a1ae847a1c66ab881a23789e219487da6a18dce3769012350a1c22b8825e3c681b26b590723aaa0e9871c33286b9a560238e1a27c90a612ca14a55d84f230e910a285a1b349391c586bda5617c861e820611f22e84ca69584b206d907641c928e4a5910244984ea13c85361f9a14a1f69aae37388de2359a866af859619c869e1499a6d823c14a054814e6a199fe18f8eb668cc6d217355771089a0e68c881e0f683591a4d0a60cc88ba0079a5612c8692176865218f86566ab89166a199d2275807e054a08e87285961688eaa6b5a11e6b38af6440928e41d91a655d85621dd9a6e1a899fe852893e1089a0e68c845e0f68499852c4ca69587e6201a14a1f65577695807e00795761e3825e06b611f007857e837ce1e841608f695807e12c912e4a391022bd9ace82387e6208a0dd823c01e15f90a613282121f655771089a0e68c881e84746930cc84ca695977e5e086922378eb66aba08e173816605f99d2350861e01f9aae0cc88ba695a1c640191026b6928e2019575823ceb6429801e1329a5612c86721b286d61b49a6e6b599fe39180ba3bd8dbe37d8e2e38787da6b29ace1f9808e15084ee14094a383b90f91a4d0a61329a566a1869217ba1ae6ab46931a480666a1833222e801e))) (q (q (ReplayFast.packedGroup 6 0xa881d9134d04e0019abe695900a6ab84d217b9a861b590326b544d30079aa669587ea0019abe22f867212c84f243e92964449126166913a6a19a6e1b4883e84e99fd003c50a00485a5001c67269584b200185361379a8600385da17785f617b85f21359a9a6b49aae67486da1b986ea2749a6e67f9ad602e815a3aa8e4613485a644b928e446925e142883a18d801e6a99a5612c9ada1a48f8a36c44d369584de6a1800e17d9ad21779a9a00186da69b86ea6b58e463aa86e667f815a02e85f267485ee6ab84d613485da19c801e6a984b24029ada3e2869236c926646b9122417850a1e880251a4d77e5e089f26b28b560288691137c00669586ce1bc9a9a14e9a6d003c00669584b2003928e44b91aa6a6853a69b870e1c28c51003c00614d86720079aa669584b2440911a49784de22886da1b986ea69b99fe6b580ba3aa8e4614289d620e800e6b688da2299ad21f9904e13c400f12c87fa3e2800e13c48db69584b223648a31379162440800614d9a566a6853a69b870e2289fd9236c8a61f988328229a0d228c01e6a99a5612c977e5e088da6b687fa3e284f2002808e021807e1ed9aca68399d22318b566ab865a22848db2179a5612c904e13c87e685d89ce22944df458904a00185360079aa669584b23678e161369ada1379a0e0c087b21ed883a2319aae273863720b88a5137da563859ada3839ad23869aca00184de3688d9a19c84b20298c5a80e8afe2d599d2054859e44d924e41e81b218d9a9a1b686e669b99fe02e802620c82fe0d846370019a5614e82668469a6d001c01e6a99a5612c800669b86da1bc870e1c29a9a6a19ad667f85de313912e4a3910258140670079aa669595fa1fe9ada12c84ea4139fd9001c6720079aa669584b22369a864969ad23838ea217d86361f987f61fe9a0e6b680661e680024a3912e167800600484ea52884f9000c4b2440911a13a800213e406769585f638384b25df9782832a11644b92964a390fa44684ea0198002023807e14084fa6b299d238e8e4220e89f638c8c5a80e8b526b38a3a0d98b360d88aa62a483ca0c28f91496d2824969aad4a0c8da6a1801e6a99a561fa85ee18d525b0079aa6695925a4a086372369a8669595fa23590fa67f92961c586366b5525b2369a860079aa669584b21779a9a1b986ea67f9ad63aa8e4681b911244592964a690fa4969a324029ada3858f8a13b800f0038db168cc01e6a99a564a0c7fa83448db0079aa669584c61b387026a69ad63919282444929643e9a32182860618399d26ab9ad2236957568cc01e6a99a56581d5fa1fe87ea6b69aae4029fd957eda5612c84e21398066023808601f8e0e3859aca68399d26b49ada2d5a03955dceb6059864a174528783c90fd49cce663c7526f05e8d41471c6ce3ad85c946ac6ea8569a5612c86721b9859e05699fd07bce2a40741e7079802e07b513b19c86ca0d79a85429ce1e396856a3a150471328872396856a1b68525239c4ca23946373aa8635314dad667f8c4f3aa86b2056859d2dcc6de396856a83d48d702e86a212c8b721408d9636984e641c88d52dcc4b244491164a5929a43e912a1398d9a2354b6709180d23304a3f49d91a9239c30e209a095235c15a1a8859d18dc6a6391a16d0cccd5631941bb038852906dc17268c401f007a1a62359aae18d885269b884e6af83321f2885a21587ba20e801e1329a5612c977e5e081b668393de0218a3e6a1890224181ba23985da86b862281e99d26b481665668eb617386d61b49ad667f8e463bd80ba387850a6b39112150929643e84ed239ca3e6a193de6839aae22e9a5612c88e643e91024a5928e44491a62d9a07a57e86d68514b6718e99d22bdc42224f41bb695977e5e08e1638081b9239da5668380864f784b25df97822394a3f6959a0e02193de6ab84b25df978217b8b664a590fa239c4f22bd8e1606edace4a19ad906dc8d66ab86362149a6e2139abe20e801e69584b206d81ba176863e1959a86674869e2d9929641141bb06d88d66ab8332695977e5e081ba6b28a3e6a185ee5e0977e007833223581b606e9aca28f9a8618d885269b884e6af9aae1ee883a69584b22d9929643e88e62bd9ace15fa1a1239da5601f99d22d588e528fc0a638b89f624089062cc8a3e80e88f7359901d06ec1b62359aae18d885269b884e6af83321f287ba20e9a5612c8a02386808e06e9a8617b88f643e92962d9d112449a13123ddaae69584b213c84ea2bd880614d9ace6b68e1e314435f69585ee12c9fd61659ad605686ee67f41bb13286362149a6e21381b623583321ee883a007977e5e0890224181ba86b99d256688e506eceb66afa07a6ab9a565df978206e85ce57e817e2018d424019ad906eda560238e1a12c86d61b49ad667f8e4602e850a444929643e84ea14d87922dca1b60ba41b72359aae18d885269b884e6af83321f187ba20e801e1329a5612c9ad2383862242990fa44092964a39112449926e23da1326749a86) (ReplayFast.packedGroup 6 0x1ebc3fa0db87ae111414780083b5050c14200a8145446cd5e40751133878e89314c3263098c51440c7ba24450f335d89a2438c39e11950cf10282161184d9b3338c2636650c346c918541eceb6173504f4a992a1410c26210a502b1038d767fa89120e4839e1f64f9326b839e7fa4a8f2a38daf4838dab4a791d1368d2924844d9f4a792a9366cc4a0ed8d97483929e42d4c533128aa74849292434842d2a4c2020a449d349490f1236d29e43348a33578d891ebc42e13ad0e24a990c9137cd6e81c41bb02384e9019cd622868c61008c1661bea075007ce6e39a8cc1006cec23c7400f1308e6e860400b13088a621b8cc239b81b9000c01e6a99a5612c977e5e0800e6a6802200085da177860e18286066a19ad26749aae1318eb655d816623a88ee566800668380861fd8302002801a13b90fa4a5915a1ed8f8a834401b0039a9a69580021839ad21819aae385a0d1002d7825df800e6a69a56000860e6b485de6a186066ab85da1318eb623a860a674957623b959a15584dd001c09e07a4003008800e6a686720079aa669584b2019800669b80026b3855657e90fa4a5912645687ae1ed801a53980091ebc0660039a9a69580026b3855657e90fa4a591260019a6e008867212c8dae166800b81f9a85000c00e6a68002019800a1d595f9002c0660029aae00895951ead252430400b01980220079aa669584b21ea9ada3858f8a1eb882a68380860c080091ebc066008a12a5a1895658347ab019800669b8572142ce5a86144db05981d9019c01e6a99a561fa9aae1fe9ada0039a9a3daa0d9001c00e6a69a5614e801e6a980066af883e008867212c95fa43e9296444915a13e80161ea400b13c87b684990f9000c0220039a9a0019abe19c801e6a99a5600299fe0009a6e1c49269000c83e14e875a455928e1368001002c00e6a680066af86720079aa669584b20029a6e20f853a02e875a82f84f9002c0220039a9a19c801e6a99a5600287fa6b680664539296449902a8189a85002c0220039a9a19c801e6a99a5612c8f526b586fa6a1815a539912e44a928e4a6910245891520199ada3858f8a13c800a1ed40670039a9a19c9a561d6853614e85563d49a6e6b39ad6399a185008c0066af801e6a988ca6a180221be86f600380660bb9a9a69599d218299fe099850a7f64637389a19d142dabe0079aa62329a8622f9aae191a12a4e444df6b384d33878ef5019c0066af801e6a988ca6a180221be84c622e800e55d9fd9008c0066af801e6a988ca6a184c622f9aae22e800e6a6867269584b269b883e14e802267f87066b58e4613f91124a590fa13499d255d9ad2383860e01944d3695853a0079aa612c860a01f95fa13a87fa383a0da6b640230039a9a6959a6e14e801e6a980066af883e22f9aae2329a8622e867212c81f202e872a13e8ec244491164a5929a43e904200895fa1e7835e674807e05384ea36880250d7c4c6059864217440231319a56182a17e05999d1003c0066af86720079aa669584b20d79ada1fe8e163e2800e22e88ca22f9a866ab84c61b486ca1b599fe69b9ad602e883e391850a44491164a5929a43e915e1ec800a0c084f2683882a36a400f0079aa60d79ada3e29a5638587fa19c84b21349a860039a6e1b886de18d9ad667f815a169912e4a39102458925e1ed800a00884f236c85f638f9ad24299acd003c4d26a1801e6a9835e6b68f8a69587fa0019abe19c84b220f87ae4599276447913213799fe1bb9ad63aa8e4600344df05680ba82385a5134c01e6a9835e6b68f8a69587fa0019abe19c84b21b486ca1b599fe69b9ad620f80ba39187ae82785090d7c0066af86720079aa669584b213784d237d8d963868e0e6b29ad20d786d21b2863e3ad99fe69b8ef620f80ba2d5900a14299d26ab911218788be1faa11d0d7c4de13480066af86720079aa66959a8623288a267f86de69b835e20f912e4a384d90d7c0066af801e6a988ca69584de1348e0e6b486720d744db3678d9612c911a45884fe13687ad228c0062289a5613784d23809ace3839ad207c90a61cb48a313784d236580066af86720079aa669584b21b586e21bb9a8669b99fe232883e02e815a142a0b616944df0019abe19c801e6a99a5612c8da618d9a6e20f88da6b586d61bb88a26a199fe6b488ca02e850a445929a44a835f0d784dd236c01e6a980066af8e9e6b488da22f84dd236c67269584b218d9a6e369801e6a980066af883e3aa9a861b499fe02e850a445929a4578e9e6b48dae1eb87ea13746371b286e28569a85134c0066af801e6a984d238e863620f9a6e1b885626b58e3e8619acd18dce3a0019abe19c801e6a99a5612c86366b586d61b886ee6a19a6e67f88ca39080ba0569ace1698e2244b928e446a18e13e463700190326af44d31349ad222886366b548a30019abe19c801e6a99a5612c86d61b886ee6a19a6e67f869220f80ba44ba0d6142469312c88ca17da0c918dc4d23cd9ad1137d00a6ab44d7)) (q (ReplayFast.packedGroup 6 0x43561f7030813587cc13687bc0420d461eb48090ed879d1322cf90190a2c1f20a261e32d780a228e61df02781d9876cc8a4768a89875c04e0d4614743a91fe85161d33208a853aeceba2e88af9873ca4a2eb61cb838901d871c09a28c43970e88395870c36e0fe844186dd00235061af6b18441869c42a13a84412c6ca063118b1a868d1ee485421f3528a060878c45867ccd622861970e48061060c182018618f48a92ae40d618329a8c4585fce3228d61032b88ba9696cd5e3634daf36b8a85415cd520c99a5936cd05636c60af3388d81822cf322df4d9736583b1810cd563358d81428d03a42860333b085d17f8cade2df5edb47d8b7d6a0c0a628d5a5b2818c46487906653952a72cb8d414a7cd5a360529b3c08b7d4a5c372539529348394e54a3c0960268c61033c3a20338cc10e5c396018527f2c68b7e47d91e149dceae3bd4c533538c51498ce128405253309a031493cfce7b6524b35da041491ccce7f841bb38681b9471c4c64714f973828f95490c546696523b12fa0ad46cc54e6a047b712ca08913ec4b613e47b312f87b1167c4be1ed450312d850113fc4b613f44bb12e859d165c4ba16545a312e85a1166c4ba16645a712e85a5283c9f22834a1327c8a11285c9f228544e712c84e513cc4b213c4c4b3098c49310cc2631044ef12c84ed138c4b2138514746c9145467d1b246752374949239489d25248950db49490d9412d28e41251bb4a691b943fd29a43f51ef49f91ed44fd27e44f509b49f909948ad29248a516f4a4916d48bd29e48b51e74a791e5472d2a648d518b4a9918946bd1ae472508b493908941ad24e41a50ab49d90a940ed29640e4db34988db1341d24a341523f4908d0548ed246341523748e8d0548bd23e3414c8b48b8c8948cd236322522b48a8c89489d232322505f4898c89009d05e00950534148025412d04a0096177390850712d850585bc04e1f7616b2088f8e0c488561f64a1b3368d622864a1f3598a1d497cd6e4975127132912584bc08a84b4c4f12e8c4d06dc4c606d60f7130a0f5008c4c600859fb13199f9656ce666564af335c8af13cac4c63ca4a2f27d8a2d28ec9f628e4f9f30c8f9d23ac4c623a431b30d831914bc4c214b45331308531171c4c61714d8f35b8d8d362cd6e3624d8735b8d85360cd6e360452b1308529149c4c21494523130852131acc2a31a4c6330a8c612bec9fe2be4a3327d8a3128dc9f628d4baf35c8bad364cd6e3644a6327e8a61175c4c617545cb13185c9174c4c617445cf13185cd2eccd722ec4bab35c8ba92edcd722ed4bbb35c8bb91f7c4ca1f747e313287e11f6c4ca1f647d313287d11f5c4ca1f55fd31329fd111bcd7611b446335d84617facd767fa446735d846511acd7611a4dab3388da96a1c9ae6a1557713195752dcc4c22dc6087131a085803cce28035fff35d9ffd859c3820fc616308ba055856c39e26d847335d8471852ca4e3306147110a1433408b8184fca4a2fe8ad184ecae22da6133024813184ac0ea0ee4a1f30a8fbe28750cf35d90cd847c3723664dab35b8d5a3008d852a0cdaa479421f36b8a81085c2160878061846d1220eb61172b8a0f33568bee2d760e70db8445838cfea3f98df1475d29247550df46c90dd836c922407518f434920e0eb4d9f367918d4e4cfe225d9391834c73e13d9d114a8ccde4a860cf0738061311cc2631160cb068843182fcd4e827c3263665ca37289ba21089f4d825c92210b608f2918a89820d1f64235a333549a3181fca062a0607b43a917e2125057009924e41552a33f192a181dce1e37c60730db83b5319cc2a3598c65818c0f20ef603b2629fdd80ac9827f75fdb32e83f169ec8da42450bf47690bd486d252486509f46c909d698dae2698854269e51f74a991f541ec09207643c313190790ebc3c231d83ad7b6c9866a95e03357960f35b847a5834a1b30a8a196b6c1a22f2828d019cc2a019527b49f92796b5debe7b687fa7804c5f35a9015287ca1e3174b4f30a8d663f18b4d6b4da967ab853e78f5acb3748061539ccce53952a330a8d664a85abf35a90216a9c4f6212514b49f91496a6c32610b50bb35481a242ea02a10a5a8735d839e103847169bc3fe24a832210b5a330688429683c34601859ff35383260db8d99674cd1634689113e4cd763e4578335b960d438cd1a34290e15dfc11a0438061233c846233917b45e96874a7918d45dd2a645d560f3398d89488d2a64888c89319ccde319520349f9201581c0f60ef55fb25788f73f188f5539c3260ed48a335b88a14e4c79a24352a30d38c654a0cc3235051ab25291a949ac0f60ec526735d899a7fa433330a833143dd1b243d525f3568c0a361525b34f901d484d0ea211917f4a4917d483d29242e51d335791ab3fb901d461cc8a42c92a648851671fc92a645d8845458c9ce712515f0278352456c04e07a514f1ac9f5544ecc2a3194a1b2868c5d44ccc2a317512b2068969449c30e1f4512310b911f23690b5) (ReplayFast.packedGroup 6 0x33383263538c4a487906681c920a80d8c260dc8a420ee4a6b2f68ade8228b19290e32a210904e4628fce4178a4229a8efe0ff93923f889765a791ca40d8a462b68efa5a98bfe2ea4a6b55780ea2998a4629b8a6a5598bfe4304eff03a88423bf8a662918a6e29a9056430c2fa28c9ccd415cbfe8ce96f93bfc8a23278ce249996f13a9c0be2218892227a31605596aa0c88ea64fc877e3bf4fab2ff9a593bfdc627108d5e8808f763d49c565c79c5d3a9d6aa0c88d5e8808efe5cc40bf2218892227a31605580be5aa83223a98daa21097324fc8eff03da32e6818f7615e9c413a9c886224889e8c5815602f96da0dc96aa0c897423548ea64fc81a26bc81e61dc9c423bf956a3eaa1a65bf4fab2668fa725189ed3bfc3fa10a90ca4349ac6483844209b83ad3a9da5a2ff8c0e5d297322918cd23f3918536cc22611a40bf2218892227a31602f8155210cd5a8c840bf0c98d4e3e88d5e228a20246a8c9e02f96c65ae96820ff892a8468a0a03d897a25f93b6593981a54f40bf3e88d5e46aa20236383263338d4e0dc88425a292fa4bca30e3f889764ab8fce40d8db202f93a936ccbfe3c096a5282d16271348432288c9e35791aa88083263538816282896e25d84665bc83f634f884240790d28254a0b0dca2020c98cce309837e5bc8a0a41596f5282e2025bc8fce0dc8d8e2fb90c25be48433f383723338c264838da248aa182491437f3f3837d205cfce0dc9b8a0dd954e0dfc79a45e43770c98cce0fe8145055d4725029446055a342502943e51c832e35388a23278cc64998c4a5058efe482415750f9446515879a24a83fe0cb8d4e30992c64b288163e98faa35788a28808cc65198fce4e48fe225d919e464919a48d92b6487917e4369036311884221184363918ea628283760df815636c4817515879a24a832e353881645c921a3128cc622863472ff8d8d8d0cfa28cfcd5e46a633b4998c9e22863370dc836e51f63338808d46366581b269822611b51870dc832257f981a461632f7158586681632b3388d933038d91876ca46876609f353837282763270fea0e58c8cc0a363631f2be8d41274c9d24604c433528a06310631b71287ea70d631722788920d641470de81467f763130968bfe0915f036eb85f27c0507782490758c3d69e50f8cce4838da20ee8c466a38a0630296a18c2cc9e3625b8b25d898a5535b6b6e2a30e8c29eee1879b698c3c5de18286066dc630b17b85f26e45b8b6e29e3a6ce85fa7845b8b6e29b361849e198c1c5de18386067c7630317b85f67d45b8b17985e26d05643177860a6e243070c183a554be2c23a08dce3f2551b547951a263897a54b551b546897e590551f2618976262951d8bfc36e051a0e58becfe640862f7029a10d8bcc22e0bd62ef3f39445884cd4a2b7821e3d68b19863ca4686350c32ef8a4648c8c8a41990c2480a21221180f61e693be3028f027f896f58bac37a0dc94158b9cd4a3124a972ac8a9633062e33958e5233062df3528b268688c498b0ce228b062db1e693b1272cd7627262d72818c4565ecfee408a2d2246596f0db953d62bd8ae66698b61fe996d62be2d665e880662b62d71fc87ea63462d319283c18b3c9968b2c5aa24562c71dc866d881c372869c79a25d8fce45ed39245e884582ce0b245459e350f92965a0561b6ba99e209e9be557fc3220ed5043262898e57f436703c83ad0d6c36600c83593bfdac6898418b062962d1e9c02e04d418b58796321218496529942e5458cce0c98d5e353836e4e58e4a3e891aa586818a88596221e990e9392c36e0fe8cce0c98d4e8818c4a482921e6b190de41084411e9d20e49a47a33328b19062c3fa338a00e36096262fd81a2869962902fc9763f883fe3f383720c98d4e30983b642c90b645d904e48888da80d8846212903610a8c461e887a602f8e4a3bf819a0628e1236c62c338790198afc7460a462bb2e68c1d8adcec21be85cd8ace1ea2e243b348383b18abc16617362ab45d90b18a9c0ca84c62a327f8d418a7c20a1106297263a2958a6c9828a5c1fe11362930db832a0ed8d9a42c8cfa80edac680e4e7f39e8e7e37c628f3ab8df13c8c7123c8622b080a22a2e1628b0808441885c40288562873c09fe18a0c4f289fd1ae443627b44e9132405834a89dce2e28d627388891f989bca060cb925189acbe22b7820211090e643b91e64808b263cd8b85899c40a08d8461898c3fa80e625f0fe8445298ca6233061a7080a1a5310cc428688b29896d0ca6b191f688ce2321105adb6b68f3e2c9625705781d9894ce567fd624f2928ba9892cade4724a330288a31891c0a238c8a39890c202112623f2919fe188eca3a38b8b6988dc47208cc23208e80613e7c7ca3e762333208b8188bc9721009fdd88acd021106227357a201888c8da10a621f03d83ad886cfee4084a8f2818d4a2a38c45885c97e83962130dc83b9883c0a228d6147483a145882c15e07862073658c49880cce236261ff34d8b6d87ed1ee)))) (q (q (q (ReplayFast.packedGroup 6 0x66e98f21c3887227260b382c87598e8ce6683d639f01f84e18e6cd7235d81720358259544c97a26395110f1c3c60c1639705c86f6173639303880d62eb638f3ad863e06d4f233ab8e662e68f218e2c07e7f360b382c84b98e1c706173506f04191ae41b4db32698db18e0cce6123925d36cc47e36c637f3e387d9733c0920a69ccd8decbc62f397218ddcaae389809a28e6373312a02e68c636f32e8a9a0fc4c433328c418dadb9278e86267d4636717285d6059866d8d8c2be0b68b617c2c6d61735eeb3088bad7a7cd6635aa10d19ec4c613084ca19e9f0a7a786867ba5f4300d805235a81e9699ce2e38c9019691da66155854a1579a45699df4215685426995f437d09a4d7bec61e1509b61785de561879bad74add2a7c69e6e1779f4d74add2a17886067895d2b79285ee7be5bb33b0a2ad6e8dba279b9bbe1829f4d6e8dbb26e886066d45bb318786127925b6f68d9d2a14f9cfd6cfdb3e6ec9f061879b6d6ecc5ee17c9bb16cfde1679685fa6cf635f8d79e6a17c9bb98d7c5fa17b9b4d6dedf166de861e78862238d7a2226dc85f66d06223180a2218d7dbc279c85f27c75b836e085fa1879e296e0db8217b9b558d6c69e166635700b804e0d56353150854a78e416f115816e091634f2d28c198d2c3d604c6343150854a78f6337021808e01f9b058ccc47611952d324c92d18cbcbee360632312488a18c6ceae8c5c5da3bd630f8b08e858b9db1217b9b098a4de6a6ee860a7d262231899e19887c0be22b61af0e688ad865cec20d742573598fbe0959131860c6d63b085c979fc4ce78f854a79f611f17d9c597d0c54e77e5f3b1d384ce7395ea75ab97021e696dd797dea67ce9f421779e5d7cec5ea17d9e357afc04e0d85ea77c39eea1839e1519edebe19e869e7a95ebf7ce86767af609705a921a076608b8229b3e1779b8d822c5f21799e3580edb6e7ba860a78540072d580057cdc09e0d8443b35481aa10d44271098cfa10e56833948fd948ccac21618ac50e6d68248c43933ef8e2e44c423732e83920e68bae08d8061760c0a2733c15e0774cff33f8b7d5a0c0be22788922218d563359c4e1218496810943e5a094b654a8b1a4ea83fa760a00e2fd9cce5a896a6280820231884420c79cb1760d52a50f969e6a38cd20efa03a42c5ccf0fe8bbe8038bf65a896a60688d522b78b1e080a1ae4785cb343981a2354a221713e19e02f5b8b3358d564b2d1324b29139678c9e6362596f7fb90215c7c9124bec40e12752f344e91320c392cb02983514b1cd1634689154a6c01e14c40673368065491cc2a3598fee35052372f881a26e7523322496ad48ac68a74c52273728e81486c09e0288c61085c406085519f4808c892b5ce1e16242170858223101846e11a839a2b5421b0868222018519b11f899a27b5193266840e244518710384690dfcc9e32e8acd02fc89202f837e5ab508746e9085460c60e787517b3768fc9459d1668c687f61fb9ced459dc46760880273a44071018392119437f0df80be5374d4789f8a0d282c5de7cd47ab26684690dfc89e0df80be22196de51d975226283750dfc0be8c5889e22187aa4598a0a27996de252970225d837d282c0be55b916622787aa02f917a282847e0dc97524fd8d4e5398d4642d8fa223691e64069a6e3b4970246a8d6a5d181a210a8d022f88b25282c8868c580be22787aa4598a0a27b877258c8932712517b22180be5b7517335a8a433bc9021282c96e276899a0df96ba24a8a090dfc3723f3837e5bf8d465398a42282516722780be51d51632e68c19430c09207748172b78b8502fe316227889222180be27a89e62768815415c9d288b4eff16a89093a9cfee2444d9b10487d9205c496121881650f96aa52d99e254a93aa2c68d4e0c990b242d83fa6b188da110842a080826a06882665a996a22fb9c9d205c49612187aa357881653694ba50294868cd8cce3f3898a0eda29272e8a4345990b1205ca422c68d9a3fb8ea635394e642d88da69b88165ae4ea75b6956a5bf898a0df4d9b2c6901e4088fa238a8fca3e38d465b6956a2629cba72c87ea71d4d473538d992c6c37265b4a4351c9446505934e353a2ea0fea26226290e672e837e2368932515842a0628fee06890223bc94691eac7aa536832a50247ab0c8832e51c41570e6a19502fc886224889e05580be53694b652e8c2633383722908fa235791aa363a20253094ce1e68fce25d884646087aa489924629180f65358bfe4d84a4353694b60ca8cce2909362210a32a53494ce352a2e648291f62c69a5a2ef8bfe0878a6a5354b1b8ca94ce2918faa5354a430dc94da52d832a3338c2629094ce03d83ba42d906680d8c4a8b98d465348d8e2fb94d62918fce48c4a4353694b60caa33102fc886224889e05580be3a98a428898cce0c98d4e312921e419a11e5b1a21e4ed4a432218892227a3160558ea602f877e8ca884233383263538c4a48291f629096c65b38a6e3ea96d529bcbda2b78a464a64a43) (ReplayFast.packedGroup 6 0x1afa0b5141c6ce18e8d7235d8172094825a1de80ae2718f2620e97de3918505004c7e619084fe41890fa82984fa176859a004887216588d627298061bb99a5272c6ea1b99815165c6721658da521cd9161ba9939165c5da05684ba1658ea222ea0b227288c6195997621c99a1004c67241890fa829a0ee1768e9e3aa8c4e12e801282d8da736986e61b697ed369d8061b798e5166c7e619084fe41890fa82984fa1768d7235d859a5f3991656e99a631395da601459b1f9864241890fa8298d7235d85161de89de094859a270cf26622459b176859a31397921958f36604459b5ed86563cd9931145cd7627089c513fc4fa19085da1f98d7235d97be652995213f86626408e3e43ea0ee829851656e996631397fa057825a03580ae63786a682d451714599661c3871663788d65fe451719c8eaa31384ba5fe80121c2a0b663744ff13e99525ef864217687e6192996238384e643ea0ee13f86721bf86f21c097fa637996602ea0b513fc7e66588e0e139910628f8166652a0ba6588f2a3cd996513ec64217687e63498d2225b84fa22e891624485aa1ee84fe5ef864a6588e0e139910628f994a1f9893913fc63e18e84fe263898635d94ea8b1953113fcd7613f898a36994e113fd57a8b1964513ec6421f9859a13f863e18e906243ea0ee1458eda19c86ca1b497ae5e480ba13e4edb4dd8eda26396528b197894ddceda35d94ee8b195413b6cd7625f897a5e28da78b19521145cd76547883a1d7897614c44ff166864217687e63488d0a5ef864a6588e0e13990fa83b851636998de13f883e650882240944ff19c84fe13e8e4602e99661c197f9369c5da1f9864a6588e0e13990fa83b85161be9032659477726293ad14ccd768ef94ed145c1661758f2a37299661dd98de8e697fa1b0978a14c8516546453321f85311ddcd7235d8e461ae850202b80ba09697f9166c64217687e635c87765ef994a19899022308e3e43ea0ee8299fd66598f2619c859a1658da6004815a14097fa1c498dd38fc4b232a8cae32c8c9206e84e23a69956021996a2d5a17a60d477719085da1f98d7235d8e3e3b6906243ea0a64dd97d21ab9fd6313978a600877609457d35f48f3264a57d35f4857e5e257d31ae86c26368b725fd578b35d95b755f897e5385377176a0b27f597b61959931418c4b217681ba13884e601c80863808e16383a0d644386565f4975a5e690625f84edb176875e1d88e9e3b690fa1398e0e56da0b1443d78a61099be66a9063316a3753b6ceaa19ca0ee8298c4e7f584ba60080121b7a0b66384e9f1d985da35c8d6e5ed865664c8e0e3a784e644390623b68afe3ce8c1a6484e3f19087e64dd97ea38f97b6195a3a962fc0ba1404e3f17698be07c88d61aa95ba1b88e3e19597ad38fce3e3a898f162fcd7235d98be8eb866a60482a21bb82518ebcd7219597928d6c6ee3c960d766c86565f560b366386565f158bf1768ed23a895ba19c86e21bb8e3d5fac5da35c8d765f7993a66d99961958e0223099ba1398ea243ea0a616686721aa9816576c2a2094537719085da1f993765f7993a665865623099ba3a88e0e13990fa829859a8d686aa63d8b72605537735c8e4e3c98f1a1d7915736e8e8538fce3e60498025fb8e0e230a35a41c84e538fc15a23584ba63c912e383a09213946433498d225ea86426278e3e45598be63295da629875e19387661ba86ee62d891662e97ea230a3ae4dd55db81b8732576606f3938d723ab8f1962fd1566278d723498d2262f98ba81b98a61d7864e62d89162308f0256f606f3be8d7235d87321c9871e05780d68f2824962fc5da627915662f8f5262958bf1b6a06e3919895576c966198515745595da8f451576278d7235d895a455877a1dc82523c997ea63286b28ec9371455d89e1768d7235b8d76629866256e98ca3aa868245582525fa815a82c82768d398bd455c6823aa85da35c8d7609781be82c875a004815a45597ea835825a035989682dce4614055bb35c8f25270e3b62704e3f19097aa38f95ba22595ba576c88257655bb35b8d7656ea0b5576cd263488d7649289c6546894e245551b35d951956ec8925764e3f190989e5ea8e3e631a3da19688923488d268b395ba62d55db6308caa35b8d76324984a12782ce0af98be2b4976229f95d956ed8c232a8d6e35d8c92225984a276849e62e82ce0af88c262f8ad25d88a7e56e63db8f58d6e35d889a82d63d735b95cd38fd8c23b48e3e62d864e3d898a58f4cd6e35da0b7128984938fd89e1768d263488922198875e1d88e3e24598ba56dc8c256d4e3f1baa06e38f98c981bc6da1ba86e662598ca5faa06e82d8c4d8f3c8821284f2f35c8f2d8f2c29e6124f2f3b08e663cb63c735c8ec23938f2d190d7aa19286428ea63c305c8f298efc98a56a63bb35b93898edcd2634887ba24663b335c8d76538820256163af35c8d7653b820256f63ab3488d0a40863a70308249272cd7232a8cae32c8c925ef97de81186ea3c94873)) (q (ReplayFast.packedGroup 6 0x14d887a217910259198ba15585526678f2e5de4153270801235d815265285a2271995259487ba659864254745a322089c205494fe618415335c8f2659c976e17687e63498d2232a8cae32c8d0a3249022407863e195882220c8916591997e811983e645997205484223aa88c6168a0aa24f576f3488d0a5db56733488d0a59c976f145863e40856733498d2234299a65918912245882218f9025591d64625e9521270cd7259c976e27a89c15dbd67235c8f266595767399852559cd67261889da40c99515d7d082654567335c8d761de89d627a82525f996721b0987159ccd7235b8f0259c4da705c8da55d6c0d614846871a19521594d9523498d226408916230964735d9522263954157ad586637977214f98a5561d58614e85465d855875d98552625552335d89ca440951f548898a59154ff35b8d7612851033498d2244053af62d994a14e98e13a6ce5a3a653830328529443c9da618984a14d853a15585526149063149852239680ca5e148d70328521141c5062354f2f032887339685291eec7ba198a3c63cb87591eecd7281ba0661d6c75a1ee989615598ed1eec54a14e98c11d6d8a66578542637401300488721ee875a3eb8d7235d877a277825244397e6418a3b1443cd723c98d7609493724d99382443820a605401321c87ba1d68fae35c8d7600482524208f264eb988a0ad8f7e66b50ff625868e63250832769861004c01221c87ba1d68fae17687e635c90fe4eb8f2635c8d6e35d908253f820a57a53af35c910f3c18f0256150ff27697e51eecfae22487b9420d08265947bb1d6896600485da1f98d2634890fe22e89121ee910e65f98ba4ddd5968e7528709880b2040510f35d910e538898a55e510f263898653a50ff1d68fae35d90fe21e910e5408d7257195b257b8fe23f3a22e3c391534ac9035443cd6e56350ff5e2898e35d897a53b506335c8d7608181fe53e475b3eb896600481861d8865e41885ae3eb876219c801217687e643f875a65450ff27687026228f52618475b35c8d7662ea39e43f9152854875a601825e09e824a0309779420d8ca605a39e4a1a151418cfae2598d22349a2ce21c853335d887a14c897625f94e921cc8923eb469781b8729190c6421a58871190c642654489b35b8d7622684a13ebcd6e5c64f633858f8a3eb4edb35b8d768f34e9f35b8d761294e9b14a8e470128df138fcd22342901d38ec98a25d9541272cd76594897e548487f02da0b521cc6721b086ba5fea39a637464319c869a1a398068e698e513fce6614a44fb35c8d760ab8251139c6aa05684b9004c96619085da1f98d72004873213e84e601c84e243e90fe83b915213f887219b97de81b97d639186723c94873176801213e84e61f9864201c84e243ea0ee43f915213f864a21c867235c8f26176801213e84e61f9864201c84e243ea0ee43f915213f864a21f48731d68d7235d825e09b8872094870621fcf6a66e4873272981513fc0ea1cc84b2176866219784fe21c8e3e81b858a3a68eae81b8d7235b8f1a38e887e46c8f7a63a8b4a61482ce3064e9b81b80ea35c8caa35b8c923a6a3ba074829e0a98ad261da37a57a4e9b097828635d8d72057824a02b8eae35b8f1a38e850263a8b4a4584e3f35c8d6e1d6825e0a18e9d21ccd7235d887205780d6092825e1d6487321c981609b875913fcd7235d867238f815e0968252035829e614867661644e713e80121cc86421f984fe19884e61974e3f19c8d72235a06638f97f619d97ed38fc67e1a298d9235d93a19f9815139c5da139993a5e38e3e176859660588d663d809235c8d6e3a699b63de8e9f8d399ad3a6c0ca15d813a2ae99ae09da3b9165cd7235d8595139cd7235da06e139992a5e18e9a165980d3a6e06e235887263b44e735c8e0213990fa8298e9a5db97763a7975e23590825d988c2819870e5de4e9f35c8d6e3de8f260008b4a0a991613a6cd7235d88723a78e9a165c15e1654e9f35c8d6e2d282c63064e9b3de992260288d663a48733ab8d723998f1913fc4fa004864217687e613f864a5f7975a81b97d638084e643ea0ee21c8e4739197ae1be8f2d391cd7235d8e4214080ae02e979205c8706096487335c8d7619ca0665eb868a5e4817221c44ff13e80121cc864235c8d6e19b84fe391978e66e8f623db99b666b8aba0b18c1d391c67256e4da735c8d7621cc0c209644ff17687e6369887213f90fa83b89ca5e38e3f0af9889369c5da1f98d7235b887213f90fa83b89ca5e399ba3d88f6e66d99ae2ae8c1d272cd723b08f266568f1a1c18e3a393887e3d8981262f98f121fd8ee62f980d21ccd7266399963d88ec23c68e4e66244ff12c81ba13884e63a680863808e0e13f459b21f89c5165c29a8e9450735c8d7619c86821a3869a63697f6035815e09644ff44399b113ecf52004c6421f98caa32b8cb232484fa13f906243ea0ee004863e18e97da81186ce14197ae3cb8f365f745071b3863a35c85065e485963c997dd165c0ba) (ReplayFast.packedGroup 6 0x39685a2178860618587c214b989e631804a170a07532bc89a8f5459b142801258790822268d7265298a617b86226409962059a2d216686f21c0996632b95ea3c095c932bc50a004961e4208da646c459b14280125879082629994a188996238e89be3498d22244881e60d8caa32b8cb23428c92208913a65a859a30f9956440c0a238ba13538ec50a004961e420910265298a617b86226408e3a65851031428012587908244098b617886166278e3a63151031428012587908218185de53f990e38ec1668b4957626a910126fcd7626f8e3a52f4e9f004961e1428e9e46c489b004961e142889a46c54bf62e997e1819951369cd6e35d83e6369504360e999a30f9981166cd6e5c4450b16689d61424d1f3478d0a2ae94bd142c50a16686ea1b38012587950641054bf2ab8b61410d99664e85ee632459b52f859a142801258790421b599a6541cd723c0970d52fc59a27a9871166c59a52f8d7635b955552fc59a25b8d6e25f94be44096e952fcd6e26296bd4ddc82246a459b142876e25b8d263488d6e35d859a44089161b586d255b8d7235b898a5b493b23c08202605459b35b8d76166954a25d887a54e459b35b897e262887a5ad451735c8d6e8d3450b3498d22142851625b8916591887a54645171668d7235d851660182520ac9871166c50a1668516410d91652f997d145c50a2758515166c01258789d6142991600495ba41086b2669450b00487e6166a3aa8e38eb656e85ca17388ba440803e059850a62e997e60199a65f3861e41086be639852214d9375410d5ba6698d723c09609142c59a41080128ea8eb6173816654889ea14250430048d765439506410897e4409601543c01235d898e5439102544550f35d9506261950d548c59a004975e5b99bb2576987262297e61b095215b9d6e65d7c0122268781576cd7235d95d9166c01216689d61e0459b35d89d616656e7004850a58756b3059a2d159ccd26348965313284c624655873b38df146cd86261b860661244b712d91b1554c2c28a954830328131512d44a618493f24f9481270cd263488d76244891a21789c1550c4c61748dde018553317798b5547c03607a54ff663994a18398b552fc5ee62e540f05985c54b7d84a620860e618450b14297a1468c85e443ce5a14950ff3e2859d420cf865ef97c618197a93e1cf86629861262d4f87182861e6524edb100a0e5270c6f2271457715d89c1391c10641a91091a5cdca3bd450b61b861e612415315e8791004c152004850a1ba87621d9896635c8d2235b8d0a4088ef23068e9e6228f4e61d45af3498d228b2450b2598d22342902216b850a05480121d889663498d22342863e245901e23d883243f45af61c850b05480121d887663a7401300485361a592de16b9586142893d24dd77615498b516bd2de20c8cb234988220c686963b6887a259815200485361f997726299482650983614f8e226379082396852e035802a1308302629994a176995222f8e4616b8f86167a12643e91a21ed893665884224434e47198a06e1c945af16c85ae1478e4614b493f24f978615498c124fc55624f510f19297bd38fcd2240746972598e3e3b6887a259801214d869665293ae62d89c244346973b6889621e89660548012503944a276853635b8d7612782be0b682aa197866e1a5875a1be8f7e3d499ad1a5c9c21a5544b14d984a14e855661489c261e540f20c8cb234988220c68eda225887a3488966054a2ce00487e665098365d7853622f940e27098de20f96b9503d8a60218536176875a65784c2380944a13c97be441842228f8935418caba04e4edb3b694be50390620048d7653f888226f987153fc53622c94fe217987153fd85214e984952fd8623b6d40e4188d7652f8eda65454bf50390620048d7653f88820f989be5de855262e44a30f684a13b6ceda26f451f374851e01854836299772156995d512c092032813214b81be6b2540f3498d22259815216a891a2088e3d4c1ce5a14b52df2598e3d492c0ca0308721443c556662506325981523498d2225ba2ca38e896e41889660548cae32c8e3e2088fc23ee8876130851a37c9fee16c866143fce3a220910e35d948255490fe503510f25f94be5b9944a43fc326608506335d930625f92dd38ecd7638e8d7654c897e5ac4f2f313912e82487b5270ce5a1eec0ca14b415325981511a1cd76263897a5504643475a08d054c1521cc80121ee85a2190887a1a1853a43f89c1369c2be12a49c335b96591a1c0120548732190887a16895861ee8d6e63d8da6596464300481521cc85a24eb85da35d868614e864227189c1190c15200485a21a1853a1cc93ae17686422704da71a686825fb8da663649c31f98d2634898e654688ba244893a208881e46998fa60ba092385808613c468700481521688d263488d0a625868619098ba5468912208901d1a1cd76271868649246431cc910d168c53616885261488e5a0328642630893f1579761190c536155855241845a3))) (q (q (ReplayFast.packedGroup 6 0xc98c49811c18681160cb00d805a0d460bb259961d82dc92e78260b338ba10d82ac5f67504eff2558efd81fc62675d607b318a17e44e4b6b35a81d23bc8b6981dc2e60be8bfa09640ab33a834a02a5eff1d99efd819c7660b960470b982fa07c8bbe2e0602b3f183317fac3fa0c8a2fd3e7cfb63e75fe3151887d7f6c4ca1318909517cc065175fd743784392a1ca462f08a856a9c37a2609aa57e5c37a260a02a13da07942fc3ba42fa08d7e2c09e0d55f8348190f61105f1f3ad88e97c3c36e80184417c2c0c20185eff16a865d7b9e23a2d85eb733c843128ccb4228c5e930258355783cc0a1375e0b35481aa10c597765d84496ecc10e5fb82f12fcc5c22424b6b2b88bf22da5baf38084f1512c4025125b7b06784316b2c0d6091494f2538efd288d21a07740ab288928e48680a969ccbc288f5a633288d41517c1d20be534330384dd4cfd33e2f58be6517533f4cf8bce4d059fb0808ade896843166fc38a63659bb2b7997d66dcfd685259b338b8a2d66bcfc23ee8df166acbda81f59a3338997128dd9a228d4afb3b28af90ccccd60cc59a73388a4a2fd8ac526ec9fa26e59a338b8661666cfee245a01a1708ef5663d08e0a35983335921a6395967838996565fcbe20698ed62c9597781a828d603cade0808bca603844231e922e43959732fd8d813a0ce1e3a0596b2b797cd051c36e0519fde484c7ee484481786c8a11082cbc60828815659d0224078fb67fb523f480923d472cade47d91ca31e9fe1658c01e14b57f73748de63f697f5657cdc23748e81555cdd227e8dde27f9555656cdc63758e85655cdb68bd541f03082454d1d41e03e9345650da6628b593b2088fc964ccdba86e592b2ae8e91648cbfa8bc59171bf99f9643c15e09159030c387dd63ecfd63f49fed63dd5761c658f33718de23bd58ef8b8a1a963ac52214980de00758e7335833285f89c1637c17e17558db29496d1632e08635058c73ad85d12cac4c61974b232c88cf22ca56b725f898a5ad58c30c3891162fc63e4b158a707f87460a3477725f8775627c0c204c58970dba289324cc92350588b38a8e2e31a587b3ad85c961dc5b6245587335c8a4a5b4584305c87290a2c0ea0a2583f032813960ee0de3a7583724288521c7582f2ec8bba2928c2145ecdba45e581b16488d1605d28e0fc48173c28815604c02a00b8245603cade080844287a8b81602c7de21d58073f58a5681657fb793977a7bf48c32309f267e288c67e548c32309f1e22f9f0d230c8ca2309f815fdc9fa30b8cc15fbc1be07280615faccde0d1a165296ca5a30457e76eb8c3e6be57e30e083195f7c38a03957db3259fd9582daaa1579f91546c12658295195f5c0c202481395f4cbe22f193e95f3cc26352922d045c38a04583f1461c9b246157c726c9fe95efc46a11b8d1a8c257b72fea1cd361cce22fd8d855ebc39e26d846d5eacbfe3618c963278bae34e84615e4cd4a8b5578f37584c21318de23c6871d3a6c4c23a655ff354a0c932bc37257f4a8f3328a8d087ccca08749cb3ad8cad147c4c214746871a189c95e2c0968d25787325a36d001c65a001577b177a3015ddc37a8a65773251a2cd554c566554576f356a32d5d8c3868cc43c703183c55d7cec27c2571311f981906ec4b206e51c718f91c53e5c0823e544770e18475270ccd627056eb339a321287ccda28756e73fb895223d447711d92655b4cc2a8644ebb35081763ae527f2b7927d5afc40e35d8fee35a8d4159cc40e118564703da2bd582cdd23708e85580c9f627fa0f1576ccd63559131572c9f627e8dd23708ce23038ac22b1812a3a152434909a62153855a78355573c78bb954ccd3e408552321e8fc9490dae27b9853e7a44e9f6918e9e4909e0a1549a71546c9f627e8cea2b355138d79b79543e2221889b81541c8fa35054ff2f78c41282ca0a796544b25fa24146cc12633a8ac53a7da466a79e4a14f9eb538ec3fe24d442f24a83fe10b4da74cd8df132bc63e3bd4c5371187fa70d4a6b2918d523348a060c98c46087920a47d8a69270cd5631849373338c51226c1723b0a385141c50664099661ac97f9166c59a226990e181989d226c5e254c459b65298a617b9901165c1668b4899655d4533165859a1428012224957214c89da46c45333428d22165859a224850a0049572407882234994be2448531165c59a142889a225887a1d695ea14d8936168a06e46c908216580921688d2634889da0af94be1ca8132546803e8b4891524dc012142889a166889621e893657a489b14d850a226893e26fce5a8c3489b166887a225889a142801224dcd2251288f6062489b166887a14285a2420853624d889a14d859a02480ca225813124dc50a168908214d859a0048caa324893602482c6032857614b8db6372889604f8ac22d58ef524dc536142889b24f87c3396a1a9168d4fe16886061889961168d8a618598c5166c50a004961e4208e3a26f889a59c859a32b8e9e46c82be57a893e24d89c2) (ReplayFast.packedGroup 6 0x86a9d2e74c8e922ae91af3ce9d2541fce524e99d2286a9d2e09782ae0b082de6f79b0e749814e2c38e0a3a48a662839cde46b862641f81b14d0ce5286a8e861e393421e1595715f857274453a72ab93a54e6c2762de939948ad95675e922a6fe5957655869a1af9d11655dbe61a39bdd645d9163d38f6677a59177768f3677548672198e5216198ef3a18dbe3f658af17d87b55f7c08a74f850675756371948791581c03e00b8139414d0527109c3614e9c39414d05273b84226c250531f484226c5853a6c347d3759853a74644b341484b21f488061fa9cb5414d0525819e7a1ff9e59581c7ee2029e61414dc6e71c87f272047d312c9cae1fe9cc112cc80e20087f67e1419700f802e04c41938889b8218a85fe6cd418f0b0809281340272038c3e12c8e1227c819213c818e009905246b90aa84b81aa0cf418f06381961f4833d064cc3e27c90fa441910a40e90aa86c833e064a12d0cec3020ce4ab32ac8e911eccf8a1ec5137385880e02184ed422c15a313820e4229135546ce0213b545f7609cce2b153a73898e8d4a2cc0e82b52631239781470ccd25815127080a2a66634ddb1249781364da223dd9a352e1d1f66b183fa8544a532ff8b85209c30230f8f8a0ce928a3ec47d34708a15141cc3e3e29261096d3ba8b693a5086c8267f441bf049848a1de821a22587d211d894627b899606f82e6568837e81d41bf1f4848a1de894627b89968ca825a227951a2228896141821a049945e33a81ca06f99160d8837e0f297de30d830a57d997a34289bb3a7a2e28c3437f00a80420d88115096c7d2251889e546888a2258506086848a049877a5178cea26e825a04583f20e087da36f8dce376837e843865e7bf802e62b425b049848a1de821a1418896227951a26e82fa2fe82e61f4894611d888a5178cea0c39fd236f8dce3a1a2f62b38a520d8802e7bf825926ec1ca58d99151f4c8961f4848a8ca96ad1f4ccea049848a1de945e086889e2228506546912664581ca225836201097de0f28d921f4a32a26e971208589ce5b797027a994de63b967d26ec48a8ca888a26e956d645c12633a81160fc83825fb58ef24a84f67ae49bb5b7970226e94dd364ccea122889e36495f5449c48a1de896227b8126122877a0b9896264547d31f491260c483f15f7c52e65597dd62bc48a049a07611d85d55f7c00e14b8e5a2b355a305c865d4d0ce22258901926ec37a8694507086848a049877a5178cea3718dd600d805a227a10e225837e0d883f10dfc1263a1837d086c1261de821a227848a4d084c23758dc64ba834f3a18e9d086c21a2279519086c48a04997ea1de945e8b581ca06f97ee26e81162278a1e359a2d285e821a1de81be33a812612281160e2889e2588d665178a1e8b4a17a568888a4d08c2a141834e5638a9e63b893e63a55a319890268028fea17545071228116049877a517889e287a2d285e896233a888a30a864a0d382a65f798ea5d985050d3c1160d3838a4d081265fa8c2a33a82f62b480d686a98ee373a2e256887da62b421b25881265fb81ca06f89ba08697de147a1c98bcc17217562d7049848a1de82fa30382e633a8d6602a89625fa8c2a227866e1978172018838a03595f663bd5ea63b8e9d8b4c12633a8ac62b382a63a18e5a5f761b71d09ead71ec1721715b5730d8c2a0d85817404a1b546eccde0d29815445c0b201a82620414dff37f84b628391ba445591719b991619755d76d595d56e9cc763208a89610c5ca61085d13b1cec617441af00f852901ec07a10881ad6d2c0ba1a28501020e3360209af60229b49020c07a0209c796d5db566e986061829bc16e9db566e9861e8da5b5718886261839b91575db565759b3a18aa369575c6165755b577939b561849e718b3dd0a70d8c3e73d62cb26589aa22a61af3b185c9428c3221eb43374288335852d1f66b1a1496b6c30a0d457ab86b88a92e1c22a5ea84823448d1a2eb8cba11844432b78bca0808d5206883fa1108b8643990ee479909a6b65ed726184f67b54ecb3b285cd8b1c3268bf62bf0c987ad8a9d1f66b19645887e21e22a57ab12097a988ac41288a579333297915f5c29a5f5411733a8115637ceca637627b353a371825cc2a82562132f3a21189bcd6689e5efb1819ef940accca89b4bc77f6902929acbc629a62a32958bb97e0c886050800131fcc7e40d5b4308081fe59d4b870809f822e155d71869b414e1d38603d95d58a6d38e03d95dd896cc3630c87d9893cf0259d61432958bad113d1f66b18202113844a320a1412b2e0b22b262433978fd988fcc9e21d5c1b07f9c1988ecc2e8a8623330c8fc988ac7c65f861bb3bc9025470d0aa4705a632b89a622ee4a272898c61864c6ca242617f050a1673a48e9d591c20288a8c822e2514b07f96452facae22faa24d1b1c44a1b1914a43b528337c8ff64a061532b7a14b080a23184ddace7a1853e7b760f32958cc17f7c93210e52b326083fa7f744534ac8451835de9e4054c4b)) (q (ReplayFast.packedGroup 5 0x19c86da1b2859e12e985a615903e18d9d4a30f802620e8cb5009d8566168e5a40f863675280860c0930600a803e02b80266c485062bf8b0a75382d2077503f327886a25646935f78afe2c58b0a6c49d4e19382d207944bb62b8ea217d90fa829869212e815a6fc459f6f69cf27388ea216750073aa9d0a7719d5e62b90721a44eab1fd87fe7424df73428d22405433b40f8b72396830237d8e263888e1e7729dee7409bf62038f8a0ce86721b686ca1b89dbe7559dea3aa859f05688ca169a122167433b2038c3e0228302149852a20e80ca1ec9a3a45aa12686c905a43e8a120ce80fe44d486365584e6209886274689e24019d2e4e9c6523a4a1be36a9719401d9562099cde02188663cd9d31218dcde1fd80863a48a662188df63898e223879d2274d9d2e30f88be89f8a11218dcde24887962188836021886674c8e923cd9d2e401a2025c689d640c9d1d22fc6221ed486373787f60218866565883a74c984e61487963cd9d2e3a4a1aa2998dce22f923a45aa12686c90fa6178e163869d367488fca812806621889ca4e9585f13c85da187a1be6c38afe2d58a0e74848bf22e88be2319d1e4719d0d565c8a62759595219ce4e2195597747903274c53a7248890a5a2503f3968e85256c00e14b80de33048277109ce67448e5a1399956209895a14b88b2394c1163a4495b39698626178e51209dc427399d12396986261784e6655895a2098e5320e886a21486367589d6e394a18675f4e5338683021fd8c3e3e28cb740f87b1209dc420218e5a618985e14b88ae01080de0ea811618d8e8e75b8dbe37d8e221f69d7e758880e209495b7109ce60219d12396986261784e6655887a003857614b802a00f80ae03580de330863675b8cb6256882e2069d7e75883020099b160768ab20bd4cb77449956396887a14b80423a19d661f99ce67108dbe3888e1e20d9d761f8862222e95961ed494f265894d139c4e66558cb5205d10a30f881532dce5221b98ed139d95670e9d121398cb54d0c80e1ed4cb7686806e394a1aa74b8cb63268e923a18a6637d8e263889cde7488ac674d880e30f8a1286c910a1ed85da18986226c39d1a0b4907f2788791219e1aa74b8e923a18a6637d8e263889cde7489d362038c3e284a1b244287b662b85da1899d0e6c381665d744e76558e52744a1aa74b9c3a4e99d22022907e4d08866747997a1bb86d66f78e923a19d0e2ae8e223a89d267379d362c285f684ba0fa139597b6558e52) (ReplayFast.packedGroup 4 0x61485da17b861e86f9d0e6c395763fb8902566420f3968c3630c8d2e34c98662149046149a25a1f886ca206891502bcb7239690a67409d9261f98826fd8086214903e15d85264c1806e18d9a3a19c86ca1b8804202b9dd67729d5677aa0ea29d8272386815a2de9dee0839086143414b70d9c4670e885205284bd009d95613988260099c3a0ce84bf4299c590ced81e6088e5a40f833a01b9c523ce9c5e3a184bb36e8f1d0ced81e6088e5a40f86e2717981e608806e3ce9c51052cb726f5981e6088e5a40f8576149930668186721b286e202b9c3e717806e17d9c5209c8b7a422402765584e62098862396a1860ce8b72396830212f8eaa009988e7429bfe624903e18d80863839dd227c806e7778b0a12e9a4202c8a7628391b686ca12640e910a052815a1ed9d5e17686ca171852622e883a48e44bb3968576032885e14a86721b2900501bca963a440273aa833a2dc8e5a0c08e06009852614a91a220e886a00a803e03287b245aa12686c90fa12e806e1ed85da45585cd01bd84a6119a1618d806e8b39cf62858f962bf9b0a18e81e912ecf8a3aa83021e584ba62b9bda73c86aa16744bb738985a61588be18d9d421a49d49009ce063e28b723968302))))) (q (q (ReplayFast.packedGroup 3 0x2c2859e14a803e0329a2629d8a0e86c910a1ed98ae3ce85da74fa2b6765459f1b286e274f9d9617d8f2d12fc0ae05284be745450733a978633044bf73780862199d3261398523a48a660ce9d3612f83127488a9e46b44bf176862217d9d1a74389e220688de25a433b3a48e2285a88223e38e868b88cda3f243133838086205934102bc14a02b98526139cde7459d2e0218e1e3a4a1aa2998dce1419d1a200833a12f9d2281288560c4a16a1f89d3622e8e1613c910628f859e2bd9b0d167c6562d5a1bd12fc086386a28212f450727893a512fca121438c3a64e9d350ced84e) (ReplayFast.packedGroup 2 0xc488b6229838e214986a7668e221418e8d0c4c9e2459986e0ce9db1037c20e396859e15d85264c186ca1b880de1a48e9204588b2278850a3a1806e18d8e223cd9d067569a3e77c9dce77685f629d83111a4ce525ea459f0838b72396885221a986a73a9bea01b86360218e0e7639d8a)) (q (ReplayFast.packedGroup 1 0x1f9806e149852a2149cea459880e2789d9a22d8e220458e8d01bc6e2037820e39683126129d0640f806e3ce9cf90c4c7e60838e5a2038802) (ReplayFast.packedGroup 0 0x1bcb0a29d8a0d009d9561398826009814a02b84be39680de))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,14317174956040),(1,8352259328252554),(2,1050361397348501205110422),(3,26757124263),(4,58550957),(6,32138419371),(7,8142874722520726),(8,16447085301389),(9,16033151737894),(25,28642218644),(27,5840507096467247620),(30,4830008073718340106),(32,26345543685),(42,15146926027397),(47,55673513),(51,4439367835577029255),(80,13766483845257),(81,558052020760602333688857),(84,13217941233801),(85,6836922120737924),(90,8811378329066123),(91,6133165420781190),(96,489323741118994167041690756),(98,14591656800300),(99,23801436809),(100,8316453928327716),(101,11565311006345),(107,15828877659787),(109,16104159270543),(110,20075359784997),(111,13838564274833),(121,27425579149),(123,17211738929340),(130,22962928639519),(132,63820456),(133,3501489495608205956),(134,16868800292501),(135,1876493624525753364),(136,3501489495608204420),(140,3500961729889246852),(141,1922197484753781599876),(148,14179607584911),(149,33614573781),(150,4041782090474219024),(162,9579994502144524),(193,6414433838246534),(198,12252775786643),(204,32808217236),(205,203411527983025379720301572),(206,8636212651321000),(211,4151345811237179433),(214,28501422229),(215,16105773553293),(217,19246962976785),(221,2994939625224729),(223,7472923698868871),(228,16317309628629),(229,6838365632402564),(230,50680372),(235,37587527688),(236,14818671324571656),(240,16309915047562),(241,12528190827145),(257,25543392915),(265,19524392069132),(267,9998691797842452),(270,5118802502559740948),(272,2784860963089425),(275,14536653850295825),(276,13479879285156878),(280,11016497343630),(281,13078217176214),(282,13078217176206),(283,13078217174158),(284,13078081645710),(285,25953123993),(296,15418974878869),(300,16792831993909),(301,20217631100425),(302,32138447534),(308,16317984118956),(309,6239472839890052),(310,11842739051140),(311,30254932128),(312,10277415978813956),(314,147229),(315,10280715587439108),(316,10280715588487684),(318,15348245536393),(319,16447352950406),(320,10351220965264902),(323,5840788570236004868),(325,16316501401741),(327,8139638313653380),(328,12530342776454),(329,15829952975015),(330,15828877659782),(331,15829951401606),(332,58554549),(349,31320526473),(357,16312470165133),(358,15349722469421),(360,16247776436269),(361,10492234943714826),(363,7859196958432941),(369,12805221734026),(370,16105367754923),(371,16103756617354),(372,16105367230090),(373,16105367754378),(400,7587727005261271560),(414,13080365655087),(417,15350261963839),(421,16317580155052),(433,1015689508846934176782),(470,15972895378473),(477,6556819497172496),(488,997784500822728020500),(489,7047339142091398),(490,6803455871890574),(491,1659510221278818836),(494,15829951401609),(496,31870767271),(500,3392910798193971749),(501,16655125670067),(502,16654588274322),(503,16655125145234),(504,16655125669522),(528,30252810385),(540,16035036089990),(543,10351839440555529),(550,32123213455),(552,59093152),(560,4258096022131628091),(563,577218187818277337052182),(565,12530342776457),(566,213789),(569,32932193941),(570,16105769883291),(573,33610365109),(578,13081982624938),(579,5660817893912503325),(589,4087236378506265),(591,15972895363113),(595,6803458695454381),(598,2273100658525699920039),(622,537785035370233872900493353),(623,31322099879),(624,30254925972),(626,16317171196587),(628,159519),(642,3392981840708524587),(643,11406618723912196),(644,11406619797654020),(646,32805067465),(647,60140233),(648,3970782161124006538),(649,7755433908709509),(651,15696548434117),(652,14596633102989),(653,1885177719484501546116),(654,15696547383940),(655,204605),(656,17209450920109),(660,30253334161),(662,7895689151483527),(664,1163827537165161588665478),(666,2996110820129305),(667,44849470025),(672,170825),(673,5911824375046506504),(675,1876493624525727752),(676,4902736579635454472),(681,12004201134830612),(684,31329723048),(690,2190125986596748857476),(693,8354456611933320),(700,16383070510219),(702,14183645927050),(710,24469058071),(712,11688643994617868),(714,12942929381004),(716,4511953607518947994),(723,28641159828),(729,595841864647956746922434186),(730,27836897937),(732,31319215759),(737,7442766773364734481),(746,16383207118022),(747,14321487285390),(748,16383207117966),(749,16383207115918),(750,16383071587470),(753,2310209191628093079711),(762,31998188233),(764,8281409423500463),(784,2093475991198667276),(785,11969020535539732),(786,6128983214411495961),(787,20493313791503),(788,6273833243011604),(791,33618516173),(792,15147331848340),(793,32805040788),(794,16797136160916),(799,26267243548222),(802,14926294496611350),(804,8811240487490714),(811,9857678894709273),(831,11759150581194310),(833,15208044888101914),(839,8213310707406985),(849,10315903189158404),(864,30256771280),(865,15491464532640),(866,30256771232),(867,30256767136),(868,15966582935560),(869,12003921557465096),(870,8527493062551195),(871,196411),(872,215893),(873,8530729333014690),(874,30252831392),(875,6146011623851591688),(876,13286388872337),(886,30256759449),(893,64084191),(895,969825696179090625028),(910,4087236386372121),(911,32807696572),(913,5280754788997532676),(914,4087232486191633),(927,4367733621030212258),(928,31870799048),(932,61182120),(933,13766485398046),(934,4367733624648847527),(935,15966584508457),(937,13081982624922),(938,16789041079829),(942,2310156276534588028047),(945,17273598334602),(946,13973452838538),(950,19662107328025),(959,13081846046381),(968,16455819415183),(969,62758062),(970,16448965138058),(984,25579362477605),(993,15349722405389),(996,25146769567),(999,8813030684325559),(1001,6803665658665632),(1002,30253334673),(1003,114368),(1021,8847113526539938),(1030,64084156),(1034,1533938093599765516),(1039,4439649722866683543),(1040,4403372845578627644),(1042,7154040715702963204),(1043,211839),(1044,1737170328687150649885),(1045,41757208095),(1046,207637),(1047,14644819519900694),(1048,4204719950711295108),(1049,221977),(1050,207625),(1051,5857215541300956164),(1053,150285),(1054,11839114384521),(1055,13011782815888),(1056,15349722454061),(1062,217873),(1063,221969),(1064,1659510224232135193),(1065,31870771879),(1066,204565),(1067,13149222293648),(1070,9892103855810577),(1071,491939214894152359094280),(1072,14038137640073),(1073,29767351151624),(1075,11016496292491),(1078,219933),(1079,221981),(1080,15212553781407),(1084,13287462878874),(1085,221983),(1087,10774465836246546),(1088,31865277069),(1091,16036111405223),(1092,16317849112744),(1093,9293627406424585),(1094,33618510524),(1095,146201),(1096,9893138809500692),(1097,1984404021099373068),(1098,13219555534508),(1100,16797136956100),(1101,20081801185813),(1102,16797136956052),(1103,217901),(1105,221997),(1106,4902736167184380433),(1107,2198555448270330287631),(1108,19738895375422),(1110,14041897310852),(1111,7190004537305741),(1112,8424486197076111),(1113,12943194400821),(1115,215861),(1116,33608267949),(1117,211767),(1118,32945055924),(1119,215863),(1120,3428724558814009898),(1121,12874072276622),(1122,211771),(1123,38258616328),(1124,8809381163263135),(1126,6803528219704977),(1127,11794885380705302),(1130,32806896315),(1132,7332188635869841),(1134,7755220623109253),(1135,166669),(1136,19251257945105),(1137,16312200422059),(1138,3811454284453059009050),(1140,32808204475),(1141,215881),(1142,217929),(1145,213837),(1147,217933),(1149,211791),(1152,217935),(1155,215833),(1156,2649235659231792999445),(1158,15147331820165),(1160,14539266403634198),(1161,31602362568),(1162,8385997507206191),(1163,14680279306769434),(1164,7614145052117161),(1165,3753196970533992977),(1167,11795160795485210),(1168,8389845791595561),(1169,15284365260442),(1170,8385998717784711),(1171,21310432104982),(1172,1588262417285523468),(1173,1921456566119264700936),(1174,32806893723),(1175,15490927116433),(1176,30256738961),(1177,13287999749782),(1178,5047132827281795089),(1179,4511425704497862283),(1180,32139467943),(1181,16455824414892),(1182,217969),(1183,1016519721563463126084),(1184,566865534806481813436712090),(1185,4757210232670917124),(1186,30256763537),(1187,15147331818117),(1188,28942315827734),(1189,19252876425753),(1190,2051487103508289498246),(1191,30255718605),(1192,55929497),(1193,2310120247737570400922),(1196,19661164658205),(1201,15212555105962),(1202,4403268670215762066),(1204,6555502685743661),(1207,16247773282349),(1212,4403268670215775896),(1214,7894171539812496),(1231,7261744984531480),(1233,1958386648694261035017),(1245,15144238017203),(1248,15828877659785),(1249,1958963672396509229577),(1252,21585848986141),(1254,1903154219121060895759),(1259,7859057903302697),(1267,14183645126737),(1271,3753619740682119688),(1283,12805221734029),(1287,6132957785691273),(1298,19664389029393),(1303,1996002546301737705101),(1312,5922471102452356),(1320,151333),(1327,7859196955491373),(1337,19252869607958),(1343,2093475990794936844),(1345,2309849960702910756523),(1346,1182643179879544151153284),(1347,8316453928327717),(1348,7331291509858349),(1350,10281059184822788),(1351,14041901505162),(1352,8636831932449463),(1355,8636211306526900),(1356,31733151899),(1360,3356741605425482884),(1364,12185801661065),(1365,27834277006),(1373,31858448013),(1377,605607921918219961953244322),(1382,4511953607518925965),(1384,6626779837831307),(1389,3356811769602137128),(1390,62766766),(1394,30251779729),(1397,16243075651629),(1398,32808217284),(1402,15348109217833),(1406,33610367669),(1407,9997661133616145),(1408,16248049867459),(1409,13766481745545),(1410,2143251672283248353833),(1411,30256742041),(1414,3176173414194881038),(1421,8351915738222736),(1424,4401504215877573157),(1425,6026879402484973073),(1428,17205151221402),(1436,12872058743950),(1440,33215337142),(1441,213819),(1452,31855302285),(1453,15418175028767),(1455,14458657797791),(1460,8670639898856598),(1465,55932597),(1466,59081369),(1476,13286388870289),(1479,1182661085416920002670736),(1494,12530342776463),(1495,16447756654218),(1496,13288402138265),(1497,16448428265639),(1499,30255718093),(1500,8809381025897114),(1501,19661164658193),(1502,8316454708729381),(1503,3500503712831706249),(1504,30256742553),(1506,5922058382938758),(1507,14181759803043),(1508,23376050819604),(1514,24474890292),(1515,12599194369678),(1517,14252096430734),(1519,15487425658510),(1521,12874072276630),(1523,14680278365934618),(1524,15420849431117),(1525,13766481484425),(1526,13696690890888),(1528,12252776573075),(1529,2253678528049456635916),(1530,14658763564680),(1531,3500891359399975558),(1533,15284766076054),(1534,4258024827663704109),(1537,8143080477519510),(1538,1163937640111461455441042),(1539,1126911498020117294097),(1540,11978433175173),(1541,8353980147661466),(1542,2898338761752725707290),(1547,4295322396969738382),(1549,2198591908025341140650),(1550,4313792057171316777),(1551,7048441742037636),(1552,2199384611858842474150),(1564,16933634019990),(1565,4510297602473145483),(1566,16311526185131),(1570,16317309627028),(1573,10068163423646225),(1575,5921439236297348),(1577,9575653082669580),(1583,4277201274961486509),(1584,4510297602468162195),(1585,16311525660298),(1586,2309849960700758283930),(1590,8670639898832007),(1591,27295046827),(1593,7931148401453188),(1594,4006810749039628455),(1596,31863167139),(1597,2189368464862751562893),(1598,8706852508228258),(1600,16655125145237),(1603,6132957785692806),(1605,32005791904),(1608,3736064668410651272),(1610,31327604873),(1612,61723304),(1616,14595962014396),(1622,61165731),(1623,61182147),(1624,2051487103507484191878),(1625,2125490606561956027042),(1626,14680278366460442),(1627,2310210601202941516450),(1628,15491466895049),(1629,738988346639628114956),(1631,11687544079538705),(1632,4060994891174455437),(1638,2190053646288632503962),(1640,30256766665),(1641,15489718126728),(1642,5912387944550011462),(1643,8636282440346274),(1644,16315023724741),(1645,4169151857939541654),(1646,11687544348760593),(1647,8670639898833543),(1652,15212555105970),(1656,15491466887869),(1659,4294123577359228424),(1662,222820870163334133048680972),(1663,7982875949593),(1664,13767024890412),(1667,1968078747563299769476),(1676,9997656972077073),(1681,12116943753769),(1686,59089056),(1688,2310138262135676155022),(1689,60132028),(1691,9998691797842457),(1692,22967089928777),(1694,146193),(1696,15695473642133),(1697,25146769038),(1699,7049264362448905),(1702,5119331988141257753),(1705,10915271640109599),(1711,33616403132),(1713,211743),(1714,6133578140294794),(1716,3428939591992238121),(1717,4402210521373764134),(1718,12390349482628),(1743,6626916873298989),(1744,14179574227471),(1746,10351221367918095),(1749,28367202948),(1754,12942928582701),(1755,8174203268288553),(1758,5119330268141073425),(1762,8600477307580562),(1768,8175717245308973),(1769,11547631627283976),(1771,10281059185871364),(1772,257961424124437893324021767305),(1798,1755616221587975192081),(1811,30249669280),(1822,12805221734031),(1832,2143215222108878561309),(1836,10103210088343569),(1843,27417975433),(1866,8175717253173293),(1888,14045251968653),(1920,59063961),(1922,9997661137811994),(1923,15490524463249),(1925,4401715322113253421),(1943,8315767546733613),(1951,2143251244984330113575),(1956,14588969297033),(1959,30659676804),(1961,15418175088691),(1965,9997523694662668),(1967,14592727389828),(1973,4294123298165120553),(1974,14538715573294150),(1977,2032968233056112547972),(1978,2069771508267068498062),(1982,1626308801674851144229),(1984,2253679302109797833253),(1986,3500503231390880388),(1987,3098358543817736),(1991,16311928313499),(1997,14592727393421),(1998,12116116658729),(2000,29707290253),(2016,984100386073955929202696),(2018,14588969297037),(2021,4155541796699674),(2034,14038809516682),(2035,10280714513697284),(2037,7802947880472556564),(2038,25550747299),(2039,5118802021523403796),(2040,10351839844781577),(2041,5588619562386745878),(2042,3100492473055769),(2043,8530935482505890),(2044,8530935485400226),(2045,32944540872),(2046,1182781566487173585507460),(2047,25543124622),(2048,147225),(2049,19734307548168),(2050,16799285475515),(2051,59087561),(2052,30253355662),(2053,16383207117454),(2054,13081845258906),(2055,27836912270),(2056,32139498158),(2057,5984022775561750540),(2058,30254918292),(2059,174877),(2060,16448964613770),(2061,213845),(2062,3212767085290084906),(2063,4313548934653516954),(2064,59091664),(2065,1578896606171799883385869),(2066,4439755275991616150),(2067,12186336434820),(2068,44649507),(2069,15489719176334),(2070,16935246204054),(2071,15491462938769),(2072,9857677008317457),(2073,3158617650145859720),(2074,147217),(2075,32140284639),(2076,19253272785428),(2078,3970782161138690180),(2079,4257601499295926797),(2080,171793),(2081,27295045803),(2082,6274931663329835),(2083,5912387943879447048),(2084,203557),(2085,2309849961116699009165),(2086,207629),(2087,7982882241049),(2088,16317171194027),(2089,199467),(2090,3392699272799476261),(2092,16315023723140),(2093,9997661003594266),(2094,25819441708),(2095,7982875423254),(2096,16037454371984),(2097,2309849960703314965645),(2098,24201998485),(2099,1894291770786889143430),(2100,3176385745946169873),(2101,8812892309785220),(2102,33618507837),(2103,32140284584),(2104,17279518606498),(2105,19662099985433),(2106,32931145362),(2107,199463),(2108,4439684908055109270),(2109,15828877659791),(2111,204661),(2112,16383207119558),(2113,32139233448),(2114,16455287541928),(2115,15696548432516),(2116,4439367835568381575),(2117,16248049867460),(2118,1659437721558722568),(2119,4257037724305607188),(2121,199475),(2122,9861050570910740),(2123,22280833894933),(2124,5921439235773062),(2125,4186670229308350505),(2126,8318658069502604),(2127,8177645567419016),(2128,15902170780814),(2129,5064866169173584910),(2130,7442766772962079761),(2131,8809175004832915),(2133,32677678254),(2134,12599194104974),(2135,12944407090330),(2136,7930736218300049),(2137,7048991637835817),(2138,64317079),(2139,16655125145227),(2140,6838640511356036),(2141,10351428197436934),(2142,32936921749),(2143,3609083718576185385),(2144,16448965925035),(2145,32944540840),(2146,32677140652),(2147,577219053496151985912854),(2148,3429363253233671847),(2149,16449370936973),(2150,12389946041485),(2151,59091616),(2152,174925),(2154,31870799016),(2155,17273598859435),(2156,207685),(2157,3428939582056190502),(2158,8812890156267693),(2159,16317842282664),(2160,19657938711054),(2161,14595962014345),(2163,14321487286926),(2164,5911824443227778568),(2165,12389946037892),(2166,558200063828146558086152),(2167,11839786261130),(2168,1116585389422719347036301),(2169,4403268670223391420),(2170,171807),(2171,12389946035844),(2172,3609223354269110916),(2173,7047339143139972),(2174,170781),(2175,8847524772546700),(2176,30256763552),(2177,4061845010969),(2178,7189451021032068),(2179,15695473642125),(2180,1588263179654564884),(2181,38401752601),(2182,31733151931),(2183,28501960856),(2185,59085472),(2186,12875144177811),(2187,38401764895),(2188,16866929125044),(2189,917894696594268122326148),(2190,17209723291290),(2191,8670293209736358),(2192,33215340214),(2193,16864778488461),(2194,7444245411029359130),(2195,27694521902),(2196,32944525511),(2197,11839114910340),(2198,28367743155),(2199,19662099986966),(2200,38400704029),(2201,14246448278667),(2202,849976076203338506764),(2203,4512199486209101977),(2204,11793090740758540),(2205,16313948932740),(2206,1071499419310914807825),(2209,22963063396934),(2210,10068163423644689),(2211,4367909821669803170),(2212,3753621665364342829),(2213,19660086717457),(2214,7048438627709449),(2215,10068165572441110),(2216,16386294125710),(2217,14538715573272081),(2218,159513),(2219,16103756617357),(2220,10105484690099214),(2221,16447085301386),(2222,8424486196027535),(2223,1660319603168655897),(2224,61196988),(2225,1588262005237888025),(2226,13150566047384),(2227,8598477320792612),(2231,548792224456107534854156),(2232,8213862748890262),(2233,5992357177874956),(2234,21246275095),(2235,24467533336),(2236,16105367754383),(2238,32676886716),(2239,3100489518952980),(2241,8316453904472613),(2244,4060605176832922758),(2245,16317982808109),(2246,16455824414765),(2247,1182753896725525078029450),(2249,19662099986969),(2250,30251761809),(2254,15487835390111),(2255,32808207035),(2256,6697139433919015),(2257,15491464511633),(2260,6626770689217063),(2261,28494080651),(2262,32132129423),(2264,3970394376047501961),(2265,4259644135578885291),(2269,31328406153),(2270,15420595675727),(2271,16860746704530),(2272,30252806801),(2274,10280714513697293),(2275,31856088719),(2276,14321487269511),(2277,16103487917711),(2280,16447352950415),(2288,16448965138063),(2293,29980971048)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s31536,get4 s31536 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s31536 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x40ec97e4284fff1d181a265d4f6303d8a460818bd20a4a0822e24f3b7aa9c161a89eed2d3c3fa333a2c5274c372818481785a8815233d78a025a1ed209daa62749775169c37a41588450eecfc63598b4e31aa2762098835062d63206285a6233957286794a65878d5e22896ea8808d8e3318bbe585962e50b96220dc832603f83ba42da0365e496262fb9a0242f96292a3c0fe0c98a8d22cc0fe876418b233961e22c85a6062849258c418b22b942a2bd818922cc8ce16983aa22b88b20628af658c4ea303ca11932dd1c2800a215169d61e2339632222942e21e957235785a658a8e0a4e580f23a8818a1d58cb53a8cd5e2288d8e8808ab2680814268d4e0b125a345169cd5e50b96123828f021694e0b50b961255c939603c8e0a545836e52983fa0c8a28a80083ad382d57250b939603c961244e84865298ce23358322050835a68145a7125928a8678842588962e169962532de19e46b89ea0508e926809a9d233c8ce221961d315cd4e8af48e33549039233c8ce227961d233d63223888aa88797aa867a0421218496545961650b94a64e5898a8ba832289783fa23390e633488da5889a323009625238c89258748cf0c895161e0c3fa8bf460331c88cd169c32a4e944ff02f89da86744d72a78cb501dc6e213f406f0b484d5009c06e238860217a80263b485da61a80767399b0a73d8f623d79cfa135cb4207940777399b0a73f9cf6278857e3898ffe73e8f3a8419d0501bc8e218085ea00985da3158f5a13580763828ea27399b0a73f89e215f8ffe73e806e46da0a61e487820a886726f6815a3ce85a674188ba1ba9cf2232912a73a4fff0b48791135cc56238860217a80261769ce66c284d66854ff733791313d8c2d23d79cf937fc0920b0a255315c0263b498692cdca7a01d8ed637f48e30099ce1143c08a14340273b485da608860e17d862674e9b120099a1e135c2c241f40c703183d204c430f04d810300f81d9009c60e17d9d3a3b49822278802661486266c485da040857e1e4830e0b48a76753430f01c8e0e1e487820b4830e753853e74386e23ce9d590c3c25e0a882d26f89d4e02c906e01b41033b48b35009c5da3b49822617860e17d86266c4802674e810261389e20c398662039136441a0fe135881a3d89d3d135d13643ea12620385f61899b126168ed26179822176896a22e8fee1359d3e2388e262cdcf5a61144d70c090fd0c3c0a26168ffe403816a07a8b423d99d4d040c5da3b49822617860e17d86266c4802604083aa74e985a02889e220a896a0d69ada4578fee315a0c5009c0a227d9d3a616855a14f80267549d0e38989e220a84c2396896a2cd8ff6835410317d86266c480a201c860e74e8e0e3b485da5429c3e61b830e13b910a41a84d6040430f60880a2616985e17687e62cd98661fe9d3e278830e25a83623598fee4054b37028a17a3168b522cd83620c28ffe350550b17d86266c4860e74e985a3838ed2617982217698761f987f62039d3e75789e238c8ffe238c0a225a9e9e238950961dc0a201c85da61d84ed009c55a14f80267545877442906a135810261bc25e02881e68958b426f8827275344d702c9be205784d5614d85273d586b7389d0217f9ced619dd5e17d9ded617d85617d987d614ddca17d9d49613e11e70f584775485f67785823608862282a582375585ee76a507f15e907d58dc9e215f9635607d81e738861e750581f17e85f273b41a7607819e06994d1607d3e606a9361606d81a6c485de6c2581b18285e673857df17681e55ebd08e424a14a2369eb55e1c6de6b253a74e997915dec2265eb56730558cc1565ca462b7a04680955872918bd22e254ef35a8ef212f54630c98c454f4c97a14253a748291f669c53870898216486928e0b94c4b3538c494d1c3224d0d18e10953070eb92930c7a02948ecfc657651d30c98cce89e51af3558cd665c51a300f81dd45acd5a2fb8b61455cd4e0c9842944ec486228508b3598d41421cd6a69850732428916104a37d411cd5e360503b0fe81a22f299f9401c22646148630db88613e5d2924344f2f25e8f0e3f890353a2cb427604e532e68f25381c97a26394ed32eccaa3258cba328a2e21608a9a3a24cb715f8e89153ccb6781854e84d4cb7156a1352dee0863ad926e1744af72578fc6359a042576901a4078e2e2cf8fea3bd4a9725491d1247c4ca131891d298c57e3a44a1705d824d22fdb160989a2122dce764f648a77399d3a17c9b15219c8668c1977a7bb486778e9e7217a9e19218c0f2333a0063b6482700c87e1205e38e40647b7018a17261d47b304381260f48a61002d8ea21a80091eace0e189a3891e5c4861ea46930e1847a59c463716d8061167c20e246450b0ff892e606450710389b280644e7038852912fcfee25590210c4d28e81e41d7355928e63941c707181d6018420f1738996174414b6228c6a44e8b56336a20d045cc2e30c8d2a34b9585037c0de4e180fe03c93d1037d34651840af3898a39) (ReplayFast.packedGroup 6 0x2998a7a29f991a28c991d045cc2e30d84c2035815e018809e60c8e5a196992e3838e1240f991a0458a123888c3e64f54a302c826e041465b1968b4a52858470279b5560dc2be615581b098827a5fc985611798fd0f5c3d661557e70248c2e30d815e7c257cf30593ce64743d730a8c360f58355324c62217b992d271cc2a30d9f891b9cc8e32444bb36d84b9012c04a0158245117c45e1b989de271845e1b989de0ac849a223878d5c8d7222f893d53ffcbe23ff4b9f35c8ca22e78d41494d2521295657010804e091562f3888fc9572cbee129550723f950501dc56601d55a35f99b99229d81a22946531948789518d4627dd8f5a7de54633cd8f427dc51b71d491b540fc15e0a98b9a035965532fccbe40f539b1a693994a1c15e56850bf29195c906ec08e06e406b01a92853fcc97642f4e8b3339461075ccd60754c8b1218c89384c2a63a24c4b3338c49143ce121434f9f3fc8f9d555d55601746471919f1d2bec17e2be4ecb05f8ec9580d602017562b1bda0f6372a395585c9aa60d55cb332a2113f4ccde89b47a335287a13e7cfd23e7554335599814cbc3e616244eb13a95fd4cac0928954d47575866e06241bb3868d4606e4077032807541dc7128e84b132c490761ea4b1301f8b1209a81b1186c60e1869b09289cd6228953231d381894c3c60e06252e34b8930e791854a7a1530f150853a7db52e37b79eb21559e0508ec4c610190a255085c6012823a08850a3131802e0158172088446b71e85c6102846933dc7068f0497325c9d321a09d0d25cc68e19d9d59180c92a1e68972100837a428878233d86014b6c9964b3c76e27b52bf53b961d497dafe6be86066bd52533578d8e4118ce612651b7067828d2c7cd6658a441f69c91fa4798d522b78a064e997ce1078b1d454c4968ca4dab12f8189112c3fa11247972628fce454a261110c3266bc43b339da08d017d84627f8c2e4c3879601796be4b8405f4b692be46d92ce0db879611089f600e89fe01783fa4cd8c0a4978d5a7838daa3318b624cb83564c881860c992524559c524348a760ec52bf110933649ac4964c751b71e584428e093351e5d6161e5967611047974ca84421e5933544ac36e0fea29d1e5d2da4b39326572932229a978a4cb44434c793360128056110824a611930e1a4c4868ce44434ca98464c392be4cd912a1e592e24b683fa1a492ce0db92be4cd932a3778dd23c68bd61108f0246d9c3249a932544ac1f208092e21e5c40e1e54693585932a1a492e20128056092984e58b92da4af803a015912a4c9584f124931d49acc024c84693611930e015804a4cd847a1a4926a09358473778de637b8dd23708da64ca931e61192e23c08dde3748f1a5ba913a1218ce26579322867932e27d803a0129dce7798a0629e932668f884204d58474b68dde3798dee3748dc23698056017843e22e841a4c7932a00e8c2e3748d6e5ba978a35792ce4cb835680f83263c0a2167178c7e12592bd44ac1de44a5823125a19d603c49621057c73368d6627d803a0178c625de91315eadf167bd8606788578b27d803a01789c2576977b3f183515ddc4822104b832f08ade2919a722e086be1a686b27a65677339848e22856571c4824d31fc2023f88bd631f564b100989558ec47e5de550f0628193543819154cd53278f9e1e1799b4544ac20244a56330db980d31fd0f64ad90ee4808f0225f8c7e2e2562f3569781448c3fa448a07158acfee58a518f4639a3158acd76103a239589d82261a562325e9cc5205c47e20556173798dee3708dde3748da5584c3fa72ca25d565cd2e3488cc154cd53218285f27bc55336e585de6dd551724b9b79542cd1a54c504b3fb950903bc0ee412550b674902152acd6644c54a30b381e5499c6de83d51cf2768c8a269967d322c9a632296623389139322c9a6268964e3f391ce3f892663328c2625b96ea357943636383723228bee893a18e59d4c8b2698c8a4e8943659a905e52b526786789a659e51cf26689a65954d973328d965e4519f7f2865d466c266671505f0ff8cd228181a20c99251401d0065924c8b269919a59f4a872f08a463098d4a281905e4888c8a47991ce4808a85466c47e210a32a8678a5246689a2269913a331964e598966a59d967a0dc8fce2918a6e309919d466d19a2699435466c9a65ba967d401d43258ea20652a4547694854677f495b11f8d76089900636c97121db919a34c840a3278cbe2568dca39985d21c9519b11f82264018db21db871a1ca840a80c48171038fee499899a252846a24489162059199033c0ce4a3813150ac3727f953974788b2549ac3865f1524f1038eb912dd4a212d515b027915a0d54a872a180ea5654daf3538cd236b946146dca463c082028aca28946bccd249a51370808bd2291836e85191c1376cd5a376512b0689ae943fcd4e6a64d033409ed93ffc3fa07f8ffd24dc3fa24d50bf3f38fe24e48d9f3679035086cf8e086507f0dc924d41bc0fe6825057025a1f1)) (q (ReplayFast.packedGroup 6 0x14f98d639680ae63f857e3a140b301c80b6647976a04197f209c80ae63f806a15f81164e2407302d991e5da81065fc827202c80720428a660548e46138415301a8c8e32880b60428ac6389806e02b98fe1d98d2a0418bae15f976a34b8c3230a853e6358e5a3a6852a00a8f268438ee63b3410b01a80ae29898fd041c0ae63f84b65da806a02b98fe2dc98d614f810601c84e243ea0ee196a0c1041c0ae32498fd02dc0ae63f806a15f976a01c80b60ae8b72635853e13890fa83b865a324878d02dc0ae63f8c925da97f202c806a02b98fe15f811601c806e1768d3234a8ca232981061e380b661584e2442906a054991a0428a663088c1e2ee86ea11c95c9042c07234c8d2a3288ca604281ba0ea8afe12a8c1a11c86ea2ee415334a8ca22a78e261358c1e3938bb9041c0ae28c98fd02dd76a02b98fe01a857e194878d01ac1165da8072649855a138910a41a810609780b62998a7e05480f664797b201a86da5fc992e3cc8c1e2e6993502dd9260a9991e02d8f890a9c1065da80ae63f806e09f97b21958f5e64b40b76498106097976a01c855a138910a41a80ae63f811602d97f202c810a61583aa27a84ad02dc0ae63f9926041825e5da807215684e2442906a43ea0ee045806e3288c8e1968b9a4588c1e21f8ace5ec8b3e606866a64489e21e3856263580b685d810a20e883e0ea985222a41075da807215684e2442906a82680ae63f811601b85da0a9991e3d09936250810602c80b65fc98d61588e6649949435da8a6605497b22508afe06c814e5fc82ba8ae49432998a3230842a729f810602c80b65fc98d615890763d1993502bc2a664780ae13bcf5664d40af0a9991e02b8f7a64940af5da82a6647828601c8552138910a41a8c2a39384ee38884c200d98d602d81062998a7602b991913bc2a66478f6e64b42a75da87320a98a6613b894238399263938e81250d76a1cc82a613b99262998b3664d42a75da807215484e2442906a1cc806e52897f20a997b2199827a04180b66358f2238442a75da855201c84e2442906a52897f204582a621f9162384487f01b85da28444ef01b81521b68665045d76a13b8116649864f3dd98fd045d8fe193807215484e243ea0ee01b8d0e3238f3e250993621f98d615c811630389c65ec865e09e99e24de49c701c855213890fa83b894264d887e6358572396910a41a94a25fc80d6130864e30b8c3605780620278fb260c411763f807215484e243ea0ee21f98d63968572442906a52897f286c806e4448662199811661549431548072138910a41a94a25fc864e86c910628f806e1768b9a40f98d602d8106042825e09e83aa5ec89c660c89425f38a132bf8b4206e9919250c06e1768a9e6468e1a1438a1264f83260ca872620b89426424fb301c8552138910a86c8fb22a7991a143a18664f4fb31548072138910a41a94a23ec503f15c90753cfca663cf4fb35fc8e0e2d28c162e68e113cfd8fe2cd99363938e8263f8e0f3da992d2cdc07215484e243ea0ee21f98d615c8e5a4448f3e64b487f1a39fe1193cd0e3238d8113bd76a01b864e13b853615f875e6498072138910a41a806e3438c8e3608f5a3d0992e64d86565ec86da4458e525fc46db30a8a6629e991a2cf99b1193cd0e32389ea36244ef5da84ee19344e301b85da7f384e23858e021f9993e1c99925196c6721bb86de64d887e635464f1e3806e34b8d0e194937a19697b21938656408465b606826264497f21bb903264d465314f98d61b886da64d903264444ef3438c8e3ec415330a865901bc06e054971912dc2b2615406f13b8c8e3438d8236282e22cd990a054806e3e88d2e4058e0e58d86521e4992619c853615e856261684b52cdc06e3e88d2e343a0d9054c06e3e884ee34b8d0e278901d01bc4ee324993e01b900a64284ee054818a1878b365ec4fb336282e2360415305487e601b8e0e13b87921e2853615f857a158867264984b75da98d612d9519054d93e01b900a6428e2a3238726649818a18797b205490462d292763e2cf4264d415313b8152324c9ea615415313b806e64f87266498c2a402990a062861e5ec9102324815264699263288c8e5da8ace29e969a6428d3234b892640f89165b84c930b48f72647406f0628c9264284ee64b86265ec806e27897192cdc2ca615472730c8c2a58b406f2788c8e41182d201b991a1e4878a15e856219c976a6358b3615f992515dc3e661544ef63f984e13b993e402930e64b44ef63f818a182860e5ec992e13b8536155853a1549926635976a1308e5a15d93825f98e22217872513bd84e3e284ee27998553e2c7e6203984660c44ef3838e1661384ee441a0fe30a9102646968e206882a64198323e28c3e3ec568f30a9102646984660c8c3e5a3585b30a87e61fe880e6419832896888e0d658532069905613d90a181818940fcc361f987ea201990664f884e8df4e2330c8c2e387a28d384cf5264d4e0f30a808e01f991a44097b128cc2e2615465b) (ReplayFast.packedGroup 6 0x44c4033013803207a45eb17a9c6930bc68a7a84c0f30a90892d7de122329e352cdcdce3f59809180c322180436300d805a0d8446b2c8846a257943e5ba96ad2c8c95e52d4b0f010802a0d84b0b1d281661864a3b0cb8322513423308c8221283ca0e28e4acf2f68a062c8474b0098b0a2c3446b257846a54a89e22738ace0ff89e624887492c4c09207a4b0f0099d552c2dd761779d011d2cfe2885897e4399d6a5a188d21779cf1186c74a1869d021829b2929fcd5e1b988a11d2dce681f9b1511ac9ce2c489e625789e211a8b0e357a2025ef82260e6814229f940252c935652380fe1d29a2129fcb0e35789e6257913a32784660fd846a5ef82268808cd62c4892250f96aa6a38a7d11acace279894a258895e11a963e1648b092c4d6ea2c3c95e5ab4b0b25e9d452b3c94a25796892b1cd6631a4a9f25f8c5529fcd4e0c9a11929dceae8084a3b28e9e3d29cc32650e45e76d785e678c431700c83167fe45eb25085ea71f4a633f9a16e3b14a438b88e8d28fc04e00c81d928edf6217d9ef128cc02e7af4a2f35a81e5284cdba36fa16e1744a0f2839e821779f25283c5ea46049c717d9ca5250dc92722860e71948eb279a19d22ae0423558cd630a8d6e4a3813630099a22a889c20b59ada8c7487f2148909102db6e6858542686424f0308252093840a5d8819520bc40e245481b86783611d9cd3e3468a411bbcdce855469735aa1b913bd0da10944e31d989e227584ee1bb87721de87621a596ea867a21e2288d5e3268c9e40790223e8863e3bb8fca3738f8e21d890a83d97be38184e11d9c4ee1bb87721d886965baa19e8878d3e43c8fee38195b51c9c72655e897655f472725e898656a46ef1dc95f51a5c77257d869622289d61d8877a1dc8726357a19e8808d8e0508e9268b9dba1bb8e9612e8f263948bee6fc8a2e76d8a7a56081fe4df472743897be8808d8e3a48e521bbddc23d09db91b6cfce43a917e50a46971dc95f613b87725ba88ad13bc7621de8772275887a56c8896509938e5648f062619dc257d8f2613b867257780f668b46731f988960e68141199dbee1089bd513ac4ea898465b80d8c49114cbaa2eb8efa07c845240d46530c990ba53944171738eca1728416350464f23a98c915dc6262c444733ae8471143d5da6a08331140c5f217e98b113ccdb61a544ef3578d85138d37250694e25228e4a56244d735a8b6112dd02235a81dd12ad75233394750f5dcca72588ca72d434300aa1ed0cfc3223a843031569ced0b5c02e87542bb0c880f64d042a70ff8d5247290ca69b418333c9a6d054c03204e41171a886b27b4410b19781076da818902dc662219818902cd5d606240af7b09f4614e9e65023cbee2b8a1e284e408726ca23501ec6fe71e40732a8a1c501bd8b2155998501ace1613c4017626801602d9831005d85602397f2021807a649806a005857a0b589ea01b98d61508e4202e84e243ea0ee14086721e3406f01a807a64980763e2401701a83e602397f2005993e021807a649806e63f807215580920af84e243ea0ee02b98d615b948102bce426d2408f005993e01e9926615864e01a806e023807a649857a27a878e1bb8f89023c2ae0a68073197900a199401701a801601c82aa6154073005806e176808601e9926380880e13c910a86c806a01c808e646850e29c991e0b69855023c06a01b8d3234a8c2e30d809a02c98d613080ca5fb818101cc01601c8069005c06e176808601e9926380880e13c90fa83b806a005991a02398d602c857a02b40b301e9926390854201a809a43ea0ee01b8c2a63f9b4a5fc80b228e8aa23de991d02ccdc638b97e619940af01e9926390854202b97f202e9b4a14098fe19c86b642b991102bc06a02680b1023c06a026856e032857604c401701b85da021807a6498e0220384f2442a1b244190aa43ea0ee01a8c3230a8c3630fa12e14393f2299808e14d857a15b98fe6358e426d297f202ba1f602497b2068833e005830285d990620e87da206865d02bc06a15b857a01e932e615408f2bf8c2a04293f101ec06a01b85da30a85868dd991a0238e1a02b80b660c807a041993e30f93f220384f2442a1b2416a12e1438afe299810b05096060ea834206890c25ec410720b872502dc06a02583d501ec0ae01a858601e991e2ae8576050407b01a858601b807a63f866283784ed02cc576627407b2ef806e176806a30aa376646808e386990a20084f2442a1b282680ae34a8d0e01e80b25ec8b621088b0e4d68be628340b334a8d0e02486560578b5e077407b2ef991a1768d2a3288d0e5fc8bae01e97b2195992e2d78b0a2838a665f3407b09a814e01e40af01a80ae30aa376646985601b806a02c98325ec825e02385da0b682d60aa991e199865e5fc8b0e402814e64f81b246fa12d02ccc2a30d83de7a440af60d806901cc2d6615406b34a8ca23438c8e5da806a02d991e04197f209c807202b8e1e389992e2d7991a2b18b0a29d93c902bc06a5da80b2))) (q (q (ReplayFast.packedGroup 6 0x73b462776a862673b430f024830d0e4c5da0e4551f11f8f914f0c19e06a93c1546de766f185f27c843935759b6a0e4a0a1288cc2a288551739d9a35472d70e3c091c9538e1d246b54b326994a312189ed16cc5b219a548f76b86a6750447335d8471520d25a8064bf325488222fc99ad2bbc5c22bb422b017822a55554736a48262705544f0798d62825543b89d866d296cc2a6368a5a330519f00b919d50acd4e3549741023c4ba023541b25584be7f69fed4f2c2125a0532b6ec82f5467caea7b941d741581d532fccd6355921a07782d65504a632418a6115dc14e15d495b2698959329cca632f519b0a693293a2cd4e3a24a273378a2520ac82a467441f2f0841d256d63a256454f03a854d421cd7242148bf58688be09b9199288c16a28842072088909055db425498206559408705580854e1c0f62f482954c3c2264c393854e5c34688a538b43991fa591512b3c391294dfcd723f5a0f142ec9fa27f90b94decfbe8024d9b7719cf21fe9d85289c34a289491f2428d9a24540cf30a80cd021c40e26c891e021537359996ca13d95e14d6cbae017530f13084c61c64aa73538aa5496cd1a49650e30fe83fe55346271899b19436d0e2436408f356808d4b6cbee84044e7330801e139464319090952a9caa65e4421f2918bc208752676e59baa1ae9b6148fcd5a2fba1393e2ce9e3e2514f7129d9e30f9db12f2dc164539eed100cbca100522f12d8669484c6623a1442f236842d480cf667d250bf0cb90bd1d7c75e06251df7b28f5a7b351a3302929d44ac20656150c7037971531ecc7a2eb420b082a1ea44a4ecf14e9e690ecc3b203f90c64774aef2bb8ecd43bc98a3f39212584503f07f9ae9037c0de5ba9751037c0de5364fff34d8d3a5dc4c7b07c9ac68704be300a91a1037cc7a5d486920374b872638ffd037c0de51c44030688d522b78b864e540df5d48c7a100974243b93f2037956a2f881a240f9679037cc7a5d484025d090ee55a84025d093f231e894a5d4899602f8fee35790224078e2a66683f60688d520dba26a5d299a2037814210097424fc81a23a4973257c875639d9a9e675876207950ef357894a125a32a38292da43b97325d29a7259e920643d912a55a50ef3c08f0659b503f07f903e6294cb72608ffd31ed6fe5d48c7a1218d5e880973251c8cb64fc80f602f8e920509a3639d95f132dc4025d08486294974a2b7913a32797123c983fe3548fe23c09a72621923d31ed6fe51c8c7a5d490ee357974a668956a5cc93f20db8cb543bcd5e382974931ed6fe51c926610097423548c7a4c393f131ec4025d08ade499975235484966968bbe3f8956a88590e643b922e4808c7a8a1534324a90394c3cfe258c9569499c3fa0ff954546fd82e306511334d8d3a244505b3448d8b34d901d274c9d28aa907d114c3fe82d44031008dda5d444031009752356a00e2108d8e4fc9472114905a03d94da38594ee2d2818a0679112671445351c975235684023638bee3628cc621093f2803845255a97325d280f63c0909e07c8206322cc8a5ef4453100975221093f23568d8e2fb96fe1149749100c4024169751452d4ee062505b8039731100c4025d4848655a44034528ae2100975235684965db93f23258cc681581f251c80f63fb86e60fd9f0d100d75280384025cc445331f9649100d7521218496803914a2fb8ae25db8c9651c956a0db905a5bf84023f8897e114505b4fc80f63f394da5b68be67e09059460cc7e512514b5d484964fc848651c956a44d9749444c0be050509f2f98a4656191fe48191d64278a8a3dd8291441c32246b50fb10990e369e8295416d7324169679436c3fe54550bb2ee805d2dbc09e2db41c3070a0cd42bcb4219b50ab1958785422c1fe7c3505b2f981fe452903f81aa1c13eccfb240f9e6e18a9b5140fc6221899bbd3ecdbce7a3861e7ec4b9f2be95050ecccd203f83b10fccce611e83860fc4a170368ca23508b9e28549c32708b428104f971f684b13e2db6a19795713dec0327cd491b3fb91aa34689193dbcf6e3de86061829bc93dede167d64f6f79e9e561849b5d3c8dc6a2029e550c4ccde0f783113b9d7aa3c885ee3b94f233c89e691ecc3ee1ec47ff60998aa1ff98cd3d7e08a80e47273a787253d5d75a23582e53d1c52e07ac02a00f81e93cfcc963268e713ccdf221a69c113c8d7aa1789e453b9df161779f493aece9a3a8cea217b860674e4ea373985e27384e9b73b9d421779d653a3c9fa27f8baa0174e8706288672198e863a385e21859e293a3de4e17f9e113a1c8668c186225fe4e4767f95391efc7be8534e43059957638ecec64084e275ad953a25d95492c4c1662c44e2305985d10bcc9da0bc4e1b11a8189385c94a8864e13059820d383d87a86b9021381cd663f98fb64074dc777d9dfa1789dfd36fcdbe7a885de7aa4dbf18185ee7a64d870b5804e00b8d664b28ac6336a27534bd15e0524cf30fe836e3e59155324c0525474c6b24b8e39315c6e6) (ReplayFast.packedGroup 6 0x6a4456b4809a2909cc27252341bb06e856201f41bb01f81ba1b2856a01f89be5f3456b399801906bce6606ba2b512dcdb636e867e14a41bb54384b659e807e15884b615f9e72176807e15d8e6601d86e214a9ab62f8856a2bf878a7ec8b4215681ba7e845775f3857e01f84c23968b7242e85765c644b712d85d63d689ea769478b399852a5d28f2515fc07e15f86e21588785175c4b617582d25d843030c09a29175c07e15f86e2158878d15fc4b65f343030c09da512dc07e12d856b15a8b721b888723af82d22f8857b12e8f26807a10912dd71a01f856a2dc8e5a13090ba12d818a1de85771d8887200a803e8b0a0e248b44b74099719040c02a04044af35a8e1501fc07e12b8d4509bc26e51c44af01f967212b971a01f84b60b389ee58b80b6393870200644b701f8f3912bc07e59c971a01f947a17580b658b8e4e40684b67fd43eb5c789ed06ccd42541817a3ca414f5a39f4904bcf32759407f01f857e477407f15f807e5d882e25da407f175969a01f812e1dc983104bc7725fe407f5a6857e17597625f395e25f386d61e285da37f976214d965a04b9fb26f09c2a79c8dfa01fa38a442a09a41a83ea15e412f5f386d61e285da37f976214d8f5a7099bbe79b814e1ea807e442a09a41a83ea6ac84ae04b81b112bcafe2c5957e2a89f9d0fac14e098911606c8a662bf8c2104bc536661998a7099bbe5ca857676982627e984ae1299ab204b83860fa8c1e2e58cc239780195b6d6da1a79b7209f9f155b6df8e09f9bb51a8c6a26dc569b175971a1dc97f11adc6b61af9f9a665950515ec57a6ad457f15f85d559ec2ca76a52036c682626fb427309c9bba0989c2109cc27e09c9aed3ced67a4809f5119dc6763ce45d717596da59cd6725a69f515b6c5d660f962d5aac5da07656075f8977d3fac5465aa9e3930bd14e03745d75d4971a30b950e60d877a1d896da45c94ee3fa8d16175980a2a896055b6d71a60d877a5d48c2227a84e25ea8aba5b6584f2ee8c1d60cd83206257535d8975260fe2c28415837062971a30b983327a8625345cd1687f576b7698f5a76a4c2f30b8dfe5da82d25d4576b30b863a5da97fb0798d6a3858e415dacc2e18e87920b282c25ea95cd30bd76a0b2971a1de8c2d5dad5f65fe971a1d8976a12ea106606c9ea5b6580b5ec89ea13857fb1e497f340981895dad76a5f3d7c67ec8f367ed576b5d4992a5da57c73d08f5a7ee57bf0b0809260f4ebf3938f263c784ba3afa1ce84257b327a97ab7469a2a14f9ced59bc9ea5894b6759b8b655c8cbe65c8576b5da8f3679c9ece14f9ab55daded279d853e6ae57635d89faa3d69fa55d8cf663dc9fb15d4d7527eb8f367ea57533d38f667ee574b2b8a3915d0da7e1a79aa95b2de7617d9f21523daae673826a67d4e035b29ec51b0d7427ed9c261b09f911aac6aa52345777ec9e6e15d9bbd37ecdfa3809e715bfd6fe7ec56db73b9d1a1509da51aac6aa703869e70446ab1ad86aa7a8548f7079ec21a89f111acd6da7ea445f7ed9f1a1ac9c25045c1161ab845e52357435cc855a6ae99f61b09aa95ccde7670186c279956e35b885425cadfb61af9c255bfde6e17d9f19409c9ea409548f5239d191abd6fe1ab9ed21a79f215bfdf127e686a67b046af1ae86ae7a856e379d86be701550f19a950d045c1167b49ea21ac9c0d045d6e204586a670b56e37c886be70456db7c585f679a56cb7eb86be70856b77d189da75956ab14f9a915a6cf5a7d3547351c9b915a3c27270543cf0fa83ce33044b78b08e4e02f889e3518d6633697c6486816612d547b13180b549bce0602f413f00f802e04f4b9f2be8b9e49b513744d94795a1d68614e854a79b568777f85567b2567b3da8f7e7ea56733da8f767ec566f35d967130bd026062467f00f85cd19dc67e7048676703467f19f8c2d0a1c28609e9bb958cd6326ab827667d4f333cc9bed3e6c9063e687e1599d2da591cc965db563f092963e84446f705c86f51a3c68e7b4868a70b426f09b99ce09999f509bc26e09e9aed1bfcd721bf8b92541a2f158fc0d20924f3309b9a291a0cf321a0867e70b56371839fb11a6c69a694855e79b469b15585526ac4547151855214e9a691a3c68e1a69c0d06eca7a06e46f71bd9ac958cc28609b9c2158bd62e7d48f367d5562f3da8f527ee44b783884b5586ceae18f86d657cd87a105cfee10555e31b58e5137fc6d63b095c91cbc2c21e1879237f89d61cb55cb18ea2ad01ed50601e55b70b4865607955ab21b8cc1562caba55f506302482c6418558321499d155fc2de308557b38ba20d2a1ccca2a1556b024989d559e37a5ca8bda5ce53ff2f693e144dd3524ff949a44d9491552cf0253555473ad98de49bd26e17549c76bc9b1e30f9b31137d5da2cf84dd250dc4270d860e71645eb5c2970629a970d177c5ea25085de27140270099c59538c0f633491d648394e1550c3526b698c1409c02676a4ae72b9a0860839111064c5da80290263b1819154ec60a)) (q (ReplayFast.packedGroup 6 0x4dc07e07b971a005811604b807a56e8a763c98ba63ab8f1e3748dd639780c239493f609f810a02f889a33d817230a8d663bc8fee493941d030c0c20a68589030c15e22780be30a858a030809204d8cda2d9412f045801601e8706042971a07b8016045807a1c580be38189ee221807e0a781b23bb8ef245886a65c680be30a889e3aba06e393968204b8f1a3a08da6812823e090805a0e941b35c68016045807a1c589ee0a7807e07b889202f889e0798b562d2812e09d858904bceae3938f1a3a08ba63369231045c12e04580165c681ee01e807e221889222780be30a8d6608d95ba3c9967e19d80c63bc81ba10582da2e389ee54181b20a08f2906ecc2a35995ba0318ef25ac8eae3c78e5e3988f264fd81ba3088b8e3368aa25b494aa3188ffa0f18d42103954508dd71a07b801604b80be381811601f807a3ab823604284c61c089ee0998eee3bc8da63c582ee4fd8c1a06e42675c6801601e8236042870227b81ee04b80be227811601f818a42082660bbc2da10542673598c2a3ab93f606e82ee2cb82663fe8fee28682ea17442670998b790bbd2762878c2108dd71a07b801604b80be3818886045807a01f82363bc864a1c689a61358d661058c1a1458b963088f163368aa23f68c620f196d108dd71a07b801602f8d662278892045807a01f818a08d8b562ce82768d889ee1c08e9908dc0be381839a2278892221927638a871d04bc11616181ed045c01607b807a01f858a2b58eae29d8e4e3c68e8280792765c6812e4fd97b66488bfa3ff89da63d82ed005c07a07b971a1da807e1dc818a3c9967e1df93f63ab8f1e39884f20458e528e38ae235a8e5e3758dd256e845a030919a2d8801602687d20f3816e04d8b322aa959608d849d116c07a07b971a1da807e1dc818a3c9967e1df93f63ab8f1e39884f20458e528e386ee27a89d622188920e69d1a11696da5d0445b0578a3e87787da45941172b88d6a8078bae2d2876a56e8546067877e1dc845a045961a5d7a1825ff82ea11d81fe521411704586a9151db665f09aee58686a1135c2c6105c4163df8f727d344177d28f767e942674be8d4104bc26e04b864a276871907bc07a01fa0de57d869a57d971a837981906ec1ba09981ed09dc09207682ea0b5806509ac9fa27f935906ec1ba6bb41ef705826a7d240c73ad95f101ec07a031878906edb9209d9bb9031c1ee031807e8e3807a5c6877e1db95f659f81ba5b88f427b241ef01f80c618f971a105876a61e8eca8e3967e07b8d6a3c19ed266486b670b41ef031807e8e3863e01e81ee1408e01116c9ea15a44175c6807a60695f50bac03e1e942833fe8d85063cb922be407b01e8586063807a64a86ad063d71a01e807e0318eb6160863e1348d6a06382821db82de3b28b622ab8e910a0c0c601f863e01e85828e38eb613486825c6818e3a48aae3478a661358d2a2ba833a2b942670a082667084287264899e172427362c994618297c101ec07e38780c63ad84c65c6827215195f602f889e2218c2a3818d665a082ea1ab807a3bc841611686ba27682b61ca967e1a382851aec9ee1bf82e5116c05e39f8c11105cd6630a807e3ad93f63068c2209b86fe61c89ee116849d01ec54657d889e02f8c2a0ba8d6601f80c63ad818a3bd90822cb86ba01e89da0ad98421ca841501ec9ee01e82e51aec07e0318eb64fd8a9a27b98424be92450bac07e0318eb655d96b219285963bd89ee1ca8b3a0a796be12742735c6807e38780c63ad84c618fa38e13490ba35a8aba09c8b2e1ae877e1da967e38383c23fb817a4218c1e39e928263899961af980109cc2724fd89ea0ba4abb01f80c65c696b21da86bb5ec95f50a1deaa7d586ba7d1427f2ae827e7d282866ab427f09f82826a44abb6e482866734a9b3ad8596083817209b4a6735a8d8a13549733b88da51e2c78a7d58f427d3478b3d48f767ed471f45780323e546a77338589031c71e5c680c61a9967d1c7d71a031871d1abc6ae3d38f7e7d546af7d28f527eb46a71ab86a62768971045c9de1f440c70318115140cf723d39fb5005c01614097c107bd1be1e28d1234d81ed1eaddae3d39da1031c0c61da97191e2cef63ac91bd1c7c71e2769dae3d49d65031c0c657d47233d085f379b9bbe17c9f19195cb4a56d40c7195810a15187aa195810a15180921a6971a01f80c61c8869a15193ae656a1aa64a8a66395878a5f997fe65199922ed93991c8d24a4188721299e1aa3a48abe8b847d36079b191cbc35a30b46575c6981a1958117045967d195d71a19597b264a8762062951a3d39511195c07e5c686561cb97b11eac2be1f49ced1c8c7221c789a6492815e5f5824a2af8a9a2fa945d1a9deaa7bb86a67d5478b7d28ece7b1469b5a19eaa8d49f4d151cfea1519ea91a0ce1e32e958a2ae8b2e61341bb7b49fb61509e7502dc0ca0f4888a0fb996101fc07e06e962e02d867f39986fa00645d71a08bc915fcd2240845771a69e3a6a4855a7d3414f58c814e) (ReplayFast.packedGroup 6 0x33990462fd825e2ef8d5e0688d520098d6e3fb89562888fd2587900a1d48ed665f91b63e09bce2b681f23bea2522ee42270fe84e901fc2665bb8fe251680265c2825e24894ca35481a20ff95fe43290d243590de368909a09a807e5c1905e03d90c608989665a581d632f83225d594e23418a022c195da40299d909ad4ca354945a09a90c68108bbe2fd91c909ac1a23548c263a28d068928a022c0970e804828a66942278108bbe0978026248896a58793c280a8fc60c795da1098a02089426751680265c294ca0688d522488d5e255895258796960c8842643591ee099970666899ba5c3426706882ba5a540270098d5a37692624f18026339976e376970e0098dda356960e09996ee4609559099cd5a0098dda49893c60098ce65db8dda5c3826a09d8d5a0098ce63608bbe376892209992bd09dcd5a009960e376955909ac02637694c9099c2020fe819e5eb91b5009c026210849651680264688cc621084821258c0a8108922431826635383264489559099c84212594c9090d64681541ef8a9903211341831d18f0a3d8408f0dc8fce32b90b247d8cfe4884027009808e3568bee2798d8d009c08e060802651b934e80394662f48922252895e25889e6515943e50ba19e0ff819e0378f02353832e10d90ca23691f64e2912a56182425054027060808e356a00e248894a2578962279818a36388a2867846a2ef8c9e037835a0c880264f681ee4efa2064ed89a211b81f24fb93be35383222918f022e2842e47e40270679af22d2830e0099a06503807a8a6876a250424307c84863224183502936280394ce03d808e2578b22279a19e037835a0ca80be53381423a4949e045ce76684408f356a00e35b81165998bee2b8976e363a0424948c8e325a0561158242605808d045d45a4f194ca5c3a00e5c18f0209a90c6803970629180f62f9892204596960c893460eb819e42c90b658791f623694ee2df81825bb41170458cfa099426b3c08a4603d8be62488269099c95225982665bb426b0c98d4e0eba11a34090b1099d61e1d48231045c922259a02a587831e06783ae4478115093ca4603d8bd236b4237592a06a08d423f3f888d108dcbd62a4423306790d9045c11610c422753890d1045c426353811507bd3624db8a9e4ef41bb530897e52141b33aa9d9a2039ce905dcdba48940ff03f8d95057da2275c855a739413753494ce535954a4e9412f1018231045d29243140fb089a06501fd3c65c18bde5c2407b01e80f203e946501ed3da03f934d01dd4ce03f940901be29a5094017005806e01e86de04582ae159878e005806e01e81160ab86de159938239b88d601d807e04b89a20938baa34e89ea43c412f1b782525e181762ea407f005806e01e81160ab86de159807e1e18ef203588d604b938239a8e6e3738db613e8c1a3088ab65b495964df8d0e548901d04bc39e0e3981204c411704b801601b807a1b78b72045878e0ac8302573412f01b807a0058b7206c811701e8562005407b005806e01e907607b40cb225849d01ec01601f807a15c815e1e2407b005806e1c4811501bc01604b8136159806e01d80ca21c807e01e878e1e1863e59f845e27a8f4276b4137005812e032806e04d938221c8e661e24137005856e04bc06e01e807e04b93f604d90aa04b801626f857657d413709b856a27a878d04bc016158806e01f812e04d415f3ab927104dc016158807a09b93f501bd71a01b813601e87621da81ba05780165ef955233a807e0798b562d28ac23288caa02d41bb01b876a04d81b357d89ea0c0415f01b876206280161b886ca04d81b101bc06e5c6414f21a95a901bc14e04d807a00595f615d80ca06ea13205780b601b994506ec01604d878a1be8109053c01615b971a005851201e84c201f93f6053826e2d28c2202f8e062878972079415f662994a15598b504dc13601f87c2005413715c801501ec07e005807a05782360b482c208f90a60b281ba5ac83025638136117423f057823600586e20b482ca1ea4237057807e08d812f5ac8016555812e175967d08dc07a00581ee01f815e01e80161c382365c695f627b82be15d4237399a1a9057c15e5c641b31c89519057c1b2057807a005807e1de876e275818a42995f659f97321b084ce235887a5ab41ef26f878906cc01601f815e01e87c21e2415f0058e6601f8eae06c815d06ece663ab81b31b88f1d057c01619f810901ec016158807904dc5023d09fad01ec07e005807a555811604bc4c23ab8e6612e86ee37c407b005807a045c5721e2407b01e801614484c201f8eae19f870e042971a27b889222780be0b38e06359826a7fc8da6457988901ed71a045801614490ba01f80161308079045c1160058512130807e1c3971a27b807a0b38269045c01614484c201f810a1be90ba01e9719030ca3e106407b49b9fed005c1ee01f807a3ab971a005811604b95ba29d8f263c78ba62e88dd23758e5e030813602f8d6602f8c2a042858a33d82aa54189ed)))) (q (q (q (ReplayFast.packedGroup 6 0x3fb809625188ae13d95ba5d986ee12ea24284183823f28c2a3378d6628884be2ca9fee3988cc20f48e9d0e0c09612ea1061bba2425d995ba22b8fee251925a40696527fb8e620e0844e0b644f702588ae5ba843e53b89da13d96ea23585222f888be4fd44f748a967d113c09622b894646a901a3428d0e192811e41483e20f283de26e438389687da0e08cc20fb8e9d10fc09622b96ea59f93f61cf956e2639c190ebd07660e439735b8c2a335a0422e6963d0a4c36e03c873e07f82924239ac68a543072cf90ad09ed33a2d39365063d2860914147149852237380421f6411f52e936252194ae3f3882503bc0ee521411304781120e580621f1887503bd4ba03b94ad00fc05600f802e01384d504ac15e155855268d40ef26084f686d409725180be2218892227877202580ee3358d5660884fe3fb978a1a4856238184be104891e5068ee2163856a24483f652194ba4d894ae26281fe3c187461b140ef537809702f8c2a1dc889e0e68892221894603b8d663fb812a35b8cd65e298221a484fe1588e0653b84125068a2202595264db953e558941626181a20c89b01025c34255080960c1412b03b812a266956d04ac0be3598fee03b87722248886251812a59f91aa38194ee12f891e192956e35d840e2058c0e24493f683a9ffe06397461d1923504acfee221841215940ef227839a22180be2518d6603b896e26584fe38194ee12f8ee259f94760c89fea8c98cc633490ea4cd93325b797465cd920e32d820a39f83ae4fd844e5d340ef02f8d663fb8772227839a22488862519fda46a8e0653b84be27b84122478ee219285b604a982281080ee0db8322051964e4e8966a2629611051c3220db81464ed96ce2639611051c32226092b27fa90ea31c920e05183ae1eb9f466ed827a35493e503bc0ee51a414710f837a26092b243a917e211884a1fb87ea71d9e3e0d0868a8c49c0904ac3fa10f8016127967e0ad94765b797463f38986051820a3318cd25d397362928bfa04a8e7e2b443070c1929a8b8858915accd635b8c2a83aa16a010801e8b888aa162441325185aa5dc890a104a0e9159c0be35991a9158d2f285392c9012c04a55545475698e765a744d77f687b50add5560ad84d514cc36e44140cb03289ed054c04205445172588e1913ac4ea005451350d94267e59445142c98e2d3450309d87bd13ed90e48a44eb24c8189135cdd23778f1e3a3412f269812d117c92a005428b11a8289116cb1e3599fee4de8df1115c93200544533bc9019113c0ea84f41fb11f89a65c481fa36c4163269847e4b340b722780b5030c162030444b33299a910ecfe24f4407f2f0807d10dc25e5c8443300994b109fcfbe09f41af1be81ad10bc29a55a442732c8ca5105c27623d440709d88350f3cb5655e43c709d98450eec27614c43b333483b10c5c04e0c543a709d83b90c0ccaa28542ef36f8dc50b6c94a24642bb59085e50abdb6a63195d50a3cf0e7b5428b24b801501cc1aa1148ed601c428344f90d509fca2a2b14277257826b0099719099d2aa3cb413f71e85c6503813e0b9423f25d8fce3f88f0608f42331d480f62f9823108ad0ce08a977d07ecd1a327930d07dcc4a03740ef4d3944632d943501fca0635281f901ce1fa2b34027009892201f826601c91521259822037942a30980ee357894a2589a5a382818a2ef846a06a832e09a8a065e4921648791ee437a02607d9fdd09ad72e5bc8ade0ff8fe27f58d0507dc3fe4388a525be40ef009807e0998072608942a03784962488d5e257894a5ba88a2382835a5a896f603b946a327973e0cba2065c48f025b38f2659a89a25884073099807207d88ea4fc41f700980724f9826601f8922357894a25896ea279a2024ef818a4d381f64f6426701f807200989224f1970a35792624a2945a5c182665c5a0428678bfe120970e5568a6e0fe91fa48188da43d9e0a885961e25596ed099d28a5c19262516970a0c982668d185e9099c4822a983fa55641f70ff81f508fcd9e14241f728183263a2a02e10e407f01c802601f81f507eca4649f41f74d894b635792624a2940a532982238294da0ca813501fc95e532407301f88ea01c40ef51a95625bd903a5a8407301f96ea01f8072037802609780ee0d6896227981e6062846a069832e6bc40ef257807d01cd6ea00994d2257825e2588d5e2799a5a2c881e652980de502835a88081a60ca94ce03d8a0667080726c1407f009892201f8ce65c2931e4c4931a4c594ca0689e02411955a2ef88e20fe970e57f84ea2fd90ca43490d65b097066b1918a41391d647b8b86597826a5c592a25a5826607d81fa09d896a5bb85da3f8897e08f890e897879e31d8c8232190363d08c4e2a280ee44b42770e3980633990462fd80263fb8f9e0958fd237c900a3c48aed099c0265c294ca0688ce6780955a0fe8922238970e4118bf65c195fe43591ee09a971649e909a4329ac62ef844a0a3897e3dd82665bb426b2b3902a3b5a0ba5a54267) (ReplayFast.packedGroup 6 0x25188ae004882225394ee0388d5e125a05e38284be27b88a23638e923b88c8e2e7865e0b180c9038c02a020809622b80a63f18fa220580d303794de51d99fe55b40cb057812a685855e73f408302596ea57d802a02581be12296ea2228896029877a251808226594ee3a480ca130852623585225d68e6a36d8dce374893e010838a4ca8fca3378a59032d4ee3a48fee1d68e9e0f7811a04383ee0f497f603280d23f28d660c440d336d8eee3f69022198866e3438d120a682c603487b1032cdea3e3a1725f88636857408300a848a02040a703280a646a8d66357899200a809622b899a25b80ea101831e12a80e103ac0de266877a25188f21978186537947633c956d032c0a646a8d5e2768992265802a025889603a80ca57d40eb251901a1de8f56051864a0b640cb00a809606f8e923fb8946496965246a8d5e342901a41689921a5877a3a783de04383ee0f497f603282da5f885b65df40cb3a788f2197829a5fb82c61f392e20329fed029c94652080a5034cbae2ec8a5600640a702991aa359802a0378496122847e59f94de51d850a55b40cb8509565029c02a020c77a3e9406b2639411012c0a650e402b3fb8946012887a00a89d614094ee063a0ea3f0890a272904900ac04a21e889600487e63fb809601a8d5e1a494ee46a84163e8883220880de253802a276a20219c8082509949e67fa09e53a408385f85225d68be222f9362032934d00ac6920378d5e46a8fa212f94ee3fb894622e85da444890a244864a0fd8d3200a942652780ea032402b27b8ed203780d25d988d644385225d6800e63a8bba15d802a3388d7e4f3893a82c91a6020a09201e9a566eb9acd034cd5e85f99a203b80d20a380eb67fa09e4749535034c28e032d9fe827936901ac0ea012887a225809601a8fa23f1882225380ca26689da04788d644380d2057411f037967e4fd94de51da0d239140cb012806a20888963fb89460fa406b012887a22580123fb8096251869601a899646a905a406841634380ca5d988d644385225d698ea00a91be2b28ced032c04a2258fee01a841612a894626689da265896e1a5809603284060c780e353794761e0956d032c8f2197843e2f884fa59f406b3fb804a57e804a3fb8946032840e244881e245850622587e622e85da037901a19280d200593f6537947624e83264699afa72a9c6a824819a01a40d31d087564e740cb25180ca012c946034899203889ea063804a357a19e04784bd012c0e21d880d227a8f92012899206394ee13889463fb803e7f6888a025814e30a8d663818fbe12f941a27298fa242891621588523498d3a0ce967e4fd947603c81565078409055c1563c98e6261c9ee9055ce7267b8a4e050414f264818e3e88f9203793f65379476392956d047ceee18f8fca1f28909038c9463fb80d2264803e2228096038850680685aa3bf961621688521c6811e05595f60e5925a5428eee0534157034899203885aa3bf88521c6885a251961680685063fb803e2228096055839607f9259055c506251849e27b411f3bc8661038c09653b80e20478692564949e4e395022e195e5053cfa226489460378fca1f289120fd942652799fe4d991d253d411f03880eb02595f5038c0d2264894653b8fee00f9fda22280960868d6e357869212f804a3b498fa0388c2a335a04238180ce2ef941a0778cc205383a2091a17e66880ea0a3811e05580f267999f214e99e9047d36e4e893ee08293e503ad40a52194ae0a49361038c94603489927f6821a35784be1a4804a63e8eee3b48d6e27b94ee0478fa22228fee02580de0d68fca3738c321f282121bb9112242891219283f603a886a1bd852a4e084e60388ce235f8bba4f382520c085467289e861549acd0c0c32e7359c9e3d29cd1094d4b601d93dd03acd5e21da17e3a7836a66880ea094a0be0a3d46a4d3946e1009415094d40a52194ae4d88cce422421b034899225189ee53b811e7f6888a3fb809612792fa35d9a860e7891624485ba3e3885a21481fe30a8d6611684720c0833a39c41ff3e38fca8b08eee3a7842e19b411f034888a025894646a8d5e35980de57d835a005967e4fd873e53794760c99caa71a88065ab40d33fb89460348996806841249640d33fb894603489d627a818e41c863e4128f8e2f180d2275818e2518fee41c863e412a0ea025902235789ea595818e53b84e23fb8946408904a3448d664b181463e3821a18e8fca12e982e047828e59f956e07f86666ba418f25191aa62f9019034c0d2025818d077ca4e2958c15063c8ae036d6ea57d40d3025847625180960e0928606394ee60481de5d6941e03680d20948d7259588ae11389da13d837e66f8e065a08e9d13dd41e859444f22b96ea00589ee13d83da11386ee12e8fca1f699d246a444f59f93f611380ed13dcc2a3378cc24f28e9d0e0c0960e0847711d88ad113c74249981a21089372721428f4fa939e0a393b110fc65e1988be229da1323a7438310f94ee2769556)) (q (ReplayFast.packedGroup 6 0x65a826503bd6ce5c9973e0dc8fce39d88b103ac8961258d5e603a05e382946a519946e3f88f0210740d3033887a2258096029982203784961de940a52e8372357980e8178e0a53494ce5358fce2a140cf02580a660880de12580261de80ce22b80d235780826039a5a8178e0a00f896e2ef80ea2d38e965578a8e55840eb50f946a51990be51b40d350294b660880de0ca8496357980e8178e0a04d40cf5ba80a5004c0960299822037849600480ce225887a53094565ae83260dc8d5e603a05e5bd80fe5bc40cf02580a660880de12580261de801203396ea22b835a35780822289a5a817803e25b8ab20349c563a58b4e51540d328e8a71033c01253040a757d94de025896200497023f880ce225887a5b78fce034897602992ae40d8f06058967d029c47e51d83724cc93361de920e45f907e59f81fa04b80de12a80a5034d4763f893324cd896255b897e2d387960378efa3c18f023f18e0659f974e406905a7fb822e8a840a7072832684a80f9025c012034809603a80a602f88860e6889e335a04244e96ba51183224ed953e2c6897e03b961233496ce30096c503bc97e7fa40a703a80a603b887a56c40ef0348d5e02580a603b81120458cd644e950288590ea483938e569853231f95de66895ed045c0de0258d4e034811203b96ea02988ae04595a64d09501044c0d25ba80a650940eb02580d2009801220e80ea02f88920e6889e13f8cd6810913a38187d6044892a1e689767df411351583720c893be553898a5849fea5bd8cd230096f103ac096034802602996ea03b80ea0478cd6810923a867913a27a8306509837225d95020ff8eda43988da4e38112579411f03a809603b83fe0348d5e5ba80260298012037811e0dc832625d8fce04a848644e9a5a138a202327843282794e63e890b242d901a49691762368ef23b8846221190fe305a2f2231a26620a9c3d04acb4e0dc827a82786523e8845253d411f5ba942503bc0a600495c5025c0ee22194ba03480ee02f8cd6227839a2248886004913a530809652181ba1b6a22d045c486138803d03bc0a652740eb03496ea20e88ad034c0d2038c39a2588012537845e5c040d357d80a703880d235780a621e8536004811603b80f203a96ba047953e121913a696a2022ac867254596c5047c97e047a21503ac0a603480e204580ee03c812a3578536004875603a848644e9a5a8808cc62ac86722748d9268d876239d966103ac89655389760518e9219c8e9603a4147880a00e27689ea5589a9606881964309b9504ac98a898811f2d390ea037920e4c1411368c865204440ef357887a22585360049456511875625d811e505848644e9a5a8808ab219c946601e80ed047c01222594563f883fe1d5887a511a2ee14d851289887961d88c7e3d0946e6688e9219c807a6a7411702980d20388d5e21e889614d80124d393be4ed8976045936e121913a696a2022ac867201e88b66b089d647387426a741174ef8fe24ed8d5e1e581163c08cd24fb99a24f641171dd87820dd81130c7a02a03740e30348d5e029887a225896214d80124d8940a03c94c252e89761d580e2521848644e9a5a8808ab219c94ce03bce7603adac22759a9d038c75603c8d5e218823603794d6810a02a48e99a22fb9a666a040d353780a621e896200480ae5c083fe4fd80f25b780d20378fc6381901a3bc83a65d1831e46340d30dca09e1948fa2114974502bc89651d4097025940250193fa3f3879a16940a7258853600480a627589ea1d880ae5ba8d5e2289a5a867a2022ac80de0d6814201e80d203880ea1519a3503ac92a0cb9a09038d68a5bc832e04540d352b94c2533897a39d9ac102bc96200480d253740a7258853600480a603896ea22b803e43880ea14d96ea22b803e35780ae50f93aa54aa2160db90ea31f920e5a991c2668969d02bc5365ba88ae00f892a02b811203b9415044c92a25f87565ad40af24a85365ba88ae00f8d5e35b936e4d3897e2a783228bf80de331a19e27680ad03bc32203c87567269a922339d6503ad0e25a293be515954e0c8836642c90b66b188da625a1c268c96fa07c82425bd40e3029896200480d35c080cf11796ad02bc53622b9f4602b886e26f80ce58240a714d801202988ae5378d5e00f81ba5309362521940a3f8836e88580f243a90f648392b60ef91c231c94ce40d99a255240a75ba94dd00fc02600f409725f897651f403f26894a100ae2064ec401300a877a02589460048992020803e57d408312589ed00fc012264802a1de8096251803e16a8efe1989616214871a27b82aa0eb403f2518012264802a54780820298fa21de80960348d6627b84be0ad967e55b803e1d080e2197898e3c19f5e8d09f6619f9ead00fc7427f68d6612f98fa3fb803e26f8e92044898e6b440e30af864a21f8e9d004c01202080a63e8802a3fb809625188ae3f18822037919257d8d5e125980e8178e0a527942667f94f253d8a6a53e401302080a600a877a3fb8096) (ReplayFast.packedGroup 6 0x7192d213184ca2428de237580463c792ee0778f067c8404713184ca2428012062803613080465e3871a6da822e882805e4c2404707484c6132890a004818a00d84c2011876e1da92ba4b984ce7999dfe20f92fe22292c204c80f269441df13184ca2428de21308dd63c792ee3c19f9a1a79ed1074c4c6132890a004818a1309f7e7c19eba796869e07484ce4bb876a4b941c74bd801206284c6132892607181de0789b3e79685f623098f2005805f0048036014805d078c1de4bd8012062892601680362329e6627a87f6005881a72e41df4bd80120628926131805a00d84ca7c19e1a1fd9c8e27a881a00541c7004818a13180360149b6a07181d9074c4ca28241c7004818a4bd89260208015054d78e08b8719035c5223d580d607a88662d282f5048c12604885463a49d2904ecfee86b412b16589ed02ad6765ab40a71879e25017d80e0764057266882d00ec0563778de637b8dd23708da6357805e00e89fa4c996020298bee8158ef2363926a89540573708dd237b8de63778da64c7805e35780262bf803a377805637080123828ef6078818a377805654395d604a85cd029c05e27d89fe45a40872d2929d018cf164b6404b0e789a211b401f16f8085002c88a30a8cde0e3800a3eb99b5002ccde30a838e3f58dce00292a2359804a223888a01880a602a801e64087de81e81525fa8ef2214884e1298d6e816a2e239895d249090323cd8f427ef401f02981fe222888e012801e002838e3378c2a4e5813a26a878d04ecfee3f58dd21358a5e33085ae1e340ab02981fe3f58dd2002838e3378c2a35d8cc229780aa3fb939626b84d502ac00a0e38c2a3378fd635d8cc2297804a223813a018888a4a88dce64083f25c640a7222888e01287920074063223804a007888a0e38fd60188876146878d018c88a223804a0078792222826a217888a223804a0078cde30a838e4df8fd63758dd200280aa1ba86ce3a48e7229781d202981c60189719029cc1e305806202941c73598cde19a81c681e83da64541d3359800a0e38cde0d181de81e40b37b8853e6b740ab222888e012878e00740a70718669018ccde3bc8c16411404b2228d664989719007c88a09a804a3f5838e3378c2a222888e018801e1468e5a21788523488d26244868662e80a652f999e1559571018c88e2228cde359806202a80b257a875a0f78aae31840b3222888e8f5806102acd6e5738e921d6406301280aa02c80aa0128d660188fee3908e85018c0aa002804a30a8cde0e38fd63308a5e3758dd23728d6605a80624e585d23a140ab002804a222888e30a8cde0e399b68b88fd63308a5e0748dd63748d663fe80aa0f3816a6838c6102ac00a012888a2238c2a337838e66da2e23f58cc229781d23fe8d6607d80aa0c48f8907dcdd63748cde3598c2a07d8c622cca1722de9b6a58741f70f683de5e08e9e57341d336d8d663198ff60d183da0f79a823a7957207484de57341d33758dd257581c2051404b0128d6615f800a30a8cde0e399b63f58cc22978e62007a2e201280124df8dd63748dca359866e198816601893960d1a36681e81d2223813a5f68e9e077872a58f847a57341df21387660c640e33d48f6a7f1404b3bc800a0e38cde3598c2a012864a0778ff60388a35077c04a3bc8fd63758dd2002838e3378d6630a8ffa077816a66d8cc281e8a5e0d197ee7f241df0048fad012cef2004800a359865e0128ffa3eb80a9012cef20e38cde3598c2a3198ff601280e338f99b502accde30a838e4df8afa3f58dd637499b63308d4281e8a5e05e9a0d002ccde02a800a222888e41195cd02ac1f607f834a3198fb609f8d6600e80360388c2a337838e35991ba02a8a264df8c121238c15002cc2a4a88cde0e3803600e8d66486834a09f888a2238c663ed81de07f81f600280aa290928e46e8a260828e9e08482e2038937e305400b002801e37c9fee16c4213153a1364959a55082c1f607f834a09f8d6602a8c2a0e38cde3198fb6289803a00d8bbe03890464df956507dc1fe359838e223888a337921a46e8a2607d818a12387920e441f707f888a4a881f507fc026222971907dd4c613a9691077c88a3eb41cb07286221879b29072db0a18a9d0106fd5d62198a2e39041bb062819b27888a5063d66e219416305886061889d75058dce61859d01057c9321339ced055db166c686066c2414f1cd9e3e784869e77e414757584da2194137607a2e61f4412b1b586d242e411f3588ff5045cbda39d8a8d044c4364ff93d503fd3664d499fe4ce40fb3579a5a8808c1503acd6665940e3838996d034cfa23f181f5029d95265384e5025ce9e57d401300480be0259822038401302580a660880de125801252796ea357980e509a05e38295e65778a6a57b40cf53d94f23a5821e53e401302580a660880de00480ce03480ea33383260ff887a3098496009877a35780826039a5a8178e0a25b8bbe2d380ee03e96c629a96d503ec37203f955e5cb91ce3f88fce))) (q (q (ReplayFast.packedGroup 6 0x6280ba1d38026020896e60880de003849660388a23389a5a2ff80ba0328b4e2ef8cc603783263098026004818a03381aa04580b6557892e1a496f1033c0ee00f9561032c012062946a3b5946651b8f0201f40bb009808225b982212588a2338980e6968bfe02f80de003801206294260c98b4e0338692256803e473813e03595e65779792482918a47d843a2e095bd02ddc9a4569b91003c89e036889600340ab537828a5c0400f02a800e5ba801213a94dd010c0427a385ee7cb404318885fe789400f2788012062888a0038026273846a252801206284ce5b797021d3897678f400f14d848a00480423a4812600380ba86f8c060be400f004800e14d804206295d664c848a07489ed010c03a00388960018536004818a043816601085a203281265df8c3602d812215184ce046a35277f41230489e6e58d9f4d048c12218186227dc41237a3861679240cb12280c9046c5361518932022410f003889614d848a004818a6e8810e3a7962a0b9410f14d8126151815e022ce76533404300e800e2258006222848a00495760598042043811a5dfa17230d81ba24187ce022875a0c5408b04983ce0fb83de222889614d8012062815a1ee8d0a36d8c623f280aa03784ce41098d22029829010c5360048e9e58a82f62d284f23d1400f222889614d8012062859a6da921202e808a003815a15d8122076a18a13c80aa109852e13380426288fda1f68cc278d83e21fb9c69076c536004818a6da9212166808a056888a1228b4a03582f61c289ed056c03a22580062228536004810e02d87ba30d81c213c412374a855e15585761789a49022c01206285366da921202e9d2a0bb854a02240bb86aa1be3a48a4e2d58b4a46c408b14d8896004818a0bba0524849b6a22283aa74a8e9e150a35204983de04897d678489320f39c6a0719c0279087ee0228e2a02e815a27c9e368df8f8e0bf8fca30e8335074c01238440d723580d5072c6f212d41c73c89e3906ec03a0f79605053de2e1879b8503cc1ca1894053145894a03c805204bc01206289e2279874903cc0f2053812e00489e6278805206292de00e81660d7801250389e282181e600c81ba106895a07e80bd06ec276303917904bc9e204b414f27989e2014801206e818904bc052004818a279861903cc01201489e604b8d664058ec627880f104bc14e014801237d82760098a321748ec636e8dca4058d0e278835a2c3812e0f883ca0f780be22299620d3414f004818a0148026278814e13381c603781d271f8f6a71a41d30cb94dd071c9e200489e60718189053c01227889e6062814e071cd6640581bb2c28ec5053c02604bc0be57d40f30048b0a062405300e82760018026004818a2529002404900a11a89e60148eb6191a08661e98c63bd86e600b8a12095812e0378a3227380be03c888a053832a06e982a1ff8b7903cce263664053014888a004a18a252818a09d80261f589e203c9ea63d740f3014801213c889e86a827627389e2252a18a1f589e6062846a402800600981e600c81ea14b80f23898386256822a1c940f300980120629ad679f95f5014c052004818a11a802603c81bb13395f5053c02651d40f3278801209d89e6062900a40488a634b8f7a440a2ce0374053014801240290122528276009818a27889ce02f888634b8e2654c405300994de053888609d894a004a18a1f580f206281aa053846a40290123b4802651d97020c883fe06e9fde435913e07180be34b8f5e1fe8051071c026248801206287321da862e164967d06ec03a004818a06a827600989220ff9fde43490d645b913e18c81ba1cc900602f881207e875209641bb248873a18c414f00480f213c815235481ba2798012062846a009892201289a243c95f60fd9476133833e4fd963a59fa0f6278814d06ec0f2004818a252815206a846a3b4802624881ba51495c20c884ce1d3863213b914106ec0f2004818a05481aa11a8ed20ff81ba06a8026248944256b8322133874e7f7828218c41bb00989224e48ff28819196508913e3d484ce18c415300994dd041c9e600481b903cc0265d1405f5f4805e2f593e1017d7d25ce405b0099119014c2ba7c09e55011c7660624007001931500dc4c62ca8105001c046009801206284c600d805213289e227380063d7867a076967e13184c2054400701189ce278894a004818a11a8026131805a00d8006017930a1e688ca03c953228383527d0900a05280be4ba405f01781330049321001c00601189e61319ce103cc88a4c040070178046273894a004818a11a8026131805213287fa1fd930a03c900a59083d63248362832800604740f3004818a011846a13389e200984c604c85dd017c04627389e22528012062846a00984c603c84ce1fd805e7228133832889e57d40f313184ca78f8b5e4c2405f27389e22528012062846a00984c61fe930a2328a0e4029f69011c0464bd89d6004818a1319b6a21998f201784ea4b5404713184ca24292f6004818a) (ReplayFast.packedGroup 6 0x79ba206f95f60058f760be411301480120c580963ada31638b8e2a00881568e38892046876e07882425b9802e01380de0d58111046c052004815607086d604681ae2a5805f01791be0aa411b01485be0ce8079025c022004805204d4083546814e17e85ee6d6402300497de00882be0b19a5a09682c20148ea2005402300497de014802222480be60880330468015008c03200497de01480220b3812a00c805200497de00882ce3ae8011008c01208aa1aa00c801201497de0d4808207a89ee0c5834e0a78bb2008809507ac35200c81e90d4c032004805227685963ae41eb004822a01481ea5f789ee0a7834e5ac8eb655da3163c68fee38a872a407958214b434f3b98f7274a403300497de014865627589ea1db9a5a5ac801600c887a046403300480320d3890a4b1a0ea46a434f69680790c6c31a76941130d3914d017cbbe017a016044434f8b3861e271434b7539da217b9cf90d1c6b20d185fe1889e210d1df2a17b9e890cfcb3e08a431b75485ee73f40a717c80a617e83190cec8a203e8c962bc43377cc9fba17b9e950cbdbd27ee861e7a5431b17b9b510c5ceb2416831338aa315010c0425bf430f6f19b5a1819ba90c1c13608480f10c0e2263a440a70299b7d0bfcb4a5f742631879c020989a4d0bedefa6ce42f70048e1608d8d450bbc17209042e75e4a1a22b3412725281250b6c88a0b640830098081095c25600441fb07e80110b8cbce0ec42df03290210b6c8825a542bb0b682de0ae9a4d0b7c60e1859a510b6daa269786066ad42bb1889a91055c2ba055861254e42bb0559d661879ce50adc7e210142af326a23d07dc8ee07d42ab7689b221879cf906cc1b23149c610a6cb464a9429300984a10a3de467cf87f6727428b00980125c64287612986218297a10a0c27600985165a4427f10389b23a9409b1768099045c5da045413f176813d04cc5da04c41cb1768e2104ec5da04e41bf17681c9062c5da06f40eb03a8189051c5da0514013004818909ec5da0c342671769079096c5da2c441031768101031c5da03142571768285030c5da0304253176a1dd091c5da513424317683c108ed1720624033176803107ac5da07a42371768e4108bc5da383422b17684f1088c5da298421f2da8189086c5da28f4217176864d084c5da2de420f1768239082c5da63141ff17684d107ec5da08341f71768ec5079c5da3b241e31769879077c5da5d741db1768899074c5da89541b717681b5008c5da00841c7176a085070c5da1e141af17685d106ac5da17341973bb818905fc026406416b3bc8189057c0266998fbe576415b33c80dd02dc0122bd409b87783c628c8d6205a401f007801206280b6056401f026801e0618012062815e04395d621e813200d409b004818a04381866da95d6007815e18786126288f8621e888a02682ae05c9c0204682d605f819671a8b7a69384223fe82620719355026c01e004818a21e815e046809a05fcd6a069411b004818a01d8035026c10e004818a06195d63fb901e38a801e6da8eb621e9ba20578012062811a045803753789325ab401f004818a05f815e187861206a8e9e00783e6739401f06b8012062815e187861204381865759b6a3ad88ae05081960ab820e3fb96e627b80de00781163f08059007c01206282ae3fb95d66da8eb608385020f080364be849e049801e208881e0268f6e71a8c3e79041af004818a057861e184800e01d88ae537892e1089ce65c09c6a2768fee14096e67a441ab0438012062818605f9ba2057861e1849b6a06b8f42794417f04389be06a810e004818a06195d66da8eb63878ef635a815e187861277e98a23e1817e0ab820e46a9e3e0ce9e3620f96dd05fd8a2004818a6da95d63ad8e1e3bd8d6a031804e05e817e16f8d423fe8f9a3db9e365c087f20a294dd06ac012062810e06181da575415f004818a043818657581aa05781c200581d2076c01204c41d3004818a04395d600580765ba9e3a6e8857615081427aaa00e13c87b9070c10e06a9e3a004818a05784ce004818a005807621e94b606ec19e4ea41ab004818a1d3815f0438012062801601d815b527819e4e3413f6318e3904cce92803a1bd01ec01206280165c0892e537406f01e806d049cfee004859e3a941178038ef502dc0b657d40573fb8055043c9e22798012062846a00980120629f3a57d403b11a9019007c03a00740eb00e80e903bc03a2fc40db00e81c1035c03a08540cf00e8221032c03a838407f00e9ff101dd15202d876e01f8f2601d877e60884960099a5a60399420b482de0328e92004818a7799dce68f9b2e29e81aa5c940cb3a48f427698f423a480120629b261879cfd02ed46639d942501fc4963ea40771258faa01f915202d877e1db84960038f266968e9202282de52b8f0601d9ae101fc49621080b61df876e5228f06454949260880de125801206294963b5807e3ea949902dc0b660880be527915202d808a125982202f8e9204c9d7102dc012)) (q (ReplayFast.packedGroup 6 0x302928a1208bfe5c29706556970e3548a6e0fea27101cd71a532800a51680e2431a04201c970e2fb815501cc00a532971a51680e2431825e062a0422ef8cd601c8d5e009812a5c2a00e5c18cd203d8182427965e07c80463f1a1e5011d4ca5c6a00e5c18a46002945a334a19e126a0422ef80263818cd630a8d5e4c58d6e5a5808e5b089b6856839e6a19ffe34f950a0118212091807e0208e662cd418b002945a53281a65c6415700294ca5c6945a03890c6867825e126a0420578072357802635b99a25c1850e03d8fc65a58cbe07599ce67799da24a8b8e3fe96ee1038c0d04acd522b78b2647891ea47d920e2df8c8231b83b5038cd5e0c98cce04a9706668a00e4a2970e038970a00a8ade8b7818a3e883fe0168fee5bb412b0c98d4e0b9970a03a8fa2312921648791da4269066437812a00a8be603d91ae0a58f766e9412b5dd955a0fe842903acd4e009805a4068fee05a96ee24b8a9e556977608c802901cc00a516971a5328d5e3be8f025c399a259997065c280724318a062b3a1a23a24073532971a3578f025c399a25c18efa5998f065978f4e3d08f52002945a057a0421438bfe3f1802a5a58cbe07580f60c890fa67299d624c875e3a4400b5c694ca35780263399e024989046556802a2ef81ae5c281a203a970e668970600297de3b580724a881965a58f420554073532971a357926200a9e025568ce64118bbe06b970a03a970e668970600287523b581a2431812a53f80725a58fa22a596ed065d4ca06b970a5c68d5e780955a498802a33990462ef80ea5c399a25c1800a3b597de068802605792a25a589326f0a31a6f140eb0688f021008f6a449400b532971a357926200a81ae5c281a233990462ef9e02556931600981be5bb8daa3fb8ed2065805a3e88c4243192a203a969600296c2089a2620de90ed06fd4ca5c68d5e498802a06b970a0689e0255683fa25f81be3d08f3607890e623691e657f8ace24a90c64a89695078c1a2780955a0fe9316009a26211196c232081e2431815e00280e9078cace2a0844906fd4ca3f8971a780955a25f8d5e498802a06b970a0fe87965b081e21118c8640d81be4aa41e35328fe25c69e025568d5e1e596c2498802a06b970a0fe90e606fc8da57f892a0b641af532971a33990462ef8d5e498802a780955a803976e5c1970e3c0820207b9586423920646d90f6452944a5bb41a70c7832280a9695062c3263098d5268c91d24328fa28928fde0164177803a1162fba042891415724c9bbe6f0817607f414f312a02e455414345e8fca8c5a2f904aced65c1971653f8a063328ace35291ea47c8da24518c46203880a18c41130449b9d038d3c62f5970d034c33603485fe1889e2d02cc62203886ca02c855a1509a75038c62217b80421569a89034d6ca0cd404b3d68049024d7de004405f8038dda0048026073809202782ba27080be01b404b3d0833500fd4623dd80e100cc03209c861218798a100ecec23ab921100ad3c64d8802a0088ede3ba805e004803a4fd81164ea934e4f68cd200f93f2867a0421218bbe2fb936e4fb836e3c08a4602393b60b888864e3403f00a8022017934e00e93aa0c8801224c93f60098c3a0d680d24db84861a49a5a4ef8bee88193ee4ed8f02012803e8d69cbd034cd4e004803a00a80224ea8932017934e35a89364d08fa246a93bd00ed3f602d93f209d802a0088d6a01780124d3803a49691aa4ef892e2a7936e121887a44e93b6327823e050403b017934e02d8fa2034920a6b1803a4ef887a1a493b6898936d00ed3f231a801100ac05e004802a1f9803a3e88fc64fc936204a8d5e385934e31a93bd050d1ce119412b3f193f24d280d2487887a41992964ec402b017812a0098282043894a221934a4d7802a4ee412b01780124d893aa04a93f64d389320c88e164ef818a88189ea4eda20286788864f681420d6906e4e3412b35793f5017d6ea4fd403304a8271008c0220178032046c9ea279810900cc156046803201784863ad802200489e6053a3163db8e1e0059ba23dd8f426ce830e201867e0e69efa57d411b017803211f81a60044033017801200c8496069803204681573ad8312004411b3578eb6017849200491aa082804e04680b66e2411b00b805e12480260088012037a0b28d5a31638789ea046403301789e600c412b5ee86065e9403301780321278eb600880128c58e1e053815604a889e00741570049ba219f932e0f99a4657d412b004812a6e8414f27a805d006c6d6006411b5688f766e841137d2861e791403301789e6003801227a94de51d8032005956e24b88925c0801e5b9815903ec99a428405f0179c4e004805e014839a025c456537405f00480963ada3160148316044802204689ee8e380fa00c805200481c21b5805d03ee38e01480120c58d6e69688a235e807603e8c8e325961a2ee411b38a8e1e0538fee0168e1e2758119053c01207891c61c09ba2007812b3d0830d044c896044411b00489ee) (ReplayFast.packedGroup 6 0x1801a0258025026c01a5ab40930019abd023c13600940835de835501cc11e04a406700180668a4406f002800620c801a53784565ab4067001811218186126d3405b0248dda803806d014c0063ae404b00180f1010c006063403f001801500ec006589402b4068007014802a0028012278874a002802200e8b5a01080064028149001c00600f89e60a4403f00f828a09d800a008804a0278b5601696aa40280f5016c03e00280220128b5a2d58b3a0168276003835a4029002315405b00f800a00889e20a2802a229830a34f8d2609d808e02640070148006012c02a0a2819a00240070a28276001809e014804a2738009014c9e6002404b03580cd00fc02a04b800900ec10600ac02609a89e2002803a00f864605981f603a900a0088b3a2d686e62d5827644c802a029825100fc03e010c0be043403f279828600e80223588c2a4008eb6252821500ec052252810e02f89e618681660d7a19607d8dca31780820199ff600f402b0a089e606c40270048009006c01a52d802a012804686796ea0d680de006807600481ba110943d006d6ea004803a24c892601094c222ba33e00a802626489ee867801a01d80123f288a23e381c286482ad010c02a713403b016803a00aa19e00680120098d6e02880e245e8fca0108d5e22896ea6968fe605081163738f8e2cb8bee29f952e3c6807208480c623e876a1b282ae22b40a3009802a01280223568d8e2cf8dda867872d016c02a011804b05f804300aa19e00680063f28dce012403b00aa19e00989ee02f8042011921205981fa009803a00499325f18121011c0222d28d5a363404300aa19e00989ee351810a0088eb63768256887402b006807600480060098d6e12184920108c2a3558cd60168152411804637280a20088ffa045976e2cf829a31883420b5905609289ea042811e02c80d209b8029034c9324d887520989b3a1fa9b8d02cc9ea00980a20108046004801a001815237281160e6854604c9ba1028c0423358d56004802601d89ea0284047010849201d801208680465f740a3051921a351405b010801201d84926e2821a0cc82d65768d56001802681081520cf8191010c9ea010404b0098d5e0b74043124835a037801200980420128022803805a02f801e497952e6e885460ca80b9016c04a008a00e0108fa2124835a0378486006807600480260218b4a3f2952e3e3834e16580be88782ae19f80a203f874e01693a9028c75201685467dd90327d7405b0a38f723d39f75012c076004802635192125f78d5a0bd404305f84920d680de01d80120098022356a00e0108b3e2d2810a46a805a082822205c82ea12c93aa1d4826e09895a1010c0228038d5a0048026010834e02f8131010c02200491aa55d919e082401b0068eea008401b009a2c236e801201d804a5f78db601081763c6801a124a00e09e821a8668e3200980a227a8121028c0123dd8f423d697c651880d27f09cda7a59ae65728a7a02c88021da959d012c01a0098049010c01a0098e36010804b27a8d45010c076004802602897de051a04e2d083463dc8041006cdb601d80120128e3600697de2d48b42363401b0048026006404b36d8012009804a006cfb2009950e35180120068f423d6832d012cdba36d807600480265f78d5a05d8f1a38581ca0128041054cd560098e0605780ca408807e00840cf07480cd04ad5762419599047cd3e3498d32346890208440f70b5811e28c40eb2378209038cc2a88c40a70038359023c00e866408302088e6403900a0a08026054826a00489ce27989e204380be2278886316805251d97025b7879a1809e5e55b820e0718b6d020d00a4038e1609a40730208f42029404786689c1002d71a00994ca357800a51680723b4901a4088fa23fb96ee011802a038808e5c340e32948bfe556a04288590c619690e5011d4ca5c68d5e00980723b490223fb96ee0ff8f663d68f6a002945a01180e25c399a25c180f60a5909242588da475920e4559ba6431818a46b40e3011800a51694ca5c68d5e00980723b490223fb96ee0ff8fde4068fa23d98f5a3cd8f6a0389706803970a47482a64318fc65a540e333480f61909385011c00a51694ca097971a357802601c8ed2408901a3cd8186068970a803923e34597065c38a0233480f6060824e0114073002945a532971a009807206180e200a81a2067970a08e816a803901a345923e5c18a025c38cd203d81820938f02011d09e59790c607c8fc601140e301c8186002945a5c694ca357928a5c1808e5c38a522ff955a8108d824318c960c980e25c28bda5e487a24828ada31e40e33578bfe3608c963638026599923e087a05685881da0ac8a760d3408f002945a532971a357928a5c18cd2291808e4689776335955a431836e0fe8c2603a8fa2312920a6b1922240ba0e5023cb76002945a532971a357928a5c18cd25c285ea29b90c647fa19e062920e120a0725564073002945a5c694ca35780e2431a19e810818a01c802a))))) (q (q (ReplayFast.packedGroup 5 0x37f9915007c01a001801227a8049006c076000400700480160078996001801a5ac8031006c01e004803e2768161001c016007899600683ba000801201e800602788fa23f82ee008829a0bc401f005801a000800e004802a0088d6a22496e646a801e037806e01080aa51d83265374043005801a0ee802a00880260048d6a4dd80b234c80c605e91aa3e896e603780020258eea0118fee140805600382be0a781ce036851e29780e60da80c900ac01600680a2208802900cc9da014401b00d8011000c09227a8012006808e010809e0088d6a00180c6000801600d80ce4dd80ad006c002004801a00584ae5f7401b0088b3a2d680423ad81660008016006840e3ba96be46a812620880e1006c0ce000c09227689ea01084c60048d6e00684921218892019818605981025f7805a09496aa0998d5a80389c20178e9203796b255d80860bf8b3a3238c9600080721018fa203b803201883f64cf814e44d874e0229a9d019c092121801a224849227a8012027802204ca00e01f8f723a580ba0198b3e48e80de0078cf2022949d024c0d2867801a225887a35b8042004809235788a202f80b6323804e8d5804a02680c1024c0d202480a601084c6004899616f805607786ca265801a0c088a28cf8f3e03b40d30248042004801626585c201581b646180cf005801255b94de4fd803606788965b9815a51d403700d803d029c76a224889e015801a8b28015024c04200480920058d5e02940930048042024813a07980d209082ee03e817a29f80cd034c012010804a024c13a5ac80925f74043010802600840430108011033d67e4fd94de55b819e40f40cb51da0be53740333fe8d41001c00600c40c3001830502fc00604f40b7001823502cc0063a940af001827d02ac00649740a7001822d028c006412409f0018d45025c0067f6408f001908101fc0066e8407b0018109015c00627b40175c08006005801224980a9011c00635a80ca0118fba407404700180ca01f9abd009c006023800a01e802601496262d280460d280163d38f72015876e0a8877e0c6857a75685ee7414057001802601e800a0239626011809635a809e01596e646a94de55b93f60378fa239280ad027c00658980461f980a9023c006023807b002811a001800a0258d6a01e91aa2768205018c06205ba05501ec006009800a025809e01e8b3a35a96ea60380b6121808608680c21b99f8a21e8099027c00600289ea484409b3f98ffa0ad4097002809a) (ReplayFast.packedGroup 2 0x4800200680061db801e008802635a801646a8ede06a804e003802e02096b200f802a205842200c8c2a5e780de27783265f2806a50c4033006800600780021db80120088d6a00980c60ee803500ad6b200a80c65e6861e60a402b5e5861e609401f000801a001801200782ca0b4803a)) (ReplayFast.packedGroup 1 0xa00694de)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z154:=zu 3 0 [1,7,35] (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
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
  have Z249:=zu 5 0 [4,7,13] (by decide)
  have Z255:=zu 5 0 [4,13,21] (by decide)
  have Z256:=zu 5 0 [4,13,37] (by decide)
  have Z257:=zu 5 0 [4,21,37] (by decide)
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
  have Z277:=zu 5 1 [4,7,37] (by decide)
  have Z283:=zu 5 1 [4,21,37] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z286:=zu 5 1 [7,1,37] (by decide)
  have Z289:=zu 5 1 [7,21,37] (by decide)
  have Z292:=zu 5 1 [1,21,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z302:=zu 6 0 [7,4,14] (by decide)
  have Z305:=zu 6 0 [7,2,14] (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z326:=zl 6 0 [4,2,14,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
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
  have Z377:=zl 7 0 [6,5,15,23,39] (by decide)
  have Z378:=zl 7 0 [6,3,15,23,39] (by decide)
  have Z379:=zl 7 0 [5,3,15,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z381:=zu 7 1 [6,5,15] (by decide)
  have Z382:=zu 7 1 [6,5,23] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z384:=zu 7 1 [6,3,15] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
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
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z481:=zl 9 0 [8,11,13,1,41] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z594:=zu 11 1 [10,9,27] (by decide)
  have Z596:=zu 11 1 [10,15,3] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z602:=zu 11 1 [9,15,3] (by decide)
  have Z603:=zu 11 1 [9,15,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z607:=zu 11 1 [9,27,43] (by decide)
  have Z608:=zu 11 1 [15,3,27] (by decide)
  have Z609:=zu 11 1 [15,3,43] (by decide)
  have Z611:=zu 11 1 [3,27,43] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z676:=zu 13 0 [12,9,5] (by decide)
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
  have Z752:=zu 14 1 [15,12,6] (by decide)
  have Z755:=zu 14 1 [15,10,6] (by decide)
  have Z758:=zu 14 1 [15,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z809:=zu 15 1 [14,11,31] (by decide)
  have Z810:=zu 15 1 [14,11,47] (by decide)
  have Z811:=zu 15 1 [14,7,31] (by decide)
  have Z812:=zu 15 1 [14,7,47] (by decide)
  have Z813:=zu 15 1 [14,31,47] (by decide)
  have Z820:=zu 15 1 [11,7,31] (by decide)
  have Z821:=zu 15 1 [11,7,47] (by decide)
  have Z822:=zu 15 1 [11,31,47] (by decide)
  have Z823:=zu 15 1 [7,31,47] (by decide)
  have Z824:=zl 15 1 [14,13,11,7,31] (by decide)
  have Z825:=zl 15 1 [14,13,11,7,47] (by decide)
  have Z826:=zl 15 1 [14,13,11,31,47] (by decide)
  have Z827:=zl 15 1 [14,13,7,31,47] (by decide)
  have Z828:=zl 15 1 [14,11,7,31,47] (by decide)
  have Z829:=zl 15 1 [13,11,7,31,47] (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z895:=zu 17 0 [19,21,1] (by decide)
  have Z896:=zu 17 0 [19,21,49] (by decide)
  have Z898:=zu 17 0 [19,25,49] (by decide)
  have Z899:=zu 17 0 [19,1,49] (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z981:=zu 18 1 [22,2,50] (by decide)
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
  have Z1020:=zu 19 1 [18,23,27] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1023:=zu 19 1 [18,27,3] (by decide)
  have Z1024:=zu 19 1 [18,27,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1032:=zu 19 1 [23,27,3] (by decide)
  have Z1033:=zu 19 1 [23,27,51] (by decide)
  have Z1034:=zu 19 1 [23,3,51] (by decide)
  have Z1035:=zu 19 1 [27,3,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1071:=zu 20 1 [21,22,4] (by decide)
  have Z1072:=zu 20 1 [21,22,52] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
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
  have Z1119:=zl 21 0 [20,23,29,5,53] (by decide)
  have Z1121:=zl 21 0 [23,17,29,5,53] (by decide)
  have Z1123:=zu 21 1 [20,23,29] (by decide)
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1129:=zu 21 1 [20,29,5] (by decide)
  have Z1130:=zu 21 1 [20,29,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1135:=zu 21 1 [23,29,5] (by decide)
  have Z1136:=zu 21 1 [23,29,53] (by decide)
  have Z1137:=zu 21 1 [23,5,53] (by decide)
  have Z1141:=zu 21 1 [29,5,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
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
  have Z1168:=zu 22 0 [30,6,54] (by decide)
  have Z1172:=zl 22 0 [23,20,30,6,54] (by decide)
  have Z1175:=zu 22 1 [23,20,18] (by decide)
  have Z1176:=zu 22 1 [23,20,30] (by decide)
  have Z1177:=zu 22 1 [23,20,6] (by decide)
  have Z1178:=zu 22 1 [23,20,54] (by decide)
  have Z1179:=zu 22 1 [23,18,30] (by decide)
  have Z1180:=zu 22 1 [23,18,6] (by decide)
  have Z1181:=zu 22 1 [23,18,54] (by decide)
  have Z1182:=zu 22 1 [23,30,6] (by decide)
  have Z1183:=zu 22 1 [23,30,54] (by decide)
  have Z1184:=zu 22 1 [23,6,54] (by decide)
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
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1202:=zu 23 0 [22,21,19] (by decide)
  have Z1205:=zu 23 0 [22,21,55] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1208:=zu 23 0 [22,19,55] (by decide)
  have Z1211:=zu 23 0 [22,7,55] (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1214:=zu 23 0 [21,19,55] (by decide)
  have Z1217:=zu 23 0 [21,7,55] (by decide)
  have Z1220:=zu 23 0 [19,7,55] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1228:=zu 23 1 [22,21,19] (by decide)
  have Z1229:=zu 23 1 [22,21,31] (by decide)
  have Z1230:=zu 23 1 [22,21,7] (by decide)
  have Z1232:=zu 23 1 [22,19,31] (by decide)
  have Z1235:=zu 23 1 [22,31,7] (by decide)
  have Z1238:=zu 23 1 [21,19,31] (by decide)
  have Z1239:=zu 23 1 [21,19,7] (by decide)
  have Z1241:=zu 23 1 [21,31,7] (by decide)
  have Z1244:=zu 23 1 [19,31,7] (by decide)
  have Z1249:=zl 23 1 [22,21,19,31,55] (by decide)
  have Z1250:=zl 23 1 [22,21,19,7,55] (by decide)
  have Z1251:=zl 23 1 [22,21,31,7,55] (by decide)
  have Z1252:=zl 23 1 [22,19,31,7,55] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1260:=zu 24 0 [25,28,8] (by decide)
  have Z1266:=zu 24 0 [26,28,8] (by decide)
  have Z1267:=zu 24 0 [26,28,56] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1299:=zu 24 1 [28,8,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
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
  have Z1328:=zl 25 0 [24,27,29,17,9] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1334:=zu 25 1 [24,27,29] (by decide)
  have Z1336:=zu 25 1 [24,27,9] (by decide)
  have Z1337:=zu 25 1 [24,27,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1345:=zu 25 1 [27,29,9] (by decide)
  have Z1346:=zu 25 1 [27,29,57] (by decide)
  have Z1349:=zu 25 1 [27,9,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1389:=zu 26 1 [27,24,10] (by decide)
  have Z1390:=zu 26 1 [27,24,58] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1392:=zu 26 1 [27,30,10] (by decide)
  have Z1393:=zu 26 1 [27,30,58] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1440:=zu 27 1 [26,25,31] (by decide)
  have Z1441:=zu 27 1 [26,25,19] (by decide)
  have Z1442:=zu 27 1 [26,25,11] (by decide)
  have Z1444:=zu 27 1 [26,31,19] (by decide)
  have Z1445:=zu 27 1 [26,31,11] (by decide)
  have Z1447:=zu 27 1 [26,19,11] (by decide)
  have Z1450:=zu 27 1 [25,31,19] (by decide)
  have Z1451:=zu 27 1 [25,31,11] (by decide)
  have Z1453:=zu 27 1 [25,19,11] (by decide)
  have Z1456:=zu 27 1 [31,19,11] (by decide)
  have Z1460:=zl 27 1 [26,25,31,19,11] (by decide)
  have Z1461:=zl 27 1 [26,25,31,19,59] (by decide)
  have Z1462:=zl 27 1 [26,25,31,11,59] (by decide)
  have Z1463:=zl 27 1 [26,25,19,11,59] (by decide)
  have Z1464:=zl 27 1 [26,31,19,11,59] (by decide)
  have Z1465:=zl 27 1 [25,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1498:=zu 28 1 [29,24,12] (by decide)
  have Z1499:=zu 28 1 [29,24,60] (by decide)
  have Z1500:=zu 28 1 [29,20,12] (by decide)
  have Z1501:=zu 28 1 [29,20,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1504:=zu 28 1 [30,24,12] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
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
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1544:=zl 29 0 [28,25,21,13,61] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
  have Z1547:=zu 29 1 [28,31,21] (by decide)
  have Z1549:=zu 29 1 [28,31,61] (by decide)
  have Z1550:=zu 29 1 [28,25,21] (by decide)
  have Z1552:=zu 29 1 [28,25,61] (by decide)
  have Z1554:=zu 29 1 [28,21,61] (by decide)
  have Z1556:=zu 29 1 [31,25,21] (by decide)
  have Z1558:=zu 29 1 [31,25,61] (by decide)
  have Z1560:=zu 29 1 [31,21,61] (by decide)
  have Z1563:=zu 29 1 [25,21,61] (by decide)
  have Z1566:=zl 29 1 [28,31,25,21,13] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1587:=zu 30 0 [28,22,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1600:=zu 30 1 [31,28,22] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1609:=zu 30 1 [28,26,22] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1612:=zu 30 1 [28,22,14] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1652:=zu 31 1 [30,29,27] (by decide)
  have Z1653:=zu 31 1 [30,29,23] (by decide)
  have Z1656:=zu 31 1 [30,27,23] (by decide)
  have Z1657:=zu 31 1 [30,27,15] (by decide)
  have Z1659:=zu 31 1 [30,23,15] (by decide)
  have Z1662:=zu 31 1 [29,27,23] (by decide)
  have Z1663:=zu 31 1 [29,27,15] (by decide)
  have Z1668:=zu 31 1 [27,23,15] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1746:=zu 33 0 [35,41,1] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1777:=zu 33 1 [41,49,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1844:=zu 35 0 [34,39,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1878:=zu 35 1 [33,43,3] (by decide)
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
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1944:=zu 37 0 [36,39,33] (by decide)
  have Z1949:=zu 37 0 [36,33,53] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1983:=zu 37 1 [39,45,53] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1987:=zu 37 1 [33,45,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2035:=zu 38 1 [36,34,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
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
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2196:=zu 41 1 [43,33,9] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
  have Z2199:=zu 41 1 [45,33,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2294:=zl 43 1 [41,47,35,59,11] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2472:=zu 47 1 [45,43,39] (by decide)
  have Z2479:=zu 47 1 [43,39,15] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2574:=zl 49 1 [51,53,57,33,17] (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2664:=zu 51 1 [50,35,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2768:=zu 53 1 [52,61,37] (by decide)
  have Z2769:=zu 53 1 [52,61,21] (by decide)
  have Z2770:=zu 53 1 [52,37,21] (by decide)
  have Z2777:=zu 53 1 [49,61,37] (by decide)
  have Z2778:=zu 53 1 [49,61,21] (by decide)
  have Z2780:=zu 53 1 [61,37,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2789:=zu 54 0 [55,52,62] (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2796:=zu 54 0 [55,62,22] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2829:=zu 54 1 [52,38,22] (by decide)
  have Z2832:=zu 54 1 [50,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2842:=zu 55 0 [54,53,63] (by decide)
  have Z2843:=zu 55 0 [54,53,39] (by decide)
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  have Z2845:=zu 55 0 [54,51,63] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2848:=zu 55 0 [54,63,39] (by decide)
  have Z2849:=zu 55 0 [54,63,23] (by decide)
  have Z2850:=zu 55 0 [54,39,23] (by decide)
  have Z2851:=zu 55 0 [53,51,63] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2853:=zu 55 0 [53,51,23] (by decide)
  have Z2854:=zu 55 0 [53,63,39] (by decide)
  have Z2855:=zu 55 0 [53,63,23] (by decide)
  have Z2856:=zu 55 0 [53,39,23] (by decide)
  have Z2857:=zu 55 0 [51,63,39] (by decide)
  have Z2858:=zu 55 0 [51,63,23] (by decide)
  have Z2859:=zu 55 0 [51,39,23] (by decide)
  have Z2860:=zu 55 0 [63,39,23] (by decide)
  have Z2863:=zl 55 0 [54,53,51,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2956:=zu 57 0 [56,41,25] (by decide)
  have Z2966:=zu 57 0 [49,41,25] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2978:=zu 57 1 [56,61,41] (by decide)
  have Z2979:=zu 57 1 [56,61,25] (by decide)
  have Z2989:=zu 57 1 [61,49,41] (by decide)
  have Z2990:=zu 57 1 [61,49,25] (by decide)
  have Z2991:=zu 57 1 [61,41,25] (by decide)
  intro h16 h56 h63 h64 h78 h82 h92 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u28 := (R u92 (m.sepC 27 (by decide)) 92)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u47 := (R u63 (R u45 (R u43 (zu 46 0 [44,42,62] (by decide)) 43) 45) 63)
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u62 := (R u126 (m.sepC 61 (by decide)) 126)
  have u128 := (R u64 (m.sepC 63 (by decide)) 64)
  have u60 := (R u64 (R u63 (R u56 (zu 63 0 [62,59,55] (by decide)) 56) 63) 64)
  have u48 := (R u64 (R u63 (R u56 (zu 63 0 [62,55,47] (by decide)) 56) 63) 64)
  have u32 := (R u64 (R u63 (R u56 (zu 63 0 [62,55,31] (by decide)) 56) 63) 64)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s31536 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(R u126 (zu 61 1 [60,53,29] (by decide)) 126),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨bk45.1.1.1.2.2.1,(R (zp true [11,13,25] [] 0 0 (by decide)) u78 78),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1324,(zp false [6,29] [46] 0 1 (by decide)),Z1324,Z1324⟩,⟨Z2086,(R (zp false [6,17,23] [] 0 0 (by decide)) u82 82),Z2086,Z2086⟩⟩,⟨⟨Z162,(zb 17 2 (by decide)),Z162,Z162⟩,⟨Z959,(R (R (zp true [14,19,59] [] 0 0 (by decide)) u60 60) u124 124),Z959,Z959⟩,⟨Z1509,(zp false [20,23] [46] 0 1 (by decide)),Z1509,Z1509⟩,⟨bk45.1.2.1.2.1,(R (R (zp false [15,17,53] [] 0 0 (by decide)) u16 16) u82 82),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩⟩,⟨⟨Z309,(zb 38 3 (by decide)),Z309,Z309⟩,⟨Z1105,(zp true [21,22,28] [] 0 0 (by decide)),Z1105,Z1105⟩,⟨Z1731,(zp false [3,6,54] [] 0 0 (by decide)),Z1731,Z1731⟩,⟨bk49.1.2.1.2.1,(R (zp false [17,18,30] [] 0 0 (by decide)) u82 82),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(R (zp true [26,47] [16] 1 0 (by decide)) u48 48),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1189,(R (R (R (zp true [28,47,59] [] 0 0 (by decide)) u48 48) u60 60) u124 124),Z1189,Z1189⟩,⟨Z1944,(zp false [5,9,30] [] 0 0 (by decide)),Z1944,Z1944⟩,⟨(R u63 (R u56 Z2795 56) 63),(zp false [20,23,57] [] 0 0 (by decide)),(R u63 (R u56 Z2795 56) 63),(R u63 (R u56 Z2795 56) 63)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.1.2.2,(zb 0 1 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨(R (R Z746 u16 16) u47 47),(R (zp true [11,26,47] [] 0 0 (by decide)) u48 48),(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨(R Z1382 u28 28),(zp false [9,53] [46] 0 1 (by decide)),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2176,(R (zp false [9,15,23] [] 0 0 (by decide)) u16 16),Z2176,Z2176⟩⟩,⟨⟨Z192,(zb 21 4 (by decide)),Z192,Z192⟩,⟨Z993,(R (zp true [14,28,31] [] 0 0 (by decide)) u32 32),Z993,Z993⟩,⟨(R (R Z1545 u32 32) u62 62),(zp false [23,24] [46] 0 1 (by decide)),(R (R Z1545 u32 32) u62 62),(R (R Z1545 u32 32) u62 62)⟩,⟨(R u109 Z2328 109),(R (zp false [15,20,29] [] 0 0 (by decide)) u16 16),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z346,(zb 44 3 (by decide)),Z346,Z346⟩,⟨Z1129,(zp true [22,26,28] [] 0 0 (by decide)),Z1129,Z1129⟩,⟨Z1784,(R (zp false [3,15,57] [] 0 0 (by decide)) u16 16),Z1784,Z1784⟩,⟨bk49.2.1.1.2.2.2,(R (zp false [17,23,33] [] 0 0 (by decide)) u82 82),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨Z485,(zp true [7,11,38] [] 0 0 (by decide)),Z485,Z485⟩,⟨(R u56 Z1208 56),(R (R (zp true [37,41,59] [] 0 0 (by decide)) u60 60) u124 124),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z1982,(R (zp false [5,17,29] [] 0 0 (by decide)) u82 82),Z1982,Z1982⟩,⟨(R u64 (R u56 Z2845 56) 64),(zp false [23,24,53] [] 0 0 (by decide)),(R u64 (R u56 Z2845 56) 64),(R u64 (R u56 Z2845 56) 64)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 6 0 (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨Z812,(R (R (zp true [13,14,31] [] 0 0 (by decide)) u32 32) u78 78),Z812,Z812⟩,⟨(R u92 Z1442 92),(R (zp false [15,53] [46] 0 1 (by decide)) u16 16),(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨bk43.1.2.1.2.2.1,(R (zp false [9,17,57] [] 0 0 (by decide)) u82 82),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩⟩,⟨⟨Z244,(zb 26 4 (by decide)),Z244,Z244⟩,⟨Z1034,(zp true [19,22,35] [] 0 0 (by decide)),Z1034,Z1034⟩,⟨Z1589,(zp false [29,33] [46] 0 1 (by decide)),Z1589,Z1589⟩,⟨(R Z2482 u128 128),(R (zp false [15,24,29] [] 0 0 (by decide)) u16 16),(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨Z369,(zb 57 0 (by decide)),Z369,Z369⟩,⟨Z1152,(R (R (zp true [25,26,59] [] 0 0 (by decide)) u60 60) u124 124),Z1152,Z1152⟩,⟨Z1858,(zp false [3,20,30] [] 0 0 (by decide)),Z1858,Z1858⟩,⟨(R (R Z2675 u120 120) u124 124),(R (zp false [17,30,53] [] 0 0 (by decide)) u82 82),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(zp true [7,19,38] [] 0 0 (by decide)),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨(R Z1249 u120 120),(zp false [3,39] [46] 0 1 (by decide)),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R Z2018 u47 47),(zp false [5,20,53] [] 0 0 (by decide)),(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨(R u56 Z2863 56),(zp false [24,29,53] [] 0 0 (by decide)),(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 11 4 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨(R u113 bk65.1.2.2.2.2.1 113),(R (R (R (zp true [13,28,59] [] 0 0 (by decide)) u60 60) u78 78) u124 124),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1468,(R (zp false [17,51] [46] 0 1 (by decide)) u82 82),Z1468,Z1468⟩,⟨(R u107 Z2241 107),(zp false [9,29,57] [] 0 0 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩⟩,⟨⟨Z277,(zb 33 3 (by decide)),Z277,Z277⟩,⟨Z1083,(R (zp true [19,28,47] [] 0 0 (by decide)) u48 48),Z1083,Z1083⟩,⟨(R Z1622 u127 127),(zp false [3,5,9] [] 0 0 (by decide)),(R Z1622 u127 127),(R Z1622 u127 127)⟩,⟨bk113.1.1.1.1.2.2,(R (zp false [15,30,54] [] 0 0 (by decide)) u16 16),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩⟩,⟨⟨Z391,(zp true [11,28] [16] 1 0 (by decide)),Z391,Z391⟩,⟨Z1168,(R (R (R (zp true [26,31,59] [] 0 0 (by decide)) u32 32) u60 60) u124 124),Z1168,Z1168⟩,⟨Z1884,(zp false [3,30,51] [] 0 0 (by decide)),Z1884,Z1884⟩,⟨bk113.2.2.1.2.2.1,(zp false [18,29,30] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R (zp true [7,31,37] [] 0 0 (by decide)) u32 32),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1287,(zp false [5,29] [40] 1 0 (by decide)),Z1287,Z1287⟩,⟨Z2050,(zp false [5,29,53] [] 0 0 (by decide)),Z2050,Z2050⟩,⟨(R u126 Z2990 126),(zp false [33,53,54] [] 0 0 (by decide)),(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.1,(R u126 (zu 61 1 [53,45,29] (by decide)) 126),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨bk109.1.1.1.2.2.2,(R (zp true [11,14,47] [] 0 0 (by decide)) u48 48),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨(R Z1328 u28 28),(zp false [6,53] [46] 0 1 (by decide)),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R Z2096 u120 120),(zp false [6,20,29] [] 0 0 (by decide)),(R Z2096 u120 120),(R Z2096 u120 120)⟩⟩,⟨⟨Z174,(zb 18 0 (by decide)),Z174,Z174⟩,⟨Z969,(zp true [14,21,28] [] 0 0 (by decide)),Z969,Z969⟩,⟨Z1515,(zp false [20,30] [40] 1 0 (by decide)),Z1515,Z1515⟩,⟨bk109.1.2.2.2.1,(R (zp false [15,18,23] [] 0 0 (by decide)) u16 16),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩⟩,⟨⟨Z326,(zb 41 2 (by decide)),Z326,Z326⟩,⟨Z1109,(R (R (zp true [21,25,59] [] 0 0 (by decide)) u60 60) u124 124),Z1109,Z1109⟩,⟨Z1755,(zp false [3,9,51] [] 0 0 (by decide)),Z1755,Z1755⟩,⟨bk49.1.2.2.2.2.2,(R (zp false [17,20,23] [] 0 0 (by decide)) u82 82),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(R (R (R (zp true [31,59] [16] 0 0 (by decide)) u32 32) u60 60) u124 124),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨Z1193,(R (R (zp true [31,41,47] [] 0 0 (by decide)) u32 32) u48 48),Z1193,Z1193⟩,⟨Z1959,(R (zp false [5,15,20] [] 0 0 (by decide)) u16 16),Z1959,Z1959⟩,⟨Z2829,(zp false [20,29,30] [] 0 0 (by decide)),Z2829,Z2829⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(zb 0 3 (by decide)),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨(R Z750 u47 47),(R (zp true [11,28,47] [] 0 0 (by decide)) u48 48),(R Z750 u47 47),(R Z750 u47 47)⟩,⟨(R u92 Z1388 92),(R (zp false [15,18] [46] 0 1 (by decide)) u16 16),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨Z2197,(R (zp false [9,15,39] [] 0 0 (by decide)) u16 16),Z2197,Z2197⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zb 23 1 (by decide)),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨Z1001,(R (zp true [14,31,41] [] 0 0 (by decide)) u32 32),Z1001,Z1001⟩,⟨(R u126 Z1552 126),(zp false [23,30] [46] 0 1 (by decide)),(R u126 Z1552 126),(R u126 Z1552 126)⟩,⟨bk45.2.1.2.1.1,(R (zp false [15,20,51] [] 0 0 (by decide)) u16 16),bk45.2.1.2.1.1,bk45.2.1.2.1.1⟩⟩,⟨⟨Z350,(m.conC 10 (by decide)),Z350,Z350⟩,⟨Z1136,(R (zp true [22,28,31] [] 0 0 (by decide)) u32 32),Z1136,Z1136⟩,⟨bk107.1.1.2.2.1.1,(R (zp false [3,17,29] [] 0 0 (by decide)) u82 82),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk113.2.1.2.2.1,(R (zp false [17,23,54] [] 0 0 (by decide)) u82 82),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨(R Z506 u78 78),(R (zp true [7,13,19] [] 0 0 (by decide)) u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u56 Z1217 56),(R (R (R (zp true [41,47,59] [] 0 0 (by decide)) u48 48) u60 60) u124 124),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z1987,(R (zp false [5,17,51] [] 0 0 (by decide)) u82 82),Z1987,Z1987⟩,⟨(R u64 (R u56 Z2849 56) 64),(zp false [23,29,53] [] 0 0 (by decide)),(R u64 (R u56 Z2849 56) 64),(R u64 (R u56 Z2849 56) 64)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zb 7 1 (by decide)),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨Z822,(R (zp true [13,19,35] [] 0 0 (by decide)) u78 78),Z822,Z822⟩,⟨(R u92 Z1450 92),(R (zp false [15,57] [46] 0 1 (by decide)) u16 16),(R u92 Z1450 92),(R u92 Z1450 92)⟩,⟨bk107.1.2.2.2.2.2,(zp false [9,20,53] [] 0 0 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩⟩,⟨⟨Z256,(zb 28 2 (by decide)),Z256,Z256⟩,⟨Z1044,(R (R (zp true [19,22,59] [] 0 0 (by decide)) u60 60) u124 124),Z1044,Z1044⟩,⟨Z1599,(zp false [29,54] [40] 1 0 (by decide)),Z1599,Z1599⟩,⟨(R Z2486 u128 128),(R (zp false [15,24,53] [] 0 0 (by decide)) u16 16),(R Z2486 u128 128),(R Z2486 u128 128)⟩⟩,⟨⟨(R Z378 u16 16),(m.conC 8 (by decide)),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1156,(R (R (zp true [25,31,47] [] 0 0 (by decide)) u32 32) u48 48),Z1156,Z1156⟩,⟨Z1866,(zp false [3,23,29] [] 0 0 (by decide)),Z1866,Z1866⟩,⟨(R (R Z2679 u120 120) u124 124),(R (zp false [17,51,54] [] 0 0 (by decide)) u82 82),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨bk107.1.1.2.1.1,(R (zp true [7,21,31] [] 0 0 (by decide)) u32 32),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨(R Z1253 u120 120),(zp false [5,6] [46] 0 1 (by decide)),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z2026,(zp false [5,23,29] [] 0 0 (by decide)),Z2026,Z2026⟩,⟨bk113.2.2.2.2.2.1,(zp false [29,30,51] [] 0 0 (by decide)),bk113.2.2.2.2.2.1,bk113.2.2.2.2.2.1⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 13 2 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨Z895,(R (R (R (zp true [13,37,59] [] 0 0 (by decide)) u60 60) u78 78) u124 124),Z895,Z895⟩,⟨Z1490,(R (zp false [17,57] [46] 0 1 (by decide)) u82 82),Z1490,Z1490⟩,⟨bk43.2.1.1.2.2.1,(zp false [9,39,51] [] 0 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩⟩,⟨⟨Z289,(zb 35 1 (by decide)),Z289,Z289⟩,⟨Z1093,(R (R (R (zp true [19,31,59] [] 0 0 (by decide)) u32 32) u60 60) u124 124),Z1093,Z1093⟩,⟨Z1653,(zp false [3,5,39] [] 0 0 (by decide)),Z1653,Z1653⟩,⟨bk113.1.1.2.1.2.1,(R (zp false [15,33,57] [] 0 0 (by decide)) u16 16),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩⟩,⟨⟨Z395,(R (zp true [13,28] [16] 1 0 (by decide)) u78 78),Z395,Z395⟩,⟨Z1177,(R (zp true [26,38,47] [] 0 0 (by decide)) u48 48),Z1177,Z1177⟩,⟨Z1888,(zp false [3,39,53] [] 0 0 (by decide)),Z1888,Z1888⟩,⟨Z2734,(zp false [18,29,54] [] 0 0 (by decide)),Z2734,Z2734⟩⟩,⟨⟨(R u92 Z599 92),(zp true [7,35,41] [] 0 0 (by decide)),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨Z1301,(zp false [5,33] [46] 0 1 (by decide)),Z1301,Z1301⟩,⟨Z2056,(zp false [5,53,54] [] 0 0 (by decide)),Z2056,Z2056⟩,bk107.2.2.1.2.2.2⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.1.1,(R (R u126 (zl 61 1 [60,63,53,45,29] (by decide)) 126) u128 128),bk1.1.2.1.1.1,bk1.1.2.1.1.1⟩,⟨Z688,(R (zp true [11,19,47] [] 0 0 (by decide)) u48 48),Z688,Z688⟩,⟨(R u92 Z1337 92),(R (zp false [9,15] [46] 0 1 (by decide)) u16 16),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨(R Z2101 u120 120),(zp false [6,29,39] [] 0 0 (by decide)),(R Z2101 u120 120),(R Z2101 u120 120)⟩⟩,⟨⟨Z184,(zb 18 5 (by decide)),Z184,Z184⟩,⟨Z983,(R (zp true [14,22,31] [] 0 0 (by decide)) u32 32),Z983,Z983⟩,⟨Z1519,(zp false [20,39] [46] 0 1 (by decide)),Z1519,Z1519⟩,⟨bk109.2.1.1.2.2.2,(R (zp false [15,18,33] [] 0 0 (by decide)) u16 16),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩⟩,⟨⟨Z332,(zb 42 0 (by decide)),Z332,Z332⟩,⟨Z1113,(R (R (zp true [21,35,59] [] 0 0 (by decide)) u60 60) u124 124),Z1113,Z1113⟩,⟨Z1772,(R (zp false [3,15,23] [] 0 0 (by decide)) u16 16),Z1772,Z1772⟩,⟨bk113.1.2.2.1.2.1,(R (zp false [17,20,39] [] 0 0 (by decide)) u82 82),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩⟩,⟨⟨Z471,(R (R (zp true [35,59] [32] 0 1 (by decide)) u60 60) u124 124),Z471,Z471⟩,⟨Z1197,(R (zp true [35,37,47] [] 0 0 (by decide)) u48 48),Z1197,Z1197⟩,⟨Z1966,(R (zp false [5,15,39] [] 0 0 (by decide)) u16 16),Z1966,Z1966⟩,⟨(R Z2836 u120 120),(zp false [20,29,54] [] 0 0 (by decide)),(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(m.conC 5 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z772,(zp true [11,35,41] [] 0 0 (by decide)),Z772,Z772⟩,⟨(R u92 Z1392 92),(R (zp false [15,23] [46] 0 1 (by decide)) u16 16),(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨Z2203,(R (zp false [9,15,57] [] 0 0 (by decide)) u16 16),Z2203,Z2203⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(zb 24 2 (by decide)),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨(R u92 Z1020 92),(R (R (zp true [14,37,59] [] 0 0 (by decide)) u60 60) u124 124),(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨(R u126 Z1560 126),(zp false [23,53] [46] 0 1 (by decide)),(R u126 Z1560 126),(R u126 Z1560 126)⟩,⟨bk109.2.1.2.2.1,(R (zp false [15,23,24] [] 0 0 (by decide)) u16 16),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩⟩,⟨⟨Z354,(zb 48 4 (by decide)),Z354,Z354⟩,⟨(R Z1143 u82 82),(R (R (zp true [22,35,59] [] 0 0 (by decide)) u60 60) u124 124),(R Z1143 u82 82),(R Z1143 u82 82)⟩,⟨Z1833,(R (zp false [3,17,54] [] 0 0 (by decide)) u82 82),Z1833,Z1833⟩,⟨bk113.2.1.1.2.1,(R (zp false [17,24,57] [] 0 0 (by decide)) u82 82),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨(R Z510 u78 78),(R (R (R (zp true [7,13,59] [] 0 0 (by decide)) u60 60) u78 78) u124 124),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1229,(R (zp false [3,17] [46] 0 1 (by decide)) u82 82),Z1229,Z1229⟩,⟨Z1991,(zp false [5,18,23] [] 0 0 (by decide)),Z1991,Z1991⟩,⟨(R u56 Z2853 56),(zp false [23,30,53] [] 0 0 (by decide)),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 9 0 (by decide)),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨(R Z826 u78 78),(R (zp true [13,21,41] [] 0 0 (by decide)) u78 78),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u92 Z1460 92),(R (zp false [17,23] [40] 1 0 (by decide)) u82 82),(R u92 Z1460 92),(R u92 Z1460 92)⟩,⟨bk107.1.2.2.1.2.1,(zp false [9,23,51] [] 0 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩⟩,⟨⟨Z262,(zb 29 0 (by decide)),Z262,Z262⟩,⟨Z1067,(R (zp true [19,25,47] [] 0 0 (by decide)) u48 48),Z1067,Z1067⟩,⟨Z1604,(zp false [30,53] [46] 0 1 (by decide)),Z1604,Z1604⟩,⟨bk49.1.1.1.1.2.1,(R (zp false [15,29,39] [] 0 0 (by decide)) u16 16),bk49.1.1.1.1.2.1,bk49.1.1.1.1.2.1⟩⟩,⟨⟨Z382,(zb 62 0 (by decide)),Z382,Z382⟩,⟨Z1160,(R (R (zp true [25,37,59] [] 0 0 (by decide)) u60 60) u124 124),Z1160,Z1160⟩,⟨Z1876,(zp false [3,23,53] [] 0 0 (by decide)),Z1876,Z1876⟩,⟨bk49.2.1.2.2.2.2,(zp false [18,20,29] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(R (R (zp true [7,22,59] [] 0 0 (by decide)) u60 60) u124 124),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1266,(R (zp false [5,15] [46] 0 1 (by decide)) u16 16),Z1266,Z1266⟩,⟨Z2038,(zp false [5,23,51] [] 0 0 (by decide)),Z2038,Z2038⟩,⟨Z2946,(zp false [29,33,53] [] 0 0 (by decide)),Z2946,Z2946⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 14 0 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z904,(zp true [14,19,22] [] 0 0 (by decide)),Z904,Z904⟩,⟨Z1498,(zp false [18,29] [46] 0 1 (by decide)),Z1498,Z1498⟩,⟨bk107.2.1.2.2.2.1,(R (R (zp false [15,17,20] [] 0 0 (by decide)) u16 16) u82 82),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩⟩,⟨⟨Z296,(zb 37 0 (by decide)),Z296,Z296⟩,⟨Z1097,(R (zp true [19,37,47] [] 0 0 (by decide)) u48 48),Z1097,Z1097⟩,⟨(R u92 Z1662 92),(R (zp false [3,6,15] [] 0 0 (by decide)) u16 16),(R u92 Z1662 92),(R u92 Z1662 92)⟩,⟨bk113.1.1.2.2.2.1,(R (zp false [15,51,53] [] 0 0 (by decide)) u16 16),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩⟩,⟨⟨Z399,(R (R (zp true [14,59] [32] 0 1 (by decide)) u60 60) u124 124),Z399,Z399⟩,⟨Z1181,(R (zp true [28,31,35] [] 0 0 (by decide)) u32 32),Z1181,Z1181⟩,⟨bk109.1.1.2.1.1,(zp false [3,51,54] [] 0 0 (by decide)),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨(R u126 Z2769 126),(zp false [18,51,53] [] 0 0 (by decide)),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨(R u92 Z607 92),(R (zp true [7,37,47] [] 0 0 (by decide)) u48 48),(R u92 Z607 92),(R u92 Z607 92)⟩,⟨Z1306,(zp false [5,57] [46] 0 1 (by decide)),Z1306,Z1306⟩,⟨(R u56 Z2065 56),(R (zp false [6,15,20] [] 0 0 (by decide)) u16 16),(R u56 Z2065 56),(R u56 Z2065 56)⟩,(R u63 bk45.2.2.2.2.1.2 63)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(R u64 (R u63 (zu 62 0 [63,54,30] (by decide)) 63) 64),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨(R Z695 u16 16),(R (zp true [11,22,47] [] 0 0 (by decide)) u48 48),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u92 Z1349 92),(zp false [9,20] [40] 1 0 (by decide)),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [6,39,54] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩⟩,⟨⟨Z188,(zb 20 3 (by decide)),Z188,Z188⟩,⟨Z988,(R (zp true [14,26,31] [] 0 0 (by decide)) u32 32),Z988,Z988⟩,⟨Z1536,(zp false [20,53] [46] 0 1 (by decide)),Z1536,Z1536⟩,⟨bk109.1.2.1.2.2.1,(R (zp false [15,18,54] [] 0 0 (by decide)) u16 16),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩⟩,⟨⟨Z340,(zb 42 4 (by decide)),Z340,Z340⟩,⟨Z1121,(R (R (R (zp true [21,47,59] [] 0 0 (by decide)) u48 48) u60 60) u124 124),Z1121,Z1121⟩,⟨Z1779,(R (zp false [3,15,39] [] 0 0 (by decide)) u16 16),Z1779,Z1779⟩,⟨bk113.2.1.1.1.1,(R (zp false [17,20,57] [] 0 0 (by decide)) u82 82),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨Z480,(R (R (R (zp true [47,59] [16] 1 0 (by decide)) u48 48) u60 60) u124 124),Z480,Z480⟩,⟨Z1201,(R (R (zp true [35,41,59] [] 0 0 (by decide)) u60 60) u124 124),Z1201,Z1201⟩,⟨Z1975,(R (zp false [5,15,57] [] 0 0 (by decide)) u16 16),Z1975,Z1975⟩,⟨(R u56 Z2841 56),(zp false [20,53,54] [] 0 0 (by decide)),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 5 0 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z776,(R (R (zp true [11,41,59] [] 0 0 (by decide)) u60 60) u124 124),Z776,Z776⟩,⟨Z1397,(R (zp false [15,30] [46] 0 1 (by decide)) u16 16),Z1397,Z1397⟩,⟨bk43.2.1.1.1.1,(R (zp false [9,17,29] [] 0 0 (by decide)) u82 82),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 25 4 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨(R u92 Z1024 92),(R (R (zp true [19,21,59] [] 0 0 (by decide)) u60 60) u124 124),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z1584,(zp false [24,30] [46] 0 1 (by decide)),Z1584,Z1584⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(R (zp false [15,23,51] [] 0 0 (by decide)) u16 16),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩⟩,⟨⟨Z360,(zb 53 5 (by decide)),Z360,Z360⟩,⟨Z1148,(R (zp true [22,38,47] [] 0 0 (by decide)) u48 48),Z1148,Z1148⟩,⟨Z1849,(zp false [3,18,51] [] 0 0 (by decide)),Z1849,Z1849⟩,⟨Z2626,(R (zp false [17,29,53] [] 0 0 (by decide)) u82 82),Z2626,Z2626⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(zp true [7,19,22] [] 0 0 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1238,(zp false [3,23] [46] 0 1 (by decide)),Z1238,Z1238⟩,⟨Z1995,(zp false [5,20,29] [] 0 0 (by decide)),Z1995,Z1995⟩,⟨(R u64 (R u56 Z2857 56) 64),(zp false [23,51,53] [] 0 0 (by decide)),(R u64 (R u56 Z2857 56) 64),(R u64 (R u56 Z2857 56) 64)⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 11 0 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨(R u49 bk1.1.2.2.2.1.2 49),(R (zp true [13,25,35] [] 0 0 (by decide)) u78 78),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨(R (R u92 Z1464 92) u124 124),(R (zp false [17,29] [40] 1 0 (by decide)) u82 82),(R (R u92 Z1464 92) u124 124),(R (R u92 Z1464 92) u124 124)⟩,⟨bk107.2.1.1.1.2.1,(zp false [9,24,30] [] 0 0 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩⟩,⟨⟨Z270,(m.conC 11 (by decide)),Z270,Z270⟩,⟨Z1072,(R (R (zp true [19,26,59] [] 0 0 (by decide)) u60 60) u124 124),Z1072,Z1072⟩,⟨Z1612,(zp false [51,53] [46] 0 1 (by decide)),Z1612,Z1612⟩,⟨(R u49 Z2505 49),(R (zp false [15,29,57] [] 0 0 (by decide)) u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z387,(zb 62 4 (by decide)),Z387,Z387⟩,⟨Z1164,(R (zp true [26,28,31] [] 0 0 (by decide)) u32 32),Z1164,Z1164⟩,⟨Z1880,(zp false [3,29,51] [] 0 0 (by decide)),Z1880,Z1880⟩,⟨bk113.2.2.1.1.2.1,(zp false [18,23,39] [] 0 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨(R Z587 u16 16),(R (zp true [7,26,47] [] 0 0 (by decide)) u48 48),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1278,(zp false [5,20] [40] 1 0 (by decide)),Z1278,Z1278⟩,⟨Z2046,(zp false [5,24,29] [] 0 0 (by decide)),Z2046,Z2046⟩,⟨(R Z2971 u62 62),(zp false [29,51,53] [] 0 0 (by decide)),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩⟩,⟨⟨⟨Z158,(zb 14 4 (by decide)),Z158,Z158⟩,⟨Z908,(zp true [14,19,35] [] 0 0 (by decide)),Z908,Z908⟩,⟨Z1503,(zp false [18,53] [46] 0 1 (by decide)),Z1503,Z1503⟩,⟨bk45.1.2.2.2.1,(R (R (zp false [15,17,30] [] 0 0 (by decide)) u16 16) u82 82),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩⟩,⟨⟨Z300,(zb 37 5 (by decide)),Z300,Z300⟩,⟨Z1101,(R (R (zp true [19,41,59] [] 0 0 (by decide)) u60 60) u124 124),Z1101,Z1101⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp false [3,6,23] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨(R u113 Z2521 113),(R (zp false [15,54,57] [] 0 0 (by decide)) u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z403,(R (R (zp true [25,59] [16] 0 0 (by decide)) u60 60) u124 124),Z403,Z403⟩,⟨Z1185,(R (R (zp true [28,35,59] [] 0 0 (by decide)) u60 60) u124 124),Z1185,Z1185⟩,⟨bk109.1.1.2.2.2.1,(R (zp false [5,9,15] [] 0 0 (by decide)) u16 16),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨(R u126 Z2780 126),(zp false [20,23,30] [] 0 0 (by decide)),(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨Z613,(R (R (zp true [7,41,59] [] 0 0 (by decide)) u60 60) u124 124),Z613,Z613⟩,⟨Z1314,(zp false [6,20] [40] 1 0 (by decide)),Z1314,Z1314⟩,⟨Z2079,(R (zp false [6,15,30] [] 0 0 (by decide)) u16 16),Z2079,Z2079⟩,bk109.2.2.1.2.2.1⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(R u126 (zu 61 1 [57,53,45] (by decide)) 126),bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,⟨bk109.1.1.1.2.1,(R (zp true [11,13,26] [] 0 0 (by decide)) u78 78),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1325,(zp false [6,30] [46] 0 1 (by decide)),Z1325,Z1325⟩,⟨Z2088,(R (zp false [6,17,29] [] 0 0 (by decide)) u82 82),Z2088,Z2088⟩⟩,⟨⟨Z164,(zb 17 3 (by decide)),Z164,Z164⟩,⟨Z960,(zp true [14,21,22] [] 0 0 (by decide)),Z960,Z960⟩,⟨Z1510,(zp false [20,24] [40] 1 0 (by decide)),Z1510,Z1510⟩,⟨(R (R u45 Z2312 45) u47 47),(R (R (zp false [15,17,54] [] 0 0 (by decide)) u16 16) u82 82),(R (R u45 Z2312 45) u47 47),(R (R u45 Z2312 45) u47 47)⟩⟩,⟨⟨Z310,(zb 38 5 (by decide)),Z310,Z310⟩,⟨Z1106,(zp true [21,22,37] [] 0 0 (by decide)),Z1106,Z1106⟩,⟨Z1742,(R (zp false [3,9,15] [] 0 0 (by decide)) u16 16),Z1742,Z1742⟩,⟨bk49.1.2.2.2.1,(R (zp false [17,18,39] [] 0 0 (by decide)) u82 82),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(R (zp true [28,31] [32] 0 1 (by decide)) u32 32),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1190,(R (R (R (zp true [31,35,59] [] 0 0 (by decide)) u32 32) u60 60) u124 124),Z1190,Z1190⟩,⟨Z1949,(zp false [5,9,33] [] 0 0 (by decide)),Z1949,Z1949⟩,⟨(R u63 (R u56 Z2796 56) 63),(zp false [20,24,29] [] 0 0 (by decide)),(R u63 (R u56 Z2796 56) 63),(R u63 (R u56 Z2796 56) 63)⟩⟩⟩,⟨⟨⟨bk65.1.1.1.2.2.2,(m.conC 1 (by decide)),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨(R (R Z747 u16 16) u47 47),(R (R (zp true [11,26,59] [] 0 0 (by decide)) u60 60) u124 124),(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨(R Z1383 u28 28),(R (R (zp false [15,17] [40] 1 0 (by decide)) u16 16) u82 82),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2177,(R (zp false [9,15,24] [] 0 0 (by decide)) u16 16),Z2177,Z2177⟩⟩,⟨⟨Z193,(zb 21 5 (by decide)),Z193,Z193⟩,⟨Z995,(zp true [14,28,41] [] 0 0 (by decide)),Z995,Z995⟩,⟨Z1547,(zp false [23,29] [40] 1 0 (by decide)),Z1547,Z1547⟩,⟨Z2329,(R (zp false [15,20,30] [] 0 0 (by decide)) u16 16),Z2329,Z2329⟩⟩,⟨⟨Z347,(zb 44 4 (by decide)),Z347,Z347⟩,⟨Z1130,(R (zp true [22,26,31] [] 0 0 (by decide)) u32 32),Z1130,Z1130⟩,⟨bk43.1.1.2.1.2.2,(R (zp false [3,17,18] [] 0 0 (by decide)) u82 82),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk49.2.1.1.1.2.1,(R (zp false [17,23,39] [] 0 0 (by decide)) u82 82),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨Z489,(zp true [7,11,41] [] 0 0 (by decide)),Z489,Z489⟩,⟨(R u56 Z1211 56),(R (R (R (zp true [37,47,59] [] 0 0 (by decide)) u48 48) u60 60) u124 124),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨Z1983,(R (zp false [5,17,30] [] 0 0 (by decide)) u82 82),Z1983,Z1983⟩,⟨(R u56 Z2846 56),(zp false [23,29,30] [] 0 0 (by decide)),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 6 1 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z813,(R (R (R (zp true [13,14,59] [] 0 0 (by decide)) u60 60) u78 78) u124 124),Z813,Z813⟩,⟨(R u92 Z1444 92),(R (zp false [15,54] [40] 0 0 (by decide)) u16 16),(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨bk43.2.1.1.2.1.2,(zp false [9,18,23] [] 0 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩⟩,⟨⟨Z247,(zb 26 5 (by decide)),Z247,Z247⟩,⟨(R u92 Z1035 92),(zp true [19,22,38] [] 0 0 (by decide)),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨(R u63 Z1590 63),(zp false [29,51] [40] 1 0 (by decide)),(R u63 Z1590 63),(R u63 Z1590 63)⟩,⟨Z2483,(R (zp false [15,24,30] [] 0 0 (by decide)) u16 16),Z2483,Z2483⟩⟩,⟨⟨Z372,(zb 57 3 (by decide)),Z372,Z372⟩,⟨Z1153,(R (zp true [25,28,31] [] 0 0 (by decide)) u32 32),Z1153,Z1153⟩,⟨Z1859,(zp false [3,20,39] [] 0 0 (by decide)),Z1859,Z1859⟩,⟨(R (R Z2676 u120 120) u124 124),(R (zp false [17,39,51] [] 0 0 (by decide)) u82 82),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨bk107.1.1.1.1.1,(zp true [7,19,41] [] 0 0 (by decide)),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨(R Z1250 u120 120),(zp false [3,51] [46] 0 1 (by decide)),(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨(R Z2020 u47 47),(zp false [5,20,54] [] 0 0 (by decide)),(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨Z2893,(zp false [24,29,57] [] 0 0 (by decide)),Z2893,Z2893⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 11 5 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨(R u113 bk65.1.2.2.2.2.2 113),(R (R (R (zp true [13,31,47] [] 0 0 (by decide)) u32 32) u48 48) u78 78),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1471,(R (zp false [17,53] [46] 0 1 (by decide)) u82 82),Z1471,Z1471⟩,⟨Z2242,(zp false [9,30,54] [] 0 0 (by decide)),Z2242,Z2242⟩⟩,⟨⟨Z283,(zb 33 4 (by decide)),Z283,Z283⟩,⟨Z1089,(R (R (zp true [19,28,59] [] 0 0 (by decide)) u60 60) u124 124),Z1089,Z1089⟩,⟨(R Z1623 u127 127),(R (zp false [3,5,15] [] 0 0 (by decide)) u16 16),(R Z1623 u127 127),(R Z1623 u127 127)⟩,⟨bk113.1.1.1.1.2.1,(R (zp false [15,30,57] [] 0 0 (by decide)) u16 16),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩⟩,⟨⟨Z392,(R (R (zp true [11,59] [16] 0 0 (by decide)) u60 60) u124 124),Z392,Z392⟩,⟨Z1172,(R (R (zp true [26,35,59] [] 0 0 (by decide)) u60 60) u124 124),Z1172,Z1172⟩,⟨Z1885,(zp false [3,30,54] [] 0 0 (by decide)),Z1885,Z1885⟩,⟨bk113.2.1.2.2.2.2,(zp false [18,29,39] [] 0 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨Z593,(R (R (R (zp true [7,31,59] [] 0 0 (by decide)) u32 32) u60 60) u124 124),Z593,Z593⟩,⟨Z1292,(zp false [5,29] [46] 0 1 (by decide)),Z1292,Z1292⟩,⟨(R u56 Z2052 56),(zp false [5,29,54] [] 0 0 (by decide)),(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R u126 Z2991 126),(zp false [51,53,54] [] 0 0 (by decide)),(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.2,(R (R u126 (zl 61 1 [60,63,57,53,45] (by decide)) 126) u128 128),bk1.1.1.2.1.2.2,bk1.1.1.2.1.2.2⟩,⟨bk109.1.1.1.2.2.1,(R (R (zp true [11,14,59] [] 0 0 (by decide)) u60 60) u124 124),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨(R Z1330 u28 28),(zp false [6,54] [46] 0 1 (by decide)),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R Z2098 u120 120),(zp false [6,23,29] [] 0 0 (by decide)),(R Z2098 u120 120),(R Z2098 u120 120)⟩⟩,⟨⟨Z176,(zb 18 1 (by decide)),Z176,Z176⟩,⟨Z970,(R (R (zp true [14,21,59] [] 0 0 (by decide)) u60 60) u124 124),Z970,Z970⟩,⟨Z1516,(zp false [20,30] [46] 0 1 (by decide)),Z1516,Z1516⟩,⟨bk109.2.1.1.1.1,(R (zp false [15,18,24] [] 0 0 (by decide)) u16 16),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩⟩,⟨⟨Z328,(zb 41 3 (by decide)),Z328,Z328⟩,⟨Z1110,(R (R (zp true [21,26,59] [] 0 0 (by decide)) u60 60) u124 124),Z1110,Z1110⟩,⟨Z1756,(R (R (zp false [3,15,17] [] 0 0 (by decide)) u16 16) u82 82),Z1756,Z1756⟩,⟨bk49.1.2.2.2.2.1,(R (zp false [17,20,24] [] 0 0 (by decide)) u82 82),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(R (R (R (zp true [31,59] [16] 1 0 (by decide)) u32 32) u60 60) u124 124),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨Z1194,(R (R (R (zp true [31,41,59] [] 0 0 (by decide)) u32 32) u60 60) u124 124),Z1194,Z1194⟩,⟨Z1962,(R (zp false [5,15,23] [] 0 0 (by decide)) u16 16),Z1962,Z1962⟩,⟨Z2832,(zp false [20,29,39] [] 0 0 (by decide)),Z2832,Z2832⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 0 4 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨Z752,(R (R (zp true [11,28,59] [] 0 0 (by decide)) u60 60) u124 124),Z752,Z752⟩,⟨(R u92 Z1389 92),(R (zp false [15,20] [40] 1 0 (by decide)) u16 16),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨Z2199,(R (zp false [9,15,51] [] 0 0 (by decide)) u16 16),Z2199,Z2199⟩⟩,⟨⟨bk1.2.2.1.2.1.1,(zb 23 2 (by decide)),bk1.2.2.1.2.1.1,bk1.2.2.1.2.1.1⟩,⟨Z1002,(R (R (zp true [14,31,47] [] 0 0 (by decide)) u32 32) u48 48),Z1002,Z1002⟩,⟨(R u126 Z1554 126),(zp false [23,33] [40] 1 0 (by decide)),(R u126 Z1554 126),(R u126 Z1554 126)⟩,⟨bk109.2.2.1.1.1,(R (zp false [15,20,53] [] 0 0 (by decide)) u16 16),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩⟩,⟨⟨Z351,(zb 48 0 (by decide)),Z351,Z351⟩,⟨Z1137,(R (R (zp true [22,28,59] [] 0 0 (by decide)) u60 60) u124 124),Z1137,Z1137⟩,⟨bk107.1.1.2.2.2.2,(R (zp false [3,17,39] [] 0 0 (by decide)) u82 82),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk113.2.1.2.1.2.1,(R (zp false [17,23,57] [] 0 0 (by decide)) u82 82),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨(R Z507 u78 78),(R (zp true [7,13,25] [] 0 0 (by decide)) u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u56 Z1220 56),(zp false [3,5] [40] 0 0 (by decide)),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z1988,(R (zp false [5,17,53] [] 0 0 (by decide)) u82 82),Z1988,Z1988⟩,⟨(R u56 Z2850 56),(zp false [23,29,54] [] 0 0 (by decide)),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 7 2 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z823,(R (zp true [13,19,37] [] 0 0 (by decide)) u78 78),Z823,Z823⟩,⟨(R u92 Z1451 92),(R (zp false [17,18] [46] 0 1 (by decide)) u82 82),(R u92 Z1451 92),(R u92 Z1451 92)⟩,⟨bk107.1.2.2.2.1.2,(zp false [9,20,57] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩⟩,⟨⟨Z257,(zb 28 3 (by decide)),Z257,Z257⟩,⟨Z1063,(zp true [19,25,28] [] 0 0 (by decide)),Z1063,Z1063⟩,⟨Z1600,(zp false [29,54] [46] 0 1 (by decide)),Z1600,Z1600⟩,⟨bk49.1.1.1.1.2.2,(R (zp false [15,24,54] [] 0 0 (by decide)) u16 16),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩⟩,⟨⟨(R Z379 u16 16),(m.conC 0 (by decide)),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1157,(R (R (R (zp true [25,31,59] [] 0 0 (by decide)) u32 32) u60 60) u124 124),Z1157,Z1157⟩,⟨Z1869,(zp false [3,23,30] [] 0 0 (by decide)),Z1869,Z1869⟩,⟨(R (R Z2680 u120 120) u124 124),(R (zp false [17,53,54] [] 0 0 (by decide)) u82 82),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(R (R (zp true [7,21,59] [] 0 0 (by decide)) u60 60) u124 124),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1254,(zp false [5,9] [40] 1 0 (by decide)),Z1254,Z1254⟩,⟨Z2028,(zp false [5,23,30] [] 0 0 (by decide)),Z2028,Z2028⟩,⟨bk113.2.2.2.2.1.2,(zp false [29,30,53] [] 0 0 (by decide)),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 13 3 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z896,(R (R (R (zp true [13,38,59] [] 0 0 (by decide)) u60 60) u78 78) u124 124),Z896,Z896⟩,⟨Z1493,(zp false [18,20] [40] 1 0 (by decide)),Z1493,Z1493⟩,⟨bk107.2.1.2.1.2.2,(zp false [9,39,54] [] 0 0 (by decide)),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩⟩,⟨⟨Z292,(zb 35 2 (by decide)),Z292,Z292⟩,⟨Z1094,(zp true [19,35,41] [] 0 0 (by decide)),Z1094,Z1094⟩,⟨(R u92 Z1656 92),(zp false [3,5,51] [] 0 0 (by decide)),(R u92 Z1656 92),(R u92 Z1656 92)⟩,⟨bk113.1.1.2.1.1,(R (zp false [15,39,53] [] 0 0 (by decide)) u16 16),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩⟩,⟨⟨Z396,(R (R (zp true [13,47] [16] 1 0 (by decide)) u48 48) u78 78),Z396,Z396⟩,⟨Z1178,(R (R (zp true [26,38,59] [] 0 0 (by decide)) u60 60) u124 124),Z1178,Z1178⟩,⟨Z1889,(zp false [3,39,54] [] 0 0 (by decide)),Z1889,Z1889⟩,⟨(R u56 Z2750 56),(zp false [18,30,54] [] 0 0 (by decide)),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z602,(R (zp true [7,35,47] [] 0 0 (by decide)) u48 48),Z602,Z602⟩,⟨Z1302,(zp false [5,51] [46] 0 1 (by decide)),Z1302,Z1302⟩,⟨(R u56 Z2059 56),(R (zp false [6,9,15] [] 0 0 (by decide)) u16 16),(R u56 Z2059 56),(R u56 Z2059 56)⟩,bk107.2.2.1.2.2.1⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u126 (zl 61 1 [60,57,53,45,29] (by decide)) 126),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z692 u16 16),(R (R (zp true [11,19,59] [] 0 0 (by decide)) u60 60) u124 124),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1343,(R (zp false [9,17] [40] 1 0 (by decide)) u82 82),Z1343,Z1343⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [6,29,51] [] 0 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩⟩,⟨⟨Z185,(zb 20 0 (by decide)),Z185,Z185⟩,⟨Z984,(R (R (zp true [14,22,59] [] 0 0 (by decide)) u60 60) u124 124),Z984,Z984⟩,⟨Z1524,(zp false [20,51] [40] 1 0 (by decide)),Z1524,Z1524⟩,⟨bk109.2.1.1.1.2,(R (zp false [15,18,39] [] 0 0 (by decide)) u16 16),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩⟩,⟨⟨Z334,(zb 42 1 (by decide)),Z334,Z334⟩,⟨Z1114,(R (R (zp true [21,37,59] [] 0 0 (by decide)) u60 60) u124 124),Z1114,Z1114⟩,⟨Z1775,(R (zp false [3,15,24] [] 0 0 (by decide)) u16 16),Z1775,Z1775⟩,⟨bk113.1.2.1.2.2.2,(R (zp false [17,20,51] [] 0 0 (by decide)) u82 82),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨Z472,(R (R (zp true [37,59] [32] 0 1 (by decide)) u60 60) u124 124),Z472,Z472⟩,⟨Z1198,(R (R (zp true [35,37,59] [] 0 0 (by decide)) u60 60) u124 124),Z1198,Z1198⟩,⟨Z1967,(R (zp false [5,15,51] [] 0 0 (by decide)) u16 16),Z1967,Z1967⟩,⟨(R (R Z2837 u120 120) u127 127),(zp false [20,30,53] [] 0 0 (by decide)),(R (R Z2837 u120 120) u127 127),(R (R Z2837 u120 120) u127 127)⟩⟩⟩,⟨⟨⟨Z35,(m.conC 11 (by decide)),Z35,Z35⟩,⟨Z773,(R (R (zp true [11,35,59] [] 0 0 (by decide)) u60 60) u124 124),Z773,Z773⟩,⟨(R u92 Z1393 92),(R (zp false [15,24] [40] 1 0 (by decide)) u16 16),(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨Z2204,(R (zp false [9,17,20] [] 0 0 (by decide)) u82 82),Z2204,Z2204⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(zb 24 3 (by decide)),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨Z1021,(R (R (zp true [14,38,59] [] 0 0 (by decide)) u60 60) u124 124),Z1021,Z1021⟩,⟨(R u126 Z1563 126),(zp false [23,54] [46] 0 1 (by decide)),(R u126 Z1563 126),(R u126 Z1563 126)⟩,⟨(R u126 bk109.2.1.2.2.2.1 126),(R (zp false [15,23,29] [] 0 0 (by decide)) u16 16),(R u126 bk109.2.1.2.2.2.1 126),(R u126 bk109.2.1.2.2.2.1 126)⟩⟩,⟨⟨Z356,(zb 48 5 (by decide)),Z356,Z356⟩,⟨(R Z1144 u82 82),(R (zp true [22,37,47] [] 0 0 (by decide)) u48 48),(R Z1144 u82 82),(R Z1144 u82 82)⟩,⟨Z1837,(zp false [3,18,23] [] 0 0 (by decide)),Z1837,Z1837⟩,⟨bk113.2.1.1.1.2.2,(R (zp false [17,29,30] [] 0 0 (by decide)) u82 82),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨(R Z511 u78 78),(zp true [7,14,19] [] 0 0 (by decide)),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1230,(zp false [3,18] [46] 0 1 (by decide)),Z1230,Z1230⟩,⟨Z1992,(zp false [5,18,29] [] 0 0 (by decide)),Z1992,Z1992⟩,⟨(R u64 (R u56 Z2854 56) 64),(zp false [23,30,54] [] 0 0 (by decide)),(R u64 (R u56 Z2854 56) 64),(R u64 (R u56 Z2854 56) 64)⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 9 2 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨(R Z827 u78 78),(R (R (R (zp true [13,21,59] [] 0 0 (by decide)) u60 60) u78 78) u124 124),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R (R u92 Z1461 92) u124 124),(R (zp false [17,23] [46] 0 1 (by decide)) u82 82),(R (R u92 Z1461 92) u124 124),(R (R u92 Z1461 92) u124 124)⟩,⟨bk107.1.2.2.1.1,(zp false [9,23,53] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩⟩,⟨⟨Z263,(zb 29 2 (by decide)),Z263,Z263⟩,⟨Z1068,(R (R (zp true [19,25,59] [] 0 0 (by decide)) u60 60) u124 124),Z1068,Z1068⟩,⟨Z1606,(zp false [30,54] [46] 0 1 (by decide)),Z1606,Z1606⟩,⟨bk49.1.1.2.1.2.1,(R (zp false [15,29,51] [] 0 0 (by decide)) u16 16),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩⟩,⟨⟨Z383,(m.conC 6 (by decide)),Z383,Z383⟩,⟨Z1161,(R (R (zp true [25,38,59] [] 0 0 (by decide)) u60 60) u124 124),Z1161,Z1161⟩,⟨Z1877,(zp false [3,24,39] [] 0 0 (by decide)),Z1877,Z1877⟩,⟨bk49.2.2.1.2.2.1,(zp false [18,23,24] [] 0 0 (by decide)),bk49.2.2.1.2.2.1,bk49.2.2.1.2.2.1⟩⟩,⟨⟨Z559,(R (zp true [7,25,47] [] 0 0 (by decide)) u48 48),Z559,Z559⟩,⟨Z1267,(R (zp false [5,17] [40] 1 0 (by decide)) u82 82),Z1267,Z1267⟩,⟨Z2041,(zp false [5,23,53] [] 0 0 (by decide)),Z2041,Z2041⟩,⟨Z2956,(zp false [29,39,51] [] 0 0 (by decide)),Z2956,Z2956⟩⟩⟩,⟨⟨⟨Z139,(zb 14 1 (by decide)),Z139,Z139⟩,⟨Z905,(zp true [14,19,25] [] 0 0 (by decide)),Z905,Z905⟩,⟨Z1499,(zp false [18,30] [46] 0 1 (by decide)),Z1499,Z1499⟩,⟨bk107.2.1.2.2.1.2,(R (R (zp false [15,17,23] [] 0 0 (by decide)) u16 16) u82 82),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩⟩,⟨⟨(R Z297 u78 78),(zb 37 1 (by decide)),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1098,(R (R (zp true [19,37,59] [] 0 0 (by decide)) u60 60) u124 124),Z1098,Z1098⟩,⟨(R u92 Z1663 92),(R (zp false [3,6,17] [] 0 0 (by decide)) u82 82),(R u92 Z1663 92),(R u92 Z1663 92)⟩,⟨bk113.1.2.1.1.2.2,(R (zp false [15,51,54] [] 0 0 (by decide)) u16 16),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩⟩,⟨⟨Z400,(zp true [19,28] [16] 1 0 (by decide)),Z400,Z400⟩,⟨Z1182,(R (zp true [28,31,41] [] 0 0 (by decide)) u32 32),Z1182,Z1182⟩,⟨bk109.1.1.2.2.1,(zp false [3,53,54] [] 0 0 (by decide)),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨Z2770,(zp false [18,51,54] [] 0 0 (by decide)),Z2770,Z2770⟩⟩,⟨⟨(R u92 Z608 92),(R (R (zp true [7,37,59] [] 0 0 (by decide)) u60 60) u124 124),(R u92 Z608 92),(R u92 Z608 92)⟩,⟨Z1307,(R (zp false [6,15] [46] 0 1 (by decide)) u16 16),Z1307,Z1307⟩,⟨(R u56 Z2068 56),(R (zp false [6,15,23] [] 0 0 (by decide)) u16 16),(R u56 Z2068 56),(R u56 Z2068 56)⟩,(R u126 bk109.2.2.2.1.2.1 126)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(R u63 (R (zl 62 0 [60,58,54,46,30] (by decide)) u47 47) 63),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨Z696,(R (R (zp true [11,22,59] [] 0 0 (by decide)) u60 60) u124 124),Z696,Z696⟩,⟨(R Z1358 u82 82),(zp false [9,23] [46] 0 1 (by decide)),(R Z1358 u82 82),(R Z1358 u82 82)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (R (zp false [9,15,17] [] 0 0 (by decide)) u16 16) u82 82),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩⟩,⟨⟨Z189,(zb 20 4 (by decide)),Z189,Z189⟩,⟨Z989,(zp true [14,26,37] [] 0 0 (by decide)),Z989,Z989⟩,⟨(R Z1540 u32 32),(zp false [20,54] [40] 1 0 (by decide)),(R Z1540 u32 32),(R Z1540 u32 32)⟩,⟨bk109.1.2.1.2.1,(R (zp false [15,18,57] [] 0 0 (by decide)) u16 16),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩⟩,⟨⟨Z341,(zb 42 5 (by decide)),Z341,Z341⟩,⟨Z1123,(zp true [22,25,41] [] 0 0 (by decide)),Z1123,Z1123⟩,⟨Z1780,(R (zp false [3,15,51] [] 0 0 (by decide)) u16 16),Z1780,Z1780⟩,⟨(R Z2574 u82 82),(R (zp false [17,23,24] [] 0 0 (by decide)) u82 82),(R Z2574 u82 82),(R Z2574 u82 82)⟩⟩,⟨⟨Z481,(R (R (R (zp true [47,59] [32] 0 1 (by decide)) u48 48) u60 60) u124 124),Z481,Z481⟩,⟨Z1202,(R (R (R (zp true [35,47,59] [] 0 0 (by decide)) u48 48) u60 60) u124 124),Z1202,Z1202⟩,⟨Z1976,(R (zp false [5,17,20] [] 0 0 (by decide)) u82 82),Z1976,Z1976⟩,⟨(R u64 (R u56 Z2842 56) 64),(zp false [23,24,29] [] 0 0 (by decide)),(R u64 (R u56 Z2842 56) 64),(R u64 (R u56 Z2842 56) 64)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 5 2 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z809,(R (R (R (zp true [11,47,59] [] 0 0 (by decide)) u48 48) u60 60) u124 124),Z809,Z809⟩,⟨Z1412,(R (zp false [15,39] [46] 0 1 (by decide)) u16 16),Z1412,Z1412⟩,⟨bk43.1.2.2.2.1.1,(R (zp false [9,17,30] [] 0 0 (by decide)) u82 82),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩⟩,⟨⟨bk65.2.2.2.1.1,(zb 26 0 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1025,(zp true [19,22,25] [] 0 0 (by decide)),Z1025,Z1025⟩,⟨(R u63 Z1585 63),(zp false [24,53] [46] 0 1 (by decide)),(R u63 Z1585 63),(R u63 Z1585 63)⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(R (zp false [15,23,53] [] 0 0 (by decide)) u16 16),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩⟩,⟨⟨Z363,(m.conC 3 (by decide)),Z363,Z363⟩,⟨Z1149,(R (R (zp true [22,38,59] [] 0 0 (by decide)) u60 60) u124 124),Z1149,Z1149⟩,⟨Z1850,(zp false [3,18,53] [] 0 0 (by decide)),Z1850,Z1850⟩,⟨(R u56 Z2647 56),(R (zp false [17,29,54] [] 0 0 (by decide)) u82 82),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨bk43.1.1.2.1.2.1,(zp true [7,19,28] [] 0 0 (by decide)),bk43.1.1.2.1.2.1,bk43.1.1.2.1.2.1⟩,⟨Z1239,(zp false [3,29] [46] 0 1 (by decide)),Z1239,Z1239⟩,⟨Z1996,(zp false [5,20,30] [] 0 0 (by decide)),Z1996,Z1996⟩,⟨(R u64 (R u56 Z2858 56) 64),(zp false [23,51,54] [] 0 0 (by decide)),(R u64 (R u56 Z2858 56) 64),(R u64 (R u56 Z2858 56) 64)⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 11 1 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨(R u49 bk1.1.2.2.2.2.1 49),(R (R (R (zp true [13,25,59] [] 0 0 (by decide)) u60 60) u78 78) u124 124),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨(R (R u92 Z1465 92) u124 124),(R (zp false [17,29] [46] 0 1 (by decide)) u82 82),(R (R u92 Z1465 92) u124 124),(R (R u92 Z1465 92) u124 124)⟩,⟨bk107.1.2.1.2.2.2,(zp false [9,24,57] [] 0 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩⟩,⟨⟨Z272,(zb 33 0 (by decide)),Z272,Z272⟩,⟨Z1076,(R (zp true [19,28,31] [] 0 0 (by decide)) u32 32),Z1076,Z1076⟩,⟨Z1615,(zp false [51,54] [46] 0 1 (by decide)),Z1615,Z1615⟩,⟨bk113.1.1.1.2.1,(R (zp false [15,30,33] [] 0 0 (by decide)) u16 16),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩⟩,⟨⟨Z388,(zb 62 5 (by decide)),Z388,Z388⟩,⟨Z1165,(R (zp true [26,28,47] [] 0 0 (by decide)) u48 48),Z1165,Z1165⟩,⟨Z1881,(zp false [3,29,53] [] 0 0 (by decide)),Z1881,Z1881⟩,⟨bk113.2.2.1.1.1,(zp false [18,23,51] [] 0 0 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R (R (zp true [7,26,59] [] 0 0 (by decide)) u60 60) u124 124),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1279,(zp false [5,20] [46] 0 1 (by decide)),Z1279,Z1279⟩,⟨Z2047,(zp false [5,29,30] [] 0 0 (by decide)),Z2047,Z2047⟩,⟨(R u126 Z2978 126),(zp false [29,51,54] [] 0 0 (by decide)),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩⟩,⟨⟨⟨Z159,(zb 14 5 (by decide)),Z159,Z159⟩,⟨Z941,(zp true [14,19,37] [] 0 0 (by decide)),Z941,Z941⟩,⟨Z1504,(zp false [18,54] [46] 0 1 (by decide)),Z1504,Z1504⟩,⟨bk45.2.1.1.1.1,(R (R (zp false [15,17,33] [] 0 0 (by decide)) u16 16) u82 82),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩⟩,⟨⟨Z302,(zb 38 0 (by decide)),Z302,Z302⟩,⟨Z1102,(R (R (R (zp true [19,47,59] [] 0 0 (by decide)) u48 48) u60 60) u124 124),Z1102,Z1102⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp false [3,6,29] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨Z2522,(R (zp false [17,18,20] [] 0 0 (by decide)) u82 82),Z2522,Z2522⟩⟩,⟨⟨Z404,(R (R (zp true [25,59] [16] 1 0 (by decide)) u60 60) u124 124),Z404,Z404⟩,⟨Z1186,(R (R (zp true [28,37,59] [] 0 0 (by decide)) u60 60) u124 124),Z1186,Z1186⟩,⟨bk109.1.2.1.1.1,(R (zp false [5,9,17] [] 0 0 (by decide)) u82 82),bk109.1.2.1.1.1,bk109.1.2.1.1.1⟩,⟨(R Z2783 u120 120),(zp false [20,23,39] [] 0 0 (by decide)),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z618,(R (R (R (zp true [7,47,59] [] 0 0 (by decide)) u48 48) u60 60) u124 124),Z618,Z618⟩,⟨Z1315,(zp false [6,20] [46] 0 1 (by decide)),Z1315,Z1315⟩,⟨Z2080,(R (zp false [6,15,53] [] 0 0 (by decide)) u16 16),Z2080,Z2080⟩,bk109.2.2.1.2.1⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(R u126 (zu 61 1 [57,53,29] (by decide)) 126),bk1.1.1.1.2.2.1,bk1.1.1.1.2.2.1⟩,⟨bk109.1.1.1.1.2,(R (R (R (zp true [11,13,59] [] 0 0 (by decide)) u60 60) u78 78) u124 124),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1326,(zp false [6,39] [46] 0 1 (by decide)),Z1326,Z1326⟩,⟨Z2090,(R (zp false [6,17,30] [] 0 0 (by decide)) u82 82),Z2090,Z2090⟩⟩,⟨⟨Z165,(zb 17 4 (by decide)),Z165,Z165⟩,⟨Z962,(zp true [14,21,25] [] 0 0 (by decide)),Z962,Z962⟩,⟨Z1513,(zp false [20,29] [40] 1 0 (by decide)),Z1513,Z1513⟩,⟨bk109.1.2.2.2.2.2,(R (R (zp false [15,17,57] [] 0 0 (by decide)) u16 16) u82 82),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩⟩,⟨⟨Z320,(zb 41 0 (by decide)),Z320,Z320⟩,⟨Z1107,(zp true [21,22,38] [] 0 0 (by decide)),Z1107,Z1107⟩,⟨Z1746,(zp false [3,9,29] [] 0 0 (by decide)),Z1746,Z1746⟩,⟨bk49.1.2.2.1.2.2,(R (zp false [17,18,51] [] 0 0 (by decide)) u82 82),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(R (zp true [28,47] [16] 1 0 (by decide)) u48 48),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1191,(R (R (R (zp true [31,37,59] [] 0 0 (by decide)) u32 32) u60 60) u124 124),Z1191,Z1191⟩,⟨Z1955,(R (R (zp false [5,15,17] [] 0 0 (by decide)) u16 16) u82 82),Z1955,Z1955⟩,⟨(R u56 Z2797 56),(zp false [20,24,30] [] 0 0 (by decide)),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.1.1,(zb 0 2 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨(R (R Z748 u16 16) u47 47),(R (zp true [11,28,31] [] 0 0 (by decide)) u32 32),(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨(R Z1385 u28 28),(R (R (zp false [15,17] [46] 0 1 (by decide)) u16 16) u82 82),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2178,(R (zp false [9,15,29] [] 0 0 (by decide)) u16 16),Z2178,Z2178⟩⟩,⟨⟨Z194,(zb 22 3 (by decide)),Z194,Z194⟩,⟨Z996,(R (zp true [14,28,47] [] 0 0 (by decide)) u48 48),Z996,Z996⟩,⟨(R u126 Z1549 126),(zp false [23,29] [46] 0 1 (by decide)),(R u126 Z1549 126),(R u126 Z1549 126)⟩,⟨bk45.2.1.2.2.1,(R (zp false [15,20,33] [] 0 0 (by decide)) u16 16),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩⟩,⟨⟨Z348,(zb 44 5 (by decide)),Z348,Z348⟩,⟨Z1131,(R (zp true [22,26,47] [] 0 0 (by decide)) u48 48),Z1131,Z1131⟩,⟨bk107.1.1.2.1.2.2,(R (zp false [3,17,20] [] 0 0 (by decide)) u82 82),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk49.2.1.1.1.1,(R (zp false [17,23,51] [] 0 0 (by decide)) u82 82),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩⟩,⟨⟨Z500,(R (zp true [7,11,47] [] 0 0 (by decide)) u48 48),Z500,Z500⟩,⟨Z1213,(R (R (zp true [38,41,59] [] 0 0 (by decide)) u60 60) u124 124),Z1213,Z1213⟩,⟨Z1985,(R (zp false [5,17,33] [] 0 0 (by decide)) u82 82),Z1985,Z1985⟩,⟨(R u56 Z2847 56),(zp false [23,29,39] [] 0 0 (by decide)),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 6 4 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z820,(R (zp true [13,19,22] [] 0 0 (by decide)) u78 78),Z820,Z820⟩,⟨(R u92 Z1445 92),(R (zp false [15,54] [46] 0 1 (by decide)) u16 16),(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨(R (R u43 Z2225 43) u47 47),(zp false [9,20,23] [] 0 0 (by decide)),(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩⟩,⟨⟨Z249,(zb 28 0 (by decide)),Z249,Z249⟩,⟨(R Z1038 u82 82),(zp true [19,22,41] [] 0 0 (by decide)),(R Z1038 u82 82),(R Z1038 u82 82)⟩,⟨(R u63 Z1591 63),(zp false [29,51] [46] 0 1 (by decide)),(R u63 Z1591 63),(R u63 Z1591 63)⟩,⟨(R Z2484 u128 128),(R (zp false [15,24,33] [] 0 0 (by decide)) u16 16),(R Z2484 u128 128),(R Z2484 u128 128)⟩⟩,⟨⟨(R Z375 u16 16),(zb 57 4 (by decide)),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1154,(R (R (zp true [25,28,59] [] 0 0 (by decide)) u60 60) u124 124),Z1154,Z1154⟩,⟨Z1862,(zp false [3,20,53] [] 0 0 (by decide)),Z1862,Z1862⟩,⟨(R Z2677 u120 120),(R (zp false [17,39,53] [] 0 0 (by decide)) u82 82),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(R (zp true [7,19,47] [] 0 0 (by decide)) u48 48),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨(R Z1251 u120 120),(zp false [3,53] [46] 0 1 (by decide)),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R Z2021 u47 47),(zp false [5,20,57] [] 0 0 (by decide)),(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨bk49.2.2.2.1.1,(zp false [24,30,53] [] 0 0 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 13 0 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨(R u113 bk65.2.1.1.1.1 113),(R (R (R (R (zp true [13,31,59] [] 0 0 (by decide)) u32 32) u60 60) u78 78) u124 124),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1477,(R (zp false [17,54] [46] 0 1 (by decide)) u82 82),Z1477,Z1477⟩,⟨bk43.2.1.2.1.2.1,(zp false [9,30,57] [] 0 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩⟩,⟨⟨Z285,(zb 33 5 (by decide)),Z285,Z285⟩,⟨Z1090,(R (zp true [19,31,38] [] 0 0 (by decide)) u32 32),Z1090,Z1090⟩,⟨(R Z1624 u127 127),(zp false [3,5,23] [] 0 0 (by decide)),(R Z1624 u127 127),(R Z1624 u127 127)⟩,⟨bk113.1.1.2.1.2.2,(R (zp false [15,33,53] [] 0 0 (by decide)) u16 16),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩⟩,⟨⟨Z393,(R (R (zp true [11,59] [32] 0 0 (by decide)) u60 60) u124 124),Z393,Z393⟩,⟨Z1175,(R (zp true [26,37,47] [] 0 0 (by decide)) u48 48),Z1175,Z1175⟩,⟨Z1886,(zp false [3,33,39] [] 0 0 (by decide)),Z1886,Z1886⟩,⟨bk113.2.1.2.2.2.1,(zp false [18,29,51] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨(R u92 Z594 92),(zp true [7,35,37] [] 0 0 (by decide)),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨Z1293,(zp false [5,30] [40] 1 0 (by decide)),Z1293,Z1293⟩,⟨Z2053,(zp false [5,29,57] [] 0 0 (by decide)),Z2053,Z2053⟩,(R (zl 57 1 [56,59,49,41,25] (by decide)) u124 124)⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(R (R u126 (zl 61 1 [60,63,57,53,29] (by decide)) 126) u128 128),bk1.1.1.2.2.2.1,bk1.1.1.2.2.2.1⟩,⟨(R Z665 u78 78),(zp true [11,19,22] [] 0 0 (by decide)),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u92 Z1334 92),(R (zp false [9,15] [40] 0 0 (by decide)) u16 16),(R u92 Z1334 92),(R u92 Z1334 92)⟩,⟨(R Z2099 u120 120),(zp false [6,23,30] [] 0 0 (by decide)),(R Z2099 u120 120),(R Z2099 u120 120)⟩⟩,⟨⟨Z178,(zb 18 2 (by decide)),Z178,Z178⟩,⟨Z980,(zp true [14,22,26] [] 0 0 (by decide)),Z980,Z980⟩,⟨Z1517,(zp false [20,33] [40] 1 0 (by decide)),Z1517,Z1517⟩,⟨bk109.1.2.2.1.2,(R (zp false [15,18,29] [] 0 0 (by decide)) u16 16),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩⟩,⟨⟨Z329,(zb 41 4 (by decide)),Z329,Z329⟩,⟨Z1111,(R (R (zp true [21,28,59] [] 0 0 (by decide)) u60 60) u124 124),Z1111,Z1111⟩,⟨Z1768,(R (zp false [3,15,18] [] 0 0 (by decide)) u16 16),Z1768,Z1768⟩,⟨bk49.1.2.1.1.2.2,(R (zp false [17,20,29] [] 0 0 (by decide)) u82 82),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨Z455,(R (R (R (zp true [31,59] [32] 0 0 (by decide)) u32 32) u60 60) u124 124),Z455,Z455⟩,⟨Z1195,(R (R (R (R (zp true [31,47,59] [] 0 0 (by decide)) u32 32) u48 48) u60 60) u124 124),Z1195,Z1195⟩,⟨Z1964,(R (zp false [5,15,29] [] 0 0 (by decide)) u16 16),Z1964,Z1964⟩,⟨(R (R Z2834 u120 120) u127 127),(zp false [20,29,51] [] 0 0 (by decide)),(R (R Z2834 u120 120) u127 127),(R (R Z2834 u120 120) u127 127)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(m.conC 4 (by decide)),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨Z755,(R (R (R (zp true [11,31,59] [] 0 0 (by decide)) u32 32) u60 60) u124 124),Z755,Z755⟩,⟨(R u92 Z1390 92),(R (zp false [15,20] [46] 0 1 (by decide)) u16 16),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨Z2201,(R (zp false [9,15,53] [] 0 0 (by decide)) u16 16),Z2201,Z2201⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 24 0 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1005,(R (R (R (zp true [14,31,59] [] 0 0 (by decide)) u32 32) u60 60) u124 124),Z1005,Z1005⟩,⟨Z1556,(zp false [23,33] [46] 0 1 (by decide)),Z1556,Z1556⟩,⟨bk109.2.1.2.2.2.2,(R (zp false [15,20,54] [] 0 0 (by decide)) u16 16),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩⟩,⟨⟨Z352,(zb 48 1 (by decide)),Z352,Z352⟩,⟨Z1141,(R (R (zp true [22,31,47] [] 0 0 (by decide)) u32 32) u48 48),Z1141,Z1141⟩,⟨bk107.1.1.2.2.2.1,(R (zp false [3,17,51] [] 0 0 (by decide)) u82 82),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk113.2.1.2.1.1,(R (zp false [17,24,29] [] 0 0 (by decide)) u82 82),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨(R Z508 u78 78),(R (zp true [7,13,37] [] 0 0 (by decide)) u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R Z1222 u32 32),(zp false [3,5] [46] 0 1 (by decide)),(R Z1222 u32 32),(R Z1222 u32 32)⟩,⟨Z1989,(R (zp false [5,17,54] [] 0 0 (by decide)) u82 82),Z1989,Z1989⟩,⟨(R u64 (R u56 Z2851 56) 64),(zp false [23,29,57] [] 0 0 (by decide)),(R u64 (R u56 Z2851 56) 64),(R u64 (R u56 Z2851 56) 64)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 7 3 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨(R Z824 u78 78),(R (zp true [13,19,38] [] 0 0 (by decide)) u78 78),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R u92 Z1453 92),(R (zp false [17,20] [40] 1 0 (by decide)) u82 82),(R u92 Z1453 92),(R u92 Z1453 92)⟩,⟨bk107.2.1.1.1.1,(zp false [9,23,29] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩⟩,⟨⟨Z258,(zb 28 4 (by decide)),Z258,Z258⟩,⟨Z1064,(R (zp true [19,25,31] [] 0 0 (by decide)) u32 32),Z1064,Z1064⟩,⟨Z1601,(zp false [29,57] [46] 0 1 (by decide)),Z1601,Z1601⟩,⟨bk49.1.1.1.2.1,(R (zp false [15,24,57] [] 0 0 (by decide)) u16 16),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩⟩,⟨⟨Z380,(m.conC 1 (by decide)),Z380,Z380⟩,⟨Z1158,(R (zp true [25,35,47] [] 0 0 (by decide)) u48 48),Z1158,Z1158⟩,⟨Z1873,(zp false [3,23,39] [] 0 0 (by decide)),Z1873,Z1873⟩,⟨Z2681,(zp false [18,20,23] [] 0 0 (by decide)),Z2681,Z2681⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(zp true [7,22,38] [] 0 0 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1255,(zp false [5,9] [46] 0 1 (by decide)),Z1255,Z1255⟩,⟨Z2032,(zp false [5,23,33] [] 0 0 (by decide)),Z2032,Z2032⟩,⟨bk113.2.2.2.2.2.2,(zp false [29,30,54] [] 0 0 (by decide)),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 13 4 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z898,(R (R (R (zp true [13,41,59] [] 0 0 (by decide)) u60 60) u78 78) u124 124),Z898,Z898⟩,⟨Z1494,(zp false [18,20] [46] 0 1 (by decide)),Z1494,Z1494⟩,⟨bk107.2.1.2.1.2.1,(zp false [9,53,54] [] 0 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩⟩,⟨⟨(R Z294 u78 78),(zb 35 3 (by decide)),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1095,(R (zp true [19,35,47] [] 0 0 (by decide)) u48 48),Z1095,Z1095⟩,⟨(R u92 Z1657 92),(zp false [3,5,53] [] 0 0 (by decide)),(R u92 Z1657 92),(R u92 Z1657 92)⟩,⟨bk113.1.2.1.1.1,(R (zp false [15,39,54] [] 0 0 (by decide)) u16 16),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩⟩,⟨⟨Z397,(R (R (R (zp true [13,59] [32] 0 1 (by decide)) u60 60) u78 78) u124 124),Z397,Z397⟩,⟨Z1179,(R (R (zp true [26,41,59] [] 0 0 (by decide)) u60 60) u124 124),Z1179,Z1179⟩,⟨Z1890,(zp false [3,39,57] [] 0 0 (by decide)),Z1890,Z1890⟩,⟨(R Z2759 u62 62),(zp false [18,30,57] [] 0 0 (by decide)),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨(R u92 Z603 92),(R (R (zp true [7,35,59] [] 0 0 (by decide)) u60 60) u124 124),(R u92 Z603 92),(R u92 Z603 92)⟩,⟨Z1304,(zp false [5,53] [46] 0 1 (by decide)),Z1304,Z1304⟩,⟨(R u56 Z2061 56),(R (R (zp false [6,15,17] [] 0 0 (by decide)) u16 16) u82 82),(R u56 Z2061 56),(R u56 Z2061 56)⟩,(R (R (zl 58 1 [59,56,62,50,26] (by decide)) u124 124) u127 127)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(R (R u126 (zl 61 1 [63,57,53,45,29] (by decide)) 126) u128 128),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨(R Z693 u16 16),(R (zp true [11,21,47] [] 0 0 (by decide)) u48 48),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u92 Z1345 92),(R (zp false [9,17] [46] 0 1 (by decide)) u82 82),(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [6,29,53] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩⟩,⟨⟨Z186,(zb 20 1 (by decide)),Z186,Z186⟩,⟨Z985,(R (R (zp true [14,25,59] [] 0 0 (by decide)) u60 60) u124 124),Z985,Z985⟩,⟨Z1525,(zp false [20,51] [46] 0 1 (by decide)),Z1525,Z1525⟩,⟨bk109.1.2.1.2.2.2,(R (zp false [15,18,51] [] 0 0 (by decide)) u16 16),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩⟩,⟨⟨Z335,(zb 42 2 (by decide)),Z335,Z335⟩,⟨Z1115,(R (R (zp true [21,38,59] [] 0 0 (by decide)) u60 60) u124 124),Z1115,Z1115⟩,⟨Z1777,(R (zp false [3,15,29] [] 0 0 (by decide)) u16 16),Z1777,Z1777⟩,⟨bk113.1.2.2.2.2.1,(R (zp false [17,20,53] [] 0 0 (by decide)) u82 82),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩⟩,⟨⟨Z475,(R (R (zp true [38,59] [32] 0 1 (by decide)) u60 60) u124 124),Z475,Z475⟩,⟨Z1199,(R (zp true [35,38,47] [] 0 0 (by decide)) u48 48),Z1199,Z1199⟩,⟨Z1969,(R (zp false [5,15,53] [] 0 0 (by decide)) u16 16),Z1969,Z1969⟩,⟨(R (R Z2838 u120 120) u127 127),(zp false [20,39,53] [] 0 0 (by decide)),(R (R Z2838 u120 120) u127 127),(R (R Z2838 u120 120) u127 127)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 3 4 (by decide)),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨Z774,(R (R (zp true [11,37,59] [] 0 0 (by decide)) u60 60) u124 124),Z774,Z774⟩,⟨(R u92 Z1394 92),(R (zp false [15,24] [46] 0 1 (by decide)) u16 16),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨Z2206,(R (zp false [9,17,23] [] 0 0 (by decide)) u82 82),Z2206,Z2206⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(zb 24 4 (by decide)),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨Z1022,(R (R (zp true [14,41,59] [] 0 0 (by decide)) u60 60) u124 124),Z1022,Z1022⟩,⟨(R Z1566 u78 78),(zp false [23,57] [46] 0 1 (by decide)),(R Z1566 u78 78),(R Z1566 u78 78)⟩,⟨(R u126 bk109.2.1.2.1.2 126),(R (zp false [15,23,30] [] 0 0 (by decide)) u16 16),(R u126 bk109.2.1.2.1.2 126),(R u126 bk109.2.1.2.1.2 126)⟩⟩,⟨⟨Z357,(zb 53 0 (by decide)),Z357,Z357⟩,⟨(R Z1146 u82 82),(R (R (zp true [22,37,59] [] 0 0 (by decide)) u60 60) u124 124),(R Z1146 u82 82),(R Z1146 u82 82)⟩,⟨Z1841,(zp false [3,18,29] [] 0 0 (by decide)),Z1841,Z1841⟩,⟨bk113.2.1.1.2.2.2,(R (zp false [17,29,39] [] 0 0 (by decide)) u82 82),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨Z512,(zp true [7,14,26] [] 0 0 (by decide)),Z512,Z512⟩,⟨Z1232,(zp false [3,20] [40] 1 0 (by decide)),Z1232,Z1232⟩,⟨Z1993,(zp false [5,20,23] [] 0 0 (by decide)),Z1993,Z1993⟩,⟨(R u64 (R u56 Z2855 56) 64),(zp false [23,30,57] [] 0 0 (by decide)),(R u64 (R u56 Z2855 56) 64),(R u64 (R u56 Z2855 56) 64)⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),(zb 9 3 (by decide)),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z828,(R (R (zp true [13,22,47] [] 0 0 (by decide)) u48 48) u78 78),Z828,Z828⟩,⟨(R (R u92 Z1462 92) u124 124),(R (zp false [17,24] [40] 1 0 (by decide)) u82 82),(R (R u92 Z1462 92) u124 124),(R (R u92 Z1462 92) u124 124)⟩,⟨bk107.2.1.1.1.2.2,(zp false [9,23,57] [] 0 0 (by decide)),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩⟩,⟨⟨Z267,(zb 29 3 (by decide)),Z267,Z267⟩,⟨Z1070,(zp true [19,26,28] [] 0 0 (by decide)),Z1070,Z1070⟩,⟨Z1609,(zp false [33,53] [46] 0 1 (by decide)),Z1609,Z1609⟩,⟨bk49.1.1.2.1.2.2,(R (zp false [15,29,53] [] 0 0 (by decide)) u16 16),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩⟩,⟨⟨Z384,(zb 62 1 (by decide)),Z384,Z384⟩,⟨Z1162,(R (R (zp true [25,41,59] [] 0 0 (by decide)) u60 60) u124 124),Z1162,Z1162⟩,⟨Z1878,(zp false [3,29,30] [] 0 0 (by decide)),Z1878,Z1878⟩,⟨bk49.2.2.1.2.1,(zp false [18,23,29] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨Z565,(R (R (zp true [7,25,59] [] 0 0 (by decide)) u60 60) u124 124),Z565,Z565⟩,⟨Z1275,(R (zp false [5,17] [46] 0 1 (by decide)) u82 82),Z1275,Z1275⟩,⟨Z2043,(zp false [5,23,54] [] 0 0 (by decide)),Z2043,Z2043⟩,⟨Z2966,(zp false [29,39,53] [] 0 0 (by decide)),Z2966,Z2966⟩⟩⟩,⟨⟨⟨Z141,(zb 14 2 (by decide)),Z141,Z141⟩,⟨Z906,(zp true [14,19,26] [] 0 0 (by decide)),Z906,Z906⟩,⟨Z1500,(zp false [18,39] [46] 0 1 (by decide)),Z1500,Z1500⟩,⟨bk107.2.1.1.2.2.1,(R (R (zp false [15,17,24] [] 0 0 (by decide)) u16 16) u82 82),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩⟩,⟨⟨(R Z298 u78 78),(zb 37 2 (by decide)),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1099,(R (zp true [19,38,47] [] 0 0 (by decide)) u48 48),Z1099,Z1099⟩,⟨(R u92 Z1668 92),(zp false [3,6,18] [] 0 0 (by decide)),(R u92 Z1668 92),(R u92 Z1668 92)⟩,⟨bk113.1.2.1.1.2.1,(R (zp false [15,53,54] [] 0 0 (by decide)) u16 16),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩⟩,⟨⟨Z401,(R (zp true [19,47] [16] 1 0 (by decide)) u48 48),Z401,Z401⟩,⟨Z1183,(R (R (zp true [28,31,47] [] 0 0 (by decide)) u32 32) u48 48),Z1183,Z1183⟩,⟨bk109.1.1.2.1.2,(R (zp false [5,6,15] [] 0 0 (by decide)) u16 16),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨(R u126 Z2777 126),(zp false [20,23,24] [] 0 0 (by decide)),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨Z609,(R (zp true [7,38,47] [] 0 0 (by decide)) u48 48),Z609,Z609⟩,⟨Z1312,(R (zp false [6,17] [46] 0 1 (by decide)) u82 82),Z1312,Z1312⟩,⟨Z2076,(R (zp false [6,15,24] [] 0 0 (by decide)) u16 16),Z2076,Z2076⟩,(R u126 bk109.2.2.2.1.1 126)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 0 0 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨(R Z697 u16 16),(zp true [11,25,28] [] 0 0 (by decide)),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1360,(zp false [9,29] [46] 0 1 (by decide)),Z1360,Z1360⟩,⟨Z2155,(R (zp false [9,15,18] [] 0 0 (by decide)) u16 16),Z2155,Z2155⟩⟩,⟨⟨Z190,(zb 20 5 (by decide)),Z190,Z190⟩,⟨Z990,(R (zp true [14,26,47] [] 0 0 (by decide)) u48 48),Z990,Z990⟩,⟨(R (R Z1541 u32 32) u62 62),(zp false [20,54] [46] 0 1 (by decide)),(R (R Z1541 u32 32) u62 62),(R (R Z1541 u32 32) u62 62)⟩,⟨bk109.1.2.1.1.2,(R (zp false [15,20,23] [] 0 0 (by decide)) u16 16),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩⟩,⟨⟨Z343,(zb 44 0 (by decide)),Z343,Z343⟩,⟨Z1124,(R (zp true [22,25,47] [] 0 0 (by decide)) u48 48),Z1124,Z1124⟩,⟨Z1781,(R (zp false [3,15,53] [] 0 0 (by decide)) u16 16),Z1781,Z1781⟩,⟨Z2575,(R (zp false [17,23,29] [] 0 0 (by decide)) u82 82),Z2575,Z2575⟩⟩,⟨⟨Z483,(zp true [7,11,19] [] 0 0 (by decide)),Z483,Z483⟩,⟨(R u56 Z1205 56),(R (zp true [37,38,47] [] 0 0 (by decide)) u48 48),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z1979,(R (zp false [5,17,23] [] 0 0 (by decide)) u82 82),Z1979,Z1979⟩,⟨(R u56 Z2843 56),(zp false [23,24,30] [] 0 0 (by decide)),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 5 4 (by decide)),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨Z810,(R (zp true [13,14,19] [] 0 0 (by decide)) u78 78),Z810,Z810⟩,⟨(R u92 Z1440 92),(R (zp false [15,51] [46] 0 1 (by decide)) u16 16),(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨bk43.1.2.2.1.2.1,(R (zp false [9,17,33] [] 0 0 (by decide)) u82 82),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 26 1 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨(R u92 Z1032 92),(zp true [19,22,26] [] 0 0 (by decide)),(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨(R u63 Z1587 63),(zp false [24,57] [46] 0 1 (by decide)),(R u63 Z1587 63),(R u63 Z1587 63)⟩,⟨Z2472,(R (zp false [15,23,54] [] 0 0 (by decide)) u16 16),Z2472,Z2472⟩⟩,⟨⟨Z365,(zb 55 3 (by decide)),Z365,Z365⟩,⟨Z1150,(R (R (zp true [22,41,59] [] 0 0 (by decide)) u60 60) u124 124),Z1150,Z1150⟩,⟨Z1853,(zp false [3,18,54] [] 0 0 (by decide)),Z1853,Z1853⟩,⟨Z2664,(R (zp false [17,29,57] [] 0 0 (by decide)) u82 82),Z2664,Z2664⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(R (zp true [7,19,31] [] 0 0 (by decide)) u32 32),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1241,(zp false [3,30] [46] 0 1 (by decide)),Z1241,Z1241⟩,⟨Z2006,(zp false [5,20,39] [] 0 0 (by decide)),Z2006,Z2006⟩,⟨(R u56 Z2859 56),(zp false [23,53,54] [] 0 0 (by decide)),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 11 2 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨(R u49 bk1.1.2.2.2.2.2 49),(R (R (R (zp true [13,26,59] [] 0 0 (by decide)) u60 60) u78 78) u124 124),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1466,(R (zp false [17,30] [46] 0 1 (by decide)) u82 82),Z1466,Z1466⟩,⟨bk107.1.2.1.2.2.1,(zp false [9,29,30] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩⟩,⟨⟨Z273,(zb 33 1 (by decide)),Z273,Z273⟩,⟨Z1077,(zp true [19,28,35] [] 0 0 (by decide)),Z1077,Z1077⟩,⟨Z1619,(zp false [53,54] [46] 0 1 (by decide)),Z1619,Z1619⟩,⟨bk113.1.1.1.2.2.1,(R (zp false [15,30,51] [] 0 0 (by decide)) u16 16),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩⟩,⟨⟨Z389,(zp true [7,28] [16] 1 0 (by decide)),Z389,Z389⟩,⟨Z1166,(R (R (zp true [26,28,59] [] 0 0 (by decide)) u60 60) u124 124),Z1166,Z1166⟩,⟨Z1882,(zp false [3,29,54] [] 0 0 (by decide)),Z1882,Z1882⟩,⟨bk113.2.2.2.1.1,(zp false [18,24,29] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨(R Z589 u28 28),(R (zp true [7,28,47] [] 0 0 (by decide)) u48 48),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1281,(zp false [5,23] [40] 1 0 (by decide)),Z1281,Z1281⟩,⟨Z2048,(zp false [5,29,39] [] 0 0 (by decide)),Z2048,Z2048⟩,⟨(R u126 Z2979 126),(zp false [29,53,54] [] 0 0 (by decide)),(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩⟩,⟨⟨⟨Z160,(zb 17 0 (by decide)),Z160,Z160⟩,⟨Z957,(zp true [14,19,38] [] 0 0 (by decide)),Z957,Z957⟩,⟨Z1506,(zp false [18,57] [46] 0 1 (by decide)),Z1506,Z1506⟩,⟨bk45.1.2.2.1.2.2,(R (R (zp false [15,17,39] [] 0 0 (by decide)) u16 16) u82 82),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩⟩,⟨⟨Z305,(zb 38 1 (by decide)),Z305,Z305⟩,⟨Z1103,(zp true [21,22,25] [] 0 0 (by decide)),Z1103,Z1103⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp false [3,6,30] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk49.1.2.1.2.2.2,(R (zp false [17,18,23] [] 0 0 (by decide)) u82 82),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩⟩,⟨⟨Z405,(R (R (zp true [25,59] [32] 0 0 (by decide)) u60 60) u124 124),Z405,Z405⟩,⟨Z1187,(R (R (zp true [28,38,59] [] 0 0 (by decide)) u60 60) u124 124),Z1187,Z1187⟩,⟨Z1939,(zp false [5,9,23] [] 0 0 (by decide)),Z1939,Z1939⟩,⟨Z2787,(zp false [20,23,51] [] 0 0 (by decide)),Z2787,Z2787⟩⟩,⟨⟨bk45.1.1.1.1.1,(R (zp true [11,13,14] [] 0 0 (by decide)) u78 78),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨Z1316,(zp false [6,23] [46] 0 1 (by decide)),Z1316,Z1316⟩,⟨Z2082,(R (zp false [6,15,54] [] 0 0 (by decide)) u16 16),Z2082,Z2082⟩,(R u126 (zu 61 1 [60,57,53] (by decide)) 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.1.2.2,(R u126 (zu 61 1 [57,45,29] (by decide)) 126),bk1.1.1.1.1.2.2,bk1.1.1.1.1.2.2⟩,⟨bk109.1.1.1.1.1,(R (zp true [11,14,31] [] 0 0 (by decide)) u32 32),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1327,(zp false [6,51] [46] 0 1 (by decide)),Z1327,Z1327⟩,⟨Z2093,(zp false [6,18,29] [] 0 0 (by decide)),Z2093,Z2093⟩⟩,⟨⟨Z172,(zb 17 5 (by decide)),Z172,Z172⟩,⟨Z968,(zp true [14,21,26] [] 0 0 (by decide)),Z968,Z968⟩,⟨Z1514,(zp false [20,29] [46] 0 1 (by decide)),Z1514,Z1514⟩,⟨bk109.1.2.2.2.2.1,(R (zp false [15,18,20] [] 0 0 (by decide)) u16 16),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩⟩,⟨⟨Z323,(zb 41 1 (by decide)),Z323,Z323⟩,⟨Z1108,(R (zp true [21,25,31] [] 0 0 (by decide)) u32 32),Z1108,Z1108⟩,⟨Z1754,(zp false [3,9,39] [] 0 0 (by decide)),Z1754,Z1754⟩,⟨bk49.1.2.2.1.2.1,(R (zp false [17,18,54] [] 0 0 (by decide)) u82 82),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(R (R (zp true [28,59] [32] 0 1 (by decide)) u60 60) u124 124),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1192,(R (R (R (zp true [31,38,59] [] 0 0 (by decide)) u32 32) u60 60) u124 124),Z1192,Z1192⟩,⟨Z1956,(R (zp false [5,15,18] [] 0 0 (by decide)) u16 16),Z1956,Z1956⟩,⟨(R u63 Z2807 63),(zp false [20,24,53] [] 0 0 (by decide)),(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.1,(m.conC 2 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨(R (R Z749 u16 16) u47 47),(zp true [11,28,41] [] 0 0 (by decide)),(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,⟨(R u92 Z1387 92),(R (zp false [15,18] [40] 1 0 (by decide)) u16 16),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨Z2196,(R (zp false [9,15,30] [] 0 0 (by decide)) u16 16),Z2196,Z2196⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 23 0 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨Z999,(R (R (zp true [14,28,59] [] 0 0 (by decide)) u60 60) u124 124),Z999,Z999⟩,⟨Z1550,(zp false [23,30] [40] 1 0 (by decide)),Z1550,Z1550⟩,⟨bk45.2.1.2.1.2.2,(R (zp false [15,20,39] [] 0 0 (by decide)) u16 16),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩⟩,⟨⟨Z349,(m.conC 4 (by decide)),Z349,Z349⟩,⟨Z1135,(R (R (zp true [22,26,59] [] 0 0 (by decide)) u60 60) u124 124),Z1135,Z1135⟩,⟨bk107.1.1.2.2.1.2,(R (zp false [3,17,23] [] 0 0 (by decide)) u82 82),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk113.2.1.2.1.2.2,(R (zp false [17,23,53] [] 0 0 (by decide)) u82 82),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨Z501,(R (R (zp true [7,11,59] [] 0 0 (by decide)) u60 60) u124 124),Z501,Z501⟩,⟨(R u56 Z1214 56),(R (R (R (zp true [38,47,59] [] 0 0 (by decide)) u48 48) u60 60) u124 124),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z1986,(R (zp false [5,17,39] [] 0 0 (by decide)) u82 82),Z1986,Z1986⟩,⟨(R u64 (R u56 Z2848 56) 64),(zp false [23,29,51] [] 0 0 (by decide)),(R u64 (R u56 Z2848 56) 64),(R u64 (R u56 Z2848 56) 64)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 7 0 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z821,(R (zp true [13,19,25] [] 0 0 (by decide)) u78 78),Z821,Z821⟩,⟨(R u92 Z1447 92),(R (zp false [15,57] [40] 1 0 (by decide)) u16 16),(R u92 Z1447 92),(R u92 Z1447 92)⟩,⟨bk107.1.2.2.2.2.1,(zp false [9,20,29] [] 0 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩⟩,⟨⟨Z255,(zb 28 1 (by decide)),Z255,Z255⟩,⟨Z1042,(R (zp true [19,22,47] [] 0 0 (by decide)) u48 48),Z1042,Z1042⟩,⟨(R u63 Z1592 63),(zp false [29,53] [46] 0 1 (by decide)),(R u63 Z1592 63),(R u63 Z1592 63)⟩,⟨(R Z2485 u128 128),(R (zp false [15,24,39] [] 0 0 (by decide)) u16 16),(R Z2485 u128 128),(R Z2485 u128 128)⟩⟩,⟨⟨(R Z377 u16 16),(m.conC 2 (by decide)),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1155,(R (zp true [25,31,41] [] 0 0 (by decide)) u32 32),Z1155,Z1155⟩,⟨Z1863,(zp false [3,20,54] [] 0 0 (by decide)),Z1863,Z1863⟩,⟨(R Z2678 u124 124),(R (zp false [17,51,53] [] 0 0 (by decide)) u82 82),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(R (R (zp true [7,19,59] [] 0 0 (by decide)) u60 60) u124 124),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨(R Z1252 u120 120),(zp false [3,54] [46] 0 1 (by decide)),(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨Z2025,(zp false [5,23,24] [] 0 0 (by decide)),Z2025,Z2025⟩,⟨bk113.2.2.2.1.2.1,(zp false [29,30,39] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 13 1 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z894,(R (R (R (zp true [13,35,59] [] 0 0 (by decide)) u60 60) u78 78) u124 124),Z894,Z894⟩,⟨Z1489,(R (zp false [17,57] [40] 1 0 (by decide)) u82 82),Z1489,Z1489⟩,⟨bk43.2.1.2.1.1,(zp false [9,33,39] [] 0 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩⟩,⟨⟨Z286,(zb 35 0 (by decide)),Z286,Z286⟩,⟨Z1091,(R (R (zp true [19,31,47] [] 0 0 (by decide)) u32 32) u48 48),Z1091,Z1091⟩,⟨(R u92 Z1652 92),(zp false [3,5,29] [] 0 0 (by decide)),(R u92 Z1652 92),(R u92 Z1652 92)⟩,⟨bk113.1.1.2.2.1,(R (zp false [15,33,54] [] 0 0 (by decide)) u16 16),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩⟩,⟨⟨Z394,(R (R (zp true [11,59] [32] 0 1 (by decide)) u60 60) u124 124),Z394,Z394⟩,⟨Z1176,(R (R (zp true [26,37,59] [] 0 0 (by decide)) u60 60) u124 124),Z1176,Z1176⟩,⟨Z1887,(zp false [3,39,51] [] 0 0 (by decide)),Z1887,Z1887⟩,⟨Z2731,(zp false [18,29,53] [] 0 0 (by decide)),Z2731,Z2731⟩⟩,⟨⟨Z596,(zp true [7,35,38] [] 0 0 (by decide)),Z596,Z596⟩,⟨Z1299,(zp false [5,30] [46] 0 1 (by decide)),Z1299,Z1299⟩,⟨(R u56 Z2055 56),(zp false [5,51,53] [] 0 0 (by decide)),(R u56 Z2055 56),(R u56 Z2055 56)⟩,(R u63 bk43.2.2.2.2.2.1 63)⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.1.2,(R (R u126 (zl 61 1 [60,63,57,45,29] (by decide)) 126) u128 128),bk1.1.1.2.2.1.2,bk1.1.1.2.2.1.2⟩,⟨Z676,(zp true [11,19,41] [] 0 0 (by decide)),Z676,Z676⟩,⟨(R u92 Z1336 92),(R (zp false [9,15] [40] 1 0 (by decide)) u16 16),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R Z2100 u120 120),(zp false [6,29,30] [] 0 0 (by decide)),(R Z2100 u120 120),(R Z2100 u120 120)⟩⟩,⟨⟨Z180,(zb 18 3 (by decide)),Z180,Z180⟩,⟨Z981,(zp true [14,22,28] [] 0 0 (by decide)),Z981,Z981⟩,⟨Z1518,(zp false [20,39] [40] 1 0 (by decide)),Z1518,Z1518⟩,⟨bk109.2.1.1.2.1,(R (zp false [15,18,30] [] 0 0 (by decide)) u16 16),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩⟩,⟨⟨Z331,(zb 41 5 (by decide)),Z331,Z331⟩,⟨Z1112,(R (R (R (zp true [21,31,59] [] 0 0 (by decide)) u32 32) u60 60) u124 124),Z1112,Z1112⟩,⟨Z1771,(R (zp false [3,15,20] [] 0 0 (by decide)) u16 16),Z1771,Z1771⟩,⟨bk113.1.2.2.1.1,(R (zp false [17,20,30] [] 0 0 (by decide)) u82 82),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩⟩,⟨⟨Z459,(R (R (R (zp true [31,59] [32] 0 1 (by decide)) u32 32) u60 60) u124 124),Z459,Z459⟩,⟨Z1196,(zp true [35,37,38] [] 0 0 (by decide)),Z1196,Z1196⟩,⟨Z1965,(R (zp false [5,15,33] [] 0 0 (by decide)) u16 16),Z1965,Z1965⟩,⟨(R (R Z2835 u120 120) u127 127),(zp false [20,29,53] [] 0 0 (by decide)),(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 0 5 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨Z758,(zp true [11,35,38] [] 0 0 (by decide)),Z758,Z758⟩,⟨(R u92 Z1391 92),(R (zp false [15,23] [40] 1 0 (by decide)) u16 16),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨Z2202,(R (zp false [9,15,54] [] 0 0 (by decide)) u16 16),Z2202,Z2202⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(zb 24 1 (by decide)),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨Z1008,(R (R (zp true [14,35,59] [] 0 0 (by decide)) u60 60) u124 124),Z1008,Z1008⟩,⟨(R u126 Z1558 126),(zp false [23,51] [46] 0 1 (by decide)),(R u126 Z1558 126),(R u126 Z1558 126)⟩,⟨(R u126 bk109.2.2.1.1.2 126),(R (zp false [15,20,57] [] 0 0 (by decide)) u16 16),(R u126 bk109.2.2.1.1.2 126),(R u126 bk109.2.2.1.1.2 126)⟩⟩,⟨⟨Z353,(zb 48 2 (by decide)),Z353,Z353⟩,⟨(R Z1142 u82 82),(R (R (R (zp true [22,31,59] [] 0 0 (by decide)) u32 32) u60 60) u124 124),(R Z1142 u82 82),(R Z1142 u82 82)⟩,⟨bk107.1.2.1.1.1,(R (zp false [3,17,53] [] 0 0 (by decide)) u82 82),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨bk113.2.1.1.2.2.1,(R (zp false [17,24,53] [] 0 0 (by decide)) u82 82),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩⟩,⟨⟨Z509,(R (R (zp true [7,13,47] [] 0 0 (by decide)) u48 48) u78 78),Z509,Z509⟩,⟨Z1228,(zp false [3,6] [46] 0 1 (by decide)),Z1228,Z1228⟩,⟨Z1990,(R (zp false [5,17,57] [] 0 0 (by decide)) u82 82),Z1990,Z1990⟩,⟨(R u56 Z2852 56),(zp false [23,30,51] [] 0 0 (by decide)),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zb 7 5 (by decide)),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨(R Z825 u78 78),(R (R (R (zp true [13,19,59] [] 0 0 (by decide)) u60 60) u78 78) u124 124),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R u92 Z1456 92),(R (zp false [17,20] [46] 0 1 (by decide)) u82 82),(R u92 Z1456 92),(R u92 Z1456 92)⟩,⟨bk107.1.2.2.2.1.1,(zp false [9,23,39] [] 0 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩⟩,⟨⟨Z261,(zb 28 5 (by decide)),Z261,Z261⟩,⟨Z1065,(zp true [19,25,35] [] 0 0 (by decide)),Z1065,Z1065⟩,⟨Z1603,(zp false [30,51] [46] 0 1 (by decide)),Z1603,Z1603⟩,⟨bk49.1.1.1.2.2.1,(R (zp false [15,29,33] [] 0 0 (by decide)) u16 16),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩⟩,⟨⟨Z381,(m.conC 7 (by decide)),Z381,Z381⟩,⟨Z1159,(R (R (zp true [25,35,59] [] 0 0 (by decide)) u60 60) u124 124),Z1159,Z1159⟩,⟨Z1875,(zp false [3,23,51] [] 0 0 (by decide)),Z1875,Z1875⟩,⟨bk49.2.2.1.1.2.2,(zp false [18,20,24] [] 0 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(R (zp true [7,22,47] [] 0 0 (by decide)) u48 48),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1260,(R (zp false [5,15] [40] 1 0 (by decide)) u16 16),Z1260,Z1260⟩,⟨Z2035,(zp false [5,23,39] [] 0 0 (by decide)),Z2035,Z2035⟩,⟨Z2942,(zp false [29,33,51] [] 0 0 (by decide)),Z2942,Z2942⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 13 5 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z899,(R (R (R (R (zp true [13,47,59] [] 0 0 (by decide)) u48 48) u60 60) u78 78) u124 124),Z899,Z899⟩,⟨Z1497,(zp false [18,23] [46] 0 1 (by decide)),Z1497,Z1497⟩,⟨bk107.2.1.2.1.1,(R (R (zp false [15,17,18] [] 0 0 (by decide)) u16 16) u82 82),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩⟩,⟨⟨(R Z295 u78 78),(zb 35 5 (by decide)),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1096,(R (R (zp true [19,35,59] [] 0 0 (by decide)) u60 60) u124 124),Z1096,Z1096⟩,⟨Z1659,(zp false [3,5,54] [] 0 0 (by decide)),Z1659,Z1659⟩,⟨bk113.1.1.2.2.2.2,(R (zp false [15,39,57] [] 0 0 (by decide)) u16 16),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩⟩,⟨⟨Z398,(R (zp true [14,31] [32] 0 1 (by decide)) u32 32),Z398,Z398⟩,⟨Z1180,(R (R (R (zp true [26,47,59] [] 0 0 (by decide)) u48 48) u60 60) u124 124),Z1180,Z1180⟩,⟨bk45.1.1.2.2.1,(zp false [3,51,53] [] 0 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨(R u126 Z2768 126),(zp false [18,39,51] [] 0 0 (by decide)),(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨(R u92 Z605 92),(zp true [7,37,38] [] 0 0 (by decide)),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨Z1305,(zp false [5,54] [46] 0 1 (by decide)),Z1305,Z1305⟩,⟨Z2062,(R (zp false [6,15,18] [] 0 0 (by decide)) u16 16),Z2062,Z2062⟩,(m.sepC 60 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(R u64 (R u63 (zu 62 0 [63,58,30] (by decide)) 63) 64),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨(R Z694 u16 16),(R (R (zp true [11,21,59] [] 0 0 (by decide)) u60 60) u124 124),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u92 Z1346 92),(zp false [9,18] [46] 0 1 (by decide)),(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [6,29,54] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩⟩,⟨⟨Z187,(zb 20 2 (by decide)),Z187,Z187⟩,⟨Z986,(zp true [14,26,28] [] 0 0 (by decide)),Z986,Z986⟩,⟨Z1527,(zp false [20,53] [40] 1 0 (by decide)),Z1527,Z1527⟩,⟨bk109.1.2.2.1.1,(R (zp false [15,18,53] [] 0 0 (by decide)) u16 16),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩⟩,⟨⟨Z336,(zb 42 3 (by decide)),Z336,Z336⟩,⟨Z1119,(R (R (zp true [21,41,59] [] 0 0 (by decide)) u60 60) u124 124),Z1119,Z1119⟩,⟨Z1778,(R (zp false [3,15,30] [] 0 0 (by decide)) u16 16),Z1778,Z1778⟩,⟨bk113.1.2.2.2.1,(R (zp false [17,20,54] [] 0 0 (by decide)) u82 82),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩⟩,⟨⟨Z478,(R (R (zp true [41,59] [32] 0 1 (by decide)) u60 60) u124 124),Z478,Z478⟩,⟨Z1200,(R (R (zp true [35,38,59] [] 0 0 (by decide)) u60 60) u124 124),Z1200,Z1200⟩,⟨Z1972,(R (zp false [5,15,54] [] 0 0 (by decide)) u16 16),Z1972,Z1972⟩,⟨(R Z2839 u127 127),(zp false [20,51,53] [] 0 0 (by decide)),(R Z2839 u127 127),(R Z2839 u127 127)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 3 5 (by decide)),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨Z775,(R (R (zp true [11,38,59] [] 0 0 (by decide)) u60 60) u124 124),Z775,Z775⟩,⟨(R u92 Z1395 92),(R (zp false [15,29] [46] 0 1 (by decide)) u16 16),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨bk43.1.2.2.2.1.2,(R (zp false [9,17,24] [] 0 0 (by decide)) u82 82),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zb 25 2 (by decide)),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨(R u92 Z1023 92),(R (R (R (zp true [14,47,59] [] 0 0 (by decide)) u48 48) u60 60) u124 124),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z1572,(zp false [24,29] [46] 0 1 (by decide)),Z1572,Z1572⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(R (zp false [15,23,33] [] 0 0 (by decide)) u16 16),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩⟩,⟨⟨Z359,(zb 53 2 (by decide)),Z359,Z359⟩,⟨(R Z1147 u82 82),(zp true [22,38,41] [] 0 0 (by decide)),(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨Z1844,(zp false [3,18,39] [] 0 0 (by decide)),Z1844,Z1844⟩,⟨bk113.2.1.1.1.2.1,(R (zp false [17,29,51] [] 0 0 (by decide)) u82 82),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨bk43.1.1.1.1.1,(R (R (zp true [7,14,59] [] 0 0 (by decide)) u60 60) u124 124),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1235,(zp false [3,20] [46] 0 1 (by decide)),Z1235,Z1235⟩,⟨Z1994,(zp false [5,20,24] [] 0 0 (by decide)),Z1994,Z1994⟩,⟨(R u56 Z2856 56),(zp false [23,39,51] [] 0 0 (by decide)),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩⟩,⟨⟨⟨Z88,(zb 9 4 (by decide)),Z88,Z88⟩,⟨(R Z829 u78 78),(R (R (R (zp true [13,22,59] [] 0 0 (by decide)) u60 60) u78 78) u124 124),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R (R u92 Z1463 92) u124 124),(R (zp false [17,24] [46] 0 1 (by decide)) u82 82),(R (R u92 Z1463 92) u124 124),(R (R u92 Z1463 92) u124 124)⟩,⟨bk107.2.1.1.2.1.1,(zp false [9,24,29] [] 0 0 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩⟩,⟨⟨Z268,(m.conC 5 (by decide)),Z268,Z268⟩,⟨Z1071,(R (zp true [19,26,47] [] 0 0 (by decide)) u48 48),Z1071,Z1071⟩,⟨Z1610,(zp false [39,54] [46] 0 1 (by decide)),Z1610,Z1610⟩,⟨bk49.1.1.2.2.2.2,(R (zp false [15,29,54] [] 0 0 (by decide)) u16 16),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩⟩,⟨⟨Z385,(zb 62 2 (by decide)),Z385,Z385⟩,⟨Z1163,(R (R (R (zp true [25,47,59] [] 0 0 (by decide)) u48 48) u60 60) u124 124),Z1163,Z1163⟩,⟨Z1879,(zp false [3,29,39] [] 0 0 (by decide)),Z1879,Z1879⟩,⟨bk113.2.2.1.2.1,(zp false [18,23,30] [] 0 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),(zp true [7,26,28] [] 0 0 (by decide)),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1276,(zp false [5,18] [46] 0 1 (by decide)),Z1276,Z1276⟩,⟨Z2044,(zp false [5,23,57] [] 0 0 (by decide)),Z2044,Z2044⟩,⟨(R (R Z2968 u60 60) u62 62),(zp false [29,39,54] [] 0 0 (by decide)),(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩⟩,⟨⟨⟨Z154,(zb 14 3 (by decide)),Z154,Z154⟩,⟨Z907,(zp true [14,19,28] [] 0 0 (by decide)),Z907,Z907⟩,⟨Z1501,(zp false [18,51] [46] 0 1 (by decide)),Z1501,Z1501⟩,⟨(R Z2294 u124 124),(R (R (zp false [15,17,29] [] 0 0 (by decide)) u16 16) u82 82),(R Z2294 u124 124),(R Z2294 u124 124)⟩⟩,⟨⟨(R Z299 u78 78),(zb 37 3 (by decide)),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1100,(R (R (zp true [19,38,59] [] 0 0 (by decide)) u60 60) u124 124),Z1100,Z1100⟩,⟨(R Z1675 u128 128),(zp false [3,6,20] [] 0 0 (by decide)),(R Z1675 u128 128),(R Z1675 u128 128)⟩,⟨bk113.1.1.1.1.1,(R (zp false [15,53,57] [] 0 0 (by decide)) u16 16),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩⟩,⟨⟨Z402,(zp true [22,28] [16] 1 0 (by decide)),Z402,Z402⟩,⟨Z1184,(R (R (R (zp true [28,31,59] [] 0 0 (by decide)) u32 32) u60 60) u124 124),Z1184,Z1184⟩,⟨bk109.1.1.2.2.2.2,(zp false [5,6,29] [] 0 0 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨(R u126 Z2778 126),(zp false [20,23,29] [] 0 0 (by decide)),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R u92 Z611 92),(R (R (zp true [7,38,59] [] 0 0 (by decide)) u60 60) u124 124),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨Z1313,(zp false [6,18] [46] 0 1 (by decide)),Z1313,Z1313⟩,⟨Z2077,(R (zp false [6,15,29] [] 0 0 (by decide)) u16 16),Z2077,Z2077⟩,(R u126 bk109.2.2.1.2.2.2 126)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(m.conC 0 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨Z724,(R (R (zp true [11,25,59] [] 0 0 (by decide)) u60 60) u124 124),Z724,Z724⟩,⟨Z1371,(zp false [9,30] [46] 0 1 (by decide)),Z1371,Z1371⟩,⟨Z2175,(R (zp false [9,15,20] [] 0 0 (by decide)) u16 16),Z2175,Z2175⟩⟩,⟨⟨Z191,(zb 21 3 (by decide)),Z191,Z191⟩,⟨Z992,(R (R (zp true [14,26,59] [] 0 0 (by decide)) u60 60) u124 124),Z992,Z992⟩,⟨(R Z1544 u62 62),(zp false [20,57] [40] 1 0 (by decide)),(R Z1544 u62 62),(R Z1544 u62 62)⟩,⟨bk109.2.1.2.1.1,(R (zp false [15,20,24] [] 0 0 (by decide)) u16 16),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩⟩,⟨⟨Z345,(zb 44 1 (by decide)),Z345,Z345⟩,⟨Z1125,(R (R (zp true [22,25,59] [] 0 0 (by decide)) u60 60) u124 124),Z1125,Z1125⟩,⟨Z1782,(R (zp false [3,15,54] [] 0 0 (by decide)) u16 16),Z1782,Z1782⟩,⟨bk49.2.1.2.1.2.1,(R (zp false [17,23,30] [] 0 0 (by decide)) u82 82),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨Z484,(zp true [7,11,35] [] 0 0 (by decide)),Z484,Z484⟩,⟨Z1207,(R (R (zp true [37,38,59] [] 0 0 (by decide)) u60 60) u124 124),Z1207,Z1207⟩,⟨Z1981,(R (zp false [5,17,24] [] 0 0 (by decide)) u82 82),Z1981,Z1981⟩,⟨(R u56 Z2844 56),(zp false [23,24,39] [] 0 0 (by decide)),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 5 5 (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨Z811,(R (zp true [13,14,26] [] 0 0 (by decide)) u78 78),Z811,Z811⟩,⟨(R u92 Z1441 92),(R (zp false [15,53] [40] 1 0 (by decide)) u16 16),(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨bk43.1.2.1.2.2.2,(R (zp false [9,17,53] [] 0 0 (by decide)) u82 82),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 26 2 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨(R u92 Z1033 92),(zp true [19,22,28] [] 0 0 (by decide)),(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨(R u63 Z1588 63),(zp false [29,30] [46] 0 1 (by decide)),(R u63 Z1588 63),(R u63 Z1588 63)⟩,⟨Z2479,(R (zp false [15,23,57] [] 0 0 (by decide)) u16 16),Z2479,Z2479⟩⟩,⟨⟨Z366,(m.conC 9 (by decide)),Z366,Z366⟩,⟨Z1151,(R (R (R (zp true [22,47,59] [] 0 0 (by decide)) u48 48) u60 60) u124 124),Z1151,Z1151⟩,⟨Z1856,(zp false [3,20,29] [] 0 0 (by decide)),Z1856,Z1856⟩,⟨Z2670,(R (zp false [17,30,51] [] 0 0 (by decide)) u82 82),Z2670,Z2670⟩⟩,⟨⟨bk43.1.1.1.2.2.2,(zp true [7,19,35] [] 0 0 (by decide)),bk43.1.1.1.2.2.2,bk43.1.1.1.2.2.2⟩,⟨Z1244,(zp false [3,39] [40] 1 0 (by decide)),Z1244,Z1244⟩,⟨(R Z2017 u47 47),(zp false [5,20,51] [] 0 0 (by decide)),(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨(R u64 (R u56 Z2860 56) 64),(zp false [24,29,30] [] 0 0 (by decide)),(R u64 (R u56 Z2860 56) 64),(R u64 (R u56 Z2860 56) 64)⟩⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(zb 11 3 (by decide)),bk1.2.1.1.1.2.2,bk1.2.1.1.1.2.2⟩,⟨(R u49 bk1.2.1.1.1.1 49),(R (R (zp true [13,28,31] [] 0 0 (by decide)) u32 32) u78 78),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1467,(R (zp false [17,39] [46] 0 1 (by decide)) u82 82),Z1467,Z1467⟩,⟨bk107.2.1.1.2.1.2,(zp false [9,29,54] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩⟩,⟨⟨Z276,(zb 33 2 (by decide)),Z276,Z276⟩,⟨Z1082,(zp true [19,28,38] [] 0 0 (by decide)),Z1082,Z1082⟩,⟨(R Z1621 u127 127),(zp false [53,57] [46] 0 1 (by decide)),(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨bk113.1.1.1.2.2.2,(R (zp false [15,30,53] [] 0 0 (by decide)) u16 16),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩⟩,⟨⟨Z390,(R (R (zp true [7,59] [32] 0 1 (by decide)) u60 60) u124 124),Z390,Z390⟩,⟨Z1167,(R (R (zp true [26,31,47] [] 0 0 (by decide)) u32 32) u48 48),Z1167,Z1167⟩,⟨Z1883,(zp false [3,30,39] [] 0 0 (by decide)),Z1883,Z1883⟩,⟨bk113.2.2.1.2.2.2,(zp false [18,24,30] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R (R (zp true [7,28,59] [] 0 0 (by decide)) u60 60) u124 124),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1286,(zp false [5,23] [46] 0 1 (by decide)),Z1286,Z1286⟩,⟨Z2049,(zp false [5,29,51] [] 0 0 (by decide)),Z2049,Z2049⟩,⟨(R u126 Z2989 126),(zp false [30,51,53] [] 0 0 (by decide)),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩⟩,⟨⟨⟨Z161,(zb 17 1 (by decide)),Z161,Z161⟩,⟨Z958,(R (zp true [14,19,47] [] 0 0 (by decide)) u48 48),Z958,Z958⟩,⟨Z1507,(zp false [20,23] [40] 1 0 (by decide)),Z1507,Z1507⟩,⟨bk45.1.2.2.1.1,(R (R (zp false [15,17,51] [] 0 0 (by decide)) u16 16) u82 82),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩⟩,⟨⟨Z308,(zb 38 2 (by decide)),Z308,Z308⟩,⟨Z1104,(zp true [21,22,26] [] 0 0 (by decide)),Z1104,Z1104⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp false [3,6,39] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk49.1.2.1.2.2.1,(R (zp false [17,18,29] [] 0 0 (by decide)) u82 82),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩⟩,⟨⟨Z406,(zp true [26,28] [16] 1 0 (by decide)),Z406,Z406⟩,⟨Z1188,(R (R (zp true [28,41,59] [] 0 0 (by decide)) u60 60) u124 124),Z1188,Z1188⟩,⟨Z1943,(zp false [5,9,29] [] 0 0 (by decide)),Z1943,Z1943⟩,⟨(R u63 (R u56 Z2789 56) 63),(zp false [20,23,53] [] 0 0 (by decide)),(R u63 (R u56 Z2789 56) 63),(R u63 (R u56 Z2789 56) 63)⟩⟩,⟨⟨bk45.1.1.1.1.2.1,(R (zp true [11,13,19] [] 0 0 (by decide)) u78 78),bk45.1.1.1.1.2.1,bk45.1.1.1.1.2.1⟩,⟨Z1317,(zp false [6,29] [40] 1 0 (by decide)),Z1317,Z1317⟩,⟨Z2084,(R (zp false [6,15,57] [] 0 0 (by decide)) u16 16),Z2084,Z2084⟩,(R u126 (zu 61 1 [60,57,29] (by decide)) 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
