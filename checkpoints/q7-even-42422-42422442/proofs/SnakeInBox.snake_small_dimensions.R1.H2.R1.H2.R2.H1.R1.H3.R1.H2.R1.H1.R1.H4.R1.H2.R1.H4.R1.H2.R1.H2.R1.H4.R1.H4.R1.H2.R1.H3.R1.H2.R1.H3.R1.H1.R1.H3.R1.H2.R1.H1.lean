import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s36695 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9408965512754617893054) (lf 7010609499510527197192) (lf 57349)) (node (lf 56628540137479) (lf 123156241842222) (lf 129754989428796) (lf 56628540137479)) (node (lf 125907840311429) (lf 837756396002148382) (lf 125907840311429) (lf 125907840311429)) (node (lf 778271) (lf 1008918473160097844) (lf 778271) (lf 778271))) (node (node (lf 84122371432581) (lf 3408183) (lf 8707628891700623392780) (lf 84122371432581)) (node (lf 34637904994347) (lf 1117009268907638868) (lf 8707718976887310499876) (lf 34637904994347)) (node (lf 100344827885064449117683724) (lf 9372062969021915398174) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 9076870068535266164902) (lf 8855446071655795523656) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 79724190736521) (lf 3162479) (lf 8707691943194918322190) (lf 79724190736521)) (node (lf 64325255864357) (lf 1143993478645399568) (lf 7674692304856976687146) (lf 64325255864357)) (node (lf 114912858284177) (lf 3490037804) (lf 114912858284177) (lf 114912858284177)) (node (lf 132507192058063) (lf 14161510460) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 101715094462601) (lf 107212987269150) (lf 7674674278363839266836) (lf 101715094462601)) (node (lf 138001394393267) (lf 1008889885857480728) (lf 8560172056890246201400) (lf 138001394393267)) (node (lf 2023575) (lf 109955995041838) (lf 2023575) (lf 2023575)) (node (lf 8523817079) (lf 8559919828922833928200) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 7158066364012550996100) (lf 3293443) (lf 6789041407241773760524) (lf 7158066364012550996100)) (node (lf 57727649128487) (lf 131954482479156) (lf 6789149506826970382372) (lf 57727649128487)) (node (lf 8486430125394151096454) (lf 1080950779504066590) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1925349) (lf 1144046255204073524) (lf 1925349) (lf 1925349))) (node (node (lf 11476787339) (lf 3227973) (lf 8560117989505461846028) (lf 11476787339)) (node (lf 61027123585063) (lf 7379382255796850196496) (lf 6789194543922755797030) (lf 61027123585063)) (node (lf 8707854109071898132676) (lf 109955994992680) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 136905372803301) (lf 9150539936938691559502) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 3422724115) (lf 3375485) (lf 9003074035555431710734) (lf 3422724115)) (node (lf 93696104730989123407855654) (lf 7822257235954015617040) (lf 6789203556619568693296) (lf 93696104730989123407855654)) (node (lf 8855446076609906966672) (lf 123151745187884) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 7584210993) (lf 1044957720103157796) (lf 7584210993) (lf 7584210993))) (node (node (lf 10671579283) (lf 13086588968) (lf 114360215797796) (lf 10671579283)) (node (lf 1548475) (lf 900803493190025240) (lf 8707908141265799938108) (lf 1548475)) (node (lf 14564368537) (lf 1080966172666970158) (lf 14564368537) (lf 14564368537)) (node (lf 2039929) (lf 9002650693891923230728) (lf 2039929) (lf 2039929)))) (node (node (node (lf 13221666949) (lf 3424537) (lf 103363488743436) (lf 13221666949)) (node (lf 32438747504683) (lf 1116999922186387510) (lf 9002776810074652622884) (lf 32438747504683)) (node (lf 128107132035269) (lf 927828389891833886) (lf 128107132035269) (lf 128107132035269)) (node (lf 7315726437) (lf 9150666024534118629430) (lf 7315726437) (lf 7315726437))) (node (node (lf 1171471) (lf 3457359) (lf 6936642382528994508814) (lf 1171471)) (node (lf 11216124826914795094032) (lf 9150296708473952649232) (lf 8707691956389057855526) (lf 11216124826914795094032)) (node (lf 8781650092566125297862) (lf 837769590141796392) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 15906726091) (lf 1004392885984198664) (lf 15906726091) (lf 15906726091))) (node (node (lf 117108257235091) (lf 819744752043212816) (lf 6567779561946705330196) (lf 117108257235091)) (node (lf 1515577) (lf 7822347307946563190800) (lf 8781496952580097933360) (lf 1515577)) (node (lf 134704738771141) (lf 954865381221548076) (lf 134704738771141) (lf 134704738771141)) (node (lf 132507057660081) (lf 950360688390766642) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 120958896734348) (lf 139648916504616) (lf 101166478721066) (lf 120958896734348)) (node (lf 17114325175) (lf 9150404799263056248856) (lf 17114325175) (lf 17114325175)) (node (lf 104576584825608356753915930) (lf 1008919572671741998) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1121531563521933528) (lf 6567779555349635563528) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 1122313) (lf 3227943) (lf 8560027917512914272268) (lf 1122313)) (node (lf 33538124898317) (lf 1080973874818842696) (lf 8781451909986754379812) (lf 33538124898317)) (node (lf 13893214411) (lf 8855337962174994251806) (lf 13893214411) (lf 13893214411)) (node (lf 16443547845) (lf 9150593969139103825978) (lf 16443547845) (lf 16443547845))) (node (node (lf 927828394321764486) (lf 3490139) (lf 6936714440123032567822) (lf 927828394321764486)) (node (lf 1089973376418857106) (lf 918813493921415184) (lf 7010555475006696325162) (lf 1089973376418857106)) (node (lf 53331750395977) (lf 1080973869248479272) (lf 53331750395977) (lf 53331750395977)) (node (lf 1080994218402152652) (lf 1004406080526581774) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 10671546515) (lf 107212584615960) (lf 8707628896098669903892) (lf 10671546515)) (node (lf 16711622809) (lf 711652306961285144) (lf 8560136024794692288562) (lf 16711622809)) (node (lf 581655) (lf 1008919572671741996) (lf 581655) (lf 581655)) (node (lf 2007157) (lf 1004417078730031164) (lf 2007157) (lf 2007157))) (node (node (lf 352291) (lf 131952334995500) (lf 134152230699056) (lf 352291)) (node (lf 565315) (lf 9150503878454858579992) (lf 565315) (lf 565315)) (node (lf 1810525) (lf 1116992771199516724) (lf 1810525) (lf 1810525)) (node (lf 1144052310303654074) (lf 7010528434717234380808) (lf 1144052310303654074) (lf 1144052310303654074))))) (node (node (node (node (lf 1204357) (lf 8523817073) (lf 8707709954294892953608) (lf 1204357)) (node (lf 127005875298439) (lf 136352529055790) (lf 129755123646526) (lf 127005875298439)) (node (lf 8412670170696942895236) (lf 1008893184392364062) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1826975) (lf 1008919572671742004) (lf 1826975) (lf 1826975))) (node (node (lf 900799099506311300) (lf 3522871) (lf 6789194529629104635916) (lf 900799099506311300)) (node (lf 26941189316623) (lf 1117015865977405536) (lf 8707800041680603316260) (lf 26941189316623)) (node (lf 114912724082829) (lf 102258474057768) (lf 114912724082829) (lf 114912724082829)) (node (lf 66528037642281) (lf 7822347340931912024140) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 114910844559503) (lf 3342703) (lf 7674692289463813898254) (lf 114910844559503)) (node (lf 64325524299797) (lf 927820693310439440) (lf 9002857878166480322602) (lf 64325524299797)) (node (lf 123709085556937) (lf 112155286683692) (lf 123709085556937) (lf 123709085556937)) (node (lf 9372026984762366017742) (lf 16376389748) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 828746454143238280) (lf 819744752982736926) (lf 9002857866071852417044) (lf 828746454143238280)) (node (lf 105015911211163) (lf 83565971079192) (lf 8560145037491505184828) (lf 105015911211163)) (node (lf 5973385289) (lf 123151745187886) (lf 5973385289) (lf 5973385289)) (node (lf 8523800631) (lf 6051171642093026263048) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 4630585349) (lf 3326217) (lf 6051198665889813790732) (lf 4630585349)) (node (lf 31339370061861) (lf 139651063988276) (lf 8560036937906308562980) (lf 31339370061861)) (node (lf 57729259986953) (lf 819741997224280094) (lf 57729259986953) (lf 57729259986953)) (node (lf 1925351) (lf 9150422830154240180278) (lf 1925351) (lf 1925351))) (node (node (lf 7453250302387237781643) (lf 3293511) (lf 7231970430594467725324) (lf 7453250302387237781643)) (node (lf 91277957943850287122137102) (lf 8264825971336519286800) (lf 8560081975002093977638) (lf 91277957943850287122137102)) (node (lf 8707854107422429315212) (lf 131948911902760) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9150666052579048063176) (lf 9372026966613175435342) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 12013707411) (lf 3506557) (lf 96766955749396) (lf 12013707411)) (node (lf 101717107957927) (lf 7527172381168909221904) (lf 9002812845468741419056) (lf 101717107957927)) (node (lf 942163) (lf 837769590141796396) (lf 942163) (lf 942163)) (node (lf 7584161873) (lf 1099000915631702052) (lf 7584161873) (lf 7584161873))) (node (node (lf 10403094669) (lf 13086654504) (lf 134151425392676) (lf 10403094669)) (node (lf 69823216705591) (lf 1116976278525034520) (lf 9003074060844199149628) (lf 69823216705591)) (node (lf 16711885001) (lf 927851479636181038) (lf 16711885001) (lf 16711885001)) (node (lf 8121131113) (lf 93467615510536) (lf 8121131113) (lf 8121131113)))) (node (node (node (lf 2617319431) (lf 3359007) (lf 127552744914956) (lf 2617319431)) (node (lf 102266058326154) (lf 918841538850160698) (lf 7010555471708161441828) (lf 102266058326154)) (node (lf 128107132035209) (lf 1116979577059967006) (lf 128107132035209) (lf 128107132035209)) (node (lf 7315693637) (lf 7600959380553625829434) (lf 7315693637) (lf 7315693637))) (node (node (lf 43433863667727) (lf 3391829) (lf 96766553096206) (lf 43433863667727)) (node (lf 32439284441139) (lf 900799095143464976) (lf 7674692302657953431590) (lf 32439284441139)) (node (lf 8781650092016033906830) (lf 1080963973643681832) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040943787) (lf 1044957718224109576) (lf 16040943787) (lf 16040943787))) (node (node (lf 117108257235077) (lf 954852740864573456) (lf 7674584206371291693076) (lf 117108257235077)) (node (lf 31339772715033) (lf 9371873810140984098832) (lf 8707746005082144538672) (lf 31339772715033)) (node (lf 9003002018649834406084) (lf 1144016568389681196) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1085498367919390896) (lf 1062972119552196658) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10551960982613777399830) (lf 10939170860) (lf 114360618450986) (lf 10551960982613777399830)) (node (lf 140200551866527) (lf 8264979098121896673304) (lf 140200551866527) (lf 140200551866527)) (node (lf 2056413) (lf 1008922871206674478) (lf 2056413) (lf 2056413)) (node (lf 1121531562716496056) (lf 8707601867903835865096) (lf 1121531562716496056) (lf 1121531562716496056)))) (node (node (node (lf 22541666230281) (lf 3195179) (lf 6494001588452941152268) (lf 22541666230281)) (node (lf 26941055082509) (lf 954875282128011340) (lf 7674674287159932289060) (lf 26941055082509)) (node (lf 13893197963) (lf 7822338308443889827870) (lf 13893197963) (lf 13893197963)) (node (lf 1892455) (lf 9372062984415078187066) (lf 1892455) (lf 1892455))) (node (node (lf 26939175854093) (lf 3440993) (lf 6272640660667535507470) (lf 26939175854093)) (node (lf 31339638579221) (lf 1080943082922672144) (lf 8707655929791062081578) (lf 31339638579221)) (node (lf 53331750395921) (lf 1008918473160097832) (lf 53331750395921) (lf 53331750395921)) (node (lf 130307833233612) (lf 1004392886789505044) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 12282159239) (lf 878301993096364056) (lf 6936768486617095995412) (lf 12282159239)) (node (lf 34638576115755) (lf 7600770210677578252312) (lf 8707718984583891894322) (lf 34638576115755)) (node (lf 1827033) (lf 1008922871206674476) (lf 1827033) (lf 1827033)) (node (lf 7852433461) (lf 1071972722408276028) (lf 7852433461) (lf 7852433461))) (node (node (lf 1400995) (lf 139648916504620) (lf 129754318340146) (lf 1400995)) (node (lf 1663171) (lf 9150512885654113337368) (lf 1663171) (lf 1663171)) (node (lf 6241820749) (lf 1008908577555300404) (lf 6241820749) (lf 6241820749)) (node (lf 14020074998952721350716) (lf 6936768480020026228744) (lf 14020074998952721350716) (lf 14020074998952721350716))))) (node (node (node (node (lf 1204359) (lf 991329) (lf 9002893888271801679880) (lf 1204359)) (node (lf 1035927981061849222) (lf 107214597963828) (lf 134153572876356) (lf 1035927981061849222)) (node (lf 6912794631) (lf 86864908615710) (lf 6912794631) (lf 6912794631)) (node (lf 1013431976714764496) (lf 1008922871206674484) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 1138699) (lf 3391803) (lf 8560081960708442816524) (lf 1138699)) (node (lf 61026184060943) (lf 1144050657881211000) (lf 8781713118765142343716) (lf 61026184060943)) (node (lf 130306155323589) (lf 116553870049320) (lf 130306155323589) (lf 130306155323589)) (node (lf 108807751488355205487820840) (lf 8855392030659290234956) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 114910844559497) (lf 3342709) (lf 9002857862773317533710) (lf 114910844559497)) (node (lf 93091568025198314593222676) (lf 1116971880478572560) (lf 9002866885365735079978) (lf 93091568025198314593222676)) (node (lf 123709085556881) (lf 131948911902764) (lf 123709085556881) (lf 123709085556881)) (node (lf 1144046262788341966) (lf 1004399484933111844) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 972878684850667656) (lf 918841536971112478) (lf 91270471270436) (lf 972878684850667656)) (node (lf 9224227824150620029082) (lf 900803493190008856) (lf 7674728343549600366652) (lf 9224227824150620029082)) (node (lf 8120967257) (lf 837769590141796398) (lf 8120967257) (lf 8120967257)) (node (lf 16712130791) (lf 6567680476157833232392) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 9463472261) (lf 3457297) (lf 6789068428839538032652) (lf 9463472261)) (node (lf 57728185999397) (lf 918841538581725238) (lf 6567806592340562624548) (lf 57728185999397)) (node (lf 57729796874249) (lf 1008893184392413214) (lf 57729796874249) (lf 57729796874249)) (node (lf 1990891) (lf 8855355989767643299894) (lf 1990891) (lf 1990891))) (node (node (lf 9731940491) (lf 3457353) (lf 8781496932788888633356) (lf 9731940491)) (node (lf 62125695688749) (lf 711647908646338576) (lf 8560090982201348735014) (lf 62125695688749)) (node (lf 61028331806735) (lf 109955995041832) (lf 61028331806735) (lf 61028331806735)) (node (lf 1117024664621465800) (lf 9150666041026793046100) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 1220629) (lf 3473791) (lf 104463537258516) (lf 1220629)) (node (lf 105015642841255) (lf 8855337954478412857360) (lf 8707691961886615994416) (lf 105015642841255)) (node (lf 1990867) (lf 954863182198259756) (lf 1990867) (lf 1990867)) (node (lf 132507192107241) (lf 1004406082137194534) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14832279693) (lf 107214866432040) (lf 103365233573926) (lf 14832279693)) (node (lf 34638307647519) (lf 918817891967991832) (lf 8707908145663846449220) (lf 34638307647519)) (node (lf 761931) (lf 1144024264971190318) (lf 761931) (lf 761931)) (node (lf 8120901689) (lf 107761266884616) (lf 8120901689) (lf 8120901689)))) (node (node (node (lf 11208302727) (lf 3490079) (lf 6125057699778824273932) (lf 11208302727)) (node (lf 1053944578863022218) (lf 1008913531397734458) (lf 8781442902787499622436) (lf 1053944578863022218)) (node (lf 8560226109437932765320) (lf 8855256897381701435422) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 6778560549) (lf 8855355991966666555450) (lf 6778560549) (lf 6778560549))) (node (node (lf 113809185431687) (lf 3539285) (lf 107761669537806) (lf 113809185431687)) (node (lf 92484965266054652776169490) (lf 1008885487810969616) (lf 9002857875967457067046) (lf 92484965266054652776169490)) (node (lf 62127843434573) (lf 954865381221548072) (lf 62127843434573) (lf 62127843434573)) (node (lf 1941613) (lf 950356287794053132) (lf 1941613) (lf 1941613))) (node (node (lf 2080579607) (lf 1080943082922860560) (lf 6789149498030877360148) (lf 2080579607)) (node (lf 66524279119913) (lf 9371900831738748370960) (lf 6936804531906789441586) (lf 66524279119913)) (node (lf 9003002017000365523092) (lf 1008916274136809516) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7852679219) (lf 1044957721445335096) (lf 7852679219) (lf 7852679219))) (node (node (lf 105014031999119) (lf 102265520603180) (lf 134151828045866) (lf 105014031999119)) (node (lf 12819341489) (lf 7600959361861928157208) (lf 12819341489) (lf 12819341489)) (node (lf 1826971) (lf 1117015860944044078) (lf 1826971) (lf 1826971)) (node (lf 1007675) (lf 6789149491433807593480) (lf 1007675) (lf 1007675)))) (node (node (node (lf 79791760533807327459983364) (lf 3178801) (lf 6494019602851450667020) (lf 79791760533807327459983364)) (node (lf 59926672416781) (lf 1117004870861127756) (lf 9002839860469435924516) (lf 59926672416781)) (node (lf 59928551710789) (lf 9150512888952648220702) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040927463) (lf 8855355999663247949896) (lf 16040927463) (lf 16040927463))) (node (node (lf 44533509398543) (lf 3539297) (lf 7010528438015769264142) (lf 44533509398543)) (node (lf 64325524299827) (lf 819734300642885648) (lf 7010564482205951082538) (lf 64325524299827)) (node (lf 62127843385361) (lf 1080980466318344232) (lf 62127843385361) (lf 62127843385361)) (node (lf 69826572574767) (lf 11006631972) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10330428896601853558792) (lf 927848735823216664) (lf 6789203541226405904404) (lf 10330428896601853558792)) (node (lf 94905178124558541550665754) (lf 83565836828696) (lf 9003056040948131495986) (lf 94905178124558541550665754)) (node (lf 1728711) (lf 1080987063388209196) (lf 1728711) (lf 1728711)) (node (lf 1117027414004498644) (lf 1099008066416705644) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 88255274414891845003001860) (lf 100066497314862) (lf 107764488110136) (lf 88255274414891845003001860)) (node (lf 97926681079912863791333380) (lf 9150593950447406153752) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15101305037) (lf 918844280247222324) (lf 15101305037) (lf 15101305037)) (node (lf 69826975227967) (lf 6936777487219280986120) (lf 69826975227967) (lf 69826975227967))))) (node (node (node (node (lf 1335435) (lf 3187075) (lf 9003074032256896827400) (lf 1335435)) (node (lf 22542605918217) (lf 113262784528436) (lf 134156257230956) (lf 22542605918217)) (node (lf 13490512007) (lf 918821190502809630) (lf 13490512007) (lf 13490512007)) (node (lf 843877) (lf 1080987063388209204) (lf 843877) (lf 843877))) (node (node (lf 10403029131) (lf 3350935) (lf 6936777489418304241676) (lf 10403029131)) (node (lf 34637770743823) (lf 684626311284719632) (lf 6936741474914936373286) (lf 34637770743823)) (node (lf 130306155323533) (lf 139646432804904) (lf 130306155323533) (lf 130306155323533)) (node (lf 108807751488355205353373736) (lf 9150666036628746534988) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 936845489248256140) (lf 3449251) (lf 7674728318260832927758) (lf 936845489248256140)) (node (lf 34638441930791) (lf 8855256889685120040976) (lf 9002947950159027896362) (lf 34638441930791)) (node (lf 132505178546321) (lf 102258474123308) (lf 132505178546321) (lf 132505178546321)) (node (lf 7584211053) (lf 1004403882979688484) (lf 7584211053) (lf 7584211053))) (node (node (lf 1302683) (lf 1080971123556745246) (lf 101166076067876) (lf 1302683)) (node (lf 33539064504365) (lf 1080947480969183256) (lf 8560226102284798001212) (lf 33539064504365)) (node (lf 8120901657) (lf 1080963973643681838) (lf 8120901657) (lf 8120901657)) (node (lf 17114783975) (lf 7231763262812585050120) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 10000375941) (lf 3277077) (lf 91268860657676) (lf 10000375941)) (node (lf 57727649128457) (lf 1008913531129298998) (lf 7674611236765148987428) (lf 57727649128457)) (node (lf 99135754527527676485861384) (lf 819741997224329246) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1990819) (lf 8855392018564662329398) (lf 1990819) (lf 1990819))) (node (node (lf 112709673787525) (lf 3490125) (lf 8707800028486463782924) (lf 112709673787525)) (node (lf 26941055115281) (lf 7526983229984559317008) (lf 6936804525309719674918) (lf 26941055115281)) (node (lf 100949364644900102929432590) (lf 123151745187880) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7315742763) (lf 9372026976508780085344) (lf 7315742763) (lf 7315742763))) (node (node (lf 83418980840614172431630340) (lf 878288798419763216) (lf 134150351650836) (lf 83418980840614172431630340)) (node (lf 9076653869361651925142) (lf 8265060158517142978576) (lf 7231970450385677025328) (lf 9076653869361651925142)) (node (lf 102762974726248130400632900) (lf 1144014369366392876) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507192074417) (lf 1004400585250062384) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 120956615032972) (lf 123158389325864) (lf 130853024677926) (lf 120956615032972)) (node (lf 12819325111) (lf 1116976278525083672) (lf 9003074085033454960744) (lf 12819325111)) (node (lf 679963) (lf 1080976068271767598) (lf 679963) (lf 679963)) (node (lf 136905641238745) (lf 134149546344456) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 13355835527) (lf 3309861) (lf 6789140486433576091660) (lf 13355835527)) (node (lf 59926672416811) (lf 1144021520219095098) (lf 7010564478907416199204) (lf 59926672416811)) (node (lf 1663051) (lf 8855274911780210950174) (lf 1663051) (lf 1663051)) (node (lf 15638241445) (lf 9371873833230728282170) (lf 15638241445) (lf 15638241445))) (node (node (lf 711647915559436422) (lf 3473751) (lf 134149948997646) (lf 711647915559436422)) (node (lf 837769598262853778) (lf 79167924568080) (lf 9003056034351061729318) (lf 837769598262853778)) (node (lf 44535523123217) (lf 918844280247222312) (lf 44535523123217) (lf 44535523123217)) (node (lf 62129722466349) (lf 1004407179904008204) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 10268893331) (lf 1144021517400522768) (lf 6567806583544469602324) (lf 10268893331)) (node (lf 11511308765289750364200) (lf 9150666003643397701648) (lf 8707691962986127622194) (lf 11511308765289750364200)) (node (lf 729111) (lf 1008918473160097836) (lf 729111) (lf 729111)) (node (lf 16443662515) (lf 950363987596787772) (lf 16443662515) (lf 16443662515))) (node (node (lf 999903581552427150) (lf 112163272884268) (lf 107763951239216) (lf 999903581552427150)) (node (lf 12752224440) (lf 9371846792941266337816) (lf 12752224440) (lf 12752224440)) (node (lf 2056395) (lf 1144050653250650158) (lf 2056395) (lf 2056395)) (node (lf 17114816747) (lf 8707610875103090622472) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 79791760605869320014209028) (lf 3424565) (lf 7010528436916257636364) (lf 79791760605869320014209028)) (node (lf 59927477723149) (lf 1117005970372755534) (lf 8560136017098110894116) (lf 59927477723149)) (node (lf 59929625468997) (lf 9150593953745941037086) (lf 59929625468997) (lf 59929625468997)) (node (lf 16577847527) (lf 9150512912042392404040) (lf 16577847527) (lf 16577847527))) (node (node (lf 44533509398537) (lf 3178857) (lf 6936804512115580141582) (lf 44533509398537)) (node (lf 33538930286629) (lf 954842291477266448) (lf 8707691958588081111082) (lf 33538930286629)) (node (lf 123709085573325) (lf 1144037459110920232) (lf 123709085573325) (lf 123709085573325)) (node (lf 110620845065368920025317422) (lf 14161412144) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10330573028832560988168) (lf 1144021517937393688) (lf 8707664924895688933396) (lf 10330573028832560988168)) (node (lf 105016045559963) (lf 837753097467265048) (lf 8781496956978144444472) (lf 105016045559963)) (node (lf 2023647) (lf 1144046255204073516) (lf 2023647) (lf 2023647)) (node (lf 134706416615636) (lf 6272523563778688778248) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 125355399856260) (lf 109964249595950) (lf 104466221613116) (lf 125355399856260)) (node (lf 125907840344261) (lf 9372062965723380514840) (lf 125907840344261) (lf 125907840344261)) (node (lf 1810637) (lf 1117002666804314164) (lf 1810637) (lf 1810637)) (node (lf 1148555360443678942) (lf 7231952413996934955016) (lf 1148555360443678942) (lf 1148555360443678942)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1040505) (lf 7231970428395444469768) (lf 77978150488493595035746308)) (node (lf 88859811084653856798556166) (lf 123158389325870) (lf 130854501072956) (lf 88859811084653856798556166)) (node (lf 8412670172896167502018) (lf 900806791724859422) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1843423) (lf 1080976068271767604) (lf 1843423) (lf 1843423))) (node (node (lf 110511187435657) (lf 3424567) (lf 8781415867995595816972) (lf 110511187435657)) (node (lf 26941189349391) (lf 1144030866671910996) (lf 8781505953182282924068) (lf 26941189349391)) (node (lf 100344827939109294114947084) (lf 3087368232) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1908841) (lf 9150666034429723279432) (lf 1908841) (lf 1908841))) (node (node (lf 97316511015053) (lf 3211631) (lf 9002839848374808018958) (lf 97316511015053)) (node (lf 64325255864341) (lf 837748699420852240) (lf 8560136020396645777450) (lf 64325255864341)) (node (lf 132506252353743) (lf 100059182383148) (lf 132506252353743) (lf 132506252353743)) (node (lf 140203907735759) (lf 14966816828) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 101715094446217) (lf 107212987285534) (lf 8707691946493453205524) (lf 101715094446217)) (node (lf 103916399583387) (lf 1080947480969150488) (lf 9003056044246666379320) (lf 103916399583387)) (node (lf 9076798002143725928598) (lf 112155286732846) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 8121147495) (lf 8707493781512778776584) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 1089541) (lf 3350935) (lf 6936615359831718608908) (lf 1089541)) (node (lf 31338833174537) (lf 136350381572148) (lf 6936723459416915230756) (lf 31338833174537)) (node (lf 1646665) (lf 1116979577059901470) (lf 1646665) (lf 1646665)) (node (lf 1990885) (lf 1144050653250650164) (lf 1990885) (lf 1990885))) (node (node (lf 13624270987) (lf 3260741) (lf 8707691942095406694412) (lf 13624270987)) (node (lf 61026049777679) (lf 7526956208386795044880) (lf 6936768496512700645414) (lf 61026049777679)) (node (lf 8117504253868195217548) (lf 113254932529192) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132506789388489) (lf 9371900865823608832078) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 82814444134824463330082835) (lf 3391869) (lf 90169885884436) (lf 82814444134824463330082835)) (node (lf 93696104730989123407855638) (lf 8855274904083629555728) (lf 6936777509209513541680) (lf 93696104730989123407855638)) (node (lf 8855446076609906933904) (lf 131948911951916) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 7584194665) (lf 1062965521542905892) (lf 7584194665) (lf 7584194665))) (node (node (lf 10671579275) (lf 10939121704) (lf 127554355527716) (lf 10671579275)) (node (lf 1564735) (lf 918817891967942680) (lf 8781695117560772362300) (lf 1564735)) (node (lf 15101272265) (lf 1116994970222805038) (lf 15101272265) (lf 15101272265)) (node (lf 8121147497) (lf 81372987424776) (lf 8121147497) (lf 8121147497)))) (node (node (node (lf 13221798021) (lf 3473689) (lf 104463000387596) (lf 13221798021)) (node (lf 25841543503883) (lf 1144014371850010678) (lf 6567833613938326896676) (lf 25841543503883)) (node (lf 114912455598217) (lf 954849988058710046) (lf 114912455598217) (lf 114912455598217)) (node (lf 7852597349) (lf 9372026953419035902006) (lf 7852597349) (lf 7852597349))) (node (node (lf 25840603766799) (lf 3539279) (lf 90169483231246) (lf 25840603766799)) (node (lf 16174686353) (lf 79167790317584) (lf 9002839861568947552294) (lf 16174686353)) (node (lf 8191291231262545068174) (lf 918834384642424872) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 15906726059) (lf 1004403881100640264) (lf 15906726059) (lf 15906726059))) (node (node (lf 14295408787) (lf 878301992559493136) (lf 6789140490831622602772) (lf 14295408787)) (node (lf 31339772813353) (lf 8265069165716397735952) (lf 9002857881465015205936) (lf 31339772813353)) (node (lf 134704738771093) (lf 1008908577555300396) (lf 134704738771093) (lf 134704738771093)) (node (lf 132506789224625) (lf 1004403883919212594) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1302559) (lf 139651063988264) (lf 103365502009386) (lf 1302559)) (node (lf 17114325151) (lf 7379535382582227583000) (lf 17114325151) (lf 17114325151)) (node (lf 1827037) (lf 1080977167783411758) (lf 1827037) (lf 1827037)) (node (lf 1121531563521933496) (lf 6789140484234552836104) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 40133315338247) (lf 3326247) (lf 8707601870102859120652) (lf 40133315338247)) (node (lf 59927477723179) (lf 1117002671837872200) (lf 9002812838871671652388) (lf 59927477723179)) (node (lf 15772262603) (lf 9150485867354883948574) (lf 15772262603) (lf 15772262603)) (node (lf 16443547813) (lf 9371954898024021098554) (lf 16443547813) (lf 16443547813))) (node (node (lf 927828394254614662) (lf 3318163) (lf 7010501416418004992014) (lf 927828394254614662)) (node (lf 8929061901273685835922) (lf 927820693310373904) (lf 7231916403891613597738) (lf 8929061901273685835922)) (node (lf 62127843418185) (lf 1117002666804314152) (lf 62127843418185) (lf 62127843418185)) (node (lf 131957302051044) (lf 1098956382189281294) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 12282159251) (lf 89620398587928) (lf 9002776801278559600660) (lf 12282159251)) (node (lf 136351858475160) (lf 711652307498156056) (lf 8781496953679609561138) (lf 136351858475160)) (node (lf 974871) (lf 1080977167783411756) (lf 974871) (lf 974871)) (node (lf 8121131093) (lf 1044951124644003900) (lf 8121131093) (lf 8121131093))) (node (node (lf 417827) (lf 131954482479148) (lf 101167015591986) (lf 417827)) (node (lf 581699) (lf 9371864807339775852568) (lf 581699) (lf 581699)) (node (lf 6510321749) (lf 1144014369366392884) (lf 6510321749) (lf 6510321749)) (node (lf 958573) (lf 7674611221371986198536) (lf 958573) (lf 958573))))) (node (node (node (node (lf 1335429) (lf 8523817057) (lf 8781496930589865377800) (lf 1335429)) (node (lf 100066766635142) (lf 139648916504622) (lf 130854635290686) (lf 100066766635142)) (node (lf 8412670172895966150788) (lf 1116979577059868702) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1843297) (lf 1080977167783411764) (lf 1843297) (lf 1843297))) (node (node (lf 900803497552822404) (lf 3178809) (lf 6936768482219049484300) (lf 900803497552822404)) (node (lf 61026184060967) (lf 1144037463741677664) (lf 9002947946860493013028) (lf 61026184060967)) (node (lf 130305886871749) (lf 109955994976296) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129453998121) (lf 8265069198701746569292) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 97316510998665) (lf 3482023) (lf 8560136005003482988558) (lf 97316510998665)) (node (lf 64324987297813) (lf 954842291477315600) (lf 7674701312056231444522) (lf 64324987297813)) (node (lf 132505178579145) (lf 113254932529196) (lf 132505178579145) (lf 132505178579145)) (node (lf 1144046262788374758) (lf 1004393987374891044) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 972861642219094152) (lf 878301993499017246) (lf 9002866873271107174420) (lf 972861642219094152)) (node (lf 138001528610987) (lf 83566373732376) (lf 8707718990081450033212) (lf 138001528610987)) (node (lf 8120901717) (lf 131948911951918) (lf 8120901717) (lf 8120901717)) (node (lf 7986798647) (lf 6124958618387998687240) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 2483200005) (lf 3244301) (lf 6272559594774731063308) (lf 2483200005)) (node (lf 26940786647049) (lf 837769597188259894) (lf 8707610890496253411364) (lf 26940786647049)) (node (lf 57729796874309) (lf 837756396002197534) (lf 57729796874309) (lf 57729796874309)) (node (lf 1990887) (lf 9371783759039157452854) (lf 1990887) (lf 1990887))) (node (node (lf 1155085) (lf 3375433) (lf 7674692288364302270476) (lf 1155085)) (node (lf 1450033) (lf 8855121781696298680336) (lf 6789203551122010554406) (lf 1450033)) (node (lf 8707854109071898083468) (lf 136347495284776) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1117024664621465828) (lf 9372062995410194464846) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 12013723795) (lf 3359103) (lf 97866467393556) (lf 12013723795)) (node (lf 135802102669491) (lf 7600959357463881646096) (lf 6936804530807277813808) (lf 135802102669491)) (node (lf 679955) (lf 900819985864507436) (lf 679955) (lf 679955)) (node (lf 7584161841) (lf 1004399485067329574) (lf 7584161841) (lf 7584161841))) (node (node (lf 12684845205) (lf 100066497314856) (lf 93469628776486) (lf 12684845205)) (node (lf 34638576082975) (lf 1143997876691910680) (lf 8781713133058793504830) (lf 34638576082975)) (node (lf 14564270233) (lf 1008916274136809518) (lf 14564270233) (lf 14564270233)) (node (lf 8121131065) (lf 96766150443016) (lf 8121131065) (lf 8121131065)))) (node (node (node (lf 2617368583) (lf 3408159) (lf 129751768203276) (lf 2617368583)) (node (lf 128655344099490) (lf 927848738104918074) (lf 7674638258362913259556) (lf 128655344099490)) (node (lf 128107668906121) (lf 1144001175226843166) (lf 128107668906121) (lf 128107668906121)) (node (lf 7315693605) (lf 8265042167208377647162) (lf 7315693605) (lf 7315693605))) (node (node (lf 87420906365067) (lf 3424597) (lf 101164599672846) (lf 87420906365067)) (node (lf 32439150206995) (lf 918813493921382416) (lf 8560136018197622521894) (lf 32439150206995)) (node (lf 1712209) (lf 1116992771199516712) (lf 1712209) (lf 1712209)) (node (lf 16846250155) (lf 950349690724188172) (lf 16846250155) (lf 16846250155))) (node (node (lf 14295408773) (lf 954870333050617872) (lf 8560027921910960783380) (lf 14295408773)) (node (lf 66524279136297) (lf 8265096187314162008080) (lf 9002947953457562779696) (lf 66524279136297)) (node (lf 8117540287063797563540) (lf 918844280247222316) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1085498367650955440) (lf 1098994319501459506) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 10551960982613777399822) (lf 13086654508) (lf 127554758180906) (lf 10551960982613777399822)) (node (lf 140200551833759) (lf 8855274908481676066840) (lf 140200551833759) (lf 140200551833759)) (node (lf 1810587) (lf 1117009263874179118) (lf 1810587) (lf 1810587)) (node (lf 1121530463204868280) (lf 9002749773083725561864) (lf 1121530463204868280) (lf 1121530463204868280)))) (node (node (node (lf 40133852274697) (lf 3244331) (lf 6789149493632830849036) (lf 40133852274697)) (node (lf 59926672416805) (lf 954875284275494988) (lf 8560118002699601379364) (lf 59926672416805)) (node (lf 15772246155) (lf 9150503881753393463326) (lf 15772246155) (lf 15772246155)) (node (lf 7449944167) (lf 7600977402648716738632) (lf 7449944167) (lf 7449944167))) (node (node (lf 44531361898509) (lf 3473761) (lf 6936723447322287325198) (lf 44531361898509)) (node (lf 64325255864371) (lf 1116971880478507024) (lf 9002803834970951778346) (lf 64325255864371)) (node (lf 62127843418129) (lf 1080976068271767592) (lf 62127843418129) (lf 62127843418129)) (node (lf 131957302001868) (lf 1062972117538930708) (lf 131957302001868) (lf 131957302001868))) (node (node (lf 6715326495144419672198) (lf 837759151089598488) (lf 7674638249566820237332) (lf 6715326495144419672198)) (node (lf 34638576050203) (lf 7822131139562495524888) (lf 8781505960878864318514) (lf 34638576050203)) (node (lf 1777863) (lf 1080980466318344236) (lf 1777863) (lf 1777863)) (node (lf 112434528969722038816768052) (lf 1071979319478042684) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1466531) (lf 139651063988268) (lf 134152364916786) (lf 1466531)) (node (lf 1613893) (lf 8855392002071987912728) (lf 1613893) (lf 1613893)) (node (lf 761941) (lf 1080966172666970164) (lf 761941) (lf 761941)) (node (lf 2089087) (lf 7010555456314998652936) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 1335431) (lf 925793) (lf 8707800026287440527368) (lf 1335431)) (node (lf 1035927981061849222) (lf 102265520603188) (lf 130855843250256) (lf 1035927981061849222)) (node (lf 98531217785703672605851654) (lf 819741997224263710) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 123709958095064) (lf 1080980466318344244) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 2885787659) (lf 3440955) (lf 8707655913298387664908) (lf 2885787659)) (node (lf 34637770743847) (lf 5829855753602429288464) (lf 9003074047650059616292) (lf 34637770743847)) (node (lf 114912724033677) (lf 123151745122344) (lf 114912724033677) (lf 114912724033677)) (node (lf 108807456308923179341512744) (lf 9150539935839179931724) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 792713258540826760) (lf 3252619) (lf 8560145012202737745934) (lf 792713258540826760)) (node (lf 1499191) (lf 1143993478645448720) (lf 8560172049193664806954) (lf 1499191)) (node (lf 132505178579089) (lf 136347495284780) (lf 132505178579089) (lf 132505178579089)) (node (lf 1144045712696983758) (lf 950357388916310052) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 972878684850651272) (lf 927848736225869854) (lf 93469494558756) (lf 972878684850651272)) (node (lf 9224227824150619963546) (lf 927825091356885016) (lf 8560172059089269456956) (lf 9224227824150619963546)) (node (lf 6510288921) (lf 900819985864507438) (lf 6510288921) (lf 6510288921)) (node (lf 16712130743) (lf 6789041405042750504968) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 10000343173) (lf 3522833) (lf 8707529812508821061644) (lf 10000343173)) (node (lf 57727112224777) (lf 927848737836482614) (lf 6789167521225479897124) (lf 57727112224777)) (node (lf 99135754527527676485877828) (lf 1080950779504082974) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1925315) (lf 9150503894947532996662) (lf 1925315) (lf 1925315))) (node (node (lf 112709673787531) (lf 3375437) (lf 9002857861673805905932) (lf 112709673787531)) (node (lf 26941189333009) (lf 711647908914774032) (lf 8707664934791293583398) (lf 26941189333009)) (node (lf 100949364644900102929465414) (lf 112155286732840) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1117024664621449416) (lf 9372026969911710318676) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 46730922074131) (lf 3506559) (lf 107762072190996) (lf 46730922074131)) (node (lf 105015642742935) (lf 9150485859658302554128) (lf 8781478938181588418608) (lf 105015642742935)) (node (lf 1728659) (lf 1008906378532012076) (lf 1728659) (lf 1728659)) (node (lf 132507192107217) (lf 1004399485335765034) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 14832607381) (lf 109964249595944) (lf 104464745218086) (lf 14832607381)) (node (lf 69823216672815) (lf 954846689523826712) (lf 8781713136357328388164) (lf 69823216672815)) (node (lf 761883) (lf 927853678659469358) (lf 761883) (lf 761883)) (node (lf 113643491687329514818043960) (lf 114358336749576) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 13355786375) (lf 3522847) (lf 6272631652368769122316) (lf 13355786375)) (node (lf 26941055131685) (lf 1080971125435793466) (lf 9002803831672416895012) (lf 26941055131685)) (node (lf 8560262138234951729288) (lf 9371765731446508404766) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15906709733) (lf 9150503897146556252218) (lf 15906709733) (lf 15906709733))) (node (node (lf 113810124972175) (lf 3359063) (lf 114358739402766) (lf 113810124972175)) (node (lf 92487031301390908245950482) (lf 1080943082922639376) (lf 8560145025396877279270) (lf 92487031301390908245950482)) (node (lf 44535523155985) (lf 1008908577555300392) (lf 44535523155985) (lf 44535523155985)) (node (lf 7315742765) (lf 1004399483322499084) (lf 7315742765) (lf 7315742765))) (node (node (lf 3691192343) (lf 1080971122617221136) (lf 6936723450620822208532) (lf 3691192343)) (node (lf 66524279119897) (lf 8855446040869469945872) (lf 7010591508201761865778) (lf 66524279119897)) (node (lf 729171) (lf 1080973869248479276) (lf 729171) (lf 729171)) (node (lf 111830139851395719213236274) (lf 1062972119954849848) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 999886538786652302) (lf 107214866432044) (lf 101166881374256) (lf 999886538786652302)) (node (lf 12819308721) (lf 7822320290746845429784) (lf 12819308721) (lf 12819308721)) (node (lf 1728715) (lf 1144037459110920238) (lf 1728715) (lf 1728715)) (node (lf 8523833459) (lf 6936723444023752441864) (lf 8523833459) (lf 8523833459)))) (node (node (node (lf 79791760605864921497911300) (lf 3162419) (lf 6567806579146423091212) (lf 79791760605864921497911300)) (node (lf 33538124849165) (lf 1144026468625399884) (lf 7010609514903689986084) (lf 33538124849165)) (node (lf 59928820162629) (lf 8855392005370522796062) (lf 59928820162629) (lf 59928820162629)) (node (lf 16577798375) (lf 9371864833728054919240) (lf 16577798375) (lf 16577798375))) (node (node (lf 26939175837705) (lf 3162467) (lf 8707628892800135020558) (lf 26939175837705)) (node (lf 29140480991253) (lf 837748699420803088) (lf 8707664936990316838954) (lf 29140480991253)) (node (lf 62128917192721) (lf 1117009263874179112) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129856700463) (lf 14966620196) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 10330573011789929414664) (lf 1008913529116033048) (lf 6936777493816350752788) (lf 10330573011789929414664)) (node (lf 94905178124558541550600218) (lf 83565971046424) (lf 9003074055346641010738) (lf 94905178124558541550600218)) (node (lf 2023635) (lf 1117015860944044076) (lf 2023635) (lf 2023635)) (node (lf 136355885498596) (lf 76974940848136) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 11074289796) (lf 107214597963822) (lf 127555697705016) (lf 11074289796)) (node (lf 97926681115941660810297348) (lf 9371954879332323426328) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1843421) (lf 954873077803057204) (lf 1843421) (lf 1843421)) (node (lf 115457101795695841518534718) (lf 9002812823478508863496) (lf 115457101795695841518534718) (lf 115457101795695841518534718))))) (node (node (node (node (lf 1597579) (lf 3227907) (lf 78074720927756) (lf 1597579)) (node (lf 57727112241189) (lf 116561319460916) (lf 6272640672762163413028) (lf 57727112241189)) (node (lf 15503843527) (lf 927828389891768350) (lf 15503843527) (lf 15503843527)) (node (lf 942183) (lf 1117015860944044084) (lf 942183) (lf 942183))) (node (node (lf 11476770955) (lf 3547567) (lf 8707664920497642422284) (lf 11476770955)) (node (lf 61027123585067) (lf 684626311687372816) (lf 7010528451209908797478) (lf 61027123585067)) (node (lf 130306960629957) (lf 3490037800) (lf 130306960629957) (lf 130306960629957)) (node (lf 136905372803303) (lf 9372026965513663807564) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 936845489248256136) (lf 3539321) (lf 8781532962685419290638) (lf 936845489248256136)) (node (lf 34638441930775) (lf 9150404794865009737744) (lf 8707908131370195288106) (lf 34638441930775)) (node (lf 132506252353681) (lf 109955995041836) (lf 132506252353681) (lf 132506252353681)) (node (lf 62129856946257) (lf 950362886474530852) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1269907) (lf 1116999920575774750) (lf 103365099356196) (lf 1269907)) (node (lf 4094124085) (lf 1116976278525018136) (lf 8707800054874742849596) (lf 4094124085)) (node (lf 15101272277) (lf 1116992771199516718) (lf 15101272277) (lf 15101272277)) (node (lf 17114783927) (lf 7674485120582419595272) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 11074117765) (lf 3326229) (lf 93467883945996) (lf 11074117765)) (node (lf 57728185999369) (lf 1080963977066709046) (lf 8560054952304818077732) (lf 57728185999369)) (node (lf 110514274869385) (lf 837756396002246686) (lf 110514274869385) (lf 110514274869385)) (node (lf 1597603) (lf 8855446061760190873654) (lf 1597603) (lf 1597603))) (node (node (lf 13758505101) (lf 3359055) (lf 8707908114877520871436) (lf 13758505101)) (node (lf 62125695672361) (lf 7600770206279531741200) (lf 7010591501604692099110) (lf 62125695672361)) (node (lf 100949364644899552838074382) (lf 131948911951912) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7449960491) (lf 9372063005305799114848) (lf 7449960491) (lf 7449960491))) (node (node (lf 10182981059645083369476) (lf 107212047761424) (lf 6125057704176870785044) (lf 10182981059645083369476)) (node (lf 9076626847213796245654) (lf 8855355968876922372112) (lf 7674692308155511570480) (lf 9076626847213796245654)) (node (lf 102762089264516544363790356) (lf 900822184887795756) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507191877809) (lf 1004403883784994864) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 120958896783508) (lf 131952334995496) (lf 134151559610406) (lf 120958896783508)) (node (lf 12819325087) (lf 7527091320773662916632) (lf 12819325087) (lf 12819325087)) (node (lf 1007691) (lf 1117004865827602478) (lf 1007691) (lf 1007691)) (node (lf 136905641238713) (lf 6125057697579801018376) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 11208417415) (lf 3326245) (lf 6936714439023520940044) (lf 11208417415)) (node (lf 33538124898341) (lf 918844288233209928) (lf 7674647265562168016932) (lf 33538124898341)) (node (lf 5302231115) (lf 9371783745845017919518) (lf 5302231115) (lf 5302231115)) (node (lf 16443613413) (lf 9150539925943575281722) (lf 16443613413) (lf 16443613413))) (node (node (lf 7600770206283894702214) (lf 3359067) (lf 6125057700878335901710) (lf 7600770206283894702214)) (node (lf 1089973376620322978) (lf 819734300642869264) (lf 6567833617236861780010) (lf 1089973376620322978)) (node (lf 62128917192783) (lf 927851479636181032) (lf 62128917192783) (lf 62128917192783)) (node (lf 7315497005) (lf 1062972117002059788) (lf 7315497005) (lf 7315497005))) (node (node (lf 10671562903) (lf 878288798956634136) (lf 6789167512429386874900) (lf 10671562903)) (node (lf 12416639129) (lf 9372026932528314974224) (lf 8781478939281100046386) (lf 12416639129)) (node (lf 680007) (lf 1080976068271767596) (lf 680007) (lf 680007)) (node (lf 16577880243) (lf 1004407183125233724) (lf 16577880243) (lf 16577880243))) (node (node (lf 8191210140077751713934) (lf 113262784528428) (lf 127555160834096) (lf 8191210140077751713934)) (node (lf 12752224432) (lf 7600977376260437671960) (lf 12752224432) (lf 12752224432)) (node (lf 1663131) (lf 837769590141796404) (lf 1663131) (lf 1663131)) (node (lf 17114816699) (lf 6494019600652427411464) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 84122371432583) (lf 3506485) (lf 7231889365801174908940) (lf 84122371432583)) (node (lf 90673421238059478307651620) (lf 1144027568137027662) (lf 8707709969688055742500) (lf 90673421238059478307651620)) (node (lf 59928551661581) (lf 9371954882630858309662) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040911015) (lf 9371873840927309676616) (lf 16040911015) (lf 16040911015))) (node (node (lf 10035389090457605750796) (lf 3211625) (lf 7010591488410552565774) (lf 10035389090457605750796)) (node (lf 33538930286613) (lf 1008885487811018768) (lf 9002839863767970807850) (lf 33538930286613)) (node (lf 132505178595533) (lf 1117024657037197352) (lf 132505178595533) (lf 132505178595533)) (node (lf 140203907735787) (lf 14966718512) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10330573028832560971784) (lf 89620801191966) (lf 9002812830075578630164) (lf 10330573028832560971784)) (node (lf 138001528627387) (lf 918817891967893528) (lf 9002857885863061717048) (lf 138001528627387)) (node (lf 1826967) (lf 1144050653250650156) (lf 1826967) (lf 1826967)) (node (lf 136355885383892) (lf 6493884492663606050824) (lf 136355885383892) (lf 136355885383892))) (node (node (lf 125355399856260) (lf 112163272884270) (lf 107764756545596) (lf 125355399856260)) (node (lf 117111478853765) (lf 86864371712030) (lf 117111478853765) (lf 117111478853765)) (node (lf 794719) (lf 1144024264971190324) (lf 794719) (lf 794719)) (node (lf 1148555360443547838) (lf 8560117987306438590472) (lf 1148555360443547838) (lf 1148555360443547838)))))) (node (node (node (node (node (lf 1106053) (lf 1040497) (lf 7674692286165279014920) (lf 1106053)) (node (lf 88859811120682653817520134) (lf 131954482479150) (lf 134153036005436) (lf 88859811120682653817520134)) (node (lf 7822338331541218279556) (lf 927828389891735582) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1827023) (lf 1117004865827602484) (lf 1827023) (lf 1827023))) (node (node (lf 684626317392527492) (lf 3473719) (lf 9002776796880513089548) (lf 684626317392527492)) (node (lf 61026184060971) (lf 1080987068958376032) (lf 9002866882067200196644) (lf 61026184060971)) (node (lf 100344827939109294114897932) (lf 3490021416) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 66527500755017) (lf 9372026963314640552008) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 97316511015049) (lf 3244399) (lf 7010609502809062080526) (lf 97316511015049)) (node (lf 33538661720085) (lf 900799095143563280) (lf 8707709972986590625834) (lf 33538661720085)) (node (lf 123709085573265) (lf 102258474074156) (lf 123709085573265) (lf 123709085573265)) (node (lf 140203773485263) (lf 15839420524) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 119309428007061) (lf 89620801290270) (lf 9002839851673342902292) (lf 119309428007061)) (node (lf 138001394393259) (lf 1116976278524985368) (lf 9003074058645175894072) (lf 138001394393259)) (node (lf 1777753) (lf 113254932578350) (lf 1777753) (lf 1777753)) (node (lf 8121147447) (lf 5460875831733246869512) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 872488965) (lf 3547567) (lf 8707502790911056789516) (lf 872488965)) (node (lf 57728185999399) (lf 136352529055796) (lf 7010510435711887654948) (lf 57728185999399)) (node (lf 57729259987013) (lf 1144001175226777630) (lf 57729259987013) (lf 57729259987013)) (node (lf 1876163) (lf 8264979114614571089974) (lf 1876163) (lf 1876163))) (node (node (lf 11476885643) (lf 3293509) (lf 9002839847275296391180) (lf 11476885643)) (node (lf 61027123585039) (lf 7600743184681767469072) (lf 7010555472807673069606) (lf 61027123585039)) (node (lf 8707800064226900869260) (lf 116553870065704) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 136904835899593) (lf 8855446074954330406990) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 10134659219) (lf 3416479) (lf 91269397528596) (lf 10134659219)) (node (lf 93696104730989123407757334) (lf 9150422809263519252496) (lf 7010564485504485965872) (lf 93696104730989123407757334)) (node (lf 8855446076609772716176) (lf 136347495333932) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 62129722695761) (lf 1062972118612672548) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12550660251) (lf 13086605352) (lf 129753378816036) (lf 12550660251)) (node (lf 34638576148527) (lf 1008889885857529880) (lf 9003056046445689634876) (lf 34638576148527)) (node (lf 16711950553) (lf 1144016568389681198) (lf 16711950553) (lf 16711950553)) (node (lf 8121147449) (lf 7674512142180183867400) (lf 8121147449) (lf 8121147449)))) (node (node (node (lf 1105927) (lf 3490073) (lf 107761535320076) (lf 1105927)) (node (lf 58827831877675) (lf 1144021519950659638) (lf 6789194542823244169252) (lf 58827831877675)) (node (lf 128106595131529) (lf 1008893184392462366) (lf 128106595131529) (lf 128106595131529)) (node (lf 7047258181) (lf 9372062982216054931510) (lf 7047258181) (lf 7047258181))) (node (node (lf 43432789811215) (lf 3244369) (lf 91268994875406) (lf 43432789811215)) (node (lf 16107577488) (lf 79167924535312) (lf 7010609516003201613862) (lf 16107577488)) (node (lf 8781650092566125297806) (lf 954863182198259752) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16846282987) (lf 950362884595482632) (lf 16846282987) (lf 16846282987))) (node (node (lf 10268876933) (lf 878304191582781456) (lf 6936714443421567451156) (lf 10268876933)) (node (lf 31339772813337) (lf 8855364976076177129488) (lf 8707718983484380266544) (lf 31339772813337)) (node (lf 121510330671253) (lf 1080966172666970156) (lf 121510330671253) (lf 121510330671253)) (node (lf 1085498367919587536) (lf 950363986925699122) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 34636696870935) (lf 10939121708) (lf 104465013653546) (lf 34636696870935)) (node (lf 105015911309471) (lf 7527109335172172431384) (lf 105015911309471) (lf 105015911309471)) (node (lf 1810643) (lf 1117005965339246638) (lf 1810643) (lf 1810643)) (node (lf 1121531563521802424) (lf 6936714436824497684488) (lf 1121531563521802424) (lf 1121531563521802424)))) (node (node (node (lf 40133852209159) (lf 3457321) (lf 8781388846397831544844) (lf 40133852209159)) (node (lf 59926403964941) (lf 1144024269602144328) (lf 6936804524210208047140) (lf 59926403964941)) (node (lf 13758980235) (lf 9371846796239801221150) (lf 13758980235) (lf 13758980235)) (node (lf 15369543845) (lf 9150666026733141884986) (lf 15369543845) (lf 15369543845))) (node (node (lf 1187857) (lf 3375457) (lf 8707601871202370748430) (lf 1187857)) (node (lf 33538930286643) (lf 954842291477250064) (lf 7674638261661448142890) (lf 33538930286643)) (node (lf 44535388905489) (lf 1144024264971190312) (lf 44535388905489) (lf 44535388905489)) (node (lf 1080994218402152652) (lf 14161182740) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 10671546503) (lf 107212584632344) (lf 6567833605142233874452) (lf 10671546503)) (node (lf 1531963) (lf 7379409281792660979736) (lf 9002857882564526833714) (lf 1531963)) (node (lf 103367511432038938879508502) (lf 1117005965339246636) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 8121131061) (lf 1044957721713770556) (lf 8121131061) (lf 8121131061))) (node (node (lf 1351843) (lf 136350381572140) (lf 103366038880306) (lf 1351843)) (node (lf 1614019) (lf 7822347312344609701912) (lf 1614019) (lf 1614019)) (node (lf 6510321741) (lf 900822184887795764) (lf 6510321741) (lf 6510321741)) (node (lf 958525) (lf 8707628889501600137224) (lf 958525) (lf 958525))))) (node (node (node (node (lf 1597573) (lf 8523751521) (lf 9002857859474782650376) (lf 1597573)) (node (lf 126456052375714) (lf 139651063988270) (lf 127556503011396) (lf 126456052375714)) (node (lf 1630279) (lf 1144001175226744862) (lf 1630279) (lf 1630279)) (node (lf 12986944728738600517712) (lf 1117005965339246644) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 900803498022609030) (lf 3277113) (lf 7010555458514021908492) (lf 900803498022609030)) (node (lf 34637904994319) (lf 1117024662070427760) (lf 8707908128071660404772) (lf 34637904994319)) (node (lf 112713566560397) (lf 112155286667304) (lf 112713566560397) (lf 112713566560397)) (node (lf 66527500509225) (lf 8855365009061525962828) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 114908697043081) (lf 3424627) (lf 8707709957593427836942) (lf 114908697043081)) (node (lf 93089501971846011145191444) (lf 1008885487811067920) (lf 8560145027595900534826) (lf 93089501971846011145191444)) (node (lf 114912724066449) (lf 116553870065708) (lf 114912724066449) (lf 114912724066449)) (node (lf 1080995317913796814) (lf 1004396186398179364) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 972878684850667668) (lf 878304192522305566) (lf 8707800032884510294036) (lf 972878684850667668)) (node (lf 7010609527555859234970) (lf 819738698689380376) (lf 8781505966376422457404) (lf 7010609527555859234970)) (node (lf 5973385241) (lf 136347495333934) (lf 5973385241) (lf 5973385241)) (node (lf 16712130803) (lf 6272532570977943535624) (lf 16712130803) (lf 16712130803)))) (node (node (node (lf 4630683653) (lf 3375377) (lf 6493920523659648335884) (lf 4630683653)) (node (lf 57727649128485) (lf 878304194132918326) (lf 9002758795676143108132) (lf 57727649128485)) (node (lf 44535120437257) (lf 918821190502826014) (lf 44535120437257) (lf 44535120437257)) (node (lf 1892547) (lf 8855337975369133785142) (lf 1892547) (lf 1892547))) (node (node (lf 42334217707533) (lf 3408201) (lf 8560136003903971360780) (lf 42334217707533)) (node (lf 26941189365801) (lf 9150269686876188377104) (lf 6936777503711955402790) (lf 26941189365801)) (node (lf 1695823) (lf 139646432821288) (lf 1695823) (lf 1695823)) (node (lf 1080992019110461640) (lf 8855446078252865290324) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 12013756563) (lf 3383707) (lf 101165002326036) (lf 12013756563)) (node (lf 105015777091751) (lf 7822320286348798918672) (lf 7674674293757002055728) (lf 105015777091751)) (node (lf 1745107) (lf 918834384642424876) (lf 1745107) (lf 1745107)) (node (lf 62129454063665) (lf 1004403883113906214) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12684845197) (lf 107214597963816) (lf 96768163708966) (lf 12684845197)) (node (lf 69823216705583) (lf 837753097467363352) (lf 9003074061943710777406) (lf 69823216705583)) (node (lf 16711884953) (lf 1080973869248479278) (lf 16711884953) (lf 16711884953)) (node (lf 66528306077753) (lf 101164197019656) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 9597689991) (lf 3440927) (lf 130851279847436) (lf 9597689991)) (node (lf 128654337392778) (lf 954870335869190202) (lf 8560081973902582349860) (lf 128654337392778)) (node (lf 8560262142083443769540) (lf 6863008537417445982238) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7852564549) (lf 8855337977568157040698) (lf 7852564549) (lf 7852564549))) (node (node (lf 113809185431691) (lf 3473749) (lf 103363622961166) (lf 113809185431691)) (node (lf 63225878454323) (lf 927820693310341136) (lf 8707709970787567370278) (lf 63225878454323)) (node (lf 44535523156041) (lf 1144014369366392872) (lf 44535523156041) (lf 44535523156041)) (node (lf 15772246187) (lf 1004392886252634124) (lf 15772246187) (lf 15772246187))) (node (node (lf 954846693886673028) (lf 1008913528579162128) (lf 8707601874500905631764) (lf 954846693886673028)) (node (lf 66524279136281) (lf 8855391997673941401616) (lf 8707908134668730171440) (lf 66524279136281)) (node (lf 9003002018649834406036) (lf 927851479636181036) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1085497268139327664) (lf 1099000916571226162) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 10551960982613777367054) (lf 100066497314860) (lf 129753781469226) (lf 10551960982613777367054)) (node (lf 1144019321196298398) (lf 9150422813661565763608) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 1827019) (lf 1144030862041055278) (lf 1827019) (lf 1827019)) (node (lf 2056315) (lf 6272640657369000624136) (lf 2056315) (lf 2056315)))) (node (node (node (lf 40134926016521) (lf 3457325) (lf 6936723446222775697420) (lf 40134926016521)) (node (lf 33538393350157) (lf 1008918479804039244) (lf 8707691955289546227748) (lf 33538393350157)) (node (lf 8634004080183119200394) (lf 9371864810638310735902) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7047274535) (lf 7822338331533634011208) (lf 7047274535) (lf 7047274535))) (node (node (lf 26939175854089) (lf 3490145) (lf 7010510423617259749390) (lf 26939175854089)) (node (lf 33538661834789) (lf 1143993478645383184) (lf 6789203553321033809962) (lf 33538661834789)) (node (lf 62128917192777) (lf 1117004865827602472) (lf 62128917192777) (lf 62128917192777)) (node (lf 1957999) (lf 11006533668) (lf 1957999) (lf 1957999))) (node (node (lf 1253401) (lf 878304192119652376) (lf 8707655917696434176020) (lf 1253401)) (node (lf 94902964506261946789871642) (lf 8855148807692109463576) (lf 9002866889763781591090) (lf 94902964506261946789871642)) (node (lf 2023641) (lf 1117009263874179116) (lf 2023641) (lf 2023641)) (node (lf 136905641320661) (lf 1099000917242314812) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1351717) (lf 10939170862) (lf 103366441533496) (lf 1351717)) (node (lf 46734412161093) (lf 9150539907251877609496) (lf 46734412161093) (lf 46734412161093)) (node (lf 761933) (lf 1116994970222805044) (lf 761933) (lf 761933)) (node (lf 8523800687) (lf 8560081958509419560968) (lf 8523800687) (lf 8523800687))))) (node (node (node (node (lf 1597575) (lf 8121098337) (lf 9002947931467330224136) (lf 1597575)) (node (lf 26940786663461) (lf 109964249595956) (lf 129757942218856) (lf 26940786663461)) (node (lf 13893181639) (lf 837756396002181150) (lf 13893181639) (lf 13893181639)) (node (lf 123709958095056) (lf 1117009263874179124) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 2885804043) (lf 3473723) (lf 9002803818478277361676) (lf 2885804043)) (node (lf 25841409253391) (lf 684626310882066448) (lf 6494019617145101828134) (lf 25841409253391)) (node (lf 130306960662733) (lf 131948911886376) (lf 130306960662733) (lf 130306960662733)) (node (lf 108807751456828358694338600) (lf 9371900864724097204300) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 936828446616682632) (lf 3375481) (lf 8781505941087655018510) (lf 936828446616682632)) (node (lf 34638441930803) (lf 7822239221555506102288) (lf 8707746001783609655338) (lf 34638441930803)) (node (lf 132506252353737) (lf 139646432821292) (lf 132506252353737) (lf 132506252353737)) (node (lf 1974385) (lf 1004400584444756004) (lf 1974385) (lf 1974385))) (node (node (lf 1269787) (lf 954870333990141982) (lf 96768029491236) (lf 1269787)) (node (lf 9224218816401005428890) (lf 954846689523761176) (lf 8707746011679214305340) (lf 9224218816401005428890)) (node (lf 8120901705) (lf 927841584031383598) (lf 8120901705) (lf 8120901705)) (node (lf 17114783987) (lf 6936615357632695353352) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 11074084997) (lf 3358995) (lf 9002677717688710758412) (lf 11074084997)) (node (lf 31339370061833) (lf 954870335600754742) (lf 6936741473815424745508) (lf 31339370061833)) (node (lf 99135164195684672269221896) (lf 1116979577059917854) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1925283) (lf 9371864823832450269238) (lf 1925283) (lf 1925283))) (node (node (lf 13758472331) (lf 3391821) (lf 8707718963693170966540) (lf 13758472331)) (node (lf 62125695688745) (lf 711647909451644944) (lf 8781451911086266007590) (lf 62125695688745)) (node (lf 100948774286038799349235726) (lf 113254932578344) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1925227) (lf 9372062998708729348180) (lf 1925227) (lf 1925227))) (node (node (lf 46732801155093) (lf 3539327) (lf 127553281785876) (lf 46732801155093)) (node (lf 7010591510958326464662) (lf 9371846788543219826704) (lf 9002839867066505691184) (lf 7010591510958326464662)) (node (lf 1744981) (lf 1080963973643681836) (lf 1744981) (lf 1744981)) (node (lf 132507192107185) (lf 1004406082405629994) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 14832607373) (lf 113262784528424) (lf 127554489745446) (lf 14832607373)) (node (lf 69823216672799) (lf 1008889885857579032) (lf 9003074065242245660740) (lf 69823216672799)) (node (lf 778267) (lf 954875276826345518) (lf 778267) (lf 778267)) (node (lf 136905775554793) (lf 127552476479496) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 10134610055) (lf 3195173) (lf 6493992581253686394892) (lf 10134610055)) (node (lf 33538393350187) (lf 1116994973108994106) (lf 6789203550022498926628) (lf 33538393350187)) (node (lf 8560262142083443769480) (lf 7379535385880762466334) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16443580645) (lf 9371864826031473524794) (lf 16443580645) (lf 16443580645))) (node (node (lf 113810124955787) (lf 3408215) (lf 129751902421006) (lf 113810124955787)) (node (lf 92487031319405306755432466) (lf 1116971880478474256) (lf 8781505954281794551846) (lf 92487031319405306755432466)) (node (lf 53331750412361) (lf 1080966172666970152) (lf 53331750412361) (lf 53331750412361)) (node (lf 7584194637) (lf 1004406080392364044) (lf 7584194637) (lf 7584194637))) (node (node (lf 3691241495) (lf 1116982327450206224) (lf 8560036929110215540756) (lf 3691241495)) (node (lf 66524279021593) (lf 9150593946049359642640) (lf 7674674294856513683506) (lf 66524279021593)) (node (lf 778329) (lf 1117002666804314156) (lf 778329) (lf 778329)) (node (lf 16577896691) (lf 1098994319904112696) (lf 16577896691) (lf 16577896691))) (node (node (lf 999903581552459926) (lf 109962102112300) (lf 103365904662576) (lf 999903581552459926)) (node (lf 12685090993) (lf 8855337958876459368472) (lf 12685090993) (lf 12685090993)) (node (lf 2056403) (lf 1117024657037197358) (lf 2056403) (lf 2056403)) (node (lf 8523833403) (lf 7010510420318724866056) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 79791760605869319544422404) (lf 3227955) (lf 6789167508031340363788) (lf 79791760605869319544422404)) (node (lf 59927477723173) (lf 954876383787122766) (lf 7231970443788607258660) (lf 59927477723173)) (node (lf 44535388872717) (lf 9150539910550412492830) (lf 44535388872717) (lf 44535388872717)) (node (lf 15638257863) (lf 8265069196502723313736) (lf 15638257863) (lf 15638257863))) (node (node (lf 44531361882121) (lf 3228003) (lf 6936768483318561112078) (lf 44531361882121)) (node (lf 64324987412517) (lf 900799095143514128) (lf 9002812842170206535722) (lf 64324987412517)) (node (lf 101553901283135817486237712) (lf 1080987063388209192) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 69826438094895) (lf 14161362986) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 10330573028832560988180) (lf 1080971123154092056) (lf 7010564470111323176980) (lf 10330573028832560988180)) (node (lf 105016045559987) (lf 83566373699608) (lf 8560136028093227171896) (lf 105016045559987)) (node (lf 1728663) (lf 1144037459110920236) (lf 1728663) (lf 1728663)) (node (lf 136355885498580) (lf 6051162634893771505672) (lf 136355885498580) (lf 136355885498580))) (node (node (lf 15302172834) (lf 102265520603182) (lf 129754720993336) (lf 15302172834)) (node (lf 97926681115943859833552900) (lf 9150666008041444212760) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 14832804045) (lf 1008916274136809524) (lf 14832804045) (lf 14832804045)) (node (lf 140204578889967) (lf 6936804508817045258248) (lf 140204578889967) (lf 140204578889967))))) (node (node (node (node (lf 1335443) (lf 3252619) (lf 6051171644292049518604) (lf 1335443)) (node (lf 31339370061863) (lf 123156241842228) (lf 6494001601647080685604) (lf 31339370061863)) (node (lf 13893165191) (lf 954849988058644510) (lf 13893165191) (lf 13893165191)) (node (lf 106994141370981130044981282) (lf 1144037459110920244) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 13624254603) (lf 3178821) (lf 9002812825677532119052) (lf 13624254603)) (node (lf 61026049810447) (lf 6715299469142098378768) (lf 9002776811174164250662) (lf 61026049810447)) (node (lf 130305886822541) (lf 100059182383144) (lf 130305886822541) (lf 130305886822541)) (node (lf 132506789404873) (lf 9372062994310682837068) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 936845489248239752) (lf 3187075) (lf 8560226076996030562318) (lf 936845489248239752)) (node (lf 34638307680295) (lf 7379535378184181071888) (lf 8781713122063677227050) (lf 34638307680295)) (node (lf 8855446076609906966728) (lf 112155286732844) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 7584211049) (lf 1004406082002976804) (lf 7584211049) (lf 7584211049))) (node (node (lf 1269899) (lf 1144021518340046878) (lf 104464611000356) (lf 1269899)) (node (lf 4094124077) (lf 1143997876691894296) (lf 8781587031169715273788) (lf 4094124077)) (node (lf 14564368585) (lf 1144014369366392878) (lf 14564368585) (lf 14564368585)) (node (lf 16577781943) (lf 8559928836122088685576) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 13221601413) (lf 3375385) (lf 96766418878476) (lf 13221601413)) (node (lf 89462576903014139050622984) (lf 1080971125167358006) (lf 8707628904894762926116) (lf 89462576903014139050622984)) (node (lf 128107132035271) (lf 900806791724957726) (lf 128107132035271) (lf 128107132035271)) (node (lf 8929278100447367282850) (lf 9150593966940080570422) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 13758472325) (lf 3408207) (lf 8781713105571002810380) (lf 13758472325)) (node (lf 62125695672337) (lf 7822131135164449013776) (lf 7674674288259443916838) (lf 62125695672337)) (node (lf 131405666967695) (lf 136347495333928) (lf 131405666967695) (lf 131405666967695)) (node (lf 16040960235) (lf 9372063014101892137072) (lf 16040960235) (lf 16040960235))) (node (node (lf 10182981059645284720644) (lf 89619861766160) (lf 6272631656766815633428) (lf 10182981059645284720644)) (node (lf 9076653869361651826838) (lf 9150503874056812068880) (lf 8560136023695180660784) (lf 9076653869361651826838)) (node (lf 102762974726248130400632852) (lf 918836583665713196) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507057856721) (lf 950362887279837232) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 120958896783500) (lf 131954482479144) (lf 96768432144426) (lf 120958896783500)) (node (lf 17114325179) (lf 8264961083723387158552) (lf 17114325179) (lf 17114325179)) (node (lf 614427) (lf 1144026463994478638) (lf 614427) (lf 614427)) (node (lf 136905641107641) (lf 6272631650169745866760) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 13356032135) (lf 3162407) (lf 7010501415318493364236) (lf 13356032135)) (node (lf 24741897609229) (lf 927851487487967304) (lf 8560090981101837107236) (lf 24741897609229)) (node (lf 7181295691) (lf 7600959365160463040542) (lf 7181295691) (lf 7181295691)) (node (lf 15906676933) (lf 9371900854828492554298) (lf 15906676933) (lf 15906676933))) (node (node (lf 927820697673220230) (lf 3391835) (lf 6272631653468280750094) (lf 927820697673220230)) (node (lf 1089973376620322962) (lf 837748699420786704) (lf 6789194546121779052586) (lf 1089973376620322962)) (node (lf 53331750412305) (lf 954873077803057192) (lf 53331750412305) (lf 53331750412305)) (node (lf 132507057873101) (lf 14966439950) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 10268893319) (lf 107212584583192) (lf 6936741465019331723284) (lf 10268893319)) (node (lf 16711622839) (lf 9372062961325334003728) (lf 9002839868166017318962) (lf 16711622839)) (node (lf 679959) (lf 1117004865827602476) (lf 679959) (lf 679959)) (node (lf 16846315699) (lf 950367286131720252) (lf 16846315699) (lf 16846315699))) (node (node (lf 303139) (lf 123156241842220) (lf 129754184122416) (lf 303139)) (node (lf 12752191664) (lf 7822338305145354944536) (lf 12752191664) (lf 12752191664)) (node (lf 2056347) (lf 1008906378532012084) (lf 2056347) (lf 2056347)) (node (lf 16846315707) (lf 6789167505832317108232) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 110510650499207) (lf 3522869) (lf 7674611223571009454092) (lf 110510650499207)) (node (lf 90673421238059478307651596) (lf 1008922877850550356) (lf 8781496945983028166692) (lf 90673421238059478307651596)) (node (lf 100344827939109294114947140) (lf 9150666011339979096094) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16577781927) (lf 8855392028460266979400) (lf 16577781927) (lf 16577781927))) (node (node (lf 10035389090457605750792) (lf 3309929) (lf 7231952417295469838350) (lf 10035389090457605750792)) (node (lf 64325524332597) (lf 1080943082922688528) (lf 7010609518202224869418) (lf 64325524332597)) (node (lf 114912858316945) (lf 1144046255204073512) (lf 114912858316945) (lf 114912858316945)) (node (lf 132507192090831) (lf 14161428530) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 84122774184073) (lf 107212987236382) (lf 6936804515414115024916) (lf 84122774184073)) (node (lf 103916399648939) (lf 927825091356852248) (lf 8707718987882426777656) (lf 103916399648939)) (node (lf 2023623) (lf 100059182432302) (lf 2023623) (lf 2023623)) (node (lf 2023543) (lf 6936606350433440595976) (lf 2023543) (lf 2023543))) (node (node (lf 1368103) (lf 113260637044782) (lf 114361826410556) (lf 1368103)) (node (lf 125908377247941) (lf 86864505929758) (lf 125908377247941) (lf 125908377247941)) (node (lf 778319) (lf 927853678659469364) (lf 778319) (lf 778319)) (node (lf 1148555359906676926) (lf 8707691939896383438856) (lf 1148555359906676926) (lf 1148555359906676926)))))) (node (node (node (node (node (lf 1138821) (lf 1040481) (lf 8560136001704948105224) (lf 1138821)) (node (lf 88859811120685952352403462) (lf 136350381572142) (lf 127556100358206) (lf 88859811120685952352403462)) (node (lf 8412634141899923931268) (lf 954849988058611742) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 2089183) (lf 1144026463994478644) (lf 2089183) (lf 2089183))) (node (node (lf 7379382255801213173892) (lf 3506487) (lf 6567833600744187363340) (lf 7379382255801213173892)) (node (lf 34637904994343) (lf 1117015863829921888) (lf 8560172045895129923620) (lf 34637904994343)) (node (lf 130306155323595) (lf 100059182366760) (lf 130306155323595) (lf 130306155323595)) (node (lf 66528037642313) (lf 9372062992111659581512) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 114908697059465) (lf 3285391) (lf 7231970431693979353102) (lf 114908697059465)) (node (lf 64325524299813) (lf 918813493921480720) (lf 8781496949281563050026) (lf 64325524299813)) (node (lf 132505178595473) (lf 109955994992684) (lf 132505178595473) (lf 132505178595473)) (node (lf 140203773452495) (lf 15839518828) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 119309428007049) (lf 107212987334686) (lf 7010609506107596963860) (lf 119309428007049)) (node (lf 105015911276715) (lf 1143997876691861528) (lf 7231979464182001549372) (lf 105015911276715)) (node (lf 6510288981) (lf 116553870114862) (lf 6510288981) (lf 6510288981)) (node (lf 7986896951) (lf 78074452492296) (lf 7986896951) (lf 7986896951)))) (node (node (node (lf 2483101701) (lf 3293449) (lf 9002650696090946486284) (lf 2483101701)) (node (lf 57727112241161) (lf 139648916504628) (lf 7674593222366639472676) (lf 57727112241161)) (node (lf 40136939708425) (lf 86864908632094) (lf 40136939708425) (lf 40136939708425)) (node (lf 1876131) (lf 8855274924974350483510) (lf 1876131) (lf 1876131))) (node (node (lf 13624500363) (lf 3342661) (lf 7010609501709550452748) (lf 13624500363)) (node (lf 91277957943850287122169870) (lf 7822104113566684741648) (lf 7674638259462424887334) (lf 91277957943850287122169870)) (node (lf 8707854109071898132620) (lf 123151745138728) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 136905372803273) (lf 9150666037728258162766) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 10403094675) (lf 3441021) (lf 93468420816916) (lf 10403094675)) (node (lf 105015777091763) (lf 9371783738148436525072) (lf 8707664940288851722288) (lf 105015777091763)) (node (lf 696403) (lf 139646432870444) (lf 696403) (lf 696403)) (node (lf 7584194641) (lf 1098994318561935396) (lf 7584194641) (lf 7584194641))) (node (node (lf 12550627467) (lf 10939170856) (lf 130852890460196) (lf 12550627467)) (node (lf 34638576148511) (lf 1080947480969199640) (lf 8781713131959281877052) (lf 34638576148511)) (node (lf 15101272217) (lf 918844280247222318) (lf 15101272217) (lf 15101272217)) (node (lf 66528440295481) (lf 90169080578056) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 1006706695) (lf 3522841) (lf 114358605185036) (lf 1006706695)) (node (lf 90068884532267569981440010) (lf 900827140340645946) (lf 6936768495413189017636) (lf 90068884532267569981440010)) (node (lf 128107668971721) (lf 1080950779504132126) (lf 128107668971721) (lf 128107668971721)) (node (lf 7047258149) (lf 7527172404258653405242) (lf 7047258149) (lf 7047258149))) (node (node (lf 43433863553039) (lf 3375445) (lf 93468018163726) (lf 43433863553039)) (node (lf 1466419) (lf 837748699420753936) (lf 7231970444888118886438) (lf 1466419)) (node (lf 8781650092566125265038) (lf 1008906378532012072) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16040943819) (lf 1004406080123928584) (lf 16040943819) (lf 16040943819))) (node (node (lf 14295441557) (lf 900827137522073616) (lf 7010501419716539875348) (lf 14295441557)) (node (lf 66524279136309) (lf 9150512881256066826256) (lf 9002866888664269963312) (lf 66524279136309)) (node (lf 134704470204565) (lf 1116994970222805036) (lf 134704470204565) (lf 134704470204565)) (node (lf 1085498367919587504) (lf 1004407182454145074) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10551960965571011592206) (lf 13086605356) (lf 107763548586026) (lf 10551960965571011592206)) (node (lf 140200551866551) (lf 7822257240352062128152) (lf 140200551866551) (lf 140200551866551)) (node (lf 1810635) (lf 1144027563506122798) (lf 1810635) (lf 1810635)) (node (lf 9187586568371679461560) (lf 8560027915313891016712) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 40133852209157) (lf 3162411) (lf 9002749775282748817420) (lf 40133852209157)) (node (lf 33538393350181) (lf 927853686511222860) (lf 7010591500505180471332) (lf 33538393350181)) (node (lf 15772278987) (lf 7600977379558972555294) (lf 15772278987) (lf 15772278987)) (node (lf 9003074085041038983332) (lf 9372026955618059157562) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 9346855575561) (lf 3408225) (lf 9002749776382260445198) (lf 9346855575561)) (node (lf 31339638579237) (lf 1008885487811002384) (lf 8560081977201117233194) (lf 31339638579237)) (node (lf 62128917192781) (lf 954875276826345512) (lf 62128917192781) (lf 62128917192781)) (node (lf 131957302051020) (lf 950349691261059092) (lf 131957302051020) (lf 131957302051020))) (node (node (lf 12282224791) (lf 107212584681496) (lf 6789194534027151147028) (lf 12282224791)) (node (lf 33539064487979) (lf 7526983234382605828120) (lf 7674701316454277955634) (lf 33539064487979)) (node (lf 1777875) (lf 1144027563506122796) (lf 1777875) (lf 1777875)) (node (lf 66528305913909) (lf 1062972120223285308) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1368227) (lf 136352529055788) (lf 104465550524466) (lf 1368227)) (node (lf 1630403) (lf 8855364980474223640600) (lf 1630403) (lf 1630403)) (node (lf 794717) (lf 927843783054671924) (lf 794717) (lf 794717)) (node (lf 892989) (lf 6789194527430081380360) (lf 892989) (lf 892989))))) (node (node (node (node (lf 1138823) (lf 991345) (lf 7674728314962298044424) (lf 1138823)) (node (lf 126455045701766) (lf 100066497314868) (lf 129755526299716) (lf 126455045701766)) (node (lf 5302198343) (lf 86864505962526) (lf 5302198343) (lf 5302198343)) (node (lf 1013431976714764496) (lf 1144027563506122804) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 900803498022609028) (lf 3359035) (lf 7231916387398939181068) (lf 900803498022609028)) (node (lf 61027123601455) (lf 1144046259834699888) (lf 9003056033251550101540) (lf 61027123601455)) (node (lf 130305886871693) (lf 113254932512808) (lf 130305886871693) (lf 130305886871693)) (node (lf 108807751488355205487820872) (lf 8265096220299510841420) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 114910844559501) (lf 3277173) (lf 8781496933888400261134) (lf 114910844559501)) (node (lf 93091568025198314593337364) (lf 1080943082922737680) (lf 8707718980185845383210) (lf 93091568025198314593337364)) (node (lf 132506252353741) (lf 123151745138732) (lf 132506252353741) (lf 132506252353741)) (node (lf 1144046262788374734) (lf 950356289404665892) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 7969822186296669536392) (lf 900827138461597726) (lf 9003074038853966594068) (lf 7969822186296669536392)) (node (lf 9224227824150620029098) (lf 837753097467297816) (lf 9002866895261339729980) (lf 9224227824150620029098)) (node (lf 6510288969) (lf 139646432870446) (lf 6510288969) (lf 6510288969)) (node (lf 17114800375) (lf 6493893499862860808200) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 4630814725) (lf 3440913) (lf 6567707499954620760076) (lf 4630814725)) (node (lf 31338833158153) (lf 900827140072210486) (lf 6494019616045590200356) (lf 31338833158153)) (node (lf 57729259970569) (lf 954849988058660894) (lf 57729259970569) (lf 57729259970569)) (node (lf 1892515) (lf 7822338321638029361206) (lf 1892515) (lf 1892515))) (node (node (lf 9887797121270128132100) (lf 3424585) (lf 8707709956493916209164) (lf 9887797121270128132100)) (node (lf 26941189365777) (lf 9371630615761105649680) (lf 7010564480006927826982) (lf 26941189365777)) (node (lf 44535523139599) (lf 102258474123304) (lf 44535523139599) (lf 44535523139599)) (node (lf 1117020816129425608) (lf 9150593983432754987092) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 7748434236364146507923) (lf 3441023) (lf 103364025614356) (lf 7748434236364146507923)) (node (lf 101717107859607) (lf 8265042144118633463824) (lf 8560118009296671146032) (lf 101717107859607)) (node (lf 1728707) (lf 927841584031383596) (lf 1728707) (lf 1728707)) (node (lf 7583965233) (lf 950362886608748582) (lf 7583965233) (lf 7583965233))) (node (node (lf 12684796045) (lf 102265520603176) (lf 101166210285606) (lf 12684796045)) (node (lf 69823216705567) (lf 900803493190074392) (lf 8707800059272789360708) (lf 69823216705567)) (node (lf 778333) (lf 1117002666804314158) (lf 778333) (lf 778333)) (node (lf 8121032761) (lf 103363220307976) (lf 8121032761) (lf 8121032761)))) (node (node (node (lf 10134560903) (lf 3473695) (lf 134149814779916) (lf 10134560903)) (node (lf 1053944578863022218) (lf 1008908582051905594) (lf 8707655926492527198244) (lf 1053944578863022218)) (node (lf 7969930299079227113608) (lf 8264961087021922041886) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7852564517) (lf 7822338323837052616762) (lf 7852564517) (lf 7852564517))) (node (node (lf 87420906365063) (lf 3490133) (lf 104463134605326) (lf 87420906365063)) (node (lf 63225610002451) (lf 954842291477217296) (lf 8781496947082539794470) (lf 63225610002451)) (node (lf 53331750412365) (lf 900822184887795752) (lf 53331750412365) (lf 53331750412365)) (node (lf 9224444023324234301610) (lf 1004396184787566604) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1237015) (lf 1080943082922598416) (lf 9002749779680795328532) (lf 1237015)) (node (lf 31339638497305) (lf 9150539902853831098384) (lf 9003074054247129382960) (lf 31339638497305)) (node (lf 9002984002601856041108) (lf 954873077803057196) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1990771) (lf 1004407182856798264) (lf 1990771) (lf 1990771))) (node (node (lf 86441664369572064459407374) (lf 107214597963820) (lf 130853293113386) (lf 86441664369572064459407374)) (node (lf 12819341497) (lf 9371783742546483036184) (lf 12819341497) (lf 12819341497)) (node (lf 2056415) (lf 1080987063388209198) (lf 2056415) (lf 2056415)) (node (lf 1040507) (lf 6494001586253917896712) (lf 1040507) (lf 1040507)))) (node (node (node (lf 40134926082057) (lf 3457327) (lf 8560036924712169029644) (lf 40134926082057)) (node (lf 59927477755949) (lf 1080976073842098252) (lf 8781478931584518651940) (lf 59927477755949)) (node (lf 1679437) (lf 7822347315643144585246) (lf 1679437) (lf 1679437)) (node (lf 7449927719) (lf 8265060189303468556360) (lf 7449927719) (lf 7449927719))) (node (node (lf 44531361898505) (lf 3514795) (lf 6936741461720796839950) (lf 44531361898505)) (node (lf 33538661834773) (lf 79168327237648) (lf 6936777505910978658346) (lf 33538661834773)) (node (lf 53331750363153) (lf 1144026463994478632) (lf 53331750363153) (lf 53331750363153)) (node (lf 69826572574799) (lf 14161313828) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 31337759285257) (lf 900827138058944536) (lf 9002803822876323872788) (lf 31337759285257)) (node (lf 94905178124558541550665770) (lf 9150296712871999160344) (lf 8707800049377184710706) (lf 94905178124558541550665770)) (node (lf 1777815) (lf 1144030862041055276) (lf 1777815) (lf 1777815)) (node (lf 136905641205973) (lf 1062972120357503038) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 29140078370853) (lf 13086654510) (lf 104465953177656) (lf 29140078370853)) (node (lf 55531042054213) (lf 8855446045267516456984) (lf 55531042054213) (lf 55531042054213)) (node (lf 15101305045) (lf 1144016568389681204) (lf 15101305045) (lf 15101305045)) (node (lf 8523735103) (lf 8707655911099364409352) (lf 8523735103) (lf 8523735103))))) (node (node (node (node (lf 1204363) (lf 3162371) (lf 9003056017858387312648) (lf 1204363)) (node (lf 31338833174565) (lf 112163272884276) (lf 134155988795496) (lf 31338833174565)) (node (lf 15503794375) (lf 900806791724892190) (lf 15503794375) (lf 15503794375)) (node (lf 123709958062288) (lf 1144030862041055284) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 9597722763) (lf 3506491) (lf 6789203536828359393292) (lf 9597722763)) (node (lf 61026049810471) (lf 684626311150501904) (lf 6567806593440074252326) (lf 61026049810471)) (node (lf 121510062301325) (lf 136347495268392) (lf 121510062301325) (lf 121510062301325)) (node (lf 108807751488355205487591464) (lf 8855446073854818779212) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 7674638247921714299016) (lf 3408249) (lf 9002866869972572291086) (lf 7674638247921714299016)) (node (lf 31339772796967) (lf 8264961079325340647440) (lf 8707800044979138199594) (lf 31339772796967)) (node (lf 123709085524113) (lf 100059182432300) (lf 123709085524113) (lf 123709085524113)) (node (lf 62129856946281) (lf 950360687451242532) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 3959676955) (lf 1008913529518686238) (lf 97867541135396) (lf 3959676955)) (node (lf 1548349) (lf 1008889885857513496) (lf 8781532987974186729532) (lf 1548349)) (node (lf 5973286937) (lf 1008906378532012078) (lf 5973286937) (lf 5973286937)) (node (lf 16577880247) (lf 7010402333927667777544) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 13221568645) (lf 3178773) (lf 90169349013516) (lf 13221568645)) (node (lf 57728186064937) (lf 1008906383028650038) (lf 7010528450110397169700) (lf 57728186064937)) (node (lf 99135754527527676485877768) (lf 1144001175226794014) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1990851) (lf 8855364996966898057270) (lf 1990851) (lf 1990851))) (node (node (lf 9731940485) (lf 3457357) (lf 8707745985290935238668) (lf 9731940485)) (node (lf 62125695688721) (lf 7379409277394614468624) (lf 9002812839971183280166) (lf 62125695688721)) (node (lf 100949364644900102929465358) (lf 116553870114856) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7449976939) (lf 9150666047623862812768) (lf 7449976939) (lf 7449976939))) (node (node (lf 10182836929063844724740) (lf 878285499884830736) (lf 129752305074196) (lf 10182836929063844724740)) (node (lf 9076653869361651925158) (lf 7600977371862391160848) (lf 7010609521500759752752) (lf 9076653869361651925158)) (node (lf 64327135043605) (lf 1116992771199516716) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507192074449) (lf 1062972119015325738) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 103364428988556) (lf 123156241842216) (lf 129753513033766) (lf 103364428988556)) (node (lf 69823216607263) (lf 1080947480969248792) (lf 9003074071839315427408) (lf 69823216607263)) (node (lf 680011) (lf 1008918473160097838) (lf 680011) (lf 680011)) (node (lf 136905775456441) (lf 129751499767816) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 11208351879) (lf 3260709) (lf 6567779557548658819084) (lf 11208351879)) (node (lf 26941055131661) (lf 1116999922454822970) (lf 6936777502612443775012) (lf 26941055131661)) (node (lf 8560262142083443753096) (lf 8264979101420431556638) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15638241477) (lf 8855364999165921312826) (lf 15638241477) (lf 15638241477))) (node (node (lf 113810124955783) (lf 3424599) (lf 130851414065166) (lf 113810124955783)) (node (lf 133603213631667) (lf 1143993478645350416) (lf 9002866883166711824422) (lf 133603213631667)) (node (lf 62127843434569) (lf 1144016568389681192) (lf 62127843434569) (lf 62127843434569)) (node (lf 7584194605) (lf 950363984375562252) (lf 7584194605) (lf 7584194605))) (node (node (lf 3691175943) (lf 1116999919636250640) (lf 6494019607249497178132) (lf 3691175943)) (node (lf 11511025036863824265240) (lf 9371954874934276915216) (lf 8560118010396182773810) (lf 11511025036863824265240)) (node (lf 729159) (lf 1144024264971190316) (lf 729159) (lf 729159)) (node (lf 16846332147) (lf 1099000916973879352) (lf 16846332147) (lf 16846332147))) (node (node (lf 999903581552459918) (lf 109964249595948) (lf 104465416306736) (lf 999903581552459918)) (node (lf 104466222612656) (lf 9150485864056349065240) (lf 104466222612656) (lf 104466222612656)) (node (lf 1728667) (lf 1144046255204073518) (lf 1728667) (lf 1728667)) (node (lf 17114816755) (lf 8560036922513145774088) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 79791760605869320014209030) (lf 3391797) (lf 6936741460621285212172) (lf 79791760605869320014209030)) (node (lf 59926403915789) (lf 1008919579315667022) (lf 7674692301558441803812) (lf 59926403915789)) (node (lf 59928820162573) (lf 8855446048566051340318) (lf 59928820162573) (lf 59928820162573)) (node (lf 15638257831) (lf 8855365006862502707272) (lf 15638257831) (lf 15638257831))) (node (node (lf 44533509398541) (lf 3309923) (lf 9002803819577788989454) (lf 44533509398541)) (node (lf 64324987412501) (lf 918813493921431568) (lf 6936804527508742930474) (lf 64324987412501)) (node (lf 114912858317001) (lf 1117015860944044072) (lf 114912858317001) (lf 114912858317001)) (node (lf 110621361578709332567834670) (lf 14966669354) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 84628054252196339615170568) (lf 1116999920173121560) (lf 7674647256766074994708) (lf 84628054252196339615170568)) (node (lf 105016045559979) (lf 819738698689347608) (lf 8707709980683172020280) (lf 105016045559979)) (node (lf 1827015) (lf 1117024657037197356) (lf 1827015) (lf 1827015)) (node (lf 1117027414004498644) (lf 6124949611188743929864) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 125355399856260) (lf 107214866432046) (lf 134152767569976) (lf 125355399856260)) (node (lf 117111747322053) (lf 9372026936926361485336) (lf 117111747322053) (lf 117111747322053)) (node (lf 1810645) (lf 1080973869248479284) (lf 1810645) (lf 1810645)) (node (lf 140204578824383) (lf 7010591485112017682440) (lf 140204578824383) (lf 140204578824383))))) (node (node (node (node (lf 1597587) (lf 3285391) (lf 6272532573176966791180) (lf 1597587)) (node (lf 26940786663433) (lf 123158389325876) (lf 6567788577942053109796) (lf 26940786663433)) (node (lf 15503777927) (lf 1008893184392396830) (lf 15503777927) (lf 15503777927)) (node (lf 1892581) (lf 1117024657037197364) (lf 1892581) (lf 1892581))) (node (node (lf 10403045515) (lf 3195205) (lf 6936804511016068513804) (lf 10403045515)) (node (lf 34637770711055) (lf 6862873421732043227152) (lf 6567833615037838524454) (lf 34637770711055)) (node (lf 130306960629901) (lf 102258474074152) (lf 130306960629901) (lf 130306960629901)) (node (lf 136904835915977) (lf 8855392031758801862734) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1204243) (lf 3219847) (lf 8781695092272004923406) (lf 1204243)) (node (lf 93694038668630720082395158) (lf 7527109330774125920272) (lf 9003074050948594499626) (lf 93694038668630720082395158)) (node (lf 8265082710607389065360) (lf 113254932578348) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 7584211025) (lf 1004407181514620964) (lf 7584211025) (lf 7584211025))) (node (node (lf 1532059) (lf 10939105320) (lf 107763145932836) (lf 1532059)) (node (lf 4094074925) (lf 83566373748760) (lf 9002947960054632546364) (lf 4094074925)) (node (lf 16711885013) (lf 1008908577555300398) (lf 16711885013) (lf 16711885013)) (node (lf 9372063017957968363702) (lf 8781289765007005958152) (lf 9372063017957968363702) (lf 9372063017957968363702)))) (node (node (node (lf 11074183301) (lf 3408153) (lf 97865930522636) (lf 11074183301)) (node (lf 1400875) (lf 1116992774085738550) (lf 8781415881189735350308) (lf 1400875)) (node (lf 128106595147913) (lf 918821190502875166) (lf 128106595147913) (lf 128106595147913)) (node (lf 1876069) (lf 9371954895824997842998) (lf 1876069) (lf 1876069))) (node (node (lf 918813498284261508) (lf 3440975) (lf 9003074034455920082956) (lf 918813498284261508)) (node (lf 11216124826914795126824) (lf 8855148803294062952464) (lf 8560118003799113007142) (lf 11216124826914795126824)) (node (lf 131405532684431) (lf 139646432870440) (lf 131405532684431) (lf 131405532684431)) (node (lf 16846266603) (lf 950349690455752712) (lf 16846266603) (lf 16846266603))) (node (node (lf 10268876947) (lf 107212047810576) (lf 6493992585651732906004) (lf 10268876947)) (node (lf 9076653868811560468630) (lf 9371864802941729341456) (lf 8707709976285125509168) (lf 9076653868811560468630)) (node (lf 102762974708232082422267924) (lf 927843783054671916) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 132507057856689) (lf 1004406082808283184) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 990895282450497676) (lf 136350381572136) (lf 97867943788586) (lf 990895282450497676)) (node (lf 12819292319) (lf 8855256894083166552088) (lf 12819292319) (lf 12819292319)) (node (lf 1007643) (lf 954876376337989678) (lf 1007643) (lf 1007643)) (node (lf 136904835801273) (lf 6493992579054663139336) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 7305658333200028598407) (lf 3211559) (lf 7674584201973245181964) (lf 7305658333200028598407)) (node (lf 59926403964965) (lf 1008916280780783688) (lf 8707664933691781955620) (lf 59926403964965)) (node (lf 5302214667) (lf 7822320294045380313118) (lf 5302214667) (lf 5302214667)) (node (lf 15906676901) (lf 8855446063959214129210) (lf 15906676901) (lf 15906676901))) (node (node (lf 927828394321764490) (lf 3440987) (lf 6493992582353198022670) (lf 927828394321764490)) (node (lf 1089971177395601554) (lf 900799095143497744) (lf 6936768498711723900970) (lf 1089971177395601554)) (node (lf 62127843434513) (lf 1008916274136809512) (lf 62127843434513) (lf 62127843434513)) (node (lf 132507057823949) (lf 950362884998135822) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 12282175639) (lf 89620398571544) (lf 7010528441314304147476) (lf 12282175639)) (node (lf 136901614297241) (lf 711652306692849688) (lf 7010609522600271380530) (lf 136901614297241)) (node (lf 974919) (lf 1144026463994478636) (lf 974919) (lf 974919)) (node (lf 9224480056519836713138) (lf 1004410481660166204) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 319523) (lf 123158389325868) (lf 130853695766576) (lf 319523)) (node (lf 12617973936) (lf 8855355973274968883224) (lf 12617973936) (lf 12617973936)) (node (lf 9224371956932425629850) (lf 1080963973643681844) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 16846250171) (lf 6936741458422261956616) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 110511187370119) (lf 3359031) (lf 8560054939110678544396) (lf 110511187370119)) (node (lf 26941189349415) (lf 1080980471888609364) (lf 9002857874867945439268) (lf 26941189349415)) (node (lf 100344237589254090412032012) (lf 9372026940224896368670) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15503777959) (lf 9150539933640156676168) (lf 15503777959) (lf 15503777959))) (node (node (lf 10035389090457605734408) (lf 3342697) (lf 7674674275065304383502) (lf 10035389090457605734408)) (node (lf 31339638464533) (lf 1116971880478523408) (lf 7231970447087142141994) (lf 31339638464533)) (node (lf 132505178595529) (lf 1144050653250650152) (lf 132505178595529) (lf 132505178595529)) (node (lf 140203907735783) (lf 14161477688) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 101715094462613) (lf 89620801224734) (lf 7010591491709087449108) (lf 101715094462613)) (node (lf 103916399648923) (lf 954846689523728408) (lf 8781505964177399201848) (lf 103916399648923)) (node (lf 1630359) (lf 102258474123310) (lf 1630359) (lf 1630359)) (node (lf 8121147507) (lf 7674476113383164837896) (lf 8121147507) (lf 8121147507))) (node (node (lf 30239724216359) (lf 113262784528430) (lf 127555966140476) (lf 30239724216359)) (node (lf 117111747289221) (lf 86864908582942) (lf 117111747289221) (lf 117111747289221)) (node (lf 1040479) (lf 954875276826345524) (lf 1040479) (lf 1040479)) (node (lf 1148553160883421374) (lf 8781478916191355863048) (lf 1148553160883421374) (lf 1148553160883421374)))))))
set_option maxRecDepth 524288 in
private def p36695 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x24ae496892aa93b051c0dd549b82f20bec0b943c5878a059c9e354918d4e1d2a04ed49d013952361e39460813b52445fd809d192217dc642859f072e267c4d083a1291a32246499495190e524c1ae87930eda167c1e087c90ff61ffc33885dd28e552560cb87d10c02055416483a706e22244492884b0391524604e8c910bee167c0cc94910b025234649949529261db44cf89a10ffe51cc37f88131929524604e8c910bee167c9e094950c26324a9f5c145027e0082491c6030be64faa464c92512450276a4e83a1191217ac6428527072e1d8404e85850b5a16945b88c93026a14f446489251096526c5fd81992921526e2fd819702a2526aa4ec6030c0e524c649409d8bd60e846448c850a4e0e5c3b0948d192617ec2c3949717f602740cb8b71026a054429e88c9124a212ca4dc1c929330eac6415497a91a324c0cc949116e2056c9e094958786524e4038c98a923161c2f58527026a14f446788ef10f6201c64c83c303aa059c6438345291f0b24187548d8be6184aa45c43929132324a43c925115952162d6836128f9232e48c88caa90714f40ba883f9192249441f54818fb61e3ca3fc607077a1feaa3ec15b031951ee33887f8a8f31e3c303869b0c7a1f6437d87f8813b0d842d6880719321e3c04e547782be063204ec3a119121f440cb8c850a6a0e5c30086070f9219543bc87d70ff60e8c1e08c8705920dc4448892510960272a3ac0c501f951ce296876f27c218f2428c8ef10a151c60af879b06711bae30186eaa8df167c3e2546d8b261832a35c1a303a951a62ce85f70a95519e2fa83f70a95503e04d940ea8cb19fc33e8582a8c71b2438554618fb6517e3cd87faa8bb50f43ac801f0c7908460f3867f042104b63188635025a0b82a2dc6350c520144107484591de2112a2cc6530d55514e0f49452a8af1fbc38e86f6a8ab1b0ca29c09b049d514632d86e8a89f02942ef544d8d86092aa25c5a90b05512639f86530cee1aaa430c1eb10c1511e0f582d8a88b19dca094ad395a6204c56854438ce21c2aa20c14d0bee06f2a1fc0a1049950f60f5875905bd50ee0f5875d05bd229647188a4a873194c370543783d6188c16f54358c4618c43745433891e127c2ef449b8cb61dcc3bc87bd0bee152c2ef849b0d821ba2a18c48d0bbd50be339863ca85b1064010542b87c214dc1f95429865207aca14820b065207ac00882dea8530ca40f5862b0419509e32a86aca7c71cc4356421180ba0842488c04127c5208e3ac82da8f97208c48847c38f8615b43e554258d7a1b8aa11c7eb0ded50861e0870a902f205c00148718cbe1b8a160c8710581507e0d693bda83a1ba2205c3e5093a102a487c3e10c9a14dc1fa487383ca4ef224dc49b0916177a423c91d10e52096412884690eb176425341f983ca197c0fc486b90ea244c435481f87ca102a40cc6710d5904e6090875103c622744518819103e21cc41c890f05a61dac1a6813883e7079401d81f284a3082c106800f0c520942a06c1e528192186094809290bb247442e41f583ca198c0fa481d903a2182a0ec6bf0d82177aa0dc1b30bbd0afe15f887190ba247443842098c7a0084104863d00421e740b4833c90d3247c4345419800a001c107862904990b4609082d083f7079400381faa82f07940fd501583ca07d2809c3e500861994203500f8c621b8a7f1c3e5008619942044fa58b3e153a433c1e50cb207d2255c91d10cd129625585c709493dfe9ef81be91431674415c5f70a9902be48988a081271d64170402383ca07dc807941503ea00fc7d2803b1efe008c00383e103ca188431f865f0cc6404c80a847b0a6e0fd4450881d105609347f1809304ca02baa0ac1e503e507de0f280430cca07daa09c057041d504636680a7049d23d640e88f50c39503e364824ca81b0b6416d80090c4607ea375c5ef0b361842373c6e70c421baaa05c1e100960a5410154098c521b82a03c82d280b24b442454038cc2100a070c5db0945037e06f800f01c150060f5819b033e0b829ffcb110ed22d3a9fecb11177201ac6fc53fb809219b41014feb992e1a2c6aa4fdb8e5210c47414fcd9fd63f347ed82871fc13fae7f58fd505023f3a7f5c29304fe3faa9fcc5690ace06749fbc0a70bbd0a369fb828d1fc20a0c7cb428d851a0a047c653f79fd63e3c14c8fdaa7eb1af438953f39712340409a8d0c9163242c45853f18c06168c28b86108d67033c9f446b18d66187c35853ef8c0614b42cd85829f8f088410a8fc6a7db180c9f5c5a50c254fa60cc81d29db31b243864ed79dae3b642c153e78d9609329f2c7df0fba18f222bc1a30041114622b856b08a14f8e1f285470cc2102a9f0c6c70d8a177a9efc19b033a00829eec5ab03211a664738697924a232230cc6990c321a5a9edc1a3015111fe22d847ea7b3181420a846109ee130a9ebc7db0ff94f5630185090be2183a9e9c46109414f463ed875d05c14f3e7e78fe7044a3fb2388c6c904a11c3e38886290e1d4f360bc93cb909224b441e53c986be0e3e2d6819083270924126819f0d961b342ef4189832615bc0c4438387060294127438d871e17741c653c7834a07529e2c2c906454f0e0a9813502ed16be5128a230c79155629385550b5e14f29e0c19903a902760aa81c88133026404e85dea77f18d431093bd807e07ea9ddc12905bd) (ReplayFast.packedGroup 6 0x181426146178c06185a210c3e70841553e0f4824a849f07a4127424d83d20932262c6050989130630284c0898f181426344c98c0a1322400c60710011fe630387f88ffb181c3fe42e183d60b82171c1eb05c50b7e0f582de85b707ac16d53bb83d64eea9e4c15f2791076630481d883a718240e941d58c1207520ebc60903ad1fee30387fa8fff181c3ff545583d25152a22c1e7288950460f49410a7ab168c9ea554d816e02c4aa5c02127d605640c555498be6533e30194ceaa8f00dc2515545817606f20edc60903b54f0630493c0aa871b548fa55418bf202ec0dc553f838e16f425a553d80220532a86c153133d51b6a868434933f164c2fd8179133e51b2a9dc461094d54e635387c0aa6f00c4042553582a60c92a3dc79928f554ce2fb80b7029606e2a98c5f7037606f40a581432a5f02c4010552d8c0a10542c1552b86060c2c932552980c210e2a93c891109554960ff91b0a94f1824a535523887e160a45cc92911de22e2a90c8cf1251525e3019496aa3f103c23f8435290f521c45a551d8cb21ab2a8dd4890865033e06580cf00414f1e0ad93c6aa3317c427c84a0aa2f18040a881c8aa2b07fc95048af923222baa89c06f15bd54460ad80830315543e3c9835f0f91542e036950aa8bf18241e5945eaa1b22ec45540b98172008229dc5270a75542ea7980fd115e246441755098d121a346a95507881e10daa82c8bb1059540e3c9835f0f8954063c787c4a9ff0fb421948218006238c41054fd8ca618f20bac15102e953ee0418519023553e60348178a91b181ca4651f9882a47e2a7bc8b11085233e47788ce9067226c41948bb925a22eaa4fc06900da2e420bdc1e9293d05c60bd855902e153d61d994609f9b01bc7e654bf8f8252fc64c45498a5a1522a33c52d28cd53ce346859500da103c26c8436a9e315bca77c5810f8953b6303878f0ff54f3e954823b279d51860ff832490df242c43743378772180ca304335866a160419b54eb82a2520aa74c14729cf057c2d0818ca9cb17242e58390878b18241e24ac38c062b0aa71c4bd01bd538604193dca9bf4f7c0dc549d81760472a01c08100f6008264bc2c307bd228629688a0992b16ac0c64c93864632461b88881112324944484c8d8a4e0fb429c4c8b806202fa43fc92d10fd2dc62f986091587169c30949a18bee527204ec09d192e2684408880f1926325430185f30c2a184c28d94d90a1e166c2d38ac3011a322c6468c9116e201ac1f687631f62500c7dc48d3925a234c2b254dd8f2a1e6431e54db8c0e52b41e185810ff520ae296882aa9b3180c28a85a30c1d535e1769198a9ab04c40dd54d39262230648588c0a9a301ac0bc53c58f0a0d1c9e254cf8a361852a66c3c30c121f6c64487faa9974bc41ea827f26494f1e30483c9278d53260cc94a8a98f14c42ef54c58cee1ab2a61c099004152ee28384c6a9331e4c3e254978be2143c307549380d605ca643c609190d4d9e30483bf26ce01340ec53678c120efca54946b03420082647c58f09de1832644c5790b02321e1dd93c690a7226c4294bfba3da4814180919a8c2317c42888610813b248c649809d2925220e48c8882933f23a4420c91910810b763c8878d0c79027604e878f2902322416e8c8d133e1f142b5856f0b5a167c2d285a916e232446498c8b0bc6323c2fd8c85190e2fec0cb815103922124a364c8f8c0e132c27684d5192a323c23091f98e061302643cc8529322fea642c60723f1267ea408c890f1e181c04e834106c20d746428b71190e267c3e0856f0b3e16946488c93026a320c5fd91f987861fec2ee81d49907054c8fc499f813a0b746468c8506c22dc43df8c8306ba321c0a9834129023224491899f19262fec8fcc3a72985320e09881352975267ea408c890f1e181c04e899f13420f0c8fc8c9107361da4a4b42dda90232243c78607013a248c64985e519060b743e287c30ade16142d6936716e25314a55c5fb032e1834472892d02a20eaca5554ad8c0e52b216ecc831246324ca408c890f1e181c04e834106c20d746428b71190e054c1d282dd0f8215bc2cf8c91026a530ca62cbfb295b0f0c9e042dd9246324c16e936789ce138464a86a719150b761ae8c872902322464183a506c22dc40a989231926164c64282c90bca17ec4cf89a105ba2fec0cb81c90c1a2126a56884885bb52043c7860707864f043fd87ff02c21f643eb867105ba32649b354c38b2617ec0cb808f03914d9e30383c30332075c3ff9367097a1c32a60c7d90fae18f2a5fc5310fae1d7a7d2c52d1f4952f614e9340a977153464854b98c0e1f6c1e488008a9b14b42fa854ca96f14b42a6454987ee1522a5ac0bb0bf213f423084a2a943194c37154798a5a1522476c8ef11d94f8e35e873128710b6609482d8a3f314b430387fb0ffe17243ec87d70ce2152432b863c811f4f2c0ba408d811a00140474c998d4251e2411c6710ca64f8a04ec8230746528464c809d29020f64644835d190e0e946414823a9423264a40809d190a32244cf839b23f20f0464382c910464792a59c6fb0dfe18f2a58c5ad031952be1a28322a95b24b447254ab90920722a54c609077e059c0ea54778b5a51da359c1650d65529e0d180cb03a5520e2c685272905222644d8888a94b1e4ca51c5a90d4e1f22a50c923100e324aa4fc6c30499)) (q (ReplayFast.packedGroup 6 0x212c4268891108205ce0b9949b02f20ba41b854f986aa53e2b2ac09b0499594e43f883caca313ec262564f80a254dab26c4cb0e99592e09a8d1cac930fa42ef5647ac8e35d44018d72ac8f20444038d7aac8b2e5c4088b9a884b10943d95643902235b2b20c8111aed58fe4038b9cac570edcb15563d900e34e2b1dc4d5121158e62f1860cac6f1c0c26056358e061ffab19c671298158c61ae962f8ff61ffca8087c90fb21f5c33886550c7958b61d8962b81860732b14c80f1ae5589e0cb96258756072ab11c65f2c4300eca0b561f8cb6587635e863c91b3236445283f0ac371e6c38396129eff001c7bf56198fb60e427bfc5f9016a3dfaaddc0c52b7607c2b0bc0c5038d58562fc85deac270f04a6087faab73065cadc5611ac222e542c98d68ac2316342c38b96ac1f01a49fd560d80d2179c9fd47058e0e1c1431e560b8cba101aabcc0c52af1582629c956b0909581e2f4847f2ad614e2b02c3ed2089580e3e888d4ab7b56f40e356018c561dcaaffc661080557f623284a8abf7057404455f98fb62002afbc57d08a957d60af8190abe7105426055f182ba062aaf7c083031157b638187f8abd7144c05d84a6abd315b42c0818aabcf00f420255e58b020632af1c03d2bc3198420455df818a072aa2ec40f28b957760688020abb7010420455d98bf202eca5a84612baf102432e84a6abab015c10955d38f5a47d2ae8c5f927be06eaacec40f2b394f4e27d93d2ab9f1e3c3e455cd90921832ae5c15b294e1acc9f555c98f1e1fe23afc2d70ebd571e332881eab8b16040c855c3918223aaae0c15b032156fe29e869711ce1832adec5610969556e1d381972ab5552e0ae954aab7716f40e354198b3650621e5c3cb03a9522e1f685e9291614eaadcc3af2a2d56de0a9834502ed56d601e8406ab67054406281732b632104ac240d781ae4fa2ad7c097017d56b62f981bcab571e3ca5155a98b020752ad3c40f018a56144578436a8e704d4a3995a2ab4b168c30955a38bd604d43b4853cab431764254559f82a256760628918ab370f24accc7db0ff5565e3fd87f907461bb40e681f12b2b23044275593826a520aac8c4a1007a10220b8c83f02e1563e04c80beab1b119c37e84c0ab171f7ca1f55898be65362ac3c033010d10e621c9489a91214e2abdc0b52af5561642688bf1231560ea6e87f8ab03158421a557f806202fc0078086aafb1054261557b88ca128aabcc40f096955de01b8404aaeb196c371557388c6177a496c169125924ce4998851039955c6a0281c6a9bf17e405d94de8967534c259556f87da14ecab6c47d2ad722dc466551b8bd20fb4a8d853aaad302dc0e054878866521c23e55678be6537aab2c5f30c25558e0b08020aac30fb4907555f8cc2101aaaec7610da21fa23bdc46109811dd63bd86230ee954fe2d28616aa5717cc30a550d8b7a12d2a85c161025d53d646988c6a7c34f84386482190422362a5dc79b0ff552ae32b8406a8e720fc0b9545d88b612caa2bc57d0f91513620a844ca83317bc30953fb869254329b3d36701164f0e01980370a954d9e0b491f980a6160a7e3c3fd28f1323e32d865d0f8215f4226492d82c60082492c4d10daa247e23e84b3117622ca48ec76d28e524662fe953e92271364a85490d82ce4d9a09cc2eb0271064e0f4819292171e24a7a49098b2652aa483c1eb28b92406335945691ff16349e148f7861254aa479c4ff23f123be30294ba91c717ec647425183d20942470c1e92899237e35f86e285a3087c7e341e383c60b4244dc22727f51fce0f494188497079c12541cb8c02072a169c1e305a50b560f182d48407077c101420783be081a123c1e1048d0fc61f083f087e70f841f943f587c20fd229fc5270a7d12d62fe84b48a7b149c29e45398a4e14e20e7c601039d071e30081c6839b18040e644bb8bfe1fca25cc5fd097512de2fe84b8896717f425941f18bfa12da0eec1dd03e121f644d887c91af23bc46b40039226000a44fc91f113d215648f8854916f242c45b486d921621b2418c90b1061219648588648ea724643a94835923220d243cc91910f122a649288a8916b249445a4877924a21da46ac92d11a9048e4968122911f24b444748999132242246ec89911fd229e44c88a68827238c209482791c6209a446c907111920e648388388c3b247430e4817923a205a46dc91d12011d4e48687528c3b23cc30e48d991ee18722e0c8df0b81235e47085c091ab236c2e048a991ba17022b2c8d90ac920d646b8564903723542b244139152104a091c8350245000e40d8002840b077c102555b82aa072630081c8aab3164c306c5fb0c19555e1c3954f0c620924aaac01705c115262ce85f50a91554e0cc955182b60752a3dc60728f518463018610aa1f16b4a8755118b565442a35c60928d551de1af947685b307ac16c54698a5a51a2487c02d121d50fe0f4943ea827079ca09540f83d2503a359c6090d654fa630493e8812707ac04953e783d24f9a9ebc60727ad4f460f593d08e2307a4388440387ca100a204c3e508111d7e298875e870707a41c1412f8a6604ba109c1e7042509260f482488c2b180c30a46138c06184a307c6030c1d083e0f3820e841b079c106420b83ce082a2a8c52d0aa1152e296854a8a9f14b42a7446d87d211b2202c3e50809101e1f284068987) (q (ReplayFast.packedGroup 6 0x96c12e9098aeeb48c492b826120ad5dcebb9927704ba42aabb9c26104b6417a83ed30120fa09cc91c577182520b8abacd7712eb241dc12f905aaeb30994bac5771a15e49ec12e9304aedf5dbc130827324795dbe840825b20c55db6081810f09855dae10d8221248d5da63989458a66f4b84924825b266d5d9ebb39769250209bc939576984ce09ac9c55767a4924d1413a9336aecb5d94bb38a6109ce296abb3c4ed09c229babb2ca8514be135c53b55bf8b0e56fabafd75f13915d8e3d7909eaec320cc47848498b0e2122bafc9cd05922742baed03b04b640dabadcb03057232babacc27724695d5e69282c91a8d5d563649452aea70e9c1d28c26aea3234443e8310ae7b0904b9e574fa4824a4c12c9252ae9b419c949827124a5330e17982f503de463c66486d919855d2e6c482411bd15d26364954eae8f097c89b5745844e4872ba1c3a503fe46caba0c3432e7f07fc8d7573d855a48bab9dc24107564712b9cd1ef05ce4672b9bd7372e72097c12e909aae73497c1329056ae6f4bcc918827720e55cd6b9a9737264e094c92f573784b2097c9215735a5e64b6c1359230a64b4c941408293253d4c96992827f255d5cce0f79731868649529b8d3712e62498c1819140ae630c0417f917aa6e34d748b8830b24a94d5eb9893710f564d5ab98c7af0f524d72b97d72f20ae094c843572f84ba095c921572da0e64b6c1349230abab197c80a558b8cf657521c8c1a507220e34ac581d6ae570104010572990223122b93c1f12e4b16c4306572390223782b90c1992a661acc06783cf2dd55c7e1e180ce8b6f16dc41a571d91fa1a4ab8dc03f0aa15c6601f80430a955c5e31686330e195c562fb94789a3b1b5c36a8d1cae2717dcb515711900e388ab87c1eb03d20e34509570d909e23044268601018a103c41a85b709695c2e0cf81bcae131d64b83c65b0ee55c1616d875d0eb61feaa34c2df28d15c0e3b986610a955c062e485cb07255bfe1e196fd90063872b7dc57f02ca130cb7cc4690041519e2ce9466adef475413f8372adeb167422a56f3849a1b243618748ade30a248dc44b3876612cab77c039007a152aab4c5f7029655a2259c6f5081e116c25984baaddb06640de40cfada2033ab75d3df2a61033e0678457ada207640eb816508ad5ba6a6e87fe838317dc9e096d1033215bc0b281d70372152c04b803d004106de0db85cb03815b9e1d89116adcb025c06e549d8a1a527229fc4ef0a7d13fe27f87030e955b8e1d083daa8ff1f6ca3f56e181961c42b6fc1a503ad5b762b7857f08a5034620e80d109855b6e1359236adb318c43bb549587365252b6bd52706e154be05b952eadab146408e550b8342542ab5fc19707361f44b5f53c5874e05549e28197110e21440e756d382c2321ab68c1612781523e0cc81ba90f714f443d948ead9f20345fa56cd84d209dc8b656cb8d2601ccb64c82711f95b1e22d81f0ad8b202c40a8bf6ad872fcc4048beea90704d4a4156c18a061c0c26085d90ff9558e0b29562ad5f17c4b5756bf85920e9c64893c4ad7b162c2ca8bd2ad771bd486b56b9ab52184cb5bc56d0ade3212b5ac8032d6956a62e585c9078656a4b5956b5901e2d6ab59c3c30ff559c62f89670ad63168c28b8616ad5f144430a53c582aa4f12b56c80f17a9595e09a9656ad57066c23685dead530b241d3839b26bd5a9e06496a5acb2073ab51c19f074206eab04c5e907da5822b50c13522714f161d393c4a90717aca4155b3881e56cab4fc53d10f60c3ab4ed09504ba4baab4dc2c92d2d5a662e487faacdf21ecb375697874a09049784e118eca1d8c708569590062044731553daa7a5a5cb4a92df04e641c2b4bc25304d2099c83b569584b60974845553daa7a491c82a8261245d54f6a9e905304da48d2b49c25304d6099c982556f84b6097c99f553d84ae095482d54eb84a609a48424e29824a05aa62dc0052a79313601f8c2b8cc6505a614cc2b18520edc1d68c4c985330a41d78d909857246c1d483b51855316662c8e291c8a0eb46cd4c599236368c1d38c3492370ec41d283b318b5245e62d880918b124566c58deb0482348a3d9c007002e0532214c5e329d510962938425118e234434b88d3104a245c0bb84290f65023e0a8808f2a2d1556020881e8a7f01ac4cf44278bd2116ca8d87232add109629385550a7e109c0bb883d104a234c48d8424884f109c21788d3122a1ecaad9c06b2b655a462f4853cad1f111c21e85828ce719d43398582acf7178c29e548f8732523aab5c5e9090655ac29e56798f521862b3ad67b2cea0bc4b3c488991122342b46c6090c0e0f32b3dd2052cf647aa29dc3ed0a755a2e2f585ed1d255a263ad93baad0f1d649dd568587224f9c1c65683800e0932b40c58d2b461b6cb3fc8cb2cfb249c3f456578bd6595ab3dc2ed235159e61839196aceb59d48f256778a061852b3ac2f5233559ce01c814c90f7233c43d56718a1e1852b37c39b291d59b609a917aacd7406c7c380f3219159a620a84ff08a951a60cf961887f70fec0a59468a94b0d74a524849909258e2a89c0692a25599e1a68c12accb16a4353844cacaf054c3b49656ac8359046b85663800e021ab30c5a529330d74a4c565f8b1255bab2ec0a10041596e15b80fc90e31b0c4385629902658a2b2cd595096d595e1a29482a937) (ReplayFast.packedGroup 6 0x577e0f789b8a663299c97c826b25b9299e129825f266129761d795de94b7296c26784e114b9296e53384d514b54bc62d092f0b01322dc475580787ca0f9cc02c0830b56113ac01c5072ffd600684490a304b241d2bffc3e907ce58dabfdcfbb1fda493410c92a8accb0f941f3966491bf204c46f57318b3e17dc2a5537f8b3e152a9b5c5ad0a5e0f9c3c9815f0b054d6e1b085ad2a014bce1b094b0909321240e4526fa2560bd489148df8c7a237c50f5261a9020f0417148dfa5e618f44078a89001a007ca0b935b14a20b8493083d107aa237c937936b2ffe28e29b5c3e907ce0cd43c983390ffe15bc54587c90dde5114bfd48df87aa0f4400694170e2a280c385878f0ff6177446f936b26fe4da49be82e725014dfe36b89dea6d70eac1d28997295228e29b1c2c92e6149be528926f14060e941d68a3915161e4c3ff526fa6fe4a0c173936aa4c3007c1708a51001a505c4078a890e2a4d8c1e9980114720f04501870b15161bc4930980324de0bb49bc580385ce0b9493e580194a25ffe1648313002a26e41098a032cdb0d0c0ff92aaa6c70034a0b83e5002a0f641ae8361042626e451c82c9100a2a2c3c7966d0ff60e6c2cf85c9255a495ca3c821b0f764d829add4812ffd4986930935b05f24d8a979c63d101e2a24006801525e60d7450f94171372084c51c8a0303fe0ad490e81ef13bd59b64b98a1f001a007c53e8779029a1da4b3652f387be4bcc1ee57ff900a2a2a979c3a3072e203c544801f00360054501880515160f0ca4083c1132e294412782e31472084c0aa92f30592287abfec2b125d14bce3e881970e2a0fa41f38371112e21440e780c1018603244a68a77098613f43708a6d0daa4c9c979827f25655fee2648a76aff329cc53283ed150511a6066846909855e46bc886e10d7e1fe2bfbc5050c295fd62f7854a86df151c204436d86de16fc1b657f38ce21b1431e562f8b4a1e3cb1757e78be62b0abf2c0c715653cfe79f8d0b01862b8a79fc0c9018a2b6279ac0a118a71b241264c299852314c79a82671e19314e12a97e698533cfc788825b1e6521ae4358f3e9237001400780be881700f432e840a8ea7181c3048c290ea6314c48d83ab1c555f3ebe797e51ba220246e757e5901620346ea4f519026375a629c6070c121d4c48d8c2918a53b6e124954f000e5f9276acf511daa3b3413a8edaafe33adcbf7c8071d793c0e04d817a91373c0c78382751de51b3e367863c83bf077c44d57ed9d8e3c7410c8f30ac9f042cb2757eb8c520932bf4c1e9049e18cc01057e784a63c72bf2c621282d5f86bf08ef2afc7026c12457e19df6094c77b4f2d8cb2588276bcef31e0e09ac77d45779e3e15dc2bc857b0ad23cb476b4f379e6e3b3c12f8eda9e6f097413b8f36afbf3b3478682651e495f7679d82711ea55f6e33b820cafb3065ca8b57d78cb23dbe01a94169ea33dbc13b82731ecd3b267648f191d8608cc7a84f6f9e3a09e47924f2d84ee3dba435cec704563c720f1c86b03c53cae0628edc9e173c2c79d8f11042e3caa785d7d71e1608a479657d7843a085478c57d58ea2048416957d38cee014410957d18cf60832be7cdd91bae20546e957cd80ae082a790cf211bad5f2e0628dc29e43201c61bc8051b9d1d4e3038609185230dc3a98d9c9d933b2411d822f1e413b2676482311d815f260198088af7719dcbdd57c780a2083abe2c05104155f0e02897c18cee083a7b6d7c11eda1f8c7b357c18fce1f947b857bf900633da602c0c701863012bdeccf7100e33fabddc20f002a18f2bdcc0512f6f19ec10757b580920812bd9c04d01c55ebe02582a32f5d1d4e1d38da48b831d4c2e057b1993e32b41d78bfcaf5f19bc1014c298c0e182461457ad81421c42bd5c8e52c73161cb1c57a995ae201c56857a78d265e9646e8862af4719eca0957a18b5a1f22bcfc2fb05fe49fa9c1cd130b5a2e22190d271270608b499a431f8642158c18f579d8b5216b40454e2982fa38a2bcdc05d00ae130abccc6c3287d45c6bcc9171060a4952bccc2ef05da450abcbc5a70c21460620784d5096945268a4918124d20bcc9aa579383a20f7292dd7931ce21354746517785fe0ba49215149a29245dc17f925aa2930b9c1749148af2b5e5417f82e924bd5e5693682f326b113b627384ec9cd7134426b8e6e89db136c2768e6aaf27133c2708e76af231af4370578f87da138c9d747018e02106c26043fd8bea118427d86df07fa1282bc6c4450cae00dc20456098b125822093c6530cb61f0204fc127013e0082bc5c167077e07620a4c5a1010205240c55789828e17dc2d0854b296e1984a9981b92a8202c420380832a96062abc3d08b248e09dc99f5785806e195c2228406af071b0cbc0c65f0dc95dfebbf8343068a2e12bbfcbb9069232f2bbec1ff07664aea992c351068e0d4c5bb52f1828e152a94bc1e903ce07ac99292f1252e0a1c96d574585860f6a7e7ccbb0d0e32c27ddcfcf045a088411c8fba9f9f5d14119821b1f9d5d16ba28fbeaef7494c1399094a5cf4b9c981927904a64cf2973d2e704aa099c91d52e7a49a096c9735779aef249e4856826926795de6bbc909104ce4182bbcc27304da4932bbbcfb5236a08648d152d3874a07fc9694feb813a54247f58d76aeeb00cc045509989861c32839d77521324bbc1399072a133)))) (q (q (ReplayFast.packedGroup 6 0x30c15780fab0b71b6c0568482b0b30ef41eb5511ab9654423c0c7811c8504960cc93c103ae025c09258578ada56622aac65d0aa961560288088b0a7131426484150a4961463b187651c25404e8098550b06b60ccaa658318b4260c220cc4193069613e1208372b09b1bccb6353b7800a001c06c53af88b603140e39595096946369db918d0a6e4ebac25c14302960082c24c09b004159ce0dd96730379611e927956f25d143ce88690e504b643cac22d2f90f5a4c7ac21c3e70a5e160ab55c0170a665aaac20d4590ca65022ba8d2f10b42557cc18554b8ade552aba7d74f2ea209ac129931eaea34d3c12f92eaa6935d44b485315a12a14dc81652e3a5c609c412b9314a5c74d2413292e2b07f188431486ae825f0564097583d8ace15d40c655e58ada5792c1dc5c90bba06e2c1bd033205209ac816538f83d6079c19d538785c20cea8b4d339268614dc8b45187a30e4e1c29b938eb06b11542278657103d52260268031011113ae2d592f1028e110c0c544e789d6139c2688b4280f316542f683ed0ec601dea448432800301dc0008078a917138c343948aac07065cb014149a5e260c40a4955e931726244c58020b067057403f818ab063051c41556d98c425b62280c5012af91e563cd879505bd183e2b5860eaa3704d4a8d58258a0a183c2b5856f098660562ed81d28a7717a429d412582ca049401057bb83ce5eeaa41c76929055e7e0508248a8e71634a3954f98b3253e2a45c5892915546e2c4951a991f194c647562d8d861b9292dc4ed24b539ae26d8e6aab7f178cadf55eb86065e7aab7c2532add14ae0aa962c882717e4af541238a56048a1f1c3e3082523fe1a288fea773181c9dc57f78be65fda1b7c66106dd5da633897689c53013c7145809806a5052b5ec5992d7955ee2fc957a8797059c1e555a38b1a568a479c60711e55fd60ad8c86adf3166cbfa44c7898e131420e96f8af1f1e643ca94c129661ff221dc0530876108248fc45b123d249622d85ed1249596e2748485301258e2aefc1a503a55516035965aa9df0f9431b86250bee60928c0c45b23014ee629783e70b5a1e3c2c1539f874e0eac4f94f718c6618dc31d862d0c4a237c4058a8e946b164c2c68a7c86430f9497886370c4a1de41908a351ee2330a51ac3a1192e0f9497886370c4a1de4c1e8320942f17e4aa245afa9de16bc17e830724d916be9bb93a9060249ea190d8212fce0f9497886370c4a1de400683e90c66007c1f3801b282e16bcaef82c3049a0c8451a82df142e067c1ca85c9037a042c087976d302a5e3cbb2935714224e7c94582ed277128d619083d92bbe0b0cc1083e525e218dc312877902be0ee451a8f710ada0632190c62d002a577c1078637003e0e841e882e1066a0c82aefc3e525e218dc3128779003e18b400a83df07420b847b8832102be0634107856d06750c86c1083e525e218dc31287790642285aa77d38525260be49d453b98c66189437489a91442276434493b894231d943b18a1a8b5f18b431286af1f761aaa190c3e525e218dc31287791ee23eec3168cc30d5e18cc00d824f001a505c16185af29de286c50889a90ec60d2c19054efafce0f9497886370c4a1de4aef881113bd16be31283e525e218dc3bc86330c5a279caef85ae998716b4a774a358c6e007c170862d002a285c107833a942f189400694170c6e007c1708f710c6618b450b85af14ae60c45204a179ee2189400694173066062403095ef07ca4bc451a8a1b142e26a450a98350bd61d8c6614a359ee2189400694173066062403095ef0c6e007c17083e525e24dc451a82c9149a292452389b10eca60d42f58cc389c60fb43468438946b18cc31286e9146a273c661876913b24a4ac19c637003e0b845298a21147a60c61649370af1f18cc31286e907ca2a045388a63151a2764bc74f71801a0fa431986370a5e007c00d862505c260c41279417306660dc1b085ad26b61f84c1086e9073e60ecc1f98410bbe27647a48f2505ea3dc2c20c1b303625d62c1fc1ab03525d62c1ec5ad0c5a18943e187c50b025384356583b87d214bc16183df0f8a06ac0d985790bbd60863198625304260e43715837b06618cc00d9831049e577e312800d282e0f9497886330c6e18ec31697e711be60dcc1d8a850ed20b0cc1c86e92bbe5d3ac1dc3e525e25f9cc1b86330c4a204454687691f760b0cc1c8a630dd229c4ba786db09c25824134934eb0730f941f485f90176144c25158379502204453e58358b0e162c2c48a8914c65624c1558338c6618dc31686252fce287c40885af26b6201c5145831afce277c408880713ce4d6c4f5582f83060f7ac16c0ab036d5c562cf971493b3276436a86db13c5276653786d713b160862fc9820ac330e840cf83bd2c314bc62fb92f0aa330f941f495188bdf166c2f79478b0570f941f3862d0c4a168c28b86ab089942de1f686db216d60a64ed89eb0dde278aa77d4ef2961609e1b0878f2f4160963b99478b0471f842ef582187ca0fa405d84a8b03f1434251581da6e24614173914eb0371a2c96958198e161322c0bc6f514095fee37986ef14193eee28c980685a33eecbfd82d1245208ac7eb581587ca0f9c2d58452aee75b749ee507daee641f2c09c069133d604639e810d1f764b9ac07c1ed2eb209d4bb7580d8712177ac05c4e52c11) (ReplayFast.packedGroup 6 0x2a3acccc1352b7d665e36f874c92331374062858f11c6103c472972511762462ccac5330299664e33d870cb32309c482d598f803e00340a64cdd959e01ac66e597b8cb221ca2a3c54732f566361ba833cb317196c3bc598995aa01ac67159878a6614c416f598590262d62cc1c80710263882cc0c80717f165fe1a4890ab2fb204c4038bf6ad9f5b3c5fc57ef90265fba20ec461083955c641685b32ae165de0349976b2f755d4254597980de4feacbbc34902f164263ef86fd321165d600a801b07ce036426159738d421f0acb8c8bb280a0314a86c1cd03961584a86596f82a20732c84c60508c213ecc84877aabf31f6c0cf860707264fdca0785732bf165b636d8482b2d711a401056498a5e5922b28c7032ca165a69ef85deb2cf12a425284610a45659631286370eed658e33084a8b2c320e4451595f89e6137471b595d88c213ec253565188c259421fec52d0c0a118427d870107f9531e302846109f61c049e986df0dba531acadc499091e1302cacc89f11f5655e06295bbab76158425b595581865512b12c1972c4957ce23084f72be563de03580fcae4b213ca0288c111ca5c9425a55bd8c0a1c04a63558d8ff21fec37683a33292072c2d985bd0c1a570c0f8441589ba179430688e5280a22ecade43fd87fa63da1fcc4fb08c21c0430284152b1a531c36f83f927a5531e31e93e5298d654e2d9860cb2a31e6c1e087feab7b116c06295bcac6b1e6c1e09634b29f071cadd85b311762394aac594d818a652e0e39949909e501446088e52e4d58de23084fb2c6d58960619624b28f118447959458a0e58da214c1350851650e2ed81b8a98715d40ae94c2ab8b15b4ae25939815664e2ca0d78f0ff50a9e43782a6b27f097c8e1436f80820dbac9ec27723b9226644c8862aabf152caaf94b6b27700fca0a55d989fa5762c9cc113023a030426584b4b26f07ac0f4838cb26b103c2668434b1eb1a1c22d98f4a8c305541d89460b267197432d9478a9ef05dca7b9506b24f135c20780c9324d64c631486e2b25b067cc96592f878261eac96c3a1142d551e2fc85db2a8e4f7ac95c5db037964a631a86e2b24f0eac37996a4b0031b44c00826504e24b72c92c151279a071ac91c4e108f96486a938372b23f144c08e4027804e0772aebd5d709456476a0380fcb237144c08c591988c213f425359178db61b5469a4a5d832e2972c8ac05701b163861f698e128b9644eb3b87033223140c2e385c90982643e2be87f8a8bb1334a2e590d87ee4bc2a4ec0832939642e62d9586abe35e242d0814725e206740cd83ff0042500caf859098ae2177aa16c3f70b3a50b403e844e9ce3032488b4cebb21239c43468ceab2131a243438cd8b20f5e34252460f8be213e4307877ab20b032486759038a321d32c7fc51b0c2d6386c7098feb2030fb4c7fc58b0bd214e2c7ec12f004163ee3688748ab2b031422d9594878f1e6c1e395f8b1f3197420158f38b56051c1fd983325e20f949ef97888dd7140c37554ff89c653faacac1cd2b2a63ca236c6cd08d963de9f285dea7234e4423d90aab1eb103ca4358f389a612d2abcc4e508b655e2c78c5730ff163be3b287631b0d50b61f3942cb1db139407f58d58eca6352c75c82d01f963a620795b08ab7180422d80c509a64ebc0e3855b31cf22a442553f7a7ee064a354c6530d51639605880b7125920063cc88008d03107c34058e3914a0fcac26c4d101926132c55c711315606742ef58e191822332c3bc70330ed637e31386390ee5580630f9600b1bb4dec1829270a2e345c4932935105e645f2c6dc6250c6e1dcac6cd4650425502630f94088f3f18b431b879f3085608e31b863307d2608ac6bc6250c5a1aa2c6ac7631c2d606631683e70c660fa4c0c58d3879a0f62c68c005017d633e04b804d01b1633619e83350f2e0b82b6ac0832da92dfe5bf806d154d632e1db90ceb193010cae358c7880a579c02081b6b18b4e04abb8ffab1870acc7c758c185764772c5fc6210c521aaac5ec03f03f162ee04b80d8b173188431187e0b16f04a417058b58416083402d9464b167083c02d8338b163110c9e18406b15f06a42ef58ad8b3205440bb58ab814e093a2d8d4110bbd1216361824e890312042d88484b15362a41d783a71c7d62a673183b51c49615e1de98570c25629e03082d0a9571c543448fce88831104a5558a587260e541dc93bab147067c3ed8392b14315b42b78338b13f1d5c3f0589d8c4218c43b9589b809a0212c4cc3c12975625ec4991f48f031e143c058958cc65882c49d13702de3eda0b1c335067a058c1705891ae025a8ac47c1512c2d62361739178b1171e6c3ff58898ad2177ac43c6072822026c2ef87d9049d621632d865d0aa1620e1cd8d4297930e745e45881976a0e6c5e456038c02580ac3fd6bf19a561f61d083bd2e89577604d80be819b0334aee587b85860f72188c219062161e6c3c83af076e367ac3cce630756374ac3bc5070989404e2fb88a1202513fe38184fe883b107426458758bee177ac39c1ef24fd61c61e083da905717dcb81882ab0df0e6c6c4586d8ec65822c35c2ad23a55c761de83daab071994b1043e387c65c7227fc8f309fe176423386a32b0561a61de93d6b0cf0eacbec58658f2e18e43159612b0c70f041eb5861af1e1ffac2fc3bd07b16116c22931ab0bb)) (q (ReplayFast.packedGroup 6 0x2b965728b5134cf201c5a5892310062d3a572cb2116162c5416494ad07860584cec944715ca5e7cb4b8af8b09f1f441ce984eab87570c3065a65900e2d2a2b1c601117e230c41a88530ac555ceab9863cb4c7017410759f399321f5cae44acf92962524c13935b0caa2b3c58a96130c561de2567cacf169a204c9eec92316952b3e189982726b61954a408b2106c216b44a589490f1e181c64c869b161667445679a530eb267cc57c407f82ba01fc9ee480d96a2248c4068b4ab4c31ecc62d80dcb4bf0d041ef58618dbe18f2aafd3c32abd52de32987c291b30f8446c4cdd8f1e1ffa5e9c9e513ce61846bd459db10a1544a5b849d0b3a56d2367c52f0a62174c2ea86ce86130c248979205060647b2184c309225a0bf489c430985f60c248fb4b7f96fe3374037806916592dfe5bf8bd2b4bb195c2045a5b88e610b41f8471b8b4e185a27ac71b09e96966861919d0532464a27ac4b109e95a3e3a1968f0d610cbe2b7832f34a5695e17982f72351695625887ef1b8d3c068d88f010cee694e108821300b6160ac71c8590a6e638ad28c73f28b15bc66558811194d0a2e14591df2de2435a145c28b05220a8c8d6428ba1920a2c8625a4f801e001c0445a4d830606dad0ada1519794d968ea8215236145ced26936522e60c1c176917ab49b6934d27927f05ee495ad27c2ef0612498ad26d141228a0bc48a75173a6ca45cc17a9188a6cb0c2c18282f326c931e663c880318f5692e5f9880317e166064089980b49320444018b56aedf003c0038084aeb35d64bb7827904c6414a223c7bf088e1ac2d23c64703b9186e18b861ab48b085c0ee5a43819205540e654d18b2e5342a16c50d07f6519c1fb957b028650b4c255a418bca13a4aac5a3f8d2e04c4b3d5a3d8f1205540cb83990faa0b2464941a18342074ad1dc46f0a6a0fb4c638fb0b47304d40b895a2a9a71414a6955fb831a57ec0c441498b4263ccaf88148b46f051cb895a35882e114ad19c01b001a02fad18c6612b6968be2d485a50a4968b665e8cbb101232fad15c1970fa2681422d98e699f7204467d5a298c1668747204cfb902633ead13c807190168960a38188b447294451c8a89143e5afc4cb5a21901e397ad0fd6bf1b116876408880f1c7533fed0e8cfb19ee203467f5a1db43a33e44048cf4b43b202c40a8cfcb4375d8407d5a1987920694acc93d70b023cd40ed461b90ba211cbda861b05a5685e4088803101e3ae2d0accbf101632e28f7d1ef23820da48f15a1382b61e3c6425a11a7722892d07c5ad06c268360c8818d009a00cc04f54aba956554ad05cd892e96682c1d2929ab41737746c496ff83fe32e2a55c8112dfd3f3ea558fcf0d1a37dad04c75905b5681e1e19710b40b065c0aa83a7039d646e05d991aa7b764b405d85f70a5a18240cc86b32a82612c065846527b6674c2ef5a03808e009407380728e4b190433684310e4a1a4ad00c64503be0fc444f885eb323466c12991c2af0f5e1ccc859ffad72200c68a59fd9a1e204468959fb8d96093a9aed9fb24c64d9417c935cb3f767ec93f82e726f567ee17282ed24e167e61dc99c0b2d306240c881450aea15ec0ae9968b3ef18240cc9648b3eb0b241a192aab3e70d0c0ff82c925554d8e0f79362b3e30e6416481ef24ad5c0e0a280b7036d15362d085f52e061532cf7c35b29d167b62ee819b298558c61e0879b0b3e58c2cf5d553291e0f3ca3e55af83325bb4ad781d2b3d307fc15459e78cf6314ccf2c00f041d678e2d687c4b3c31de49bf8772b3bf012c1448202b3bb491493582212441676e8a182f724e167660cc81d6af0f6764bc3826704d242babc3d9d9212609ccbc359d984ea09dc135908ab3236764cc8905504f25e1acc8c26f33216766927906304da49eacebd1a9224614dc8cf59d58f120c92ce9c6cb2a9d62e63ab98b90ef1513627b944cb3a314b42988778aa8b13c4aa258f789de63dace7c78506965182c12c19907765b4c1d096a32ce65bb40a58124a9a7034cc1285c70b96130c380c57f03a516fe23087030e021d2c3a486530d5d158e2dc81ce8ac307340e585610ac616f42df84b929a612eace6c4dd333a6524ca9c8e532a54b561d981ff25a9672e3ed87f8a883067ca2059c9804a190423d99c7885e0fc2ce2d17d230a0c1c8a159c386c25e82ce0c3610b5a057c9e494770f26543ca4c8861337f5f0c19d59bd8dda6382cddc51b2a7d1b36366824cb373203c68859b7a7a21feac59c3350c561e5cc5959b5833e02d4b42538f82be1e4c9c759b3af1a12a29c7c35f271d1a96352869f2981654e0e681cb0ab2654acd8d50f0f8a1954cd4595791765014cab5949909e65244608557096d56ee0629405117665c41d187ff0dda56ea7e3c76f0b3e3f1acd7c8df1519323e2d48c8eacf7161cb3d475f8f2e1d7a29dc5890a7552260809488b06716acc195811821e6042212c5970849109e26b8426ae1b1364b8644b38f1212cab75d5692dd55bee0b096faab3b1364ace44398b1210e2b09c79b2c25547e266951e9ee3182c7b8417380d605cacd6ceb12b46387acd5c8131cc9667e2c7999e8abf157c25d599f89de0314ccf59a98eb21de2a2bc56b28ad669e3b48e5ab34b03140618dc4b34719eca3157ab89ba6674bd559a18fb65722ccfc40f2e49667626e9970ab1b0324ac6599b91be) (q (ReplayFast.packedGroup 6 0x1f443b487e91252233c29d967b1c5a5ac471d59e9947628f42ed85dd03360674a0199b9338f68a4ce2d7e71c7566e61b085ad32d166c651d8a3d0bf264b405d97971c4e38eccdb8c5133620d842d684590bb617740cd819d280665a222cc5ad06c238e42c385e31bbe149c0dc81310ed214f440388c71c86580c30395010f1e116458599d10ef21d5c2ef59b7817617e40cc95cb037166c67209797102238eacc3d5f131e65d42c98c3612b8a678abd2c3ad0dea1f5425d511f8b52115288ec4bd0e1d30362fc992b0951300660083ab075a3032600cc01076e335a88dc583087e064288cc1eb03ce0cd26e1c2a10fde32b26d6c645338d36a60d287db07920e4a268c4d109c613346e144d19b5a13446d4420384065e943484f9f89b23e7c39d911922393e7e88f911b085e3e7a88ccf9b085e4462400c20d2fa22002c6ed1bd23aa096c8ca43f78bea0fdc250586f89c258e22dbcb5d100e2d5225cc84f11822134300840f019216dc25c58518f260d7c2d699b0af17661c9dd875d0bbd598615999e881af057406b563ba8221b0ca27824eab870b9c9b9482bb34e37b2284c013003203721ffc71b0a12169c3ba98db028e0ffc31c882aa987570ca61464f987a0fb462144eb8a620b821ffc5a707fd10ee02897c887ff4bc40a384eb08760ffcc1d864f031513ae2f9871b0b4e4bc4a77814730625bbc4158493346218e43ab864f09d558be3b48e92944b570c6244a1194222892ae1c7650ed231d2acfd03d01ce3eaa038c8a7105201c2a61c76318851d560ae91f8887717cc38d85a7028e60c441593c32ea258043aa84f9087536466c89194a7ff099491753ef8c3e64c26c8d1bd04ba40f2685d3ff0ec62032327c5f302ba342cab3443b8be61c6c2d392f129de20ac9e18443087618e4ba893ef09260574ab340278c9e009a512ca810ed228926b1d8511c3e1da47584d0f86d20a4c18e8d909a170564a614d098de21bd46b14ad99a1e5f9c5c48d0927aa17c468385972b863444b5786130c2a2b642d284cb09f201ac6898d0b0d0e103ca8388ab280a22ecacf99ff181d570eb388d09ab8650646868d092c5e562468383ed2fce2e242c688031a2a1d8cc8088c7119a22ec45896610b9258ec30b856d0ff21bb4381945d1a1558ee281963aacc350646868d092c5e562468383ed2fce2e242c686152cee58ee28d8d0b15b201acc9a562f924666e468955c39246344aab7d48d2897674cba487f8a74b51742c785e52b854d4635686ab0f26512a8bec10303a53c0678096932ade4b7a780d24724f6096491a4b4d81a65e2a184cd0f2c5e4e941848d9f0772329cb308d96861345f46e883091b2e67e45d283c11ba60f446538d0f2c7620146e782c3294a2bec04680691f5d0c2618498dd17490c26780831306ca0f348be8dd106120f4c0ad94b110c236241e883d307360b245a69350acc30d0c6c44f01b0de1f448be8dd131ba2e942d6878f07a65e84b3083c318620d94189968d07a20e8c0cb83132ab6212c4488371062e3c02c6ed661068a3622b30c3d107a661bc8f653dd8e7267ca8bec8031ba60f0c1de8d9f0782365cd0f8c30934316840a3971325e226842fb8189031a06dcb46803733d93fe61dd83bf05c539c63d78ff8969f08bc111922291ef671447b98dc86130f4c1e88d8906122d3c6e88d8907a20f4cb3093dd174a0d4c7388d0f10ce62f41cf935726f60bdc8be53dd9b125b9c9ee8e70adcf62f4c0481889ce339c43b29384acc336241e883d326ba598417882fd2d4f0c1c92a4b4f969e343a5a5c2f126b90c265a58308acc336241e883d32d825a9a5a7c3d30f8636241e8839f10ce5984b538b4f16965b06b6082eb0602495ab60d26505ea4d425a7c3d107a62d3c8be56a787a60f446c4966123124d745a5cb4b16a15986af588f726f52d2e687962f169558ee1cc8d88ac5f0e7c6c44b4b96964e946e88d8927bb0d4465353a587a20f4c8f64ff98f564e925a5cd890eb20f4c3ad99e3174a188c5a5901507a61d6c3ac946f1b92678c5d281350f8618ac31183d1338a04a40a68033194e05b49ee87c528de16a46e4814d1b561ab4020803900de1d0c39f8ff9094a0fb46db53dd9ba269442d78e718eca1f9c9bd4b5182524eec1dc82e0969f2d2c5d294771b2e2d361a18ca696970d3c6534b4187821e6ccdb9470965b0fb421c4b15881e136406296a49617670c32a935a95f31cdccf9437d86fa0b823d3c59509b222bc42095070f4e5342572c35d0f260ce255ec6db0daa35aa092c039024920365858ae5169e2034d338b51077a1d943ba947f0afa523458a880f10222d345a596c12d722be45a080df157a0324b734b2187760f62572c92316962034a409a68954f103cb53494b8786056caa881d9190a15b4d064949b41e0762406caa7169a39c45728949078220324a4cb4d06ba252c4a48b212c5e204c5a54b21901a2d32553cae5154e532455e4aa79ce22b9455383c116a2201c9ee4acf841e00440494aa795f22c847388ae5294a2cb41ae8aa716a269943c9835d2cc216943e486a10ef21d64c594aa792962524567962f19ba2a9c5a587030bce58ec5a04e7195ca2c2c5908b4f34d62af43ba87651006203c5a88b4d0782622c3818af91682037c1d58e70b4d753245725a69900e2d42572cb2115ca2af458a94951615) (ReplayFast.packedGroup 6 0xc405f958f00c6005c17b95ef232d02460168715085e50ac45288fd2cf1018e0d798850cba196c12999d7101a0abc15c91a90ca6468c37387150c7e188c31080bf2b1e024404b90c301e2468439991a70f521aec33580630d22465c47c838111b6508c3f0420182ae5f841228ef5237a464c13391c3035e06d40d6912700565074374863f0ca6196c32e91cb23a2471c116830b0a6e077442b88591072229409e942b02da108c217957f1f51055eb11824480c71d4432683e103c200b409085370276203441b883b055e12ac42388170c3a229c3e5824705a6055c100878b0822243ca15876b06d2165403184e50d0a10dc455887f0f560c92122d5df2b9a5984b8d8f071e0a47340f0825504a648048d281af036a00ec89b958f017e30ac00b80972432404cb5590d52b8e47a490781210ea20bdc1f0864d0a6e00b4406813b01da20dc41d8fb7108e229c3e597d705aa50ac3b59215048a1a1430e571b84de09ac12c91931dee470c77a803b035e06d405f91272b1e005c615901323a25aac8df82f70db658846ff86650a6e471ab55c3810eba0b82b30d5df2b9a46f48ee825f03e64652af7c38105c1577eaef827104ca46f2aefd1cd04ae4772ae6d03d2096096481d55998d6654ba2a7c1f70a9d561eba88404aa1b22f4425950ca9b717dc0dc4e41b0761fea70bd587010e00c40dc49318eaa5f22021c0432e3522de1ad879b067911fe207845b327211fa06ad55302b64fa41d180c12fce035472088b7143e287470495cb1b122c34a6497f5295a37746f48e1d0f121f5437a84bb126221bcb308cb89c1f103c26c84b6944f1754ae448b7900e383ca6d8e41028e04c406a815b27d2554c0cc86092fea52b45148a271c2e37ecacc95cb0b0e178c4089983340e13741b086a700fe528c3e180dd0ae61d84c5c80a30a7a177c46685f9116e381c693959b88b6616aaccce411452289cae58b129c1f035471c88071c1d536e21195530786536aa5fc78f297d536eaa98811340e16b4720813f02b64fa41b08191009a5f24a538321280652ae4038a26a7e31e3ccf987c09c835f9c0ad94ad25e639040ad97e727e2536a11ec1ff047938dea4481b881af0b6c318875d2d550356bf3815b27d2035c06a8e372956287c50e93eb29b7200c9798e1aa957201c71b53f19016056caa992f3340d390e2fb81470b4267aa720d4ab1c4538ee0ff89a69c6f38ecaa98e370786289a71dd7e702b628a450f8811342138de0ad93e901aa035c9f58e371c730f0caa94e3782b65f9c70e881125e6388a718c1990c1214bccfb837b304538b63c795989c4f1bd425d4d998f1e566a628c15b2bbd2efeb1284e92b99023e09a808e96330fb422cc6db241d0ffe0b28c5108b238ec40888071c82390ca408e2707fe0eac6cc43ffa902389c0b28c51032e0ffc5df951729b6366251dd527309d116622c8b190be64fc471689231c8205946288a3b1c86615ca0c8e271c725abcbfb85270bd61d8c7188e373202116cb0188c688b3116451d8e4288b311641d1816518a20ffc5df83bd1c4e36640cb97d929b7212c448984f1a69377e1559a5e99930d8c1ee445982ca31441ff8bbf02a228ec72184591c722efc6648dde9477201c4018e3b1246390222cc5f7147628f43039419343a39042cf878f19ba11643fd87070bba2474a6094790cae1f0222cc16518a238dc06283ff177e0544491948119ba38ec71386ed0b26657c0cb994a82cb0ffc5df8a3b147a57bc71d983333b24f042b7814f0b02059422c83a11c4e34d46ef88071022390c72094db2f3e33743eb87d9322e2c646648e390382612c6cc80d5055e090438691bd0ce20f543e44cc9a9060d3c6645917a78216042b799d90332033c06995330e1a643630f86710ef21f0222cd83327820594b6895ef1c7628ec51e990d163254bcb7695a908b16436c1983db01ca0b12c7ec1c1024a5bb2c2ec5a92a5960ce1e18e43338e57be4918e412d72200c72155298ade55921ffd9c507fe31440ad94ad08b3201c72143ff87fe38c4af78b1909d2116471c9529026256fc3b48ddeaa53116471c83ff1c6257bc58c84e92c7223c441988e711ca161ca949833036e02acaf78b191a6a61746cc583387fe38c4af78b19036a1b9c69a9917015a412aa94c3ff1c62116471c85e90a4e5a8c7138ddf2c061f4446486970bd21da41cd853908e21fa222cc3ff1c6257bc58c8a3b147a051c2fb85a11992671430584e908b20fecc1993df03721b9c0f98d351bbe07bc36d91a488b32c6471685252abe01b47d943ffabde2c6422c814725e264341f58e2d07fe38ec2c784ef100e20442f38e431c8218341b0982711d2062434188af2a510ffec18860312460ffa22cc5f9158638eccf48c51102239044038e430f1e2c2ca408e27304e4d6c3038a3b147a63f422c87790bb6177431899b92aea66cac7ec5ad06c202f405a99ed33a21de43aa875927be4facc7e55ef947628f4af795f1336167a60ad94ad16e2390cce3c8071c7557bece38e31338a28ec51e8361016267a42fb95ef1c7102c62d680b1016e67b403d940327d60564a5859edaa960642af7c5ad06c2161c2f48d35322e201c72194812a02389c3b0839d0fa21fa449488cf2d2214e409883ed2bde38b2cf4ca3b147a377ccf481bd03725e241cb83a1026238e471399170bd2))))) (q (q (q (ReplayFast.packedGroup 6 0x12432483e10d2a1a4c39286d91b5a236444e88a70efe217440b88292f6a01d40398153059e0d3407d8323110620ba09dc66d085e00a43249a0103be1b64bd341378da200ac0ee881e823f08148e08137238e047c015919303ea47443248423282a07cc80a8005001200fc01a903b0c3e188c32c91271f5211ec8e585370272227442e88470276474416982272356084c18983292faa46fa169ccb30a9232da102c137023e00ac8c9834103ea4744a0a9015007e00d432c91271f525dcc8e58303047605bc5ba41dd83e6091209cc02d285504de01581f72325047e0159193023e219c8e5411f8056464cc9d811f1f5200ac8c981f7238e10bc89381f3207611ecce4889d10ba505400481f5202a47443118537026e04e409dc2f7237e0b7c1898329235601243368227040904e66f98df10bea010a09bd1271f5247040c4816f06062eba08fc02b3012464a015c6d10a8a09ac12f91bd07aa00aa04cc04f03020212048c031011a5dbc2118445017e215423783f0805707b441d826b04be46f413b903b05a63ea408580310c961b443c5854510b61d4401582ff0122472409b809910aa11cc08f8859114a0fd41f88535084610ac3ba91cb0f7257ec046411f821600c40ee9a45046246ac8e597d300a2593c0af80890896063204cc2ff005602640ee9a45046246ac8e597d32c9e539cbc6409990ae20e433082ff0056042c0188ef7036a06b404c80bf091a177c3ab87790a6a04ec08f8121237e0e0404941378da21f8c3e540918ea2042c09b87cb05fe00ac018878b0a8a07b409c80bf0122003c3b584432b0e021a09cc1ad036a3bdc2378493091221542ef8537121e228c09c8839237e04ec1c0875d023e0b8209bc75105fe00ac08580311dee1e2c2a281ed036a06b404c80bf08de124c24488550bbe1d5ccf086550c9a08c41ac81dd0022047c42b88591072229409b83f102da108c70b4099836a3bdc00b80b501321d5c1ac91cb2f0a1954cf043598eae0bfc015823103ba215c44683d10742471417087af237e0c541ac485b84be09dc81d86d1035e1512169c25f04ee40ec36885451142216c16948a184d6097c8de86d107aa151242dc1ed107605bc17f822f026201840c48b7490ab1dac8cf483ba332097c8e04837913e23741f886d90d25091612290412076098c825481fa3264694131919a8f97474412f92188f173bd412f8f048ed7483c12f91c68ea35d1c89346bba7fa0fb47d8464da396097c90a4555807a101c450881e8a8b151413a993e8a8b473412d9200893719b410142d3835e449a012c02709360c941ea849b05a609740138325004a3ea413b91cd0a8a47448e087ab06021aec20887c28a8b196c2a086e70dd21cfc39a86bf2396473cae483d507a247048e2945b0462370c8d5449b804a5754c048fb704ca3ea2169c027064a464c13291a505a610448d14475b16e50040dc42d384ca4694373873507aa46643d782d306ff469c1e8919d05361fbc57f8cdd16010b4e13291a50dce1cd48d380ad07a2467414d87ef1b7633746de4025804e0b4c192837f04ca09748d2841123461b9c3a091a1004a027e1ea9198804b10c407a86e70e2a3bcc77780250f5e08ec30c88fb11fa227c41380730002680c022804902de430c8c8912303ce11d48cf83e50cba01042aa86e9013e1514a0e4475804a11d46d6437f85a60c940128027232609dc8e6864d224e0dfc8e8849b0822472a24dc30b04661ea4d23885b11ba1b9c38a87410c3210c48e4437fa24e3bd477b865b0dce1ba438a873f0e6a1d0431886bf2396473c8e48647046619ac218869311f62154d2382ff05e647048df849b06fe04b2326c2d3232609dc8e68061004e193448891c70dce1cfc3a091cb08a24724217847501ea2ca2326c02705a6464c13b91cd08224744169919323961ea432691c10f860c0435dcb11015a3812326c02705a60f5419244118e7e1b9a192c325232609cc8e1432584c209748cd42d38c9a0b4c192993b2baa1042332c6310ef110460fa8265226e632490780612432405429b8659101a104405696dd0b52062c673806917b91936c9d866523820c94c6491c700c2449c0c4816f03ea19348e846658cca1a461ea80268ccb1994122468590e606da332c0ab317a06da169d5d505a5193629b880d015a2f72169c027064a07d41228867202a1994c9d83d505a5104690c920f082244dc29b8e6d015a2032169c06103120b4c132912723a2472c8e0816f0f5a0c0c5dc42d383120b4c90c9897241e44dc29b8bec864b07d41924541b13a1ba2208d215085e483a192d93b20250b568e5826123fd0b4e90c95d32429091612291cd04c24802122c27904ca470a0abc15723ee1ebc90b41578f561ea48f94027804e055c10095d504890806100903b04a640da100c26904ae464a0abc027048a46f481e825d2baa465209ed9590c31018e4398c2b0ef267842a09718804f09140ab97e10402018c09e81b5035a009c9de413db1ba0954cc8402780c606d401340639df2094c7774027835e018c32e8027233e094c8ec4063a252094c89140278cb6194c31f802d00c647848ca91db061602447d58233004e10bcc7140918a6e0c2c0168031017e693cbb7842302da50accb0813c80c71b9c0d798850cba196c329863f0c46094c8d191a933ae203415c80911f4e) (ReplayFast.packedGroup 6 0xac048811f04ca40dc001919f04b24654368881f01f601cc41d83a107a206b40da8ef31dde00b4d2c809e805b025c081802d0eba0b8400896d101b103ee01e87230e4e468c8d084930881027e0f599d92186099481b8259232a027c8ce83e51b16368461986db0fc652541d78db923520ffc6eb80bb0cc2622c57e961b2f95027ecec803d1de63bbc161802d0eba0b8400b80bf0926027c07d4095a33a0da41748094813f430c01e83e50da202d4b2880ff0e721fd437f91a30c821ebc04f919103ce5f44107892d00224f4419c40ffa3420f948d387450ffe12c432b89fd2f1d03ee8d085d92186467407d91a7098a695207dc6c50e72627c3f081570f861d74c598c58812b430c04a919d34b20c540f18246813f19b4112804b052a080a048c0730006047c132809103ee41148f8803b185648440d7913306063cb490687ad30123ec40c4816f0f862ee2048c003023e098c36882452b0647ea039c003023e099412c826300561b44039881f03ee47ea039c12303e607dc822402d807a50c4ac74003823e099412c802b026e01cc001812310ce07cc8244003800601840398137023e099412c802b005a465481b883b2346027c891818902de02448c894452186011c8d0874300e3043c1624047808e00a4324842d34b603bc038409184ca40dc01483eb07c2448c0b78091232e03ec8d499d702720c0c5d940fb8caa1d640da99e08123088c0b7812105d20244445831706ad024604890c3288a4644111861a813f00ac016811f04ca40dc0d781368123078404a8047102d00b60018073026e047c1328867209206bc01d8c2b242e47cc03083eb226a06240b783030a6e055c099400380e6047c132800330123dcc7968fb4800700ac08f825904ca04dc039813b0c921ae48ca90371f4e468c08580310006112c016989b035e51f4c67402d805601cc8d1811f0d72192409b8259232a099481b80030892468423984230062042c1f081e121860254048804f010a05f40af815922465f4c016919107e2012c14a889d0956205c123812106ca511c8cb4091805601cc8d1811f0d72192409b8259232a099481b800308924684225883b01221c9c04f81af0319027e08583d1233a00c4042964f002246441d08319319a0ffa048c0730056468c08f86b90c9204dc12c919504ca40dc001844b1dde10fc77985830ce6430c22491a10062042c36887150e72469c258829d035e448caf2809f005a4644048866f113a236c37c40038062042c7798eef07c20784046808929120044022805102ba430c0d791912962025414a91232bca1ac4016968f0e2a1ce48d091a7096219bc37c89051206207400188f510d2081c090874f048e0c4c8cb836505c501ce09b811f04ca09640158073085e03fc07d813b824607cca0a80351ee5048e1ea919481ff03fc0d7903681ff60240d78f7281f701cc217802b01f6448cc048fa281f700ac08f8265024640dc039842f1f4e10ac12c919501f620ec8d08ef31dde108c09b83eb0276081407f82e9232e1d640ef8775059e4bc4abf42cf9f4e153404641df8eb200c40da81ad03be12242ef838105c20b6c0089477010d077e01880bf2afe005ca3b943c81ff099481b842b085e09648ca80fb1f4e00c421181df0a6a1dd407f9a4f017d090eaf297a081ff099481b91a1092e096439193ed206e46848ca80fb04861cec167963911e220cc07f837e859f0e84ba54243961e386407f97612c7108163d7883a83bf40dc2178fa7006210ac8ca80fb0846077c04685ad2bf5077e215842f07d6385458896f901fe386c41888eb0bce238a09dd0370d0646a4ceb813a824701cc217813707d6047c13281f5024614dc091868330123dcc7d6813b8f5a0c0c09c87c31c2904e60da855082672ee47d28bb2824760247dc40fb8216043c7d94073823e099412c802b00e646540f9903c813f042c028964f042602240af8c9480e7047c09b807304ca027c0f99415301240540028f730c3e083c81c82270275027e13281f3013e0f44821409f85260a6c14c9039209a5e8c80d4073826e047c132802b206e01cc8c880750246027c1e89a58813f1a0c07d820f0cf60f4404f40fb87d600140078051017e043c8d0845108e6369a04fd19d01f601d486180950c921ae48d38717026611e4238809f035e448c8d3866b233a03ec7768ef107d60f840f083f3027214d4ceb820511f2236c30e81df0fa61bda102d1a70cd61a3c0f8c7a10ee9077e0f084ab11b6187412386f706d20dac3f885c0826719241f886b9013f027c44e412388de047c015813704ca40dc039919100ea430c04a86490d7202ec0d782c522461c541ea83d1074200b441d919d34b20fc43d7889d114a12ac47e82470d1e0da43f18669232e2b3c8d4409f91b6240203ac09702066454a6497cc80e7047c13286b904b20784015866d0246027c7d3822700ea04eca058243052e0a4c039409f824600ac08f8265206e04dc085809f04ca40dc018866d0d060fac1a0822500ea502c861809729120134c4d80bf0b5606bca3e944d01b5048e015811f04ca40dc09b80fb805a06bc89140758c92217c41b886280e719241f0804903be23e447d88fd10ba187440b889f104e5ed42949a5b1b5a0fcc03a807302a60b3c3c386d908e2163409980fb105a20c445d812303e216d41f1856483bf)) (q (ReplayFast.packedGroup 6 0x1a5cad18d690a5a167cc5a83bb23650c8e304835d1a660d845cb81531aea1e2469089df13ba02741a08d4305920e6c19188810d2e568c6b4852d0b3e5c845738ad9316a07fc159814b079e0f4c951414bada2511c957414380860d746998361172e054c3c48d21013a0d041da87cf100a35c40a18d430592065c1cd8c9282872e5c1a0811f876a1f3c0a98789023e35a456c997f110e220c428892f09761bb437a8d612e26052c0a181cd13be277406080c3098e141c573411f82a6568c463887f0795010e23c836b013a047c6b986891ae2010c6998ad903fe0fac60f99cf0762221c428844b09110fae02183eb09130dacb23447986d6591c408836b0086027469b83eb33fa308c0ff83b108f21f6c1de8801236511e61a080431a6e02740ff83b11a8e065c6a387d11a4a5d5c1cd817e88e3065c0bfcc91063d047e1b58043013a0814cfe81ff06d6010c1029647023e02740bf8d7315b20fac60f83b1339e221c428844b888268146a187db30d261f41de88010e06037c87644418182030c0648ae71ac21c0cc3b88ef0bb2643a0bfc36b2c8e047c02188111a260fac611844b07a60ef422097db02fd112e4088d1300860dac102964707d6308c1d892071022344c021836b040a591c1f58c2307625f6c8d943eb83320f0caa8836282ff010c1b5820507622044b2383411a8e05fc3818d650192681442688832eae0c7a0bfc8111a8e05fc2f3836b087e10e402182052c8e0d0422386230caa194c3a484cb12125914c188d252eae0b6c1f58769256d111e04e94c10d5e1fe427f877d1aca5184064888710a268120bfc36b2c8e181c3f58043040a0d0430f947b0dfe1e6433a8bd30b9217542ee87db079e0f0c0dd8d47184604c46419645030a05fc2c144419022344c04e844115d60acc8ed4441823e010c8da820d2f9a5f4430f862932361ba43a3411f86d6047a21fc9dd1022279221cc9df1022279a1fac1d903ae16042ee96b287e70834be6820b0c5a001422b43ebac8635a21f1c2c907c30e9495743cb92162b621c0cb8d02aa2d821bfcd1702aa30421bcc62b0d5d0dae02197e706c50d664078b9886af35b44078d6a866f35544078d5285a734dc40783fe859f0664b7695af007206ea154cd6f101235aa102cd37102234ca0efc4e92c1d06360a9960f0a7e13a426e80799aaa3574ca38d648087010c305807915b104eea0c8d6c827359c4374407980860d6c04e807917362e2c407880317322e74a4683c12d726264c458b8f16c21724381839b0756533ca6c80df1e7e441454b808d07aa527cc614079808602741a08079027204ec6928aeb00d25064d1c8d6c827701e409c804306b602741a085992992063409d83370f360f04c4c956f0ffe17240ef8ae31a7e3cfc10241df8e060b1404e94190c2a184cad28775097a111c0469509051a485ca4f8d0a8277054404e834103be53e441e94052c56506409d418d9836203c4018c212c6a309209cc043299204e40c68c1b1006141461282470c290636b589419013a0d0440788030552081c037818d2a92348a0c6c1352b4620fcc564139afee359203cc043013a0d0409c94192d62532403c8d251ada355461181352b4616340378151107e05da03cc04329925ac4b579419013a0634a0c809d0682203c4018079055335ac6b794cf048f1724c4c407982a25ac4b57820700de01e2103d5491aa501e6346807903c7132ca954079881e1664a7b80792c95063660e94c31832305c2f584cd07da01bc34684388273010c04e81392992063406497e4831b12b41ad809d0682037c0c681e3078262642e4880f040e30445598c15184201a4159839b29b202347c783d51f29081e04e820715d22b74a6c83ab011a2b7c0378f96840f166403482b3026e244c6a295891a750816034813683c7166404e834103be01a44018c25026e35220c6c3b9291a06340f0c803184906361a0818c83bf200c576418da832632c09dc151012904e62568aeb0566031c09c83b9291a35ec1e280df3196308a09ccd251a8e0e6c09c8d7b075a04ec1e783d3077e037c87a413b82765324611413b8386037c867413987825ae406f8c230756433a021c35b013a0d04b149647291a0f04c4586ed008604e44088b9b1aee2bac3818d130266359209ccd73172e35c46a18ae70b321c0c0348ad91ac2031c09b94c9183d04de0cb992480871e6c1e087fb0bba1f342e4988b0dda52341ad809d06820f2c09b8d731a422e5c6b88d43183e166438182c3073605440cb8ad91ac20eac06481cf1096213442788910d2e2104437837306e2568c6b48139027607d402194148277438c92497a304fe489209cc2f302ee086411582a8826f1e6c1e087fb0bba0f2cc45948d06b602741a08811173634946bb8c231a8e164c38182c302a2065c6898d6529060eac0648d6d2a6664948eb941504564672099c59300d20acc26e80c701fa20b441888bb11d65c9a091c1550972556a090c1211a6e351ca4a8c22824320446998c1f2d7e350a08fd6292c8103feb3795a281f71794306409f824e1ba204acd6f2906349a048d54915d501d632987310dc501ce1bc837b286500b635e87352ae900ae35e87350dc9000e01580910da2207c08f8265206e01cc12c9195107606bc89186b907a20e848ce8003232e0da418a82e9012a376c03a83348007) (q (ReplayFast.packedGroup 6 0x530406f90fb0f5e1eac8898655222d12e621483c11a66123621496291ae2277402189df1296307c6b98ad908821232255c42915b258a46b889dd0086277c4a58c1f088235ccc3d83c1077a34cc6a1848da78a3482214c043102620442149641087210fc4a58c231a4a1234575987b07820ef410294951a8d123621488111a4a10fc02184391296308c68988132c8212246a383ab0fa2065cb12839b292a212c69b889107820dc416394708913030ca4683bd27ae08143768703076267346b24079977e1374471807888f317e42504429a90211e421489c5013a00740f381eb00862d044e4975f2cda273223cc78f1616010ccf183e50c6e4bc43bc44298f1e010ccf187611616684c2d6982729020f2c1e08429074605c4a518c9915f2027420281f50dda1c0c3b6875908e2304c60a8c1b1822305c26a845488e3010c2388d171a0634bc6958d310192103c26a84b7229268fc45e4471808611c46828d3f1a3234ec0ff834309aa4af2238c04308e2525468f84d51a3511c60cb815508aa340468f8aa71a351156164834326a910a6d098813304e1e3c58583cb0782520407f43e18a1a129a1e5c78f19ba58cc3fd41718f1e67ccbd040ff9a4634d46a294951841010e021892301fd050e95190f5052a4b7a07fc04306ba027407f83cb0086050c2d685a90b0a0d04a4096b702e20dfe5c58d171a325d4c608837f1a36065c03793cd2a2d05c62d696b729020d040b88b8f171a2d843e883a505920e6c0ff847082e352042cf834102e234cc6a18d6903fe0e9416495a311120c7a0b8c59f2d6e52041f0876902e10f866a08c1d292a34c20b8c5a9068210a40b8806f182d0f2e021859f0b521e8404e8ad92706341c686806f1a021da40b840ff8796010c0a1878f013a0d0420283e1138e27146888d0306c252046828d0108aa03fcb599495181d03fe37f8d01171227144e3878f0c0e17242ee87d719321f043b0891d1a1a4fcc07f445587360b24a4095c919ba67cc9f887d7079e0f4c0fa82db07d65dac9b044058c0e5f4451398b487c3010c0a1878f28fe0f841d1814300860d841e783d307861012225c1ff07d510162028b8d1a2e34a4609839b0fa25f640cb91b110962244b7b4405808602740ff91b1235a1f9c3f291b7237657543dd9191045a46d21f5c2c907364ab416d82d9281a1d648a9922306164b421f0c3cb0286010c04e8cdd1c5a5d24716970507c2348469983e31a850f86716970506c21e3c3fd87d70bba172466e86ed0c0e0f844e989d11a8a2e3c68c87030dfe3264a5994bf1a7e247433187610266350456e81710586629a1f0ce2d2e0a0d841f5840507c2345c1cd92ad26be0a4c977440599ba1bb42028b8d1a6a1c0c69781332e8a2b6a202c1ff074a4a6c1b392c487d738b4b82878f0ff61f5c66e83d5080a5d7c1f581ff05920e944e58d23254a3264a5994bf25a6198c116922487d738b4b8283610f1e1fec3eb85dd0b92337430383ea880b38b4b8283610f1e1fec3eb85dd0b923374303929707c20fae1ff8b8d1a2e273c37f8c99296652fc48e86630ec234c4168806102e10f860ff83e08797050c3038043013a0d7422582b508f20fac2ea87d707961ef4c5a840507aa12221f1c1ff07c51016225814307d61f5c02187152902181c2ea835d07961ef4c5a84050f760b6c2ee878f013a123416284ab190a075c2bf8109020a11544098d331a86606c6a844ab808611e41ae81432902204c6998d432d52307a202c3d309190f2e021835d028652041f587d705b6175423c844b06c2181c1e58cdd079e0f4c24698b50416167c0028c5b282a45ca1e5c40500860d740a1948107d61f5c3ec85c908f2112c3c7809d2fa21fdc1e587c10ce2237c32b9479102634cc6b48d4303fe1da41d292d68797010c1ae814329020b6c23c809d056a5adc4098d330796350c60f83d52d51101640989dc87d7112c021871506ba050ca40878f013a57243fd83eb2e920f3c1e9848d0c4618ac2988631202a1c342028907288e0044004812b09565e743df82d089571f04a9686ac880b010c04e82b506ba050ca4088131a6610146a1448d808611e404e82b50286122640983ca880b07fc202447990263482225c81315b1101694a92a306ce4a7a1fec5330a5a175cb3943eb865a5f421e5d48106ba0b6c6a18d33059207fc94f4171826a0d040b8967a851f010420241438086248c0a1417582b64fa40cc8e370315050e021835d028658f40a1804306c258fc0a1828f07960d042c9815307d627ac4f48d27184a2bb440985e7012a52546bc8d4905860e84c96971307b65bac6af8131074605d441e8841280a23a40e695590182132c270811b00fa355a1f5c80702850f2e04e83eb079620f4a02880707f334542958c2487d7010c1b0963e851f050c403804306ba0d8404e83411a7227ac4f48d15173a349c0ff828f1a920e94164831f1102221c34b884507962bb4b9095a31add0f2e2c9836b82a665da147c09d00860d7469c8d1503fe0d845ce89e906820eec0d288131af2077c57682c32dbe0fcc8d691b305020a3c8d58f352371077e2f3815313d227ac0ef98130a7e02546af84dd1aae17d41fc8d66864717d41fe414380860d746998d7502860ecc56c41439aea050c60f8043064618241ae8d3306c22e5c0a98d21013a2b640ff997f1102) (ReplayFast.packedGroup 6 0x622c37f9612839b1a8cccb418d813a344cb228043040a5f442da4079868e00b4b2288112c5259042f380ff1846344c2c984890186351cb138909280a239403c40ff80860f0c1ee83c300860b0c04e8aeb01fe34dc3cd945f02ce0cf4c4585dd2f46076a07fc349031900b61a380430f1e00b4409828d01fe073415a96b30786337439c867113c2278ca6086552d6e540215ac97f13024f7461041cd839a1e3c02187c30f921d842d4859f2d6e308460b8c1d05862acc2779999182107363c7804316c211c4b5b87c881ff0a3401688130f1e0d1c02181c301fe0f0466e91190ff61bb43eb81cd12c22e6423884ab29660b0c38187c3172219840468a9717263cfc06f8f9e839b0f0466e81c310261e3c02181cd29460b0c381809d011a544c79f80df1f0d073602183c1223252046888d4513c60eacbec9631109635ac34b95a31a4503fe0e1828d005a520440985e7068e010c1c082b50f8654042d4847101fe0544161837f2fb2073468280c315b911c64b0895f27ba2e621c0c1c30f1e010c1d18cdd0c36528c161870308e22e4454b8b930702246230dcd11076234d2238c1c30f1e010ca5182c30e061ce404e97d1011a544c06f8f3f1f3a3e4c1128f8a856b0a34016948110260d1c15a815108e25f640e68d051a8a030c1618adc88e30d1c016828d056a05440e194811026179c238837f01fd11c60e1802d2902204c3c78043294603fa1bfd40511ca2134420859305860274a898179069234ac4718ada856b070ca4088130f1e010c5c78b9908e20e040cb94a305861f245c88a970b3e13bc4248b94851b00b4a4088130f1e0d1c021828d0f861f243b0859f2d6e0f7c1ee83a3078203fc15a837f171e2e34a4a8b8a86ff0e5c1bf8d411a52595c68c437f8bce1f44bec884b280a232447287e92ab21b44b2642b596c230546098c1d056a3042146c02d10261e3c1a380430c361ee4238866906fe0a34335801303ce002c0f489e1138a25fca5183c313aa022c7e6809c8cd719543dc948100860f2c1e18c0f184230546098c99013a30443ac848c851b52043c786070086005400d800d13c6271c4c098430492528c1e1979313ae022c04e806f051919a6021864d87820f721bfc02d068e186c0e187b92902204c3c7860700860dfc3b680ff05b602743258c99138a27444e6848d1391192e00a801f02d6610a1bfc1c3068e00b430d84712902204c3c7804301fe528c1bf44718caa1d84a4088130f1e010c4b0895f173232641e599f315f2528c3b6875930ca0e8c1e186ed2fa21c0c04e81f508e22d8230dc02d2902204c1a380432a0216a4b5b83dd07460f0407f861b12c2257c5c48b8f16c20e045c899f3032e1bb43818b9309aa2a9a30dc043068e1e3ca3783dd07825404b5b97db013a16a41bf8c0f0b6a304a1bfd7db013a58441bf8d0d1a6216d61a4973e86ff054404e948106fe0d3c1a48d1686ff520c1bf45298ed20ad609a95a3068a59ba016c043005a54042d48d510f1e53c43e18347172e2b6404e806f0a5235c415a94812d6e350c60f83ab0b6a186c1a78d208c370274021861b0cee083410783c100a23fda30dcad90086186c0ff8d330c3b0f0419e461ba5864aec3f283d1257116d604e8ad900860f741e08d332fb616d2294c09d008600b43e18347172e2b644ef89dd33e61a8434d87312c2634ccbe8834903fe4b043f192c2805b0d1c5cb802d15ce14a4034809c8a532b641a38b97005a2b9c4ef89dd0f1e010c30d8d71056e14a46a885a909561f243fd869f0782027410682c51a6616d60ff8349254114a630d8ad9068e2e5c0168ae70b6a52046a189df13ba1e3c30380430a521fec2e485dd0fae18746b087070e0a247432a8d211ad21f24ad196b7118e307ca0296248c3b35c42788ad90dda103c06384b7118620ccaa2461b8b6a1bb40168ae7068e2e5c56c878f0086528c3818d511ac2165c690840f018e136425b88bd117e1a5c45795a32a0e35a4341859f0f911706035840f018e136407e9505096d16d60168ae7068e2e5c4ef89dd00863374ae484ab1aa2165c03585b5298234843b78d69026a568c46888252b6e0f0469945b595b20d1c5cb802d15ce33743c799cb1a86010c4ee89df2b9212ac6a885290fae187c34d854d8f92167c3bc4529874635c427883c3183e065ccaa94072a2d12ae3c785a90d4a1f22016c9df13ba1e3c021802d0c3e18ac3bc859f0f9219c4ce596310955112e7ff8fdd053a3e4a016c09d15b2010c69094811a8600b41ec83c11a660834225402da902027456c85291ae20ad42a68d43068e2e5c690834f13be27743c7804307a233743fd802d0fb21f5ca60870d322e1984a5a8c1f1ab20eac36a937c8a9b348404e8347172e0d3c56c804307ba0f04699820d2a2914a60fa9481013a0d1c5cb8d21069e2b6402182c307ba0f04699820d095607fc3dc9221098f4afc11692a08853162429e434788520d1c021878f2f4227744ef99e30caa0f2c1e094810b5a12aa25ccb4f1fa512ae04e8d331a862b640218d213412123618981ff06860b2420292aa868f10a456c89df13ba010c6b996291ae2252c60f8441095612346a1948d077a4f5c69987030762037c87d83471a411236255842915b258a46b889dd0086277c4a58c1f088235cc1d584b9091a34cc0af879b067a622c3fd867b0e06)))) (q (q (ReplayFast.packedGroup 6 0x1da08fc923005903365a89687012b1e34cf1402d813a103408f802d012a591c2d6804308720334cf194990f1a5794ae28d332fae34849dd834306224b0c91082f525550336016811f1aea591c04a80cd28ee34cc979815b183e0ed421c804303125f5c0ac809d081a3484a1e834322e205040ef831183fe2b620efd22105e64aaa0a0d14322a245fc10a83d122cd0336016964708721ed43b0811f1aea20146b886a71aa21a8404e840d008602542d683eb026231340ef83df07ba3c2c1cb83a31a4267442388d330f120d0c27f8ae7019a06442da814f02820c440a38d68862317ac21441418686231c468887f10fa0c44cea40cd8d42674409887b50ec21a9c6a887cf13be27742d6803302fa1d542c184210a0e03343b68d690bd6162429e88c7119624ac49384bb0fd21bb4c7d40cd8a0e18f43bc84670dfa050406684c489ff3c2c072806d12621222238c15f06760ee443041df805a591c08f8d75189a1ed404e840d008602540ef8ad91a663484b43844088730274206811f005a591c04a80433386543c3e195e52b8a34cc626806115b207fc21c8447a36a08c48c844399a66027421c8ad8888307fc1a1977d24424aac1e882ed25711036021802d2c8e02542d6811f1aea20146b883eb081a104e0af97c7032110362098043005a591c04a85ad023e35d44028d7107d61032209c043005a591c04a85ad023e35d44028d7107d6670ca878581042601440c8440d84265f4c0ae819087f30314ccf999d32a50fae3c8869b0f910ad615a932d257a085493442b5856a492c10e9226856b085c11492a683bf057ccfc833c82ef1d34b0f874a823f00b440385e702ee0254b2385ad023e5294a8794991aae1a0c3b081df056a138426a8d5f1ace51dc1b794b483bf52946ab858f0c1a23a4457858f0f26057c2d69477279204c403095bf2a0e10dc6b78d67081a14b43028582823f02740168807023e309404a80431a72077c1f58441005a0254403811f0bce05dcb2380432bca528c6ab858f184a010c30688e5280a556c6a483a107be0fe41618aec87d700b404a8807023e30944f489eb02ee591c02184cb088257941f594a31ace104c15a44419a72313409f8d27287a0d0ca4a91e32332352417683a123d9104e97981890afe05640ae808132d50fae01681772c8e025402184d51aae5794a5141df805a0254b23804333c657940168807012a591c02187c31a72027468a97db03fe051c6b78d270ed20d0c961411f805a201c4f489eb012a591c2d680432fea056c6a492f303223454019890d1a720274be281ff03be678c3c69771023d077e6a48861023f67d46934095805a047c04a8177900e204c6bc4095805a047c04a88071a4d0256016811f2c7e591c021809d069e0fac2098d39012a05dc0cf83a103be325c57640958086182469c81531a2a02741a780952e823bfc2cf98b488270d3ca528d5700de52946ab87930bce27a44f58043299230940a88095133e167ca3782b509c21f243b6876f1abe1a6c31e86dd08c6104a1f5c807023d0cce0a9997e82ef201c6a48d39292a309208fc09d1a422e5c1f58c1f02a200b46ba88051ae2591c56c811f2c2205dc6b4411f87d6307c0168d7515b20edc5cb8d21069e20146b889df13ba591c021859f0bee1104238844728de1f240fa876d0ede1a6c31e811f09fe0ee4c41833289ff3d3c27f8ff6866714b42df8333041e516c02e8ec30b0516fe2da808d09fe0b0c78545b59fea0f4424444ff8a5a4d9a244cfe71fa208547e1411f95b20d3c60f802d1aea20146b880431a665f6c08f4447805a591c2cf852d15b20d3c60f8d75100a35c402185790f26111a238c02d2c8e167c2968ad9069e307c6ba88051ae2010ca5194a50af2111e69998b5023f047c1e6977c8883010c030806f00d2354457394a30d4e1464afb4177869e568c09a88c711a221fc412890b02ee34cc03794a51aa110fe098982c87d72e5ca64809d1a4234cc1a4802d1aea1e240a986090f9e591c0218ad9076607fccbf88811106224434b892f2b4612ec6b4852d0b3e10fcc5a8d432efa0e6c16483eb06da0f4414292a0887f00b41dd81a51aea591c02183c51912075c69987c9288a0d1404e977d15b110e60ff83e39f5a5f148d74381a3c6535c8f6437f8c561e741a3c2e106710ad657684ef1aad0816a039544831b0ee41ec41218106538403f818902b25caa07fda0923c501e60148dac805b010c1a3802d2c525914b20807915b235cc07f809d06aa06340908d43291a1f6c1de93d71a66200439a81ff25821f9c95c4121831a0d1c016964500f235ccb14964101fe02741aa82c315ce01a42cc8ad90086048460f81cd87860f620c6c347005a591403c8d732c52590407f809d06aa0b0c57380690b322b641e883a11a86048460f96b71a86027456c86071a4252b4a6485751a6662d4b8283e28243110409b40ff80f2010c07f8c1f07860f7207fc079005a010c07f864d0386048469040ff80860e84c2c4079805a58a4b20881100f22bac07f987d1a8d03fe01696292c82204403c8aeb05860d1cb2285e701fe308c6898909099606346aa84d509c235942df8d5c831b0d1c0168439087e58a4b20881100f22bac68985e72c8a03fc6118909013a132c16184ff1aca133c6ae81cd051a08140c683490e961a74223428d8782) (q (ReplayFast.packedGroup 6 0x1dc02197e70be618540ef81e11ade359c28284f90a062bb40488d7900d6522c09a8d2683c3200c03b41df80ee010c0168b9d172620242818b98823f01dc021802d2fce077c08f88031739077e0f1802c823f01dc401802d023e5064207807700862bb46b795492d5e35e404886872a36349a08fc077023e0506035859502a2569c3d78466823f00b4a0c806b081e17f403b85950086077c45f88af086e10d43d186870282047c1548527106a53240a983fe823f00b4a0c80770086047c1f688031add047e016967100ee010c08f4141805a506421180770f4230740a083ed2ce230620efc40f00ee010c0f0802d0be6184c2b780430c164fa406084b5096e116c0ef8ad9095a34243798d7883bf010c016860b2ce2357c37a8ad8824764d4030847e823f200c6af409183be01de08f80431af6048c08f802d2b123554048802d0c1601dc56c811f2ce235740218d7b09ca0b4c2b78c871a8e1f542f994c92cee34dc2598d6480ef047c03b4207881e1bbc06296592c2d04eeb8688350b72585a03bc02d184601dc09d42058b2e524a03bc0431af601dc091c8051aed01de03b8aeb005a5f9c2f9956517365624b3b86150b0a59c46aa8d6509963574035840f2af20fb4a364077aa9200b2021c07706ae010a03bc403040a1c540169589040e2b7a021c40d08060d64102802d2d72010c55996af299e63fca0c8c190b9215b460e87f90ec666f2021c42308060814091802d2d72010c03b85a7283263fca4b880d15c20d541f680df1e7e43f203bc40d0c02103c1ac85950806081401694192ce20d2c54b880d15c2054429385e90ec601dcc8087a329e910362018205005a5524571440386b20814091802d2d72182c02180e50a7a56241ab840d0b2a10e456c80df08f63cfc201447b8dda0394016804318362d8420784d9018e01ac25b90ff1f2622fc28787332afe22bc60c9101204211ecc9a44398a7a0d5c2068359040a00b4b5c99510872306c6098b610bfa103c3c281530b2a00b4a0c9671183a3064293876311a6231cc804439b2a261a429e8357081a048c21c80c506ae0394091802d2d72010c2014467818a136420781512b62534221ccb931a5e34fc0a8955b279653421abc3570409103601696b9040a562460b80e50246010c6a680c50807037c8654359840a00b4b5c811f0086308c1a58aeb06b2169ca0c871b292e56246b685031aba0d546aa83ed334a037c8684359823e0d2c575802d2d72308c10281232b122e6c6aa815129a220f4a0288bb2b3a35941abc7030d050d2e0169549040b048c08f802d008608146bb835715d65abc1a54357823e08146bb802d2d72308c09183570be22b0c2068b9b09f235941ac93d51aa90d66062815109e263a4a684357823e08146bb812300860d2e37395431ab90cde2b69564840b00b43058ad9040a091e2d19564840b00b4b5c84ff069608140618123023e0cdc2ca824706b2054403594d1026e210c41895450be6615c6a24247823e0cdc016812300862b0ca0c85f106ae077c1f682468697047c01696af2d6250640ef833706ae0fb41a583590d62010c01696af2d6250641aa8123023e3fac9c04355851e55dc0c4434b823e00b4b58833728320d5cb5781df07da048c021809d0d623fac03798c4848f47c4aff84030cae055a102c80f15d1048e091802d2d72047c3058247184635dc169856d0b46169ca3f83371736351c0cb834b15b20eac10297f715d508160a880c3040a073a1a5c11f048e00b416985a71736048c021834b1a6e0d2404e434b8ade15b4c4c83c131160cf43ec999285a755940164247805a5594091802d0b4e0d641aa809c83bf203c6ad4123824600b404e94192b1259c40ef87af0f560d2c12399510cd234c46958d2d0cd634ba123c123013a077c1a5802d2d72047c39d87030e361854123843883bf00b4b3895890c162b6404e82c32d72047c6118aeb1aaa357403680c309ca077c39d87030e36037c0468f9a83bf047c01694191ada149cb5c8c230c0259c4b458d5d30d265443348d471a6e68ac6b2412383be047c09199511a6e186c01641df805a182c56c87ab0f5e048cca8802d0b6a077c2d38ac32832525cac486690bc2158c6958d311a5a01dc69741df8f621e94ca89869005a5ae408f958903be1804341843905a605541a680c917222e3cd02840f109a20d42938466887300b4ac487b10f561ebc5c68d2b1a5e10e4b5794cf283234b42f080771a611a0e0168669b22259da326c56d0ff10b4e697834d1725048e37682d30e0600b43058ad90c9a1ec43d587a50f5e5ae4021941907ba5624b3883a3077a0f040918d2f0ac70d2c04e41238ac6352c60c8d2d024634f22b1c6690ac6307460b866b8bda01da2b1c45b0bfa03240aa85631a9e34ec2f685270fa2065cc739a048ac7103c2b1945c8cd334acc708d308c9b00b4b5c811f0086308c6b280c907ba5624b3883a3077a0f046aa8d5d1a8e34dc20784cd032e0554b5242d3823e16d4016804307ba0f04169861b8c365f9c5cd461b868a34922dac80f0b6916fe2f88ac28b6b010c29e8b99069a19341ff453dafce00b227fc80f1841119ea0c8b948873077c6958d2f15b6054403584d92b4d10a6b8c8c2a881b185401643118b2e01acad341df9846599c5b041419842308c3438c1680ef16241f684cd081e) (ReplayFast.packedGroup 6 0x678c4b845b38aca28cc3128637061e1de453a8a190ed20d7409a9185069e26d22cac0dd27d115962b2892314ed159650c830f14ea1594b2b89708acb201c53d830f0c6e18942b1c77926b515162a2881e891b18b400a879302ce0efc107833c861f248c53b8565124629dc187856287af1e4c2ca430f803e18dc1b282e114320e6c187859f07ae28cc164848d13260f0c9af83a513fd1236a4a8a3287af1e3c319862d06ba0f04ca883d70f921ce4386430f924629dc2cf830f14661e4c2ca848d13250c3e4918a77061e15962b28a4a861f286416483e50fa20d9400f863706260b7c1cb892314ee179c00686330036189497885f72e2a276c127941712e24dfc3b08345026206bc187973710f21b44b3e45958c12059cc2145878c6e18ec31286330c5a237a246c48d0acb52042b1c80714f512364ff8a4b0756065c24689712a2e212c448984f13b51236525880714f6181c4ff8637003e0d842d6936b136a28cc171848d143114f6265980714b5143e2ea85cf0b0513fe27f826904ba4b8227fd08d04a641e225ad05920ea097c85144adb4361832244d76131ed120e1d0838c88ff0d4cac9431182a20c4223dc8111515115620783ed124910e637386bd0dc6187c32e94b50e1910d62fc81bc86af201c6c740cd86ae03341e18435186e374a21ac0cd0786201c7a840438bfa116c46a804286af0f0c21a8357124637621abc3c3019a0d5c21ac0cd100a248c4018dd4881b17ccb3b440381d23dca091cc2b0f81033606697e702450d56844905904a641d2091c0cd283259c409181990be65594b3b856f27d20c34d3081b8861b025cc6896e4829305245b9806b19410526034806d1741033606683c301ff10346e988031ba1033606688070bce03fc1dd83bf078636746d28cad029237342c3830d290a035409882c906860e6c3b4969e861b0f0c07f81491b9a0efc6ce8bab2cae363a0a4c19907860eec6d283bf1b3a17dc6c781bb05920e6c16c91e481ff03fc1dd83c3100e369207fc3c3077e100c1dd83bf078603fca4282d90b5a0f3c0ad819100660f444038d8f27d206bc164979f195a505468a972f06864bb207fc43907a20f3c20188071b1e0b241a280ff08a903361dd8d9f077e365c6c482c902922e940ad83610b5a4bcc0c880cd00660d846c48d97194e2b64a0a973282930eec6cf83bf1b2e362416483c31ba61e243ea812315f60c241d18609068a078444088871106066443b8845125e12ec3768149079e329c03488ff1b9214b42cf85f7316a06ec1cd813105b20c349918215255905266cb8d8903c22204464834502a605b41648afb07be0e5c64985b302921a8435397db011a329c80a8069091105263e1955d0e8d048e1df8435024605246cb412386aa0efc1e194d308f611fc24181530246248c6ea4123858666ec28d95892ce237646e294190c2e36bc6dd85ff0f12372c2c2812289070ffccdd8d9a88ff11eca698355077e0f0c23f88031b3911fe2cc81530f0a5064b5896af08fe0b0c4018dc71b9a36c46de85fd024511fe4018dd688f70f0c491880f100a3762091c4cd081e149c2f483ed1036234c2b288b511562304091435587860d545d58435174a200c4028ba933762e9a21ac149086911563e186a7195a5f6c6d88349235e01bc8e982151f5a5f5c8cc4439900e2eaa21ac3bf0786100e4038d9c86ab056c1aa840306c24bcc19095ca88070efc1e181491b3a200c6cd43558786282c20189ed077627d41df89f103d6056c1b085ad13460d5422a8191020e4fa2206c807102237621aac15b29c210341aa84351402280c6d58dc1099a66dc6db443582b6538420683bf086a13540a48d94886b0efc0a48d92881b056c048435589961c6a1a5cfc5043e488a0a4c3bb005a0d2c0a481eb03ca268c4fa835533e227b2201c803140d0d560f281eb079e4d8c4f6434b87760f0c01686250036007c31b8633001a27dc4d2941704923fe41a5896506920d541e783d11c6206d4c0089ef30421ba40d98359af2a460a1aac3bb13ee007c31b8ff933e227ba1a5c01f0c6e3fe41dd801b049206640ad832101aa0f3c1aa414986261acc0cc83bb078600b41a5815b336e4fa40a495cb2a222dc4a5380912f3e03549798359282a008409782db0c4618ac31886e90e261abc20181b722fa0e7c78044038eea0f443a3974f31de5fbc6e84359ae0602041e7818886ab0e64164925725de41cc129917d26450d2e0cc83bb078600b41aa83130012511ca99834b08060d64b578a172a82201c5d28ca71b120f3c01f834903de0b2492a43558d6606641dd83c3005a0c4c304840d079e0f44a0a834b06aa2eac6c78cad06b20d1416481ef0a5a4f6c2fb92551b7a0b6c16c86db0c4606e4a0f926c86ab0c4c1058803100a201c1aa8dd1174a329c6e78d89069207bc92299dd2442087c353808b1f851036359819907760f0c0168a172a62100e1a5839d06b2200c402880706aa36245d28dc91b6e329c0f783450b1a04d43b4934886b337345d58d8f0bd6163409a8769068a21ea1abc80f1bad0d5649195491ba90d2e6d28803100e368c4918d9e85a75a14126863105bd0aa610b932e83c3054c16494ae83bf0d6cafa411f8be6615a048c0d327d101deb9c91e6808722cc241402d812201dc021802d03c2355c40795891af102460169419023e))) (q (ReplayFast.packedGroup 6 0x71c42688410a961bb4ca88a390c961614cbb89b88a97265c4b98151032e03140e3884f118218cc31b863b0c5a18942a58e0f14be52942dc454b92e6265c0a881971472192c1d385a9162a297a25bd58d13f50596a64816482e70c3c491838f011e1c5c3ea836507ca18cc31b87e1100e25cc50f81730bc217accfb8a7d132e167c2a58151018a525452e813114722134420820514be529454284df096d05ce1c7892312e61f54047830f0c6618dc31d862d0c4a237c5428725132e065c1d78151292a297451c884b109a5294448884114be165c0b94725873667dca6485f7147229f451a834505921da409a969e8e2f25e45458a2909ba0d9431986370bce1f84aac88e511ce501434b95a3150617dccfb899d0e0b065cc47451d91be25d21b3c6330c5a61ec38641e1878661ea047c1e1071e248c1b38937129a25642c986070f1e14741a0835d128624fc37b89390c96065c1d3859f011e203237bc01b002a1bda28ec1e106ce2564491838f126e0c3c00d80150a3a24e437bc3c30d470374cec451d929a18cc31b863b0c5a1894351878f0b26528c49d894730ce032420784d52e490d9e0f083670a3a18dc1b286330fc218944f598210dd229cc36d89eb06ca18cc00d824f001a18dc00f862505c228a4a0b9795226e3c1c34185448a3b0d9400686330c6e007c00d862506ba0b8c52289c3282e28a4164824f13d667c41ea98210dd25cd21b3c63306ca006c491838f049e6084006862d0c4a0054382836706ba084ca0b86f70e4a0b0c2b2974501160f0c38b43678c661894374878f0c0e0e3c4918637003e0f7c0e683d905860f0493089d90c9616a4bb2851d262e4e6c1b3936e8e4b18cc31286e906ca006c127838f12461bdc4e582c3073a3c02382c6333042189437483650036248c1c7824f001a18dc00f862d002a0b84a0b86f705861594382987b06ba084c045874f0e4a259c4f78a151f9a26a23a7c015001a022c316821312d227cc5178fcd13591c96164973500591c5e3c786070c961efc16889ad292a25f2382c2c30f1e181c0068637003e006c3168625002a0f0c1e083cf01c6192c109859f029a1de43e1979d02361cdc38285b38b664dc417582f533b51c1614589ee8def18cc31286e90f1e181c1f2800d0c6e007c31d862d0e1a2764ca887ff0786192c2cf85a9029a1de4bb2851d231a237c53f46b987ca0fa42fc981e891b239407d41e1900e07844918a0283c31fac1c7830f0c6618b437a871303c21ae437b835d09191bde37a83650c6e007c316801505c625a410987050dee4ad2382c1ff12b91bde16489668d7318b4319871300360c3c00a80e30d7107863f5862d0c661c4c00d830f124600540f080e30dea078435cc63306ca006c12791cf21ae0904064898083c31bd41d686f703c2054c35c46f7877e482a0f0c1e10d73201c51c41e1875a1e24bd2892f11060784cbf89a88d47237c4a9469f8c6618dc31d862d0c4a1a7646f89988d1f00b42ffd80f2eb113fe27f9249246e095c82e438f86c20d9431b85ad07ca18cc31292f1071e1de49ad87e10abe1a0c661455f8af21f12238c15b08e10e3e2af8361071e0c4c2ff85ad06ca003400a868f26b61a7435398d30112570234ec923071e157c347836106ca007c31b831305c618cc31d862d0c4a1a6cbeb869d11be288234ec2c90d291a6e34799308d2b4d7434a96a72d811a569ae82fd2d811a3e1f292f10c6e18943bc468387d214bc2cac1ab2835157e1f292f106c218dc31285538ef21f0a238c01b002a16521c7c3610bfe0d9431b801f071e154c347862d002a26b410984708aa7006c00a815b01ba0762238c943124628e4187800d003e006c00a80db13164e7c06284dd21f643b4cce8223043a63aa1c7c68306c217fc491830f001a007c00d8015074611c451c894309ba0e3c2c0815b2946262c1fc8a2e871f17fc34184711286248c51c83a306c216b4187800d003e006c00a93b9148a1f541c780892cca142c5188553131606642af45538bca116c26e85fd032e0314a8684150aa622a21c7c361071d11c61b085ad001a18b400a815f0f265294a4c8089041e11c40c7468392460d94341468f82be1e4c1a346838c6618dc31d862d0c4a1a0c46f83fe8d070d8431b801f0c5a00540af8793041e4e1a334c2ff23c5186e92a932104a64bb2209c3610b5a1e4ca3b841308e252622ffc3610641157e00d801502b657040e9810701b914e626685388ab705442ad44b790a624d442788c10dde0ebc2af84b68a7317b429383ed0b12580c45988c708fa1f8c29c45b991be2a122dac15b277103ee26780fa8acb1464b32447987ca0fa423c45358c120694b24430f861e29e42b28535061e29e42f998570b6914d629a8a188b6b200c53d45358a6a29d418798db061e29e41f285ef0acb204453b4535803e18dc1708a4b061e29e431680150a6a1d9ccb2856514660b244da8213256e07fc4ff4565861e29e429a801f0c6e0b842b285b5331e2044bf38a768b6b0c3c29a996514f21d9c0068625282e16ce9b8981d05d20bcc93845659496007c31b82e1061e14d4cb28a790ece0034319801b0c4a0d6ca0b8971029a45cc09a83cf22f6462c1b4824f22c50c3e2b28a3314320c3c53a86370c4a1de43b485b3331e3c249b545b3861e189431b87790aca28cc3c9835d0b66) (q (ReplayFast.packedGroup 6 0x4344b1c83ed11ca298c45d8458878f03040648c5113350656538830f011e295c0c28195151211545318977061e164c07d88e51176133c0478a57078e11664cd8185061e006c00a8a0901c60324c2690d30a322a321e3c3bb19125b7c50480c1078e1bb437a94b9152111560ca8a8914e2115454085f713ce067c26785e512ee164c22d80fb11ce22d41d081bd015665b222aca7107da0f94319862513ce1ba422c419594e20f9431986252d6205ac4f386e914c62c645404185811e295c0ca816b074206140cf85f30793007cb39419592ae0c3c0ca80c71411065600d801501ba06521e3c5e72ab2239445d83c8832b06544cd8957030a25dc544830f09ba023c52b85e72ab2239445d83c70dda0f26b638a710bf214d43ed8510878f5b7c86b8a0907921bd45484195830a0c3c0478a57032a2a220edc151018a1374ca4994e832b255c4bb8511033e137430387db2c921784aac88e532ae667437683c703b506164ab808f14ae0c3c1f2818513365f9c54484dd25e22a04b1c88e532ae66740ca81db94820ec450441958dda0f1c54886f51411061604797f514ad053e31986370c7618b4312860b11bd023e0ed808f029e2a240ca84551336061426b86f70a21135e26b8511900e2a4226bc2c30c9511560ca81db011e053c544830f07ca007c0cb8807152211544bb92f10ed6143c5408a41074e05544244455832a023c0ed814f1512179c187859308aa2904aad940511ca183407d84dd14e260e44ab445583b6023c0a78a89061e201c54881c3003600541e08a0901c61c920cac1db011e053c31986370c7618b431299ae829f5f9c0ed808f061e003400d801512ee053c22a93d514c60654b5c899b2d5e255c04380db00d6081e0628f86832b0c3c04781db029e2a3422a93d514c6135c2f9860306ca18cc31b852f0c5a2a4438487e130461bbccfb81951336054490982070a22255a22ac08f03b605ac54085f3061e18cc3128a710dc22a3436a83e52b4a635c531845507da1c749d8414f8be6076c047830f0b465524a6c9671029e298a3b5c4dd09aa255c7dd8a628ea31d8c53e474f86b664ba351c2410d451c5e86290c7052e435a344c6ed32a1076e04783650d12076cb389549346618dc312816b0ee259c438b86370c4a1dc400686330036093c3748a11282e5d3c01647178be618540068633003618943a08743049e505c34783d502ad0b8e2ee81bc83b7204438b897303b6065c171951710962244016984f14051c961d599048d131a24407881115091a2604786370c4a17cc0b595a531ae1c943b892170d121a1c34689bc8d13298434489b28e4b203c3b18a7e8e2f076c047880306ca070c40897e7003e2a2cd11850f86b62d02171c3ab1405076e17181db2fce1ae20edc2e30a1e023c38b8811132e59c44c8893912b60f9400686370c4a00540ed816b131e021c4ca877107da01ac3b190108e2f552435cc811132d1a8e0ff82ad25291a76401899c85c7143c047801b002a06142d182e305860374cec83c308f50b8ea6481990c120d94297864b304617dc1b182e28c9753241e18cc888f7200c23d461da6024b9413392388bdf151401645a3833218241b2852f0be6152eb5c98228a1f0d94297850f0c0617cc2a596b90332608a2a5c80f1331147606389828a1f143c4cb881513310b8e31b86250ee20d9400f82e3001a505ccc785b31022287a287c50f295a16041e197170ffd143e31986370c7618b431288df1ee22a121c7c6f321ad06161b2801f0c6e53241718609011e0f94006862525e2554c0ad847107860c843cf83cf030a505c3bb917301aa261a18bc0bb0d71076e1f2800d07ce00542d1851503b50aceb5794192ff1053e2078a7112ae266c266814e83b7021422741c7adf231342f74173832e649a0b5c59b29dd053e0cb8151275d023e187808f038e1374072838f12460d941f2800d0c66006c3168015029e021c0b5896f12ba01b412780dd041e259406382b31f363e347c58f8f0a460a5c3a18f9e82d70d941c7808f02e6071c0a7816b0f1e181cc21859f01ca003400a8087061e13741f28637003e006c312851d01ba0c5c1ae87bd05c6076ca0b814d018e3e247c28f991f223e8417a853714350c5e3168015041e18cc00d824f09ba18dc00f861d05c6076c0638f8d1f263e2c7c88317052e04cc4d641db934a58344f9416b811e03941c7800d002a053c0438173061e071c26e878f0c5a18942b781db02d61f2428786ad0e6e3ecc28ec06b00d226ca287c30f09ba25bc072800d002a021c31686250d5a257439c873700da083c01182b482d7023c1c7801502e6007c1ae816b0786039400a801b0d45053e0b9878f0c0e0e3c2d49843029e076e00f801532a21ffc1e1816a829f05cc3c786070b52610c04780e50a96248c1c7830f038e18cc31b863b0c5a1894376851d029e18cc31b863b0c5a18940ed869d0b2613740cb994c83b7137431986370c7618b431283d711be26f4b0683fe838f05cc3c7808f01ca0e3c491830f0c6618dc31d83e70c5a18940e396b303b616a428785b90a9716a41f2800d07ce528c353809908a5076e491808f01ca05cc3c7830f071e071c1e196b30bba076c51c8973001a006c00a808714be01ac06e8a03018e0e947cb41db803600540b380dd03b5071e4b9878f0c0e265c0cb80c502a2) (ReplayFast.packedGroup 6 0x4534138802c871f133c5a2436783d2001c00d80a108ad068ebcf82490346075a18dc7652c5d0c3e818903505d640ba145d79f05150ace269959a851767641e880cd2f3e5d241454207a43a494415190de83b732e44038cbe838b0bcc33441a582ce63320c2d20923d2473468791b682ab0eec06996de829f15f488f408f8bea151a043c0871022053c04783a1010e18dc00f880315160ef4a469468829f5f9c04387a102d6023c2f983a1033e0f2207dc4d92b65023e043808f01f6204452840fb829e55240a7958901f6021c047830f2fce291c4a284d9028225b20a7c08f14a6203c04340fb81f6023c0a7815514a217cc0cc86090a5e152a0aac14f01f6021c0aa8803299a2a2a0aad529190e03ea0a7c811010d03ee04386b9011e263404385f330ae1a72043c1851246021c0c2808f14a203eca408a8a81f718dc31d86250c6618b404385b9029e021c0478a510f9e03ec4cb830f034a0e8c1dc8a03147203240aa8789126612ea0d2c087029e023c52883a10fd603ec4cb830f0c66006c31680152e8a036c4a680c514061c4c1db9114829f021c18786f5140503ee0c28923010e023c52883bb034a03ec00d801501ba075a07dc087030a023c18786330c5a005407d8a51034a0eeca4094a9151628e4501871304261bd496a89b881f7169430880fb029e189431985a50c2266ec370830f07ca18b4b5c8709151e5ac415997fb0daa4eca0a7d6b914e503ee2d286113376023c18786330c5a1fac38480fb100a29ba07dd9bb038a03ec0ed814f100a294a0edc80514090716265953e829f189431985a50c2266ec37083d7029e145ca9f414f829e201451e414f8766053c3e784b2829f29841dd86d5275503ee3779816810f06141878087038a03ec0a7880703b6081c1e2862d002a084c6cc85e5099e1594532858f141a18cc00d93a50c1a239445d9181053a0a8c12691aa840f076c6cc860b0c6618dc31d862d0c4a666a0edc08f001a005452c85b512da0f0c66e836707ea5b841ae958b136227dcb8b85650586291c0458fcc829f023c524814f1b3229ca0a7c08f14920c3c319862d0fd61c4c4fd86f507760f1490589fb076628c207dc0870c1618cc31b863b0c5a189407d814f11be29ba0a7c18501f6182c31986370c7618b431288df029e023ca408a52829f0c3c18d814f151e133c1038a0481f707140438185011e0c3c2b28a5b082a076c07d898d3342267437a898281f70c3c0478185010e07142b28a5b082a159407d948119ba654452389f7074628b4207858f01925c94d2140fb8aca11c407d8a59040e27da07dc58f05860e3c2f280fb11ca22ec8c080c908a60e841ef836112c9114e1d0974507722694cbc89f2871f201c53941db8aca076c229848d0b1e4e94403838e891b1594cd0847194ca081c4fc44538aca114a20ac565011e0c3c376841503b5114e4c893a5131d0e3e539878f0fb612da0edca49148e163ca2e88bb091907160438185011e0c3c0ed838f08a6071420a8a49131a17944038470882b5204319862d0e25071640381c5131a66844ce41c58bce137423899a114e628340e2999d11ca6904b1c8979346e2a0a0e2c3b1148a5294532858f1232071420a447189ba292452c878f2b762394d2088e312da291c35399c288a7182c04786330c6e18ec316862508aa520430586330c6e18ec316862511be0fe64038a8e876b16a4229438f871e023c37b880714b10e3e00d801507760374b6f41db811e076c4a2420781921bd41db99490ac1021e0c2808709ae081c0edd481100e2562043c185010e005426b801b03b6036c1878207001a007c31684711dba4dac10990c50a3a16041da838f131607fc4be438f861e081c1da8471002a135c00d80db0c5a084c862863307f20e3c38996bb14890fe626e852b32921bb437999cb0a350ed6238898313e60ed41c78a0c876b13741da99cd07f21bbc4fc85111409147618781db08e2005426b801b01b618b476e936b0426431431993b90e26435cbfd851b100e283228dc4dd0dea0a844ce8a8f07f214445324471818a14720edd7f5040d021e0c28087040e0e3c4038978810f061410383e5003e021c2fc81db0b3e51e41eb943d07420eec1c841db840e17e4043801f034a0e84b394087802a135c00d80db061e081c006838f03b6021c23880c51f0e01ac4038a6488e3201c4ce41db8c66081c1c785110bf2067c00a84d70036036c187800d07d214bc312831b018a076c79598290bbe1b8c86a8003070a433413a941721850c6e305869e840f182c04786330c6e18ec316862508aa135c0478945001a14bc00a8511148e17e418d896d010e01ac103860903321bdcc114207811e2514187801b002a036c103898c86370c3c047894509ba0f9400d801506c211c497880db131a293479580c507f2178c9b590cb12320c6c51645118a16599226bd92d011e18dc31d86250c1618cc316983908ab237c52943c78bea4dfa0cac36107b906160ca982103090e3e3ed860707d214bc0cf9614832b06545388185011e295c18784551512180c2d384d714c613341c7899b02b60f149e3879e871f0614187808f14ae28241e38633003618b400a81c301c6434c28d8a8d0e1a0e3a26bcfbb3055116628d871a88ab0c3c0478a57030a065450483c714e20f9400d80150a7a5fd407192f11502)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4a04129930e91f30964b6d469f91f21a7c8ba48f985ce0ba48a348f7a9e22b9247ac2db288e18c400b824e91e3097c8b648eb94ce4b72474d16122ae09ac89e48e588b614f246ec26b04e23dd2223c8dd088e46ba46ec8dd23e6085c8d148dd843608948cc48d9aeee086c1138fa68c9b1934c5a43e380d20d241f148d580d6300a1c0c81115a90bf6a7489a085f75064bf3814c85df0bbc1c091e505f60be417e9197189a47aa1c0c2e705d60b9417492052336313489742efa3da478c1c082ef05e244b462691f685f7478c8f282fb22550dfe1c6943b07250c1618291ed23360bfc897430586fe4664182912c86ff0be417d912283b32fec0ec830705fa46620ecd1f705f246a20b4c16929750696b68816703b206941bf941291a3201c65648c598025ec2454c8a9193a327c1d48cac91835234a408362916f32a44098ca69157204c67c48a991520eb41d28ccc915333041d98cd688af115c4038cfc914f229c67d8cf6914f33ec42e48a581020622451c5d90fee1322450c15b129255423adc2db34121d6ccf1414fa9461a9c0a7489f8586647a44cc1992a6522363c3924f25d2097484941a7849a178caa781a70bbd16c61bb83830b61222eaef95cc863b46448ce831d232d22262c0856d02220642443c887111248dc132905c911309dc12f9078910f42d4940825d261d220625a826504ee48ca43fc87f11024ca4173925291030c04175924290ff4cd492282f5264121f62d4878f2a7105d62d68174820f013425e810710f7028406e4879966a39ec0628c6490ef181c302870e90df040cb7248698006412c8e6825d2349218e2cf85828d571964355485f8b52113a42ec80f19e9216e42d8bea9087204c421485b901e2fb2423ccbb102632e21a3d753108e30e20b4c7d70fb61e6c0b199510cf6083c0088169068d216690087e32409215e27a98b70d29215680687e32011214e40983fe909f1f5c3ec94b32dd121364088a1c909332f44088cb882ff0d0c164817e908f0e9c1d58d7c908b2044604417f874a07fc0bf48439022387a41fc811162120ee75b83ff2d7e31da41cc233233520de1f380870b6a1cdc38184c88a1f0f04287995082970e949a9935f2996052a41ac35d104e5262418c7d719ba609c33297f28d3f0bfc92c450f86b61a7c287947102525ee40c4482980120222101c04b0cda0a2410148278caa1f22412c5c90c25207e14a829d259d2076a9e802c8a673fa4113933c89d714cc275481b89f21184ac8953a902f16b4a814801888655da298c1e90a6214bc36194fc8feb08843e547f1865a5f323eec5d531e11a4ecac86928fa7175c2e28c4d037d1f2e33699de8f63191c10d866d0d251eb6a4c97da8f57194c39e86ac8f3f19c43cf47a58ace184a3cfc5310a5e194cb0e479d8e6a1af438646f98ace6222057c0ef08e602ba337c66f2f5e226437c479784aa42ba3c5c78b0f2e41c4131908a8f2f09e413292de8f17424c9748261267d1e1e3c3826904e2095c91e47878f0e418c12990808f0f096413590528eff09a41388f228efb0c04ae147778cb667423b5c61f0c421c2a3afc52d30e91cde00a801b01b11c962c48c8c8e1317e4aeb44f591ee13d4af591450602462234ac6952d824d7234acb4b0d29192670c880f1c3513d647b95eb05f20bf48a7438b87166032057c649085a02bc46284f48def42c493e8277274d1bbe3cb942e8dab4c54847435586aa1b54922825724651b56134825d25b908061008d908b0f1b545018587102228222c3c587010e1bdc28383e907ce006c00a86ef141a1c0c2648cdd0786036237bc5870b722834377c6d5100e280a36ac0870b0e140cc898a0d2a7e200c5044587940a1b5449185868dab203c50445878b0e2812197c581065d1b361d39a3c884f103c21342b38bda0aca07dc59701f51ae61dd96e287eb0f0c1fa469f82be22da34ec79b2add19a61d08b208c931924d2d46658f1e2c2a18bc317285914d600d853480eb1af403a464b8202633a26ac3e909a91846c0c808688db00d461540a7814e11b22f1c0a70d9917862fa8fc68b735ffc04345b5b006021a2d2d519010d168ea098629287d082688c82088acb165ca7b45618d9262aa2a7c5e52cb5109e2c484268a97586cca845478a5e608a29ec5e92cbd14d600c8f7e89ab65d404342bba1925e7c8de42b58f1e609c1b085ad0a6a0f044f789ed1afa0aecbf38d891026362c1f594a315f267cc9ee8703041a326c6c08d8509aa0ad4953932d2fae088c01145358f1e2c2cc1389ef13da0f2a15dc9ed13de609c15d87f933e617246c593ed1026362215dc2ab1616609c1b083130fee0aec6c594a30e6e57b4be88c9b1b021c6c6c28d8909aa405415a42bb99360aec680451d8f2219dcbd0451b832e589428bc3ab1475135e12082ad2379133e3ee875e898f5e1c01644bb83ea153a25bc0cd079912ce01e840b093a5bd4b05448d83de3f0c9358227244111c61358271206d115e67a880519f1114e936827120b10aa69ac831d26f9087610e82a9279e08dc11a8fd6855308747e892a104724afa10ec21d0552087c1108ffa855308747f38227265d087610e822504463fb2114c2290552677410e8225249908a622984c7045208c49544453a442487411b92288553085410d82a8882b0c7492a43d78c4219921e4d13f2052) (ReplayFast.packedGroup 6 0x27669bc92f7053a43e24ebc59f0ede1a843e049d58b3e1f02234c52d0bc217d49f29572812311a404849d39cce36943798e5893a30ffc6e781ff19e9273e261808685530aa496049cd9bb635fc0ff8cae9397507437141a1834202424e4c3ed238d271e39e8743098d186613b904080031864b648000938b4e6493b821b2591270e0ae807b032126e63278c3e903717c440d49b58b065194d3149b38f8a509c3e443398f26057c1af9851067107ee0fd824c9363013443d48a391461fe24d6d0f5297a4b7a4d4d1ad23b6089c7d548d991b246c241bc787005920861f4883687df0fbc41049a5a98257224d0d6ff1bb9129608884a481fb01ac26c80fc933f0d6ca3848c38f1e1486093979089e3614c29044378f861e343bc431189e2165c03580c5086e0c42419c8031d6510de38e84f1081e383c45f88c3115e20cc21b872b01f925a60618dbe909f213cca04835b3a657223d3c35d02d30f040b4466581061ab2300c2411289104e1b085ad07d6104c4ad439b8dba61820b1c6590cc61f1a0a5c4c9010d02e61b08c96816702cc05c413b82963a5409d88071d1d052e09d8e8f0296393ca4087a68297052c63486011d26058c5ee982714d629a433283cb078238bca4a8dfe82c7052c63486011d261e3c3e8836514d629a46ff9495073638bc1e0835d32a21fec3eb81630cf6530441a98a1058e36d40cb83ab2dae619a0a5c13b1d1e052c3d3c8111d25052ea648e2f0786684c5ee8cdd299a393c1fa8dff2e0a5eb4ac5834507360b240a58db48c0304ec4088e8e827704ec63496b90c0104ee4b4813b101a248c749880f2a923a4209dc13b1d22248c4078e92827704ec74499130c033a54401899e827704ec1238e6c827703140a886010b2e01ac26c840f2b0a248c74987a70275050626c8140933f248c7494969afce2f720a7c50b029d24664078eb29103220448c927904f2418248cc27504ee42b2477c6db0dae33ac74c4881a1764a3413993a08dfb029c1c543c58dea402a0d2c3c50349172ec1283a1077664da0aac2df22e50276a9e809c81a3086c95c409182aa034c28385cb0122213439a8c530bde602401d81148123172c37e815501a625a428380d10c4e07940f480910afe246423082c30dd2261a426c11b00620462380d17f24ce0bcc9a944b591024be425a825d24d9055606989690a0e0b0c08d8119006203440aa85cb81a6141c26288ef0bb61c02068c0d300425becc0a80d082ab141c06982c3023206bc31c81e50c4e1bf45a68155288e141c06982c30232046ca6981b501760244cec86e90ade16041e7874d2f0a67843e285b3109a288a1cac5cb0729264e4c9899f04ce09a4859499faef64d0a4c9d27f24a609b48334991a3a246a412991e08c3b18744c9825b1321264e4c992768efb267c20c826b0ef9267e17382eb2e992676185932893373b9c78982f71e4d266678a8ee905ee3ca220cd057248609c492f437985b6188c1bc40b7816e020c2d5954d31e610624cbd72f2e59190e1aa864310fd1f2ebe697c50225190e17382eb12390b0614482c10f950126024866d2d95080e32187a904050a46983829121dd25a61f48968932b171c2e580a89327187412a924a93234c04129933a931f26344c7825b04ce46f24c7d19504aa464a4c6d19b2386094c8ea498b87ce0fa42608086930f00b44c1cf011306261c12a826f2479261e9278263245d260e780969304ea611a4c0c78b005925fe1f383e9010e141c4bc497db152313c62b83a918f525e626089779e6a178c2614973a14e4234133905c92e31d2479a975502311c962f4872492df486c90e8255244525b64b6929904a64a8a4b6c26704b64a524b4c3e71232021a483c90730f230c41d68c7a92cf259c110821f1f01259e7bb823920dd1e5e7bd9069044e42423c5c78b12ce25a412b879692d3259c982826d2101259e137827104b241da489c913227d259614492989017202c6254961860646a24afc1ef2e79246628384c291d7246447543358492553c00780170c5218c410782e106690ad615a8b9e92bb00d40fc495b8b5a52640af947710c22b924acd32124aa09ac9ac4907b0f2315a475c8eb248923e647c890692975054c9d88a48903138c1f6848092933b5c2ef4943800625144a191dc928f1d1c28c983e928b000c8e6494384a64692446d7e308e3223423891a504d2412a446d195327a40f23c3c7871119074e124979f014a074a49fc0352fae24ee61587c2927324e48ad92fb05ee4bb249cc93922c60ba497a493986060bac8ac4937a2ae09c48154935a5d64214138931e926724cc12b826522d924ce8168259206510a6214947892634da49be82eb27590cf63c994f1067924ae35e873128852236446892b04ee4ffa495d05504be41c2492c9251afe0ea46be4925875a0ecc6ed4907920e492248cd33112312476833825724812466919825924d9244e47482592299244648889131d990d66c4683589227244c1358f4905ce3d4a489cf3b05ce3ce2488d7dd12223c941388f1092230b9c13b8f48920b241478b46738ce61aba487d9fb0bbd2436486890f22ce0bcc990490f85fe0b9c8b2490da48a45dc89f490b89ba32d2405c80b1891241e9a2825f25c1241679384eb12070bac78948ff84e249b247ec6210c46555412748fb832e6484aad48f991f2)) (q (ReplayFast.packedGroup 6 0x2dd653382d785ae2dd25c4cb870466402c7ca82a520012e1e93e90e1054a49ca5bac61900592dc63af877896cb4434811827721c12d86939938b04ee429a203c20b041a003cbf5405980b2101c13b93a7054644325a0c7f93396674a597d3d733a61ff241ad9a110690ce619c92cc95d32d0496649f9a4f2097c98142d785ae2dd2451c807165d218e8868859a1c2097c877451f9fbe402c14e8f94899314b4431447793f246c21c8c47707224b3c149930688ef4bf49c68297258911ce108820d0f32228a1fdc7dd0c0e622c3ff856d31690ed6965922304624ae21c8c2a105364a6216bca5b05ae1d14087809b2bba0024018803d2caa178cbf1863107f6067c087891b072262ec1da856b0afa11cc3e483d32d090ed626483b50a3d11ce2b5857d0f921f041ae943c872353241dd82df07210fee52d97e32caa026c9f385e305ae1d1452d810f033e577408784770a3e0fec23944778c0a1d7c239d6d910b10b5e1618ae90d1e1d0c01685e31daa015426282d7221a4e9c9cd90af24f603ac2588acd03de2c2216bc5e30e860154262802d13161c545b884732fb665445b286a10d4e0b5a239cb7108ee2d8419c805904ee101e93e82a321c10ce6836827724450b5e2f181e92fb61fccbe094c906ba101c007847327ce092416b8b61033e0ee43af877902760ce462d84f5230e381c1db8c3e96cb16dc07f8b6520460164077906d2f863df25b2c27701d6438202cd0b10546408a02ac5e32f3e02845b2805500b2130464380de96e349dc13b90aa8d6f41b407590ea88ef11cc23b97852162416c7be902320da1adc5b84473a72211dc23990a895d348045748b75945a00b251fca37102228fa574c7430e2a026caee891b006200f43f996552fc6178c35a986916ca2ba435385b701fe2dcc5a58b75221e03bc8054b73a5923f4c07790ea95d3131457491fd16e611cc5b08b7524fa443c805821901de5ea25bac2a321992dce93a93972006441c5b8c2190cdd2d9643d80d9098215fc6434ae9a5923f4c9638ae9085a39bc4038e72903f207c9679299053a43aa40fcb65103e0a5c8874b65a60e0a8c8774b619b662bdc26e8db696b749d412f92fe969b4c0412f927696974e7415191089683488c12f9298957b2af409d4b3ba1ea4a8c0a1804b09352c8606188d4962b08647f449f393e6422a585c0ef21e92c06007800701152be63b6946e804703cc0114aed95da0854110927895db488c11692ca95d34b2423992c695cf18acc864ae5877a5eb2571c76b0d091c4ea0b81f70c3e18849e9871295c32c044038afa925b2abc4038aa88ac30e2c2b042d7877224b416b8ae495bf558c9f446798cf21c4a56ed9070e992596007824c85070a0c43940f981f243bc13f90ea8507187c38940f985062592079c0f901e642aa52eca5d200a03c47ca4adb8d9219ec3894ad98b16581a56ad5650b361dd2567c03b036d2ace5ad880716a52a9e57f881115f52a5e0fb8c0c94d3316c0424a5b94d2296c547d93b036d2a2e67d8cf495074b44963853722a529fe5668aa500de2caa011cf7d01ee008a076c0ed1efa03a47ca45b7b49216da076c0ed01e6408a53dd7e7048e023253ccdd51022373a2a6c7c32b921e3c3eb854c94ef022404685ad0ea929d611c821f259529ced0b97f094df2d4c4088b5894d7201c67242379702201c5c34235846e401c11a9374846f08e411b8ff494d3296c533c03b185621623f8c3df0fe20f6a532c16f21810a465fe8ac5194e328cbd58ca4850b0a441428283221d1ec69f595d08ca309ac9d043f187e23f1411c927887e308b4115900686970d2c11582151fa500be328802f07e265643d84a618bf2064a52dd1d514b6466a52ec0f901da442252dc02d04d64802349c69300f1296636194a094a7042c162472d86c20232160c72d05810e3e1c78b3a949b19c4a8e452582221492525c65d2b69292634b8724947301a451c4a478062626a451c7031145138e7358e7509c63a2a46ac8d516ca01b45af4a4596ce13945b24a4195ea01bc5624a3d8186052246ac06911a928ee28c80b72da928e60358cde946b2bdc0648b36946704d42c69690825b04b42ef45218f1e68bc2904a3196ce2dac1f68b64945f1b5c36d8e9a93f7000c0c2491393f63202478c623201d23a636587e09083244c474825311e108160358597115e21041024a2d80064802514c4630499289e134919a944b427c50fd26504ba4bda30cd2010c32466a50dd26504ee4dda50cc0390066227a47fc26911fd2856c049415007e0622508c1ef05724652506c6d70db62f7a504d06305ea426a502d27d216209749834a038db658222e6c5cd09510456253811508ca500a4ffc36102be1e4c0ef9851337e543a102d581040927f63e787d11cd127ee4078c7e93f3480c14b91c293ef3fa499d842d267127ce7f480e721e927be12982572336588c82049ebaec642b24f4c00708ca575a4f3c39b09412796035806d170d27764ee8a248b975fd42e540af805202ba25dd93b09750ff62e283fc865f15d4197499f8782267a29ac00f0a69278e37f86fb0e06021c31e49e18b56446a4efc423347504861f2812080c7198c03143f383ce0fca2a0c65b0a8127763d094c2880759acacf80ed080519be25882a30cdd071e0fb81c693b7669461a80c718e1052e1f383e90295) (q (ReplayFast.packedGroup 6 0x1c6425c88192e923cd414f40598c822a3c02c8641008a1a3c43c840706ba0f641dc824b049218a4cf246f78cf65f4437b820e90f3679c1718a728f5b1eb43e142e38c0e1f74171864c8d5719dc355486f8f92218e2d4808c903f5ee4ca897c48def003ca46871085431e3c0db8c4d05420f4c292c2e30ff50a86a8087c30b52293202cc0590c822a3a02cc64100b20a842fc868f2e165d2224dc5e712110a86320868f00b2296c02282a10936178cba48f3529021c3ca3184570836140433888d90a4a130a20ed4e52e150a8602286410d1e016401697491e6a0ce45398a79053f0ef414f8b6480b31904347841d008a296c01683390dee20d4790805905420b140828b6107a60fdc22b441d808a29cc5458a7932a2107240cd8692f3e01623b8d40f30d25f8a3a2cbf510222fba391c813100a2fca38cc80f2fde201475d46b58cde1ad2369cf670e323daa35ad3a10e324e8a320ca670c8119be38e8723274d1936ca8864c8c83296c320810f0da51906320804514b619bc24d810b0d6a1c9c3a28a728d6b296c02286410cde126c016810b0d6a466c3b884070a891dc60168a5b021601143d3835d08ae0f641dc97e3172e08bc349466f80960154a2287270cdd1d16bd197d10e4e19bc1ae8b9308ad1c9e33d97a32fa2083c1e0879b00ba1fec2ec86c521311c4eb9887788da7011416246c7b3de27fa35ac04514b629cc545995107f65f6c35a46b797121ad61e98b928cdf19c4387870b0ed61b1cabe88188c83011452d8a53005a296c24d810f0c8219bc0254641805a01142a2940f2fc661a43204693a5ee4ddc12f92648c83115c2ebd1b11f5e08648cd4535901e66145aa44b9901e204c6e8449b808a0b1452d441daa4a0ffa1fbc3f709724ae21fbc3f704322d3c93243f79f8a085c7fa42d785ae1c6493d92cd0432402216bd2cf24fa0864805405580aa4e6c391939880ab1c9c39493a08097012c9ce87192735012e38f8727274d011616b8045152e012c16b85f9008a657452d868f05865bb4203802d0bc61a7476a84a709520fdc3a1850b06de10ec02a835d0f8501563478adb0dee01545b280ff0b6e0a946028b61065a2e4a1fbc5f9037e14d42eb819280ab015c43d404b80960b5c0228a9680970b5c2fc804532ba1c5452d868f05865bb401685e301be0ce42538b650e761d0c285804b00aa220432083f701fe5bc4c348ba104910fde3d0849b11b21cb41da405580b25c2cbcf404585ae0114285805507ee17bc79681f70e8a5ee422843f780aa0b5c022850b016a17e4a07824d0bc65f8c20385a30c4218c41fb9869077252943b880ff1eda064c7b48edf054a3d6202ac2d7017a505416b80450a1600b405a80bb0bf217bc629824d0bc65f8c02a87450c4218c41fb84a130d21a9c3b8844501fe16dc7b68ba9169603bc76f8192808b0b5c05e941505ae296c022841d0d265f8c20383b9336a0ca41ec4693816a00b405e80bb30aa2ea44fc86930e7619ecbe897a3169a083ca648863086203bc35a8af51656032455b46b588c25e6a349c9f908de1d1427d849310de2d6c4318079085e227446d8469172608cc1e9927b24fa2e1c93986d3120111a66508cdb018e2b2220ec2d7016a00b405e80bb14b60114c2a8ba903ce17e43a187390cee5114be097db08f21074ca88693049a178cbf18631307e12840cf83b934ba68dc2348a411ed63b841528f5a8d2753245a6886301de16dcbd4869300de4f244964693914621e2022c2d7017a505401680450cdf503c2a24045808a61a4bf185ee808b0b5c05e85f9008a1c4c022940f0bdd19b65358cde808b0b5c05e941514b60b5c01680b5017602f42fc87150cde1d14249866d01120234a44804525e21a4c12697e30c4218c4b5181830ef20ed41ec87c32aae1a54d0a469395d2207c4fc80ff0c821e841b083b5093519b62378ba90cda1ad45308f311e3a3d7c3498f648d6b3cbc78d8f5d1ec61a4e217802e8cdf00b405d80bd0bf21c543a1866f011a15142f197e3094268dcd2e466f805a02d405d80bd0bf2151412685e32fc64f9c02a86b50942067cd2e875f1e625fb47b58f610cde3b82336c46f11b219b45d4442d885a1ada336c9f915d22d6c320866d085e1a4a1dac3b516ea4dd410b927897533b1c7628a61172d2dee5658cd900d62dea5ced0051efa03ac7ca4b4b96964b225c4cb892746442c1529388948305245208a9890df015c4374b5b96b64e5216bc2d7171f07cc5474977885a4e4c35bc431200510b6215842d200d0b5e52d82d70d6e1a3c364824d001e5edc35b802d0d1e3cd45b286c9049a5d2439c888105860ce45d0897729020ef4b78829f853e2d824bbc02d0d1e3cd45b2804b0e722204320974905861cec38a97a9171e1e8424d829f16c20f4c1dd945712ee30125c7cb8f173a02b48554ba191b22dd4d26976e973b2e3c27497bf19f11ade016940f1459191e35b864701d6442c10d90e08c8f416c10d90ac8c831904323927a93f327e49d04b99a33646c410d91fe972f3f14804825f1fbd2dd65ba83b4969b2d349cd4b95854a0a649834b93972649e47e2823b24c92e4e5c9822f0462401a5c9d37504663fd25c8d3a326060a748854b75844a086c93242d785ae2dd45474b8f99de200c6764b8da16241dc14e902297170834105861f000a505a171c5c905c5) (ReplayFast.packedGroup 6 0x1a12396d4090e191cae37380448cdb20345798af1153214a4577444d808a03d435e86530ce21c3425e844d0f5504ae09594468c8f20e455944ed89da1cbc394933c89db4cec395939889c713b4271444da7b21b82075c08d313616a401b844c805f00bc02280eb2baa1cb2075c045125603d2074c64701d203aa31fc5251ede087a101c9c1100e26da017c045005e257402280f50e661cd4016863f2a7a3cd408c80f5008a1cc439a85250cb200b431f953d1e6a07a401787150d7a5ea410186df11b1080e292802d0dd2242432d80ad040518fe02280f50e6a10b60168f031319014e04695370b52014c226402f808a575402280f50e6a1cc410f802d0e6600bca9e80f31e6a045cbd4402f81ea01143988735043e00b4399863f093a11442168045093a11bc07a87310e6a087c3998715005e02ecbd4402f94ba2dcc923933d13ee00bc99c463f81ea01143988735043e196401687330d7a1ba432e8c8f0c7e10b679a92e70c3a10b4336463f808a03d439a8733023603d402287310e6a087c32c86bd0dd218fc3d0802d0e661c54bd48f0314ba2cec97342038a4a080cbbc496587ce0fa44e746478c8e408a1c8c8a728b21492075d0f501d64cea07ac0f5008a0e4436198692a9d191e84580f12155080e101899281eb0e44022864701ea21c4396cb9900b1191e02295d50c8d1aae00796628c8f191c022872d01ea1d2c24c84fb010e142c28985250dbe0e4436181e90cb25ea416e99c3011a5e64076464785860e4402297990e821cb436f80f50d8607a4355864711b324ec0bd46478cb216dc4e296550c8d080e845906d0406408a396c0f50e5a149432c804507221b0c374865d0cb620641b08f03036e5c543d9824c8e5b01141c886c30dd25e643a080f512ca206464782c30e5a1aae1c880452f321d0407a86c311b25ea4b2a86aa92cb196416188d9138a236c32385b69277006cbb782dd338503d645580f481ef201470e40f5808a0e4407a8a5881d303dc0749108921333bc4038ce881eb2594022873d07221cfc78180f503d2262c484893a935b0ee4aa74965808a1cfc07a83911e062594c1781b692cb5dbc0bd493b808a194c1c886c30dd1242608c8a17009a551a46dc09b191503d646d80f50696016246dc39101ea0d2c022873d11b63c0c08e48db8722011446d97a881eb011432983910d861cfc37140f3921203d499d80f3200903d607a80f71fd1242684580f31ef9236e3618f03049a028407643f987f22a12390c72111b523463538088843f087c46892a2920303e425c48dba6821c7499e47218e421cac9d148d1843e234229ac53514dd234653a8fd287230e44455c045113b197cb1186848047008c7f4908b01ea4cea43dd6c317e121e64c6802c9073204c41c471f9e4220144098dd288ef1ca438f93a28893002c00e814c87230e44224887930d2654466e83c308ee21d243cc39108ee012a43acc9f193a2ff4a4a8c9a9033196ca5b46d3a4f242b412e93028baf49cc97e825d214d112623b96f0872320641c8802d0bae042c1dac32520810e465cc88750da60ed41e98361072233742eb808d08923c848fe871f240521de0198a6890eb2e64369804528b218a4a504863ad8a5b3a41ccb57100a2d4a3d8c0b50f611b4e3698819a6ca466a369c0450e7e2e62292caed25465dac99e434b8a4a0d2c95141878da63eba0c0c05103020d6c0c398d885430a84bed47f5afa20a1237bc6f730d265441284285850a26b211ac235267a4cac11d8fe88e33014438c953687e30fc49238fe904664cf23e9c8071bf504f652e813d1fd1039e0738fae8d571aac5ce42a18cee5f0402e82a08f7f1bdca3147b797260cb45c447ad8c3e18844b2820e8f233dbc30f97c68e330d6cbe246cf8d9e3eba369d0cd01de47f228ed50f0a3a084a367c83923fd03b607689f28d6b386c1a68bb4827b2c2c99d4079885e04f403c40e7a082039c86646ab8d5642ac07391088d5703d40779022857f013c8fc414385120afc3fa40f981f2050a32cd7bd102219621c0c38115a119664018cf88a671ed43dc85328c831edc3df80990a67548c53b421f8a66088410f90068b0704bca01452586962c5492344b9897229e222bd76f0e21048e01a878f304e218c091443d8f1e5204a2543b5a33646c410b91ec85af4054a0a86212d05041e0838cdc853f172443a424b8b92568202cc52508ad015638c8a7280972344653404580aa092c3208045053e1a3c025867b2fa2083c43b835d0f26001402e805b00b216a4a8e893a80b31eb43e985828097190414f868f00aa079c02c80450d6a012c36986590cee5474367843d2f825f6c150c05b26a10a7e02a8641008a0a7ccd1805500b2092c35a97c12fb6003c1ae818d0491015602a824b0c82011452d82d70542190402a804515c60b5e02c86b50c82015432c868480ab1904347824b05ae0154083d4812e91015616b86410d1e092c02c804514b61c3ca3185250f2219c4ce183b511b201541e9835d0222041c0db99d91c520ff4c2e808c85af1904347824b00b20b5c41a852485af0164025804514b60b5c08882c48a4b20144554339a88206da171c5f93231092e02c8641008a092c17186ab0e321ad4be883c10f361492171c24b0c821a3c02280590e320a7e37b82e2849719045478045005a0164320868f0672)))) (q (q (ReplayFast.packedGroup 6 0x8d40a580452b921afc2ec85c933421f741fd86070e7e1d040f3982732a20f4c1e1821117160d2c07a8b93156212cc5648ac515a22b1c54a8977093508d63a081870469045e30f8116846b5ea4570873f005a09fc28f8b91046a08ccb11814284ff57543db8406846b09fc196835d171503ce02580010589012e107814b0002008c0f38045046a012c1fd99f307460a3407680f31e060a141c883c3080a11cc2cf8290851b083c11a8023008a000402581e7029667cc3a584cb0722609c37b8405050a16a42cf8ac515e22bec54c8a41101a17ac9fd404b851a03b409e8f030e7a0a14079804a851b052c0f397a915c20a1436195d510d60fc433b86532f825f6cbdd85310dde003c02d89b5049e1ee42674235841e052c0008023008a08d437b95c9050a10c445b872101e62bf211ac71f043e191a107c0010046079c022867b2fa2083c00a8235051a1cd4162428daed20c3421c8733027a0e041f8865f051910e629a80f3114d08d6011867b041e0054be880450d7a079c11a873508721e7211ac0232fa2000402284570e621ccc09e839106ba08d4bd44457804619ec10780152fa2011435e81e70e1a10e638584390a9510b60cf8392861b1af438585b70e6604f210fc0ed1e060a1207ac81905ba528a079c0ed2c460fc202ec38f16a5000621682c3008a008c000842d021e042c02e9623043e0c3407a80f3089b0d745c9805881eb33fc35b97ce81e71e84781962304220834259940908de1b3c45b8b910a3e03cc07a807880bb19dc32997c10e7e1ab4a24805d10be1274373442d808a0004b11842c88730d7440c443183ce19dc32986a50d590d2e108820d2f8a082cc5a861f223e00142cf95d70dd10cb63698b8d028609fc12e823321de147c5ca97c5065a175a08bc6290dd1000600082c30046045c3e5832d07b5045e64b8001822e008c0228001061b1f7430399510c9a08342e485dd0c3e272a000c0010046011402a802d06ba575420383b48287050c93e40018002015213fcb9113b208ec118851f0f2228140a1d0e1053a48d2000c1170046011440c814300021c7c02c86e313b218a4a2d820f0a3e001402e805b045e08eca0b8f1b1e3a4d4493c41438d8609fa000c02d022e03940118045041a5f6cbe28b8b0cfa50245c987c9116e16a400041178046011433d81430e6a1cccbe381168287008c0228143043f19ec35e870b0f3a1c9c27e86e683f719ec3df41438046011435e83db0cf65084be840f588ee1c749ce40f381e64e5a000c46f0a3e289450286d30f5e1c7403c80f30922122c83e84c51fb610c473b87c3000212c41b78a6481e7441c14e92fe81d343bc12e90e0805f02ec3744023808a03d401780230e060d2c07480f302861b7c1864143805e03d4011870301e60114399834b01be14242dc86ff0d7a5304a6e96b281e703d402280230e621cd40798525005e03a4781834b0e061ccc38a80f9158a329c65184dd267644249cc861d02864b22079c0452c4603a61a5802f01ea008c38180450e6a03cc0fd881d1362011407a80230e6a07ec40e87310a4a1ccc074843883f701144ae80f38046011407a87330e621cd4079821f03f6207421cc02f01ea0d2cba49481070107ee02280f500461ccc1a5802f0b721c0c0f2865f109e07ec1e180de83f7011432f80f500461cd4398821f0e6603cc1a586bd158a07ec07c434b805e03d401180450e621cd41a584392c463c0c080852501f20fd41ed9871077a21d221cc34b004600bc02280f50e661cd44ae844c86970d2c07a8023008a3c0cb11873510f10e461ae98628697011407a80230e6a1ccc08e409d81761b9a01ad25b1d023a5c2668ea4804700d41628022806b011421c80f4804700bc30380f5008a02741c884870046115c01a849d092a0d041b0835d069654dc018805300261e7c320434b88ae0d2c569813d097e13b422883ff170633d467081530bce14fa25fc6bd0ce2208c38684bf10bd125635e827f90321b8a01ac04501ea02740118457090e00bc40e83df04fe00d222bd76909da1494545427fa9020d8422b4035869603cc5694023890e0e4404e802f01ea011432f962310e20f7c011976909da18fc545402390e61e3ca40836106ba505c0fb8035078e008c406866d01f209fc9db87790fae5aca243c09d005e03d402288ab085a113640e83db15ca04621c8c09d008a03d435e83912ed213b43708a8b0cbe14921c8c02f2902027402280f50d7a14849f1982709da14945c18cd50dc2230c40c859f06ba33c465d852907fd09fe8b48a8304fe048e97f915d0a6e4c2204ec02f008a03d4091862f07220f6c2438495093211341e194e30d52149404e85230e0e14d454582b71e791c1e30387f70ac11aa643889008c5f011407a8123089a18bc29288a68c5f03d402286bd072213f4386861f0e5d0e4602280f50d7a1cb402280f5005e048c3838391008a03d4091844d097a197cbc180f90c7e148e6558ca9102a329a290c6bd2f01113635e86710d521c3425e93d92871048e017804501ea1af4a40844d304e1cac2908491093220e438685230c3e18bc2d49a350c7e048c49d8711013920e624c84bd27b2023410f80ed15a5148629080448e5700bc22698272902011407a86bd0e5613f424c850d0e1a187c41c8525013a5eb43888b01022520e6022872f8932) (ReplayFast.packedGroup 6 0x4ec06f877508fa05440b3831b08fe669486c447d8eea27746358c67185a0d4c15780c722060f5487b447396de2da45b58a4514622d8c3b38ad888bf37b46f381411bc911766248c43188230f44dc85990bd201aca8f44398872381222bc0c52b76116c49095970f9a1fa221ccdf1187e2c1c5d881411bf910cea939a04859b0fb42f482cc88630474beb8786884f5d2459743ef8e665d243c340fd924603f21c0c34900de0cccb2981788623116c20784cd11a622cc23e42cb9d0e201474140fd872e019407e82cb2fce091ca0c802d06223a745ae8bf91d6a388c74395492fee04d475e84271d550c46bf383112a920e043e785ed100a1b6c7588e1f1ac62fd43f495212b450e064028e9886232cf45568b111a1620342f487cf2d010b36207891e859703f403297e70be6091c1d086152832132c01682cb2a925fdc21883bf100624644078e671d3638847428529041e059448942cbad6a2034b3b8803167e2abc5898b3516920ade36d813511c9083e22d8538840b1b64c7a40fda8325f9c07e8065048e55941d0858513fa083c016827f17da3ad470a8e7f1cb608140358c7502a2065cadc83af293509fe05686db0be61854265824701ca019413f8775056e06bcabf95e705961da4b5042cb8d7637e215bc775209e412c3b498f92c0a37e2102d5650ade0e840728065040909fe5dc87692c122f5a107ce9d17c204ec7028e532b4614a44638e33280a5324adc8c6a81fb5f9c07e8397100609fc2f983a10bda63544078e5d1ade3acc3e886db2cee1fa41078ea284ff200c07e858b0ec6203c2f982470c2a00b426580ad0db658245ec8dfb1d0a04d4b3b956b08b639ea102d3c127d20f44bcf802681fb019409d80fd10062f8c0b3876302a211fc70340fd80ca04ec4018c6d17c653241d08e351c0e14a472a40fb840a20bc03598ec80cf02b45014065afce5abc2f893d52ce2248c30a84cb09f203ec0328aad101e2aaa032d4191246342c40695650b0a0e841cb80fd0bd601945ac8b11164a2bacad187d104fd0196a0c8d0b101a203c2f58527161e2d145918b31129e254455f8353026a568c2fe840f02a25a7c21288c7119a0b3416587830f46580c458856508be1174219806700ca0fba07ed419124620341d094c92d725ad45888b250a522c6a07dc5f10c2a13e4265941912460e84b3893d5072e0adcb5c80fb01fa203c5f68bd717d22dbc5dc8bcd173617ac3b480c50fa21b5c3f48921280a22ecd028e0f0d122f0207ecbf517ce2edc5ea8bcb16da0314b5f83ff32a21bb470788bf115e53cc5c140fbad72248ca0c95650ada03f407d427f8dae59fa07ec80f04fe0544188838100d651cc75080fd1ad90e0673c8e7f2b76231cad143119bf2349407e8e0c84ff1dd44ee827f18ea31247dc8135321644e207ec2bd01f903eeb5c941912460c447588c7d1d4e3a0c07d8e1e86230c440a8838106a6520c74f81411cf90e0670581411bed0c466308c4718e601ac1a99a38856f248cb3882b705770aec218880517f10aee2188bf4856f17c430a84f92ce24f54ab2856f2832248c1c082b70576203c4028e8706223aaa15dc77508722774035808d1f710ade1d0819903aa4fa41e880cd01820adc38782bb23be00b412086f113a50e063ba83a11ac600b422b8391070211cc23bc3bf1d4d11ce382884b0d2e66b4237c80302823a121c0ce651cae0e047264391872231f222bc19903aa0f4406682af23c103f606284d92b7603f2226c0c5089a03f207dc13501f503f641680fc889b655c3f79970887320146324431901e200c5fb440596ba20145ac43fb900a388a1f8cc7d100a32021dfc803101e3aa21c8c80318fd0e060a0891682cf17ac0b34005817655041c085db000a1c221c0d5410bb6551c005870886971f541b9432d9da20974787430d83320c3400a8e16861b066470b86ab000a004c0268ade8097137ca3a4025804a412a022c04500950aced2b91eb0616465a148d411049e12a431095da851b5f3416842339f56476c1199194850b200c710427f98c601ac56042358f0a54d210fc06b1879083e45c82b2830f0c6c70241678bda04ea0a5c0032431050e1208fe0827b000c7db40f381e601a40368bd681e72ccc0378aac81bb4ec4943825f2625028ecc48b8480a327946724045808a097c12e90bc80974c748418277247d0116948826520c9008e36187ad0dc50006011804b00a20004be3867f2f8a0114bdc810501ba1d04a6480df322a028c26040dd804600040258051020a04f440f805480a30004022804b0046015c02882c30e6a1d04a0997cd0c3e18a433f86e90ef6037c06e8167077e51aa028c8ab00460004a2297a32f9a654422680548097008c3f880018096008cbe2945b008a25740288001103e04f407f865901e626b43f9808506b60f62079c0512f825ee4079814317221c6411889d8827b5f1c33e80512f825f141ae851d10dd03ce1da802c81db0d6c042404b8002011407682c50e82061c0228001009603b40119449041e03cc1fd838132a20f4c5c58b9281e716dc02a8741030d03b6025820f008a052c07980ed027a3c0cb11873d050a0fc4b7840f3808a0004107804b043e008c0798aa6843f03fc10f85b68297012c107802309720154079c6f70509012e022804b01e61d040c38023008a012c079820f0002)) (q (ReplayFast.packedGroup 6 0x262c39a847889ab021c33684fb09a91e2e2c3802d055e0ac44a9456387ca18dc31292f10ac5062e31b801f05be056c06a818b035e59d23c4c0032402470c4f791d48f0b16ac04198348f0755a4cc343b38ebe1eca067c899019d027e2d482c30a321a9c1d9874b0d7a027a002c5f90a2602ec44f89e900f64fac002477d80865c723bdc77b24360a7486d477b85460a5c86e47679e6e5f7a39bc26321b91cbe397901d04f24392397c27504e64092396c72d04ea09cc825472da06e09e48d242a787a22234153472b87aa1bda2c5c58b22591c9e1ea820082df4704893816f1f511c8e8299075046241fa390d66104aa251238cc2f523311c460f788c484e36024a0a95d510ce00ec13844ed89da099c13a91dc89db465413791a484e31e2c08985a3135213b4136827124011c36aea86f68e0f40f48208267206d0a4e1569249245e0a4c90e4665a7de194c3324705af0e5f8c4c146f783e6222a214c1f708510ed62fa9932864b0c94bae83b480a3014456b438182a60e0237ac5c732550d4e1a9834f19951b1e51e88d48a7701b45d74481b23a65ba225c5ad0d8d10fe240843f0a7509461a4806f03fe02347e882512fa25f3422546f390861922352c8430d491bbe7088e1b0ed23aba21bc4370f9108763e1821d08da08a233dc8530cf51016b5a8404896f1bbc25b46f187a20002377c1ff07c503de07b8e188d531aa44028e628b3316b42cc87c30f8a5f5cae246e180860f62367c9e10d611aee02183de8d6f2114605455799ee61fc65c45318b8231e2119c531046505e60a884d332e2565441e855702f11aae3e88ba5177a62040bf8bb48d53117c72f46a5afce192234cda211cc11a2e5c0835b198d19ae5508aa50cd62a8a261d6fd1c3508e63f3901884675a54730422b846608ac7d382392345106e26184c50836518a344c86310f519fe3918bee8cf7687471e4677a7765a8a1f8c3f11c7919c62c9852b8a560dae9e5836a845708cc116822b1f690fc64018e3e87230e4440783f08cdb1cdc308464d85be1a52320cfcf197a387c3458df88c5f0ef402a418f90c2024c317818e8c7f465c17491988c5f0044414461d900e20446259481189117aecc194811085176e409880718fd175e4088dec8b832044d1345bbb0de1a643924599989a11b40c4458b8602448a2c4c62d0c661c2c4c54565902266aa2adc8071bdd152e4038b128a63182cb4a85308a7f20444038e448a7b16a4a6243b38d4e640a0d0c8112e21024628381a10afe058404841a181a6529c0d0437f8f120ecc71342d385a60dfa07cc7f501f114e6be897db0e8d09fe274827e8a63201c73445258c161d12063c569018d148e2f48b2c8a431194514451f8b1253fa05bc0bb016d138ec588800859b13341664235869a08d201ac4e300691476021985e8a2f040452342e381760b8a284c78d15f10cbe2bd832e89fb127452543e386260f8a113c2ab0ef901261138048816f601c05b44ed92ce1e5a267c96d12dd1306a75891c897f0d7447b44b3aa7a1214bc344b18006482224ac6f50b811246129919c8697549c1a5448b84021214238448783d2000a23fc1a3238911f68de88e1111911ce1e891bc88bf204c4038e6688bb4aec912822f1fa9115e03a878688730d24c354433874e23ea18dd749106904ee0cb813a856f1b5cbfe42a787a2250a13fc5e5015a12b20c3c6db0bda1fa20b9c3a7032e030c219984e82970904156973d25ba085c94a413b8756613a07ec1970a2e619a062c6f3054e2252032c8111559010e016806500861b9c07e941912461dd41d0813b018a052c36d92188297248cb5c9419048e5f9c6858d6313ba5fdc407882b02962fb4a0c8923048e39fcbfb8ea102a205cc6e5414b8ed238341078df88277019402186e72a56132ca0c89232aca0e8412385f32fce180c06380c5015a1b6c09d84390296216c13f96092d59052e3b4876517d904ee072802720960f540d7957f312d031630185f32aca0e840218065018e1b9ca0c89230eea03140a540c78ace064cce993f8818b04ec3b18186808700b407e99132a9254ac265941912461dd4b5c83a1048e5f9c03283970086203468580c5018e2a9454f8a93041e2a82063c6db101a17a468580c7056e04d451988cb124e1fa42dd87d10a7a2c7215bcb051606083c58440c7901a2ad455d82b7156d031606f8aa3160e2ae458f8b3d146a2bdc1a9910307560f3c88b404381fa644caa496b901be54ac265941912461dd41d082472fce019418d80ad018e11cc0b386db0872115c5e38bed17ca1f440cb8765018a3b8c0214457afce091c07e9419124654ac26580ad07421b6c21c806502ce5ae4239852704fe1d9cb048bc317a21f440cb804288732ee45d7986d1765031e18d80fd32265524b5c95650ada037ca9584cb2832248c3ba85850742091cbf38065072e031c0a881670db610e422e84570eca20ac28d8dca88af436422b896888bb5064032816712465f9c13f876708fd10e622f87d1032e146c2ad8d84818f02b406f877513ba117436d843918be31bc617806b018e3e84abf9026887304d4b04956b08b6317218dc0fd32265524b5c80df2832248c3ba83a1048e5f9c032813b08720c6c5f08b67178a2f6c5d187692d7e03141d58bbb0782445a18dc0652fce03f4b5c9549048e248cc8984392832) (q (ReplayFast.packedGroup 6 0x18d400e83d10016006431386390412010c01681e90892554c1d081af08f21b8c24bd737110e12d418a82eb05ce28ac23dc369248111e60068635003a002c00c86270c72082401681e903ca07ac161847b0e7e5cdc44384b5062a11e4515447b8f8611ec527881114a911ee00687c30c6a007400580190c4e18e410481e903d611e4164969726ae281a23cc9f11312146c4a040d98c72079400e800b0c4e07ac06c847928320bec24b4479805a04e406c4455805a04e61cf800081db00b431a81e903ca189c4c181390dc5036606c80ed050a00b431a81e903ca189c37189830d1e043c4078813144654fc50e40ed805a18d40f481e50c4e0364161953d005e260a06cc02d0032004c49e89ed01da284cb8783b90776283c4c280d9018638ec0f481e503ce43a4875825b21b503b601689ed03d2079400581e700260e741209299246a269c0ff82170432283c97b80ed1fbd0a2eaa7828b03a618a402d821287d3010c1d9d98301ed0c86a0899d307660922142c3211c320f9c49182851c3d0f9e1908e1908aa311c1f48b0f07ce387c02185f32fce5594a0c82472a56615c5db8e131bee050470584f9018e245470198c71391115619096b91c310fa61f383211c32010c01694192d62384cb578df71c060fb437387751ac61b6c9da86410d62579c7f1888087cf0c844918e1887cb17cc021948e86430f941f38b0f0bd637ac06a8321188d0f9e1f2802d0bd6660c42185e71bd6143cd09935b0fa20e741ff8c470ec2362c09d8897111e21444909a050fd2061c06486d11c060b8c70543e587ca311c2f5802d1bd62edc07e8d8a81a700340cc860927826764067856f0aea1604069998310861ffcad48ae727c10f960b294c90bd637accc1884307860fd466e958b19765d0c6c54321805a146c6c5428d801a07a4b2e4175abaa505401d898082d700342d5808333d9006e006807b01024f7c00d81b8810f09cc91d4067801a010c29781b7028a4f7a00fc00d022e00149f7401b825e54ba00ac28d02250036043800d07d218cc31b801f0c760f9c00d8625002a0c84408880f00ce2a1423d802d328a58dc4f1894d346629b43749869015a1b6c52897e907c9019e033817502d50c8603381750c6618dc31d862d0c4a0c84546816b11bd0c860168175010e00341f486330c6e007c31d83e70036189400a83211512201c54899452c6e278c4ab9a3314e21ba4c3480ad0db65fa452b83e5a10209042c3432180ce1bac043406780ce021cbfb802d00ce010c043800d07d218cc1f386250642140cb3889790dd268cca0b85fe8643019c021800d0c66189437185a534661ae2033c02d0c6e1894319863b0c5a237c033802d02ea021c1f2800d07d218cc1f3801b0c4a20444038a81151a2a44ca288f32c6e255c53180bf14e21ba405690b680cf18b431d86370c4a18cc46f8175010e0fa41f38a8914fa1d44542847b328a23ccb1b85b9129a297c53684cb00cd05d60ba982108aa0034319801b0c4a00b4372832108f2093430844798642128c316863b0c6e11e4312863311be11540ba98210dca00b41f2800d003e0e840da81af28a6505c1708a2133c22104b9a82f72e9d0c86316863b0c6e11e4312863311be11540ba98210dca00b4043800d07d20f9c00d976d049a505c4de851107aa288419084b5069e25d2251c45502ea608431986250dca006c126869a88f305d404385052a7d11560ba98210b6a021c302800d0c66189401682c312fe1ba434d941713060e8423c43f9818612020c5c3bb2e0105d600a801f003600341fc97e9031600b404386330c5a18940ba845509461d0c37194170d5a13dc05f88688947262c39c858888ab05d40c582c50e8616e20bac3f9031611540ba95a9097a16e4162417588aa0664312800d07f2062c0ba80870c0a0fa4319863700361f842a3875f0bf2663c3bc80bf036e0f543e14455802a007c00d800d07f25fa40c58923010e18141f286330c6e189422a87e109461a0c1ea97310aa511560168015003e006c00697e90c6618dc31d862d0c4a161c41086e30c021152251c02d001a18cc31294170a8a135437443f9831652042519a330bf2158c31686250c66248c31b863b11be0fe22b1c08707ca0f9c9e9873532b5128e1d083e5001a0fa43198625282e144437486e30bf21d04251418b801a007c00d8625002a062c2b180bf0d365fa41d086b9a82e144234dc02d001a1894a0b87868cdb1c8451645638ac6520435c84d48ac700542fc83e50316006c04393d30f16007c00697e90ac51846a0b89828ac7598401644bd810e18140cc854707ea0f0c25e8cdc8317021c302863307ce006c31280150dd21b8c2fc9637031603640cc86b90a8d05d6312800d02ea505c1f292f106c216b404386050c6618dc00a877926b61a6c21b94f111a25284979851107421f84341452f808656b2288c6330036093434744fba486494c17b913e892f1de48b94479835a06d42a3418b810e184427d896482eb68cc0438605001a18cc29783e7003618b4312856309aa19b40c5870b0b1257cccad849714c205d40169417035e260a0c5da33010e13ec23c8087346613ec4c585110ac613542d6860526d60f9431b8625093e01d4b1192f102ea1de421b8183031519b604386053466158c26a866d0b12125caa981990776151a336c08709f6) (ReplayFast.packedGroup 6 0x41e0f9805d8dce00b402e833d020e0e3c15383dc856f5d2c15b8d8886d3106499382692135068e1d081a2820f003408383d106d20cf402e82851a3a1b9c005804307d206bc221864929da20c425584151769110e02e82a0882b624c085957e820f00b4373810710d10e3e1f480430bd65204324410780ba0f4402183e9071e041c324438f8bd6210cba48cdc86d3017437382851a3a0cf48fa43598742022219ec05d05b30f5401682851a3a1b9c02182a1318232e2150c8130509097ecbe867e80bb0e8416c83d500ba06bc01682a103de097c1b4833d06b2042c48d436994a606221acc33d021654da19ec3d50dce010c0168003312e2e044098b8285b300b412f86e712850a8637391a504be000c016425fafc60176016805d06b223d4aab825f03de010c34e805885275b34c1b4209841209dc9a782690411097e02e835905b223d41ae88fd09d6256c149836904be1d843e182a10679097e1c7825f3352453a1c7c5092802536a12fc6e704be66a494943698b8617440dc42d986b2017447a869d05b10d66373831d90d200b216cc04300a90a4e430829283d707ac89e42938f860b64c5b833d2932188c29e41eba29a0994814405d8dce00b402e81eb10d1080e2b2869883d70174373802d03d6080a12fc02d141a04d455e420380ba1b9c01682032e6a23ac174841484071b9c02e802d07a206bc101825f227a45048a3914d06d21b6c36b8e5084bf1b9c01680032f29080e10182f305fe5e5412f92ec84070d6412f915b05ce45620f5c3d512850176101805d03d60f5414941eb80ba0f5418e405d80ba080c221805d03d65d243fe802d03de010c02c41eb840650440f581ad035e06d4a29838f0d9611220f5c05d04065044373802d08860924aa78335033a1884318877903d61d7a221d7490eae2cbc474438f9e323c541748ee8855300b420c838f079101761e883cf04065044373802d33a6017422182a9089224440d7890d04d65e5477542a9835a06ac15444498bbe1be43af857333a2209c3ba4443836a06cc154c90d04d209acbca983680bb080cce9979f07a20f3ca0886e7005a0aa4488841900ba06cc1e4890d071f0ba4229405d805a1b9c1e8838f0b62177c2b086210c6262740d5805d0ef2678408981190b3e110caaf42a987a2080c149d4110dce00b40d681b528a6188436599d11291080e373802d04060f3c1e881e68407080c14982a906390e3e787877f1d950c76373847100590aa60d7899913360222149c02d0dce080c15497e305250aa61348277269e0bd499342938412282417a822784d6421a104d0bf04d642520f3c5b310fe06bc0f34203808600b41ea97490b6606bc0d981ab165e015425f820303de0162101c3d50dce00b448299d327ee07ae3a9857680bb010cc2984f100ba46820f3c22712b223fc85282f520b1036632189968113504404d81ad036a243a02ec0d90112017426984dd1d2d017602e80d989ce036426d84df167103662738b3709e63a2a044cea5071e13a47464073873a067c732401da5c641ea00cc4c12d3a494a009c00d0d66529cc25400b801a036402186390c6a079400e800b0032079c313801300e628740f583d107aa082450794ab1022204c511828529021e3cc3d8a132946269c4f6808903fe0e9422e41eb80e6269c0f580d90086287401681e903ce52ac4088a2306ba52045078a130d4627b20f5c073134e03640218a1d005a07a40f281e729562044511948113da052c5094073852600b40f281e703d601cc10181ef0639080e0398293055203644d1929705920e844d7407385260aa406c802d079e01cc06c80430526080c1e183bd12f652544d740738c6a07a40f281e70c4e07ac0f783431e1623ac1aa861b248a3c5c37482c9055a01cc4fa429381b20a4c1548043005a07a40f28449146e26ac0f7880714860ef44f8973d1455112606c8293079e0aa4021802d03d207940b483b908924e3c101847903de49141a789632e7a25aa23cc203055a28044038a0a8893036414983cf02d20aa4021802d0c72079431381eb0ee621fc10182ad01fd0a4e1548449005a07a40f281e7135607bc14989f088930aa406c8043005a18e431a81e903ca189c0f5911906ba1dcc22486e9074211e44cb80bb08f61d9499492f504a6498a23dc1e5137e28444aa447983d2079423c8811137e29540f7919d06d2464a23cc1e903ca293c4db8a8703de1d9423d92848893036401681e903ca07acb9a87872e9e0bdc20ac1af10810aa606c82a9001a18d400e83d100160064313863907aa082401689ab03de27c401681e903ca0e8451583198482464a154c02d01b20f441ea83190c4e18e4154877931be167c02184150f92080c4db8cdd10261ce44dd441580861e3c101431983ca079c0f581ef0686499c20a92208553003431a801d01b20f4400580190c4e18e41ea8209008600b40f281eb002616cc22482a905860c64374873f0a921f0cbe48a3f08f226fc40889b688f307940f3834309190c6623c80d88553003406c83d503d618d400e83d10016006431386390412010c0f386e3092e121c49882a909460c649594487890e00b2251c1e703d624c418a82a8892f214c51b4479801a07941ea81eb0b6618d400e83d1001600643138639041200b40f483a1035e125a224c00d03ca03641ea81eb0b66))))) (q (q (q (ReplayFast.packedGroup 6 0x1e1ca08979f09520f8408980812f1a10243d68228805f0b0c017835b142a052c1ee409784125d32017c02f30fa00bc04b82c3325a0d4204bc331040e025c05c8459058600b426780ff03fe14fc1f84207812e0b0c386802c812f0b0c016833104e20cc401780b908b20b0c1ed82c3077a101c1038f030136503c04b824c840f0b0c016978702f603fc18480a1055a07bc08c8733040d0cc61d0802e81d700340c18582812f251cb79402f817211640168097005e0f3caa9833101d623d42138309046607bc1bc83f112fa0b2492c43798b8214fc16483a724b103ae19880eb005a0b0c10040eb801a0cc404b802f079e554c00580b908b20b0c01681b5035e06b405d801b2f121dd41a882d106f2213cb8286532e6a5d3c47c884101d60bdc1a3881110550de6184823312be03fa00dc00d00161e1405d810d00360b6c311862b0c621abc374874c86a3083408b853886630b0c0cac02d1db61c32017c2c3005e02de76d8174805f003404b800b01720b0c016812111c254f405b802f0176045c1069811023621340c1807b27be54bc097943505b500be08097cd05a260fc329802e816f002c28c80b682431c140164097992e025c50a80b905860cc43e54097942a0b0c11480970b560d4204bca15032a0b0c114800b06a21464b6a94fb0106113c04b812086a3285400580b9307e553c1a886530d5e5804c18801e86a302e4161802d130e0cc43c34195858608a478580b9005a15ac2bf857d0ae219d44e189e10ce660fc21086530a0e553c2188331130d02e6161819506a20e8405c435186c2166403c4331801a002c05d81b5035e28ec0c497c500360de4114414b88b20ee420999ef0eea0f041dc802d061203fc0f782ad248a21fc92983512aae0cc40a599a6865f0b4419797a3022e1d1a246c27504f24162221d9e308850bfe246849705fe258224bd1f7061646620e2c497038a18fa24bd12b225a0b9c891448d8b1644e222fc45f1e2e3d5417a8f4088bf117c4818f2688bf0b9c1808f4a8383070476643a98b5a1f1a1aac3a1008637a470e83af07523114a648ddc81d7010c37740d986aa006406c830306024eec24680eb227d115e29693ef11e2196cb83854308ae272a096c3a10259115e2bc89b28383095c788412d88ae23c4096998b0b3e041c3bb88190dc61b0435f814f27de117ca3381c134121e4c4d9445f8b3e041c2fa842907d200b40218595028e097c02c81ef069e3c620e0c00d08ae20640a7804308be23c4096998b0b3e041c2fa84290dc61b0c1f4802d00160b6424e825107a2070438f8241090e1a7c1d585db120d121e976923305e6456a128c997121a0d5417382e904a104b622b88190dc61b0435f814f07d2041c3e18487074204b424b88670b65117e22f86a8892f115c24388190dc61b0435f81070bf216540d586f90ae61f12096c5f909d604b2246d3bb05be456c8b18009060207e489e44878ad2157a22bc33d005a115c0f7847b8086229a22bc45708f30e844704457874211e48cc804311e25c1c19e802d0406115c92082eb060648c4c5b913c88f30034021805511e25c1c19e93ef005a002c0fc88710cbe62f400486e32c260b7c35e893930d2080c22bc24109710dd6b6883752a1510ae100802c8613068426142699d9e3c341348f3284a344f4075c257205101e603c80eb08265a343ad83d1005a09440a383090b021e343c783cd01aa074c06c998b0f0d0c260068147028a16b41f5800b005a528cbd099e306de1a84ce887790c62553c3c387ab28a255ec0028a7733d9094603c80eb08260f4401694852bca60ec1e697a12b920c6c22b40eb801a104cb46800b035e02c40c495e5307a00c4a518a7680f30f7c03c80eb079a0c6c01685450e6a0c220e6c78f04a21ce4bd040eb924600b40e6842b01d600041cf80d4885700b41ef8923073a1bc2184c02d124600041cf839d0612073406a80eb87be325c491807901d6201c5938cd71c5612dc5e7430987be01e41e6831b005a151440c873f0a990946006800b02e1053e00693ef0dc618d435e89a481d70c2403c83d3005a1bc412880eb0d4e16a4ae783cc81d70c2403c83d3005a094435394a328ae1604215850b029e03ac9f4442b87a6528c2c081d30b521a9c1e8802d064a246c9f495372cd25b92128cbc9073a389466982511c9501e61dc99c107820f4c1e8802d046e00b4bf185450f2601e423c82c50e821cfca51953f011a13f4000825b234246648cf8fa7234610ac520823b0482333a23cc02d2fc61514161809c846f11e42294079805a5f8c2a29193238201e4161810f021654fc7d4822f00b101e68e087a1058a1c543a0873f294654fc8e491cb011a13f41188fa9238e5ea411b807909d228e223cc8e10649117694482732171114e3968618888751fc02a401d888624d400e8537126d110e12c82650da9041e02e810707423b6a083c02d000601740fa8106882b2a6454e969b153d041e373805d020e10541d08443005a3b6c395444380860a9cc048867281a0624c4b87c30d1262640f9983a882b64ec02e42d98c621c4cc4e42a7854e0b649ac82f727090b66153830305d24dca15bc93322c10a9e8c7917905d6460a083c05d0dce0a1408382d907d20e3c19e8043054e0f4443382b6867b010c37942b7a9da1f0c626983a854f00b476d8813056d) (ReplayFast.packedGroup 6 0x215c170820d133e68b2020c7750d1e02ec081810f051e034404180dd2742442c9cc8047200d00be00d802b005a06bc017800f00820b0c0968249327621a2020c02f001e006c0d7802b005a0924c9d80450f0d00be00d802f035e00ac0208045adce00b447082008083003400d800b008200bc0838a3b035e572c0a28147027e00ac00a802d32761e1c146954f02321884318850705c21de40f38caf17fe32dc6588cb5041e32ca020c00d005e006c00593eb035e051c2328041000b5b540024041803606cc0d78145028e00ac016812d07c212a47f184090f0e1884aa7402f801a006c00593eb036606ac0d78145028e04fc1618107025a010423283e10df2575c088996880370034452818900f6006c161810b036e041c00594de803700340c4807b114a006c02180ed005e559a00dc00d031201ec452802b00162854a6f801b036e041c022807930f5011600688a50016661c50a877505fe011200dc00d031201ec452800b29be00ac05883df020e06d400a86590e9e006a022c015109100ae1d0819f325a0054005805f008a0b0c50a80b30056038421e805881c300541ec83bd0cb1034647785af0c8102ce006819f0016017c02282c3346e02c408587752b8a110a02fc02f0a5d01161d083de805f00342d3861713860434aa6402b805a1a3ca9e82c30dcd008e0069703330e00b405d8a170bf264b437a85dd033a4f7c259996902d6552c2b587090212017a00ac02d005e011401580150b5a0d849e489c3032257140c4820b02b2038c1fb80e1020a0344006802d07ee09cc12d814b0166017401194a10d863de4117907481a30034082802d005600541b085ad138606249e4820b03220564ae280e3008a0fdc070802f029602cc0688261022a1b0caba94a10751052e3139928822b3ef490d822324650416016802b002a0d842d689c303124f24105819102b25714071804507ee038401786e681c3044c082803901c209e4936922b04463f22089c27502263ff410b8fd8822708bc10c92c0820b00340898115044649b42468263020a48ca08ac00d245609e413180d1020a486a089c00d1f9209e413180d11f7a04160f4984881c7058c43940e181a209d47c1822f214503467ba90510446416205cc5670aea064200ac015005e1b9cbcb80b8802b005405cc02f00560114000802d00aa143c3528399040651fcb0c96892bd1005605c8045002a00b438d810f08a502e60228b8e8107020c946825b2635020e13a8263247500ae0228015021669340154081844a414202ec231043641aa01ac0350462034201ad223044a4992011d0ad20c2428412d82170e46008c837402b802a04440858045005e00b41ec871b005600d422982450c5e3b6a01ac02f010600ac358895d27de5f1c223402b802a044438d81050102020c0858045005e00b449f805d103202e4372802b2c5a1b04262803520f902e60178015008a020c04081110e360174332802f002a0114041808102221c6c02e85ad02161f0c3e495e506de02e42fa80e108ad02e62d68819086d017649f81050222042c01685ff0002178c21e841b022600d405c84a700ba17d4071411388ba09d413c905e80bb044408580b9094e17d4bc64045802a0f54017810707a2010c02e80450296042c0888105022a044c09f95e4822b003400585f90229052e022805d002a0f54017810707a2010cae281890176069c0ac815d02960106006800b0bb2177414f824b0212010401080a9070a674a0d3c02f002a010c1e8810707aa017402280bb03125714a7081910ace15a42d081a70b92177412599190082102430f93e10ffe01520d3c0430295044e14f814a808b0034005801507aa00bc08385ad1386011408580b302b20642022c02f020e17e402240e3abc21f0a022c05d002a0f540178107008a176414f824b07c20444444818906de678a022c00d005e005408383d500ba044cc8c85ad13860f4400588a1142a010c01694ed0e3e0fa438781ef034e129c2f18465110e011407182a5053643720d3c01507aa270c50a802d022204240c881df0aea15ec10581a70ef60112089c5ad0c52118c1f084a7111226ca075c4a9021e128205cc10b09490176017801500330f540964015817200bc08380bb00ba00bc1b080b900860154006811300ba0d8401795d506b602e408383cf01d6002c30380150ffa1fec35e856d0ae653741da800d11e25c1c0838043005a0e842fc99b72c7613fc00c89dd0cf60e9c10140158bba55040c180148227017405c804306c20d6c017802d022608243c380550cf60cf40f781fb0b920e143eb847504060b2420c41fb805a01741b0802f0172044c104804300aa1e1c08383cf01d61ff40fd86c905a20e0c0c19540841300bc02e83610172044c0218107079e07dcc9d9809049657a40a5c7fb00a9044e01780b90176041a075d49d0d6102e602e8361005e03ac3588083022602e4c20850d0239044e0a5805d01d6219c0169787005e0d84c5f965481d7052c16b800d02960174005835b0226026c115807b01024f7c07588f5070e0f6a103c20724f2194499e4207840e099c13a934c840f4a34137924c8227052c02e9a4d05a2168c089414b805e05d44c386e702ea00b405d953c81735164c2086b1082e127424c980480bb0f7c006800b129600bc02e802d325a57c405d85f9025a)) (q (ReplayFast.packedGroup 6 0x2652053c02d0742532414582c30122033c4458013a9920e840058609035e06d410480d72a150036067800b0bee00340d782092a160dd4a649a0905b615443118554801b002c00681990bee033c35980910c1206e400980dd0ade0744054800b01ba17dc053846b005a10a409182c30f0d048ec9986e881531d7c054837b33a5033e06780bb0a260b0c08e8add03325504005816b0a2602ec161811d00661ecc01681f902f60802020c02d02462db40208bf702a60f9c1e194c902ca52b41d081a302562f2c1649697174d054e0a9812316da01045fb96b90001054e0918b6d00822fdc1cb802d073a2f2cd0c8da882470c345e58123005a0e740a98aab03a60ffc5d3813b112e2144d0280c917ce5fdc0008107025a0b8a186c04117ee520408f87448247074c1ff802d06ca0e741d3830d020e1b9c506938b07a62e9c00081210482248ca0c885b32763b6c0fb81f502450c360e983ff074e00b41ce836502a62aac0208bf72d5e02ec3a280010f1e0f3c5c183e71c825c140f782c9327649620e9c04117ee1e9c191874482a7054c0e9830d063e0ffc191c02d00822fdca468bcb073a62642ee85c917ea010ca0c8beb037a1d8c1f3877503e661cc5c1431f861a2fd40208bf702a6074c2f9985717965afc142430d82a6248c0e9415380822fdc016852529022f2c28d8ba680831fac403802f83a60104491840503a6248c01680432fce091ca9594190576132c017839102a613e437398c7061a200c74d8a2f1d0a5584759430d9d320b2c58c8eb082a70c7c75e82cb1d4e119c6ef844c805f55942b789232fce0aeca0c952b048e17cc020802d008653240b283e5061a4f049f48c87059e04c4066911d005e054c1918ebd1d0a3aa4759834d0f0217f43b184248647200c73282cb1d4e0e7403583c4863f11bc1df41d383a60c7c5f7802d050a0e7c0008165074231dc72f80fd1b9d0c7e0e983ff063e67bc02a85ad13fd0c7e0e9850f07fd0c4e085802c83a70a1422a815b862600b41cb83a1050a397c1648dcf074a09041b688931106056c5f7834513a20c7a0adc3a11cbe00b41a98b531b9e05cc63b8241055e0a1416483132aa6390c0ad83d11d5a074c3b4832286a70c4c016800517de0d4c1cb83a1020e0a1472f82c90a520d143e88ead019e31dc41d86cd032e0e9c2f08eb906e2225c0a7885105c6681475280c91b9d0d4e0168001073e0a12198c25904ae094c9c590a72c4649ca191d2db34124baa101c0bd04050c5e17b9734860b4d2c8b5830b24950bf677a82fd04aa094c78d42fd9e7a096c787409daa920272177d76712e6515499b42dd84b646f2079c039035250ccac740a381e6028a049c2ff01260712152c1ef053f000c8d2422fa64a08ba0d2d6d1034a511a14dc09b14c2246a0bac2d702e90a4e0d898ae851f0e745d6427789da48048cd826b23a9089e179836904ee089a146d981349509c6c3486fb0499086610c802c845f0d4c5e0421985260f2210bc0bb113e144c161991b009a03b4aa08005062e5dd2085c39d0001033e005810a801b0034067420f801a63f2104c00d2b3103d600680f4840700343d841fb801a279a0f4c00d0735079e00682dc83c7003441841df801a213a0ecc00d079505de006817682e300340b841a7801a67b20b5c00d336d058e006998682bb0034a5f4159801a4f720a5c00d05f904fe006971e824b00342e54111801a65a2085c00d27b5042600694c6820b0034ade4103801a0c8a076c00d2a8d038e00698e481c3003409240dd801a612a06cc00d2fe5034600693ea8167003464c40b1801a4f7a03dc00d27c901e6006863c8043003401040738586006202fc1b7317a2a5a022c04512465abc039805f1d3901ce4028040808b01140208043005a1b640398079115a01ec343851f081e5524bfb83be80f7010c0208045005a1b640398079115a248c40297f71d560b34207871d0a3d01e645a8697087d01ce02089232832017c4028eb480bf203c02040458082203caa496b112460b2a020d6b1124655240208e8510063a0a020c0452832010cb5896af318e17cc491954900be3a642668eb1005a1b9c02086db00e65354472405f83c600b4a0c95492d5e20cc02281670ec6011c4018e9a808f116c39283ed0db655b2022d54912465fdc23b40419d323ac41f686db272900be307876b284a206a00dd3332e924b72002c045001600bc0208005002a00b400d836119e61dd41cf876908f64812022c041002a006c1b08cbc8083005400280412fce2172020c7a1000a005467d402f801a0014af881070f05007e17781d92d0e0c12002c01f0016003416180bb2be2001200fc459002a006c1b0865900360d841ad801f002a61f471c802f196e301c6628cf32d7e3342017c00d1c7261f400d800b058628ec1b08459002a05b4017403d873e0e74657402f8d6e00bc4088ce3197a33b43b485ba805f155c345402b805a03640ed4023afc2507200fc00d0b420b0c016801b06c2002c25d92f1330e1e0cc189789007a1504c4e83830f0d006e00680150056006c09f8147028a002c017801f2a5e4f7c0338a17192e1b9c50a868f2a9e1884318877910ae211a00fc02f07be006c0a389c30b5a1dd42b685690ace01ec03f815d001e00bc005813f005600540b6802d0586092450a86cf0082007c37388f10046) (q (ReplayFast.packedGroup 6 0x15120e4c693039248cc13a92f88393096c131926c838721543f28238834f099c7c44195834e070c0ca8fbe838709ac1378fc4834f3fbc7e482672011068e23086df0209065613a8fe8830f061c383826d144d061e38391d504e646520c2c0b1283905ce161810682d705ac18082e71e9905ae79482eb1e2905960b58165235205ae18082e723d50596175919682bb3d5c17a8f1882b747f482382732341012e025882d280a22ecace41539e3e3d1c1738f4e829f1a7c380413f8e2e0a5415191ce8257457c988830b246d049e27d80cb8196459417a916e81970bcc4ce40c581960312091c2b324de44e208ec4eb08bd04668fb871923c503de0a280d10eaa069a078c75933c1034e3cd833e8197032c94282f724b1032e18582f326d903168ba914705ea462a060c2ff002902be8d3919f21863e9c05791a0814f13ac7778ee505e63bf2049d22d22760bdc90f409181260052026c1af03110126cc6833a8037517416688bd0fc6292200ac09100860054024801b01aa2ed200dc01b002a01240218091005a03dc324838f07863374a6481a307ea562c04880431bba682c6f4401b802a0124016809100860e8400694c91bd22c346ee8d892e960e944d08cb907c60f3c23f401587420244021801b000a2ed40a8802d002a03dc16183551bd2065c1cb8d892e9604ec44a889710da21440e780c10192646c7048e010a0e1b6c08c80ab04fa0ab40ed401b8086024400a8e1d005a37a41cb8b0d01a6362200ac091008637a400d80a70122010c6f4802d1bba00540658b0c802b00b402180911bba00540ad81071bd20e9c0268e091b125d2c09d82b10192031206ec1f70495005604880431bd237741d38197005a0c6c6c4974b02e632e45868015055a1aac16192e106920f3c96e401b808602440168309067a0e846f4801b161a029c6ee80cb82e63622053c043012200b42878bb501fa362200dc09100860e846f4802d0586006c1e0869d1b125d2c1d592e1055a32e200dc091008600145da8151058637a40cb8e1b005a37741b183a70d6a3624ba5813b1126225c4418851046a073c14482a3003502461d080910bae00b4048881101962c4405380490a363632053c8110122029ca6480d5078652b41b18de1034604acbbf91ee819720440488005177200b4421800d009203f46c640a78342024607880a7019600b406e804311c2076c1ab824107560ab404840f1814e032c01682a101ba070c00580ed01e2048c3d3811c82472bbc07e8a9a823b00b408e851b056904762c9851b1936070c1a38d7d06d65f62078c02d11c21e3c00582c30f4e0d1c0ca8201035e02ec04f943509fa02ccb98998b0f860f3c8eb8491238903b61b0982700ea05c206ec807014e1f442f3802d0196070c06e80ed0c02598400183d107aa48246c78169068d03b63e8802d072e08fc21980ed07a20f5419a831b1bc503b68ee8ef91df61f8c04491e108e2198c6158c4d03ee001c16c824e81bb032c05383970556037411f843301da0e8c1ee835d084e378a076c2a10556037411f80a70196065c2fd839706e6225c47688510392072c2ac855d0c1a235c26580f1095e1d244b88b130e062c2206ec02d01af1bdc4a140d3875e065c120834b2c49033e0fa88670f85032e00580490196003406983c307d1032e0168049014e010c067854b03b6032c15c83d1019a0654120847c8197068c00194c90332075409585810ade0fa402183f303b6061415c80cb07aa1cfc3e440cb89ae032c8eb40cfa992002c1e196b707ea3374b8281a32b16000c150878f03be049c0c240a7801600b4409855b050a1e3c18d80a7009253241e196b707ea3374b8281df2b16049c4fd40a7814e2eb4016855b10260a146bf85e7019e2c0c3d382c31bb60ec406b83cf23ae0ab465740d79bb635fc0168439195d033e2c9802d055e030c0548de5294a376c2958cae8153122447140a7805a156c40982850636002c0028361304e05c40e680752eb65982024c04900863114403881118961e9c624404d85c652d432e814e809300b40218c450c3a204c403881118760a146258c49009a0124613834706362ad412082af012311cc8e2404d805a010c622861d00863114b948c3b0fa2041c0218c45187e17941cb878f0636309c1a38241009a239c0488761030e24a446780a718861c9461e94a3013e1a42053c78f0016275c3b681df13c602cc1e7854c8123041c61f8043188a21f49ad8c3d16c61384aac404d8fa21b6c0218c450bce002c1cb8891116a23241b9836d030e16f4163876102ba21f42cf8c3d0c9e648a024c2c3000a010c622800b0176646c289811d009a03b4aa08a19042e1eccbd984612bb2201c4798c4a8057079c26440138c8a10bc024400d801a033c0cc80910c1200b400283a10586532400980a703660c8405480d701ba1e1c015873d0ca604743748033332a5072015c3a105860664a648091019e004c0028609005a029c190800d0152035c06e86b30f0e045c109943533161d2c28c802b079e5dd49e081d709fe0cbc454402b805a0b0c3c38043045200aa06ec2c3317a65ec3a340d781ae1e1c9df828281af045c9fa40a985860014016800b03c204fc1e18363006600fc66e83ef0239029e067802d07420b0ca6480910026066414581b90152029caea848a819724946c740a98196) (ReplayFast.packedGroup 6 0xb403380d5001603b41ce85d6807b0354aea8015015e00f400040af80a6012c057403d8152005401680ef266e003c06a8735009600f413980fc81df08e41339236807b0354054804b005a02dc00a800f055e0bbc3a087350e7e03f412d930b261a03bc94d821b007903bebe297cd1fc203bc87840fda46e4a0c14e829721c65f3491240d581aa02a4016801501e307cc2a240d5815200b400a8244815f003c1a38c3b0762376a054c0a9015e0d8406a87710611035601682d701aa005422940d581aa02bcaea86c307a6595407840d5802a035439a83da81e300b400a818681ab1b0caa79869015202bc1b08308815f035401680af05ae012c20385e3002a114cbcc802d016e00543a087350e7e1314223815b121632e206ac0af0bc602a405b80e5002a002c781809b2fc6595413886210c62035407895dd0bf2052c101877900fe102425087430f860c22078c0310072062206ac09b2fc6012c05b80e5002a0354004819f05a50356b2a86312fc65774cda85f90ced03364708120815f00541ef40ad8cb6127407840a9805a178c05b80e500a6012c00a80a91e06026ca0797e327ce093413886210c62588413b889b080e0ff40cf81930ebe298414d81b10ef202fc46d98bb0aaa002416983d30612076c3e18743015a044c00040ad815e4692054c02d002a02a4056817b000e005c19c40ad805a0b5c22940a99db623842294067802a042c6f44053802a062c01680d502c2000418481db171e014cbf1823680a7005401680b7001e0abc06680d507fa012c072800b0a8a0c943a0873f00ce102c029845101523ea412d8fa680cf18242cf85f7316a083c1e98446809753240258067015a50643ba80b7001e030c0728015081a037c86c87e52199038601680150e821512054c0690a75019e02580ad00ce003c01680b7002a146c6f481310611019e02580670a1e0c22033c0b7015a012c016801500ce003c06180a906820004184948d2c6a654401e828f0dda01a409981371bcd02a602581690611012e056804b0bf202dc491800f06ba5294016800b089602a46fa813d0a36132c26c8de91c12067c23081033212038408481052bc665ca054c5f9016e030c01682af002a03f42c780a909de179c28d84ad175a02acb8540fd805a00545d780fd031a3792025c0ad1246003c1ae94a50896049405b80c3005a0abc0a0827f0b1e012c3e94141816e37d4272813d816e030c01682af002a2ed428d806b090237a41db81311c39049601680b71be238040548bb0815b02b46228923015a311412380ad188a30f4a0c8bff016e01b4624868d015a3114b388c3f09ca310c4ee8522815b02b41ae9728815b049405683b907822d8cce0880a824b00541ec40adae5202dca52821f299202dc01694a5187a003c0a082af1896125409285f90bee30fc4dc8c43015a1b6c2a741258332050c05b84ef0c1600b400a800f055e02a40928001005a00540664125801e108c0b6802d016e039400a808d03420494b768fb32fc61d0409e41a19872312c1148bfe828706840cc80b7084605b4305802d01ca0054a64835d001e02a4625808d0002068c30e800f18760cd41d681428347532401683b9073a30ea054c151055e030c054957131ed06860d08199816e13bc0b6802d002a04c40b0814103325c8cb94800f055e0ec41fc4199816e13bcca8800f0e06379c24d8c40828300540b68161026200b400781410f4e05d661c80fd1bb5050605b84ef0c1600b400a80012c1a00f205bc141002a0b0c1ef9549000a00b40008175026261c405b8363063620741ce80bb139a0d442674175802a0504aa48001058600b40ed800f055a03360ba80cd04ee465478182dc83175b4ca648199024a0eec0c5836705a505860cc800b295a0f0cad48161041e59ca0a0c02d02822c34b388b070bda091c491840d160a50646858b09099a011c40641418c16201c5898141290220fa0a0c02d002a042c5814131833e1f6c1de961928fe0e4c3ca801704e103ee05881ba81c354ecc8481a2819b06dcc9d818680cf164c2c88bb88097163c2c98591175e56ac5dc400f80ce003cbf38b9e801f08fc6c4800f15de50646c396af1b0617a4b588d8107da1634016954912465fdc14284d11b1a08146c2400f805a012c6138067001e002c1f280cd01c1012e07d8285057a019c09885f127aa16fc6c08b9f00d605440258d8509f21852098c067001e039400a8d832fce091ca0c8b9f1b0255fc0e88d8681f7019cbf38247124610345cf8d811b1a05046c2400f80ce09ac6c180ad001e00540db8131039a0aacbf3824728322e7c6c08d8707da03ea135c00f002a017c192400f80ce09ac2fc8015001e59c4142892330ae36344048d8e84d7039400a826b033e08fc6c485f304df06ec0de80392bb909ae00a800f00cf08fc6c4400f849206740078edb2fc6238476a800b00ce17cc19081be847f0d5c11f860b290235fc00a8312847f20446c641fd8a32524209fc1fd027d08e612a8330846b188416c42298b2e0e02014c2210581004e0148012842f1df4022420986565a220fcc5fd06210786242829081f7139407d414b8016052a0ebc80d15460fb455040c993b62d1c56080c915fd07562e4839483a702b4c0541d180d6277a0e7c5f32ce2010ca9482ce834f069c7c741cd930262f4a9e41cb8086)))) (q (q (ReplayFast.packedGroup 6 0x50d41d0802305b6041c00683cf036a06b400a8005068204fc1a882d116f22ddc06982c9018a3d1c7a2941d28a1034e5bc8b77074e2d7a011c0c12c46004c02d8107079e010c002800b06820d74071813f01a60ca4168802281a70014146995101a61cccbd1811a80b7016c0164023970a20445c04013805a004cb11898f035a06d43bb802328a1004e0b680c1068200b40a48015020e0e840da96230e2a50d42ce840b027e052c01389910246039418582db065244d48928fa3002644ca0a5c3a1002a00b44c899d70246468c11582db0f520d746794149805a588c4c740c18dce588ca1a8149018204f409b83d88293196c060802d286a1b9c37486c30d821afc0a48039035206c43b993ed192e1be40a5958f07be15e420887c88297159c2b980011dea1f2412a825b0e7e588c78741498cb61ba435f86e7286a0304b83877933a208d42fb859f2dde56d4a518579192e563a060c107035a06bc0da80c10eee5144c4e865b046a5074ada81438af2528a060d623035e03020a0c123002904fe0d681af036a0e8432986e9286a005409f814105b60d8c3dd81228283194c3749435002a0d743b98123028200b209fc3a10d7e1b04016813f028313ac011413f802a121c48685b304a63c645b8413d89ea003a09bc00f16a21a5202dc05b0f1104ce0258b93026608c412d809c826704cc13080d504763dd2099c09d04763ef2041c08323fd04c6192802c81ab035484f40d180fe034208fc245005904562fc84352e1606741244081807e505a02ed1c923fa096c8d04035806a01741398261013a089490d405d81aa0174040403f807e2b3a089d19923ea09d48f640e9a1e6216413a80e8821707241fb811301f204541118263245503e67de82631f9103a639b90f281c303a4082408385aa472c824825b2c46468a036c10b0106011c016804300da047c02285f301f203840e4411f805a010c3b886e7039101b6085806d008e0f4c08f82c5021e049630b86150ada5a6208fc06d008e0114162410b805a010c07c845282071ffc3fe856d1049012e369804b04c2040a04ed23320ea09cc97b406d808e00b4021809d098e207436186e50ca6196c03640ef8086085c3738120813b010c0778217013a0482077c0430be600b401380e1afc6067c13740838682011c3d0802d008603bcb5880450a3a1ac4373834101c25f8c04140ef81f203ba082d01f203a096c811410384b6418207cc0470dcd03be1a080c7016d03b62f1838b0141031e02185f32aca031c1ec40b7839600b2023c02d008659c402383d907be0b0c2f995652a561d0c3a080b7018e0724041c7af010627e2063c26f0712031a05bc043008e0f7cab2802d0be654ac3a18741016e62540ab40b7ae1606dc07080c7189a02da070c0ef01d902de05b80e104f20984c22406d93261ea4bbc404782065064ac496710086552420697e72a5629ec07c8105099600b40b3810b038601b40358b7f16f62df43b18046821700b4368873d021601b45bf8b7b0ec6074a085c02d023e04261cf800e820b03e4aa4941914f654acbf385f3081a073c08183412b1259c4016804302120f6c1d1810b03861cf408b811f073a0414b8583b901be0834b1181a705a211a208fd0070f524032085c02d16fe1d8c06f81490d8e0abc87b41098e82037c0e1814916422dfc3b191110fce4482082cc551786391c6678e4900d205e207cc043005a59c4a0c95890206552420697e714f654ac26581cf2d7a203408281090da21d0439e810b0e6655942b68803166a047cc388b41163a037c57a839d01f1042e40696bd0d1a042c3b19016821720340378a7f1546075c22d840f0bd2521a084c02d2ce25624a0c81032a92073c20697e72d7a54ac265880d020a29ec02181090d1a1d8c0e1806f0cd5042601696712b12040caa481cf081a5f9ca0c8a7b2d7a54ac265880d020a0424021876310064ea459a839d023e2c72084c1090db62ca2084c0430db62a8c03781c2820b149c54a8ac9159a2b2c55883ed0bd2054436d840f08b6521c3d181f8820750640f840fd8cbe1ba2077c8810f5e1234851827324d903b644097630f5e286a070c0e120ea098c85140e181c2098c3d790ba81c31ebc83f40d5a0ea096c82c40b79ce24dd43d4937a8143178cce9944f0491021e2ee8067864a58ec229404b810e41fa007c015171e003c03396710c06012c00a80a1124610342f997e72a560ff41b183df01c21bf4bf140a1802a00b405b800f2b120284229800f0e8254aa050c0e5002a2074263817b0142693c2014067801e012c00a806681531cbc5b2406792465f9c1b183d8801f003c03380a9005a005402d4009802e002405f405b8cda00f601e826d04ce09548c99623207500f68de826104b640f4b119194801f00f40548015001e0e3402d875d085902be2d683ea80b7005401e80a9001e0e3402593bb3121014ea0a9015001250da007c0a9005a005400795d503b9003e1e9803d077a012c00780532fb60844105820d00b6187c315867d03b60c2476484c90aa5014e1e9803d077a02a401680150a8a1cfc22381da801f0f4c00780a900a6012c01680b7002a5f142a283250e6a1cfc3258447027e43140618bfe80cf0054000403d802a0004029804b007a0f340078053009600b403380af051e05d41ce800f016e30ec3388cae815f) (q (ReplayFast.packedGroup 6 0x28e0518ff3060e3fc2051c2ed05ea403203fc4990dcd01c61f5807880df02f421a40658c0e196c0ef89ca80a3250ca0784708037014400d8b3500d22f62023cfa71f5e09d47db403b972e03e413a825b1fc9006e02889e500de006a014c07d0c9a003a012cfa70476468a009c00300490036006803b07a6040c023873b00e2004cc9d8028808f003401d83d3024900ee009993b0052004cc9d807f03ca011c01d96210c420184021802d042e0192030c043123617cc07d401380fe011c0168923008601b403084c7002600c40ca809f042e048204fd7e7048e028a030c047001a010c1e98103013e1a3c030856d0f32185c39d8ed90a0a0b12009c07f008e010c26389870026577204fc047005a010c3b8854480ff01fc9ea85f1008e010c04f84c71302071c7f185210951027e2f88047001a010c1e981030c26615cba4856d0d1e03743fd407f808e00b4021877101e10196a29866c808f001cb38802d0be20034021861330ae18542b3856d0932019432f80470ffe5d2419240478c0e0f4c076881c8083028c0e1400d866e003435d8041021e54aa020c041001a010cb5780070c42011c08f400d80821884023800d016e003402180410c42011c016807f0489020617d819b0a5d01febf3803b0d76506402185f300fe02fc004819d2ce501feb3882c4808f51fcaa7400da8fe238402086530cbe001cb5c802d1246010ca9584f909320032020c041008e0b0c35d4047808259c40039913008e51fcb5c802d1246010c06480df00fe5f8cb1080e880ff5ae4c8980df1246011c0649671000e00b402180810151010602183df00825abc16240658dc650943ec87f880830104003804300c21a3c038952a80c351fca2540418086020200ec6c90d7a261a00dc01b1536010400e802d0786520421394c92e0a1052020c01d155a5ae44088aa8803b00b454c801d055a2a5200ec04100c2248c00e406195262a6403083d100ca2a7c213973a80cb2aa4a40806480c300041cf8a9a80832a4c54c8061153e0eac0cb813b112a21b454f839d0fa22a64120807f0082027c5548001002a2044556831b25c20f0454e817f1529027e54f839d15320904021804725be0c6c556407f953e0e7454c82410dae204c13e827b155202ac0f68043019a2072030d481003b2ab440788110082011c554401b955e006c49187eb0c8e003c00d892308aa006c49187eb0c8e007445194a5013e1a9c2d4807f125a00b400a97a903de0d3c57082ad066622144418865125e08f4030966901821f3c1bf401d8036248c21187eb00fe24b401697a9011a01bc0698015003a07bcaea8fa681a7006c49180010036248c3f58647021200b2060c807168502be1278250803b00542118923125a00b4bd4808d00de07bc1a7801d1f923b0475f8fc307aa3efc46e825906b23ef200ec3a1002a00b40f981f503ee64ec4338edb2e2a1f0c40683d5026a007415b401b80fe00b43f585b7080a091cab296710be6073cb3b80470b0a166c59e8ac1168e2ab4599880d0bda1b6c1f681510036149c3f681f880ff1facbf385b72fce1fac2d68647013a27fcbf3809f06c21fac32380af2f52030435394a300fe1f0c3c695e5042607d49dd821d001e110457040c1afce1facbd4809f0c8e0d8401680d32b8a579421d9809001e07bc1a180c081a75f9cbd4864706c202bc2d6802d33861f1435081f5001e67440f783431e32694c060d22103fe2b8204fc807162d02761b085ad028e4bc4d1295e5006e528cafd4029808606da006c04b01be003407080c913d61ebc50f400d81be00343d780c9020a098404f400d81aa098404e40078dce00a436180c111c20e84003800d286a1ba432d80e2801b00a4470800707420f62003c02902f6005c00388e1033e0e84069800d07a606dc0de841d286a17dc9dd835b0299034e014847901a5038e09b813c81a700b4060800d030d030601486c301f900a6aea800d005210aa045c269038209741298ed28053022c08383a107aa1cfca1a95d50052196ca2887770a82662c36086bf0b3e1f242bc8b710b2a066c048402981165754a1a83d50742005401498b705fd022e44e808a813f09cc86e408b801a04c203ec13d02521a54007403da09e40dc17a903e805300541ea801182ca0462006c02d018200341ea86e70e8254ac0848000801b0034b118011004700e417d8009002755240774011801a06bc01680011e0600f2006cf0301820034008865b0026041c0da94510a82002c11a8117286a1eec3de84e302ed004e01680c12c460bf46148011001a196c3748013046a246c03e95b480230304b118029036a50d43738011000a0d6c0048155001d0046373800f001a030401485170dce50d40da85c70062588c8b9802305be0d8c16d80110012520404581fd0a02027c35e8678805300340609623068200b4b5194350dce03140218015079e034c17082db00120d741ad832901ca0404086813f01c6046c8ca91a32322430c01491a0823707bc18596f1226244a4140912681c700b4071811b03de04ac9a392eb21ee0a64b78412b83de094c095929d050e5bc208dd253251e48b401490e681c74a2c18282532631034eb1194350dce0504062c1bb2802016e8b9800e80470c9c1ed4013a86a002c32d970733161ef437485f72dde0612006c02d004e0304b11801300b6) (ReplayFast.packedGroup 6 0x71200cc0030023005c4a14003802a000c01d83d10032002400880030046005c00a84b52e6e059417482e7062a07ac00e8169045d006600180192992004400b83d107420fcc4fd4023802e005444381af029d00661d08011002e005415283d10022005c46284b080070e841e88011002e00540d2801900060a7c388920880330f440b4970480230f4403980190e7e001c00580cb0dba1b7c1d08023002a07bc00b8043004a004407f831904650046005801101b9009600a81ef004a4662011c015008619643e18023086e00c4c5088a900ed00c6b8480233351005e00b802c803b051c0088774802f0e8400e801528220f541e88edb0062553c12499d3002e188431880a5066a2dc43a98152807706bc0e240318062005eaa782490c62005c1be4031803a0f5476d80d3002a16cc066941133a6165200ec4790039008e00585090b3e01c200ec01d07425f8a00ec3a11db611c200dc923001a006c064880f07f5006e016839f0046010c00d868528321dd400d9419001a0114021801d000e17c4b3893d50b7e185427c803122e61ecc62d990b2dda036c07384048063010c00e80072ce223c42f885bf283202aa00ec043005a114c00dc0232c4200dc00e8ad500360034022802d008601b404f8a7b0075006e021800d008a4f542df808d03860104401801a803b5954318941901361dd40119621003a003402282c5001a01140219671017e00e42f980c4803b008c0219015006200dc4c3809b049a18a400e803d0e8e1d2428a86ae807b010c00e800d005a182c01798bf0cde081a01bc007093217c430a40318046010c1ef901507b6131c40e80070d8616fc4d683628047008cc9d8023001600c40068045008600fc03081b68063010c01181f300bd008e018803d283217cc3118043158602ac30a89230eea199c01b9671138e1d0c011805a807b50642f995a50c2a010cc6384010926020201bd5a50d6100c602186230c3e00b4005860300a2001c2f886150c2601fc2b381bd2e16021a009c0a700290046009803130a2057c1af950f0f2600442d6800b2792025c9788445006e063cc2a80488063004400983a13411004e1b08005009a00f400885ad005a0e8404e81f507ae62e40098031028a06bc0d981ab009e05f402e824d2822693c0a1844880bb00440fa85ad00f220dc045865b0a6610da027c3a1001601740888007282220da018c013002200f404e83d7005a07d41d0801503124bcc121804f0d4e2344d278031015d004e00881f5002a07140168011007a02741eb83a12a9e07d402685ad028a06bc0098063086e206443440638caa1ed439f88d133a21d9c15f4013835e00b4008809d07ae0e84aa785ad00ba001c009405183d2001a026c5ad007a0044ae78655001605c43c794a333a21cc40ac8607002a0134236805114ee243401880c1005901362d695cf0016004432a81d902e21cc40ac804d002207d441b8377063500f600885ad007a041c09681f5032202e42bd8063290217e416280a1009a20da031c5ad0022041c02ec1910af602e4ae2818900160e842fc9a2501ee62e4232811080a300cc0be80110c0e1e3cbd0865533a214ca01ec107025a002c01e81af035a00c405a94b1025e013c010403d8bf2002c01e94b101aa06e40278037016100f600885f9016e16b4005804302fa00cc0a3803d086e1984cb395fd01a100f6299978d0b99004600a83610f86219c008836133c61e34a788817277652c2004c03d005a018ca76800903e664ecc1d4009805a337401e800907aa0142004ce2d29da1f5c02e802d001602cc0ef85d50c0e17240508cdd0dfe00f43e1866100ca002441b81730025002666e94ed0fae017437f800b1c5a077c05987c30cc201940d7987b00120242032c5d90b9207ec39d83dc80c7020ca7685dd0b92018a02ec03d29da17742e4802d00ba020c031c1f3327606fa02ed4ed0fae172466e86c5020e0174031807501760b14a768e2d005a3374362806480eb1764125983b011e19843bc4065a8a6250a02ec00b020e38b401694ed0fae17543c78cdd0c0e0174a8094990f820f54b82886701b2195c044824a80bb53b43eb8cdd0016041c2ec85c900ba0f743e180d90cae03ac162405d8b3e16a4a76800b03c638b401685d50b92181c1ae83d52e0a0174c1d81f301110176c9d81af0f66078441b403d805a337403a94ed0bba17542e4878f1c5a609c005806500ba1f0c4ea83d506ba5754b82803d30761ecc245405d800e53b42ee89232baa10d402e80cb8dbe077a041ccdd1c5a5d242a2405d80ba53b42ee85c91c5a1754c43854480bb53b42ee8e2d19ba00043738075019610d424c945500ba1ca404140cb873e032202bc057317502aea0081bb025259ca049c1270156024c11080de8157032c116821501c100f6055803c817b02f449c8265054d03868aa92b105ee4b6206fd28f22960bdc92e40dd81ea023204bc5f702c616849e19a24807b005409181af007902260d780150112025c18b884081ab17e4ca184a8812f025c044974e81a7047400a40bd817a0c3a066c16b02ba3d0a064c00f050903061548227043102f605e909d05d2429205ec30305ee425a05bc5d333a21ddccb140a99422196203ccef5065a094c12b8eca8057002c3b6876f0056107c03c4081808602040db40a381463f147e582f11f81))) (q (ReplayFast.packedGroup 5 0x540128001005a002c3348017077a012200bc31d0b6e14c407f8659018600ec325805700b500560048031001e00b400b8031004a178c032800b2caa00542e185c50bee007402a4015804a00040cf801500a50036006802e804b003c0188029018e17c437086030f4a03b2007c01b000200241dc80650056002c0128007006200b4007873f0cb2014402580612f8a00d2012c037000e005600085f9001600b4020801500a9004600a802c8017002c007c2c50055002e0158001006200b4008805d000e206436e873f0016003cce881e72f421f242b4859f3352662c0e287570f660094126804e80bb004c018802d00ba003c01682f905ca0a7c8cb9557001101061de8040805f1014017806b057500be305802f101e0b2a032c00d077a0002008c7c30e7e0042027c04f0089000e00180a2808f000c0234063800601ba030c0030265012e001804a80bf000c0334035800600d202ec0030225016e001810a80a7000c137405180060452027c00303a90136001842c8093000cc51404580065c2a021c0030869010600195f8807f000cc9b403d8006629201dc00301d100e600183da8067003c1d94001800600b40198001073e0e746f44033805a00cc40980c880670e7c009403180062e3a015c00307bd00a600185ee804f000c192401f8006007a012c0f3093e1ba200ec0030d965b64149813c8033000c4c7401180221f0a00bc00308a50056001800f003604e2009c0030001004600180111e5a004ca3785090f2600a2009c00300223cb409e80390026000c03e813d005202540a64013800604f401c807d102e0532008c00310ce114a004c3d90007000caea802d0012005c06b40098006005c00a802d07aa0044aea81f303ea64ec0b4800880230f5400180cf07420f54001802d3012005c021823301fe64ec50a824102de0a32004c0530179000e001802d002e250c004801d0176001a001c3d50005002600c800306ba0e841ea802d004a005c00a800900260804bf08123035a0b6c3ae80272866250a004c0110eee001c1d0800307aa00b400c80250012005c10097e1035a1274a1983c73171004600183d5002200b2012c1af0039008e0198183011a021443b80990056152200ec00307aa005c2154019808600242db800307aa00b40548014801300b400183d5002e250c0048003079e001c00580cb11e25c1c9f7801907420f5400a8043114e516400e8e410176284429a401d80060f3c1ea80090c0e00542b9879b2e0a0d8c04981812bd100660d78003002e1c9a004c003079e0022001c02d002e000c1008015035e0bfc00c8003002e001c4a14019835e06d400a8019015a) (q (ReplayFast.packedGroup 3 0x7c01940038006006c00080051182006c009802d073e00ca001c011001600040cf8003000e004c018802d058a13b2003c0071e06010a005d52b2aca091cbf38a7b0ace00444918031005a0034005807f008d002e2f98603006200b429780450bba017a001c031005a003c00b800f000e17e4018801511e2002c000819f2d46011401e848f0b9e1f6c3ef957500aa191c1b0835d00460064019978b0005006602c806904bd005e01b8026802b003c0058031005a00541e98018802b001cb388001033e010c05a80630bf25a8c36f803f090600e4026812904121cd439f807b28521a04010400f806200a2005c00f0062) (ReplayFast.packedGroup 0 0x18801b0002000c00480650772)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36695 : (runProg 6 (evenMask 217) (s36695,get4 s36695 0) p36695).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1303 := (m.lowC 24 1 [25, 26, 28, 8, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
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
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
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
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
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
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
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
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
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
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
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
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 57] [40] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6233 := (m.poolC false [15, 17] [40] 0 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6235 := (m.poolC false [15, 17] [46] 0 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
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
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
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
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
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
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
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
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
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
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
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
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h16 h62 h64 h78 h80 h84 h86 h87 h90 h96 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u32 := (R u96 Z1625 96)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s36695 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3263,Z6848,(R u1 Z3 1)⟩,⟨Z956,(R Z4402 u87 87),(R (R Z7366 u16 16) u80 80),Z956⟩,⟨Z1776,(R Z5197 u84 84),Z1776,Z1776⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z5627 u90 90),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z178,Z3574,Z6967,Z178⟩,⟨Z1150,Z4684,Z7464,Z1150⟩,⟨Z1966,Z5311,Z1966,Z1966⟩,⟨Z2626,Z5807,Z2626,Z2626⟩⟩,⟨⟨Z380,Z3818,Z7133,Z380⟩,⟨Z1322,(R Z4825 u87 87),Z7599,Z1322⟩,⟨Z2082,(R (R (R Z5418 u86 86) u87 87) u90 90),Z2082,Z2082⟩,⟨Z2819,(R (R Z6258 u16 16) u80 80),Z2819,Z2819⟩⟩,⟨⟨Z599,(R Z4196 u86 86),Z7251,Z599⟩,⟨Z1499,(R Z4947 u84 84),Z7749,Z1499⟩,⟨(R u107 Z2240 107),(R (R Z5512 u87 87) u90 90),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u43 Z3005 43),Z6726,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3325,Z6891,(R u65 Z34 65)⟩,⟨Z996,(R Z4456 u90 90),Z7401,Z996⟩,⟨Z1833,(R Z5218 u86 86),Z1833,Z1833⟩,⟨(R u113 Z2507 113),(R Z5649 u90 90),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3635,Z6996,(R u65 Z232 65)⟩,⟨Z1166,Z4742,Z7502,Z1166⟩,⟨Z1990,(R (R Z5331 u84 84) u87 87),Z1990,Z1990⟩,⟨Z2665,Z5840,Z2665,Z2665⟩⟩,⟨⟨(R u1 Z414 1),Z3873,Z7168,(R u1 Z414 1)⟩,⟨Z1382,Z4853,Z7633,Z1382⟩,⟨Z2099,(R (R Z5438 u86 86) u90 90),Z2099,Z2099⟩,⟨(R u64 Z2849 64),Z6332,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4256 u84 84) u86 86),(R (R Z7301 u16 16) u80 80),(R u109 Z657 109)⟩,⟨(R u96 (R u78 Z1548 78) 96),(R Z4970 u87 87),Z7787,(R u96 (R u78 Z1548 78) 96)⟩,⟨(R u107 Z2272 107),(R Z5538 u87 87),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3052,Z6746,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3434,(R (R Z6923 u16 16) u80 80),(R u65 Z70 65)⟩,⟨Z1044,Z4504,Z7421,Z1044⟩,⟨Z1875,(R Z5240 u90 90),Z1875,Z1875⟩,⟨(R u49 Z2523 49),Z5702,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z300,Z3684,Z7044,Z300⟩,⟨(R Z1226 u32 32),Z4781,Z7527,(R Z1226 u32 32)⟩,⟨Z2043,(R Z5352 u84 84),Z2043,Z2043⟩,⟨(R u113 Z2713 113),Z5972,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z489,Z4002,Z7191,Z489⟩,⟨Z1413,Z4883,Z7657,Z1413⟩,⟨Z2195,(R Z5458 u86 86),Z2195,Z2195⟩,⟨Z2882,Z6494,Z2882,Z2882⟩⟩,⟨⟨(R (R u78 Z723 78) u80 80),(R Z4310 u84 84),(R (R Z7322 u16 16) u80 80),(R (R u78 Z723 78) u80 80)⟩,⟨(R u96 Z1605 96),Z4999,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u45 Z2312 45),(R Z5567 u87 87),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3099 u128 128),Z6782,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨Z141,Z3501,Z6941,Z141⟩,⟨Z1103,Z4608,Z7441,Z1103⟩,⟨(R u109 Z1918 109),Z5281,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2556 113),Z5744,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z351 u87 87),Z3739,Z7073,(R Z351 u87 87)⟩,⟨(R Z1305 u90 90),(R Z4805 u86 86),Z7570,(R Z1305 u90 90)⟩,⟨Z2060,(R Z5386 u84 84),Z2060,Z2060⟩,⟨(R Z2781 u126 126),Z6136,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u107 Z551 107),(R Z4064 u86 86),Z7223,(R u107 Z551 107)⟩,⟨(R u96 Z1458 96),(R Z4922 u86 86),Z7700,(R u96 Z1458 96)⟩,⟨(R u43 Z2223 43),(R Z5489 u86 86),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2946,Z6580,Z2946,Z2946⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4354 u86 86),(R (R Z7341 u16 16) u80 80),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5033,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2329,(R Z5595 u90 90),Z2329,Z2329⟩,⟨(R Z3153 u126 126),Z6810,(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u64 Z3269 64),Z6852,(R u65 Z21 65)⟩,⟨Z982,(R Z4412 u87 87),(R (R Z7373 u16 16) u80 80),Z982⟩,⟨Z1781,(R Z5203 u84 84),Z1781,Z1781⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z5633 u90 90),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R Z190 u84 84),Z3579,Z6972,(R Z190 u84 84)⟩,⟨Z1154,Z4700,Z7475,Z1154⟩,⟨Z1973,(R (R Z5316 u84 84) u86 86),Z1973,Z1973⟩,⟨Z2646,Z5817,Z2646,Z2646⟩⟩,⟨⟨Z389,Z3825,Z7139,Z389⟩,⟨Z1326,(R Z4831 u90 90),Z7603,Z1326⟩,⟨Z2086,(R (R Z5423 u86 86) u87 87),Z2086,Z2086⟩,⟨Z2834,(R (R Z6288 u16 16) u80 80),Z2834,Z2834⟩⟩,⟨⟨(R Z612 u80 80),Z4206,Z7263,(R Z612 u80 80)⟩,⟨Z1506,(R (R Z4952 u86 86) u87 87),Z7771,Z1506⟩,⟨(R u43 Z2244 43),(R (R Z5516 u87 87) u90 90),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u43 Z3018 43),Z6733,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3359,Z6902,(R u1 Z39 1)⟩,⟨Z1000,(R Z4468 u90 90),Z7406,Z1000⟩,⟨Z1847,(R Z5223 u87 87),Z1847,Z1847⟩,⟨(R u113 Z2511 113),Z5660,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z244,Z3649,Z7002,Z244⟩,⟨Z1173,Z4746,Z7507,Z1173⟩,⟨Z1994,(R (R Z5336 u84 84) u87 87),Z1994,Z1994⟩,⟨Z2675,Z5849,Z2675,Z2675⟩⟩,⟨⟨(R u65 Z440 65),Z3878,(R (R Z7176 u16 16) u80 80),(R u65 Z440 65)⟩,⟨Z1388,Z4868,Z7641,Z1388⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z5443 u86 86),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u64 Z2857 64),Z6344,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R u78 Z702 78),(R (R Z4264 u84 84) u90 90),(R (R Z7305 u16 16) u80 80),(R u78 Z702 78)⟩,⟨Z1585,(R Z4976 u87 87),Z7792,Z1585⟩,⟨(R u107 Z2276 107),(R Z5552 u87 87),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u64 Z3063 64),(R (R Z6766 u16 16) u80 80),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3460,(R (R Z6927 u16 16) u80 80),(R u1 Z91 1)⟩,⟨(R (R Z1089 u86 86) u87 87),Z4524,Z7426,(R (R Z1089 u86 86) u87 87)⟩,⟨Z1882,(R Z5244 u90 90),Z1882,Z1882⟩,⟨(R u49 Z2528 49),Z5718,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z320,Z3708,(R (R Z7056 u16 16) u80 80),Z320⟩,⟨Z1255,(R Z4790 u84 84),Z7533,Z1255⟩,⟨Z2048,(R Z5359 u84 84),Z2048,Z2048⟩,⟨(R u113 Z2720 113),Z6012,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z500,Z4026,Z7196,Z500⟩,⟨Z1421,Z4888,Z7669,Z1421⟩,⟨Z2202,(R Z5463 u86 86),Z2202,Z2202⟩,⟨(R Z2890 u128 128),Z6520,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4318 u86 86) u90 90),(R (R Z7326 u16 16) u80 80),(R Z747 u16 16)⟩,⟨Z1614,Z5007,Z1614,Z1614⟩,⟨(R u109 Z2316 109),(R Z5572 u87 87),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3103 u128 128),Z6789,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩⟩,⟨⟨⟨Z158,Z3519,Z6947,Z158⟩,⟨Z1107,Z4626,Z7447,Z1107⟩,⟨(R u109 Z1931 109),Z5286,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2575,Z5751,Z2575,Z2575⟩⟩,⟨⟨Z356,Z3760,Z7082,Z356⟩,⟨Z1310,(R Z4809 u86 86),Z7574,Z1310⟩,⟨Z2064,(R Z5392 u84 84),Z2064,Z2064⟩,⟨(R (R Z2785 u86 86) u126 126),Z6176,(R (R Z2785 u86 86) u126 126),(R (R Z2785 u86 86) u126 126)⟩⟩,⟨⟨(R u107 Z558 107),Z4076,Z7229,(R u107 Z558 107)⟩,⟨Z1477,Z4930,Z7708,Z1477⟩,⟨(R u107 Z2227 107),(R Z5494 u86 86),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u62 Z2965 62),Z6590,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4366 u86 86),(R (R Z7349 u16 16) u80 80),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5039,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u45 Z2334 45),(R Z5603 u90 90),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u62 Z3183 62),Z6820,(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u64 (R u62 Z3276 62) 64),Z6867,(R u65 Z25 65)⟩,⟨(R Z986 u84 84),(R Z4424 u90 90),(R (R Z7381 u16 16) u80 80),(R Z986 u84 84)⟩,⟨(R u43 Z1804 43),(R (R Z5209 u86 86) u90 90),(R u43 Z1804 43),(R u43 Z1804 43)⟩,⟨(R Z2483 u80 80),(R Z5638 u90 90),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z194,Z3591,Z6977,Z194⟩,⟨Z1158,Z4728,Z7483,Z1158⟩,⟨Z1981,(R (R Z5321 u84 84) u86 86),Z1981,Z1981⟩,⟨Z2650,Z5824,Z2650,Z2650⟩⟩,⟨⟨Z398,Z3849,Z7143,Z398⟩,⟨Z1333,(R Z4835 u90 90),Z7610,Z1333⟩,⟨Z2090,(R (R Z5427 u86 86) u87 87),Z2090,Z2090⟩,⟨(R Z2838 u87 87),Z6304,(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R Z616 u80 80),Z4224,(R (R Z7293 u16 16) u80 80),(R Z616 u80 80)⟩,⟨Z1515,(R Z4957 u86 86),Z7776,Z1515⟩,⟨(R u43 Z2248 43),(R Z5521 u87 87),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u107 Z3033 107),Z6737,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3395,Z6907,(R u65 Z62 65)⟩,⟨Z1004,Z4484,Z7412,Z1004⟩,⟨Z1856,(R Z5230 u87 87),Z1856,Z1856⟩,⟨(R u113 Z2515 113),Z5683,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u78 Z275 78),Z3656,Z7006,(R u78 Z275 78)⟩,⟨Z1205,(R Z4768 u84 84),Z7517,Z1205⟩,⟨Z2006,(R (R Z5343 u84 84) u90 90),Z2006,Z2006⟩,⟨(R Z2679 u84 84),Z5857,(R Z2679 u84 84),(R Z2679 u84 84)⟩⟩,⟨⟨Z459,Z3884,(R (R Z7180 u16 16) u80 80),Z459⟩,⟨Z1397,Z4872,Z7648,Z1397⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5448 u86 86),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2867,Z6368,Z2867,Z2867⟩⟩,⟨⟨(R u78 Z715 78),(R Z4272 u84 84),(R (R Z7311 u16 16) u80 80),(R u78 Z715 78)⟩,⟨Z1589,(R Z4983 u90 90),Z7823,Z1589⟩,⟨(R u45 Z2299 45),(R Z5558 u87 87),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u64 Z3071 64),(R (R Z6772 u16 16) u80 80),(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3465,Z6932,(R u65 Z117 65)⟩,⟨(R Z1094 u87 87),Z4536,Z7431,(R Z1094 u87 87)⟩,⟨Z1886,Z5254,Z1886,Z1886⟩,⟨(R u49 Z2532 49),Z5728,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z333,Z3715,(R (R Z7061 u16 16) u80 80),Z333⟩,⟨Z1275,(R Z4794 u84 84),Z7537,Z1275⟩,⟨Z2052,(R Z5367 u84 84),Z2052,Z2052⟩,⟨Z2734,Z6054,Z2734,Z2734⟩⟩,⟨⟨(R u43 Z519 43),Z4035,Z7205,(R u43 Z519 43)⟩,⟨Z1428,Z4893,Z7688,Z1428⟩,⟨Z2206,(R Z5476 u86 86),Z2206,Z2206⟩,⟨(R u49 Z2902 49),Z6552,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z767,(R Z4326 u86 86),(R (R Z7330 u16 16) u80 80),Z767⟩,⟨(R u96 Z1653 96),Z5022,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u109 Z2321 109),(R Z5578 u87 87),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u62 (R u45 Z3115 45) 62),Z6796,(R u62 (R u45 Z3115 45) 62),(R u62 (R u45 Z3115 45) 62)⟩⟩⟩,⟨⟨⟨Z163,Z3545,Z6959,Z163⟩,⟨Z1111,Z4640,Z7451,Z1111⟩,⟨Z1949,Z5295,Z1949,Z1949⟩,⟨(R u113 Z2602 113),Z5792,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z363,Z3764,Z7099,Z363⟩,⟨Z1314,(R Z4814 u87 87),Z7580,Z1314⟩,⟨Z2068,(R Z5404 u84 84),Z2068,Z2068⟩,⟨Z2796,(R (R Z6235 u16 16) u80 80),Z2796,Z2796⟩⟩,⟨⟨(R Z586 u16 16),Z4096,Z7238,(R Z586 u16 16)⟩,⟨Z1489,(R (R Z4937 u84 84) u86 86),Z7725,Z1489⟩,⟨(R u107 Z2232 107),(R Z5499 u86 86),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R Z2993 u126 126),Z6696,(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨Z907,(R Z4374 u87 87),(R (R Z7355 u16 16) u80 80),Z907⟩,⟨Z1754,Z5048,Z1754,Z1754⟩,⟨(R u109 Z2357 109),(R Z5617 u90 90),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3229,Z6830,Z3229,Z3229⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3318,Z6879,(R u65 Z29 65)⟩,⟨Z992,(R Z4444 u90 90),(R (R Z7393 u16 16) u80 80),Z992⟩,⟨(R u107 Z1819 107),(R Z5214 u86 86),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2490 49),(R Z5643 u90 90),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3613,Z6983,(R u65 Z225 65)⟩,⟨Z1162,(R Z4737 u87 87),Z7492,Z1162⟩,⟨Z1985,(R (R Z5326 u84 84) u86 86),Z1985,Z1985⟩,⟨Z2654,Z5832,Z2654,Z2654⟩⟩,⟨⟨(R Z403 u80 80),Z3861,Z7152,(R Z403 u80 80)⟩,⟨Z1365,Z4845,Z7621,Z1365⟩,⟨Z2094,(R (R Z5432 u86 86) u90 90),Z2094,Z2094⟩,⟨(R u64 Z2842 64),Z6312,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4240,(R (R Z7297 u16 16) u80 80),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1524,(R Z4962 u86 86),Z7782,Z1524⟩,⟨(R u43 Z2252 43),(R Z5528 u87 87),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u107 Z3042 107),Z6741,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3417,(R (R Z6918 u16 16) u80 80),(R u65 Z66 65)⟩,⟨Z1008,Z4496,Z7417,Z1008⟩,⟨Z1863,(R Z5235 u90 90),Z1863,Z1863⟩,⟨(R u113 Z2519 113),Z5694,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z286,Z3677,Z7023,Z286⟩,⟨Z1213,Z4776,Z7522,Z1213⟩,⟨Z2021,(R (R Z5347 u84 84) u90 90),Z2021,Z2021⟩,⟨(R u49 Z2688 49),Z5865,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z483,Z3984,(R (R Z7186 u16 16) u80 80),Z483⟩,⟨Z1409,Z4878,Z7653,Z1409⟩,⟨Z2176,(R Z5453 u86 86),Z2176,Z2176⟩,⟨Z2873,Z6452,Z2873,Z2873⟩⟩,⟨⟨(R (R u78 Z719 78) u80 80),(R Z4296 u84 84),(R (R Z7317 u16 16) u80 80),(R (R u78 Z719 78) u80 80)⟩,⟨(R u96 Z1599 96),(R Z4988 u90 90),Z7844,(R u96 Z1599 96)⟩,⟨(R u45 Z2308 45),(R Z5562 u87 87),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3092,(R (R Z6777 u16 16) u80 80),Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3495,Z6936,(R u65 Z127 65)⟩,⟨Z1099,Z4552,Z7436,Z1099⟩,⟨Z1890,Z5264,Z1890,Z1890⟩,⟨(R u113 Z2552 113),Z5737,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z347 u87 87),Z3721,(R (R Z7066 u16 16) u80 80),(R Z347 u87 87)⟩,⟨(R Z1301 u90 90),(R (R Z4799 u86 86) u87 87),Z7559,(R Z1301 u90 90)⟩,⟨Z2056,(R Z5382 u84 84),Z2056,Z2056⟩,⟨Z2750,Z6072,Z2750,Z2750⟩⟩,⟨⟨(R u107 Z542 107),Z4048,Z7216,(R u107 Z542 107)⟩,⟨(R Z1435 u32 32),Z4898,Z7693,(R Z1435 u32 32)⟩,⟨(R u43 Z2214 43),(R Z5483 u86 86),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u113 Z2928 113),Z6570,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z775 u80 80),(R Z4340 u86 86),(R (R Z7336 u16 16) u80 80),(R Z775 u80 80)⟩,⟨(R (R u96 (R Z1674 u80 80) 96) u128 128),Z5028,(R (R u96 (R Z1674 u80 80) 96) u128 128),(R (R u96 (R Z1674 u80 80) 96) u128 128)⟩,⟨(R u109 Z2325 109),(R Z5585 u87 87),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u109 Z3145 109),Z6802,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨Z167,Z3566,Z6963,Z167⟩,⟨Z1115,Z4664,Z7456,Z1115⟩,⟨Z1960,Z5304,Z1960,Z1960⟩,⟨(R u113 Z2612 113),Z5799,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z372,Z3793,Z7128,Z372⟩,⟨Z1318,(R Z4820 u87 87),Z7593,Z1318⟩,⟨Z2077,(R Z5411 u84 84),Z2077,Z2077⟩,⟨Z2810,(R (R Z6246 u16 16) u80 80),Z2810,Z2810⟩⟩,⟨⟨(R Z590 u16 16),Z4120,Z7244,(R Z590 u16 16)⟩,⟨Z1495,(R Z4941 u84 84),Z7738,Z1495⟩,⟨(R u107 Z2236 107),(R Z5505 u86 86),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R (R Z2997 u90 90) u126 126),Z6718,(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨(R (R Z933 u84 84) u90 90),(R Z4388 u87 87),(R (R Z7362 u16 16) u80 80),(R (R Z933 u84 84) u90 90)⟩,⟨Z1769,Z5055,Z1769,Z1769⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z5622 u90 90),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R Z3258 u128 128),Z6841,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R u64 (R u62 Z3265 62) 64),Z6849,(R u1 Z18 1)⟩,⟨Z959,(R Z4404 u87 87),(R (R Z7367 u16 16) u80 80),Z959⟩,⟨Z1778,(R Z5199 u84 84),Z1778,Z1778⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z5628 u90 90),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z185,Z3575,Z6968,Z185⟩,⟨Z1151,Z4692,Z7465,Z1151⟩,⟨Z1967,(R (R (R Z5313 u84 84) u86 86) u87 87),Z1967,Z1967⟩,⟨Z2628,Z5811,Z2628,Z2628⟩⟩,⟨⟨Z382,Z3820,Z7135,Z382⟩,⟨Z1323,(R Z4827 u90 90),Z7600,Z1323⟩,⟨Z2083,(R (R Z5419 u86 86) u87 87),Z2083,Z2083⟩,⟨Z2821,(R (R Z6260 u16 16) u80 80),Z2821,Z2821⟩⟩,⟨⟨Z605,(R Z4200 u87 87),Z7253,Z605⟩,⟨Z1500,(R Z4948 u84 84),Z7761,Z1500⟩,⟨(R u107 Z2241 107),(R (R Z5513 u87 87) u90 90),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u43 Z3007 43),Z6727,(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩⟩,⟨⟨⟨Z35,Z3328,Z6892,Z35⟩,⟨Z997,(R Z4458 u90 90),Z7402,Z997⟩,⟨Z1837,(R Z5219 u86 86),Z1837,Z1837⟩,⟨(R u113 Z2508 113),(R Z5651 u90 90),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3637,Z6997,(R u65 Z233 65)⟩,⟨Z1167,Z4743,Z7503,Z1167⟩,⟨Z1991,(R (R Z5333 u84 84) u87 87),Z1991,Z1991⟩,⟨Z2666,Z5842,Z2666,Z2666⟩⟩,⟨⟨Z429,Z3874,(R (R Z7173 u16 16) u80 80),Z429⟩,⟨Z1383,Z4855,Z7634,Z1383⟩,⟨Z2100,(R (R Z5439 u86 86) u90 90),Z2100,Z2100⟩,⟨(R u64 Z2851 64),Z6334,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4258 u84 84) u87 87),(R (R Z7302 u16 16) u80 80),(R u109 Z659 109)⟩,⟨Z1572,(R Z4971 u87 87),Z7788,Z1572⟩,⟨(R u107 Z2273 107),(R Z5539 u87 87),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u64 Z3057 64),(R (R Z6748 u16 16) u80 80),(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3436,(R (R Z6924 u16 16) u80 80),(R u65 Z71 65)⟩,⟨Z1045,Z4510,Z7423,Z1045⟩,⟨Z1876,(R Z5241 u90 90),Z1876,Z1876⟩,⟨(R u49 Z2524 49),Z5704,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z308,Z3688,(R (R Z7053 u16 16) u80 80),Z308⟩,⟨(R u96 Z1247 96),(R (R Z4784 u84 84) u86 86),Z7529,(R u96 Z1247 96)⟩,⟨Z2044,(R Z5355 u84 84),Z2044,Z2044⟩,⟨(R u113 Z2714 113),Z5992,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u78 Z492 78),Z4004,Z7192,(R u78 Z492 78)⟩,⟨Z1415,Z4884,Z7658,Z1415⟩,⟨Z2197,(R Z5459 u86 86),Z2197,Z2197⟩,⟨Z2885,Z6496,Z2885,Z2885⟩⟩,⟨⟨Z724,(R Z4312 u84 84),(R (R Z7323 u16 16) u80 80),Z724⟩,⟨(R u96 Z1608 96),Z5003,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u109 Z2313 109),(R Z5568 u87 87),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3100 u128 128),Z6783,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨Z148,Z3506,Z6942,Z148⟩,⟨Z1104,Z4612,Z7442,Z1104⟩,⟨(R u109 Z1924 109),Z5282,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2557 113),Z5746,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z352 u87 87),Z3756,Z7074,(R Z352 u87 87)⟩,⟨Z1306,(R Z4806 u86 86),Z7571,Z1306⟩,⟨Z2061,(R Z5387 u84 84),Z2061,Z2061⟩,⟨(R (R Z2782 u86 86) u126 126),Z6161,(R (R Z2782 u86 86) u126 126),(R (R Z2782 u86 86) u126 126)⟩⟩,⟨⟨(R u107 Z554 107),(R Z4066 u87 87),Z7225,(R u107 Z554 107)⟩,⟨(R (R Z1463 u84 84) u90 90),(R Z4924 u90 90),Z7702,(R (R Z1463 u84 84) u90 90)⟩,⟨(R u43 Z2224 43),(R Z5490 u86 86),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u62 Z2958 62),Z6582,(R u62 Z2958 62),(R u62 Z2958 62)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4356 u86 86),(R (R Z7343 u16 16) u80 80),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5035,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u45 Z2330 45),(R Z5597 u90 90),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u64 (R u62 Z3169 62) 64),Z6812,(R u64 (R u62 Z3169 62) 64),(R u64 (R u62 Z3169 62) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u64 Z3270 64),Z6853,(R u65 Z22 65)⟩,⟨(R (R Z983 u84 84) u87 87),(R Z4418 u87 87),(R (R Z7374 u16 16) u80 80),(R (R Z983 u84 84) u87 87)⟩,⟨Z1782,(R Z5205 u84 84),Z1782,Z1782⟩,⟨Z2435,(R Z5634 u90 90),Z2435,Z2435⟩⟩,⟨⟨(R Z191 u84 84),Z3581,Z6973,(R Z191 u84 84)⟩,⟨Z1155,Z4708,Z7477,Z1155⟩,⟨Z1975,(R (R Z5318 u84 84) u86 86),Z1975,Z1975⟩,⟨Z2647,Z5818,Z2647,Z2647⟩⟩,⟨⟨Z391,Z3830,Z7140,Z391⟩,⟨Z1327,(R Z4832 u90 90),Z7606,Z1327⟩,⟨Z2087,(R (R Z5424 u86 86) u87 87),Z2087,Z2087⟩,⟨(R Z2835 u87 87),Z6296,(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R Z613 u80 80),Z4208,Z7270,(R Z613 u80 80)⟩,⟨Z1507,(R (R Z4953 u86 86) u90 90),Z7772,Z1507⟩,⟨(R u43 Z2245 43),(R (R Z5517 u87 87) u90 90),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u43 Z3019 43),Z6734,(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3375,Z6904,(R u1 Z43 1)⟩,⟨Z1001,Z4470,Z7407,Z1001⟩,⟨Z1849,(R Z5224 u87 87),Z1849,Z1849⟩,⟨(R u113 Z2512 113),Z5662,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z247,Z3652,Z7003,Z247⟩,⟨Z1201,Z4747,Z7512,Z1201⟩,⟨Z1995,(R (R Z5337 u84 84) u87 87),Z1995,Z1995⟩,⟨(R Z2676 u84 84),Z5851,(R Z2676 u84 84),(R Z2676 u84 84)⟩⟩,⟨⟨(R u65 Z446 65),Z3880,(R (R Z7177 u16 16) u80 80),(R u65 Z446 65)⟩,⟨Z1390,Z4869,Z7643,Z1390⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z5445 u86 86),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u64 Z2858 64),Z6356,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R u78 Z703 78),(R Z4266 u84 84),(R (R Z7307 u16 16) u80 80),(R u78 Z703 78)⟩,⟨Z1586,(R Z4978 u87 87),Z7812,Z1586⟩,⟨(R u107 Z2277 107),(R Z5554 u87 87),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u64 Z3065 64),(R (R Z6767 u16 16) u80 80),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3462,(R (R Z6928 u16 16) u80 80),(R u1 Z100 1)⟩,⟨(R (R Z1090 u86 86) u87 87),Z4528,Z7428,(R (R Z1090 u86 86) u87 87)⟩,⟨Z1883,(R Z5246 u90 90),Z1883,Z1883⟩,⟨(R u49 Z2529 49),Z5720,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z328,Z3710,(R (R Z7058 u16 16) u80 80),Z328⟩,⟨Z1260,(R Z4791 u84 84),Z7534,Z1260⟩,⟨Z2049,(R Z5360 u84 84),Z2049,Z2049⟩,⟨(R u113 Z2725 113),Z6042,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u78 Z503 78),Z4028,Z7197,(R u78 Z503 78)⟩,⟨Z1422,Z4889,Z7676,Z1422⟩,⟨Z2203,(R Z5473 u86 86),Z2203,Z2203⟩,⟨(R Z2891 u128 128),Z6526,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4320 u86 86) u90 90),(R (R Z7327 u16 16) u80 80),(R Z748 u16 16)⟩,⟨Z1617,Z5008,Z1617,Z1617⟩,⟨(R u109 Z2317 109),(R Z5574 u87 87),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3104 u128 128),Z6791,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩⟩,⟨⟨⟨Z159,Z3521,Z6949,Z159⟩,⟨Z1108,Z4628,Z7448,Z1108⟩,⟨(R u109 Z1936 109),Z5289,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u49 Z2576 49),Z5789,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z357,Z3761,Z7086,Z357⟩,⟨Z1311,(R Z4810 u86 86),Z7576,Z1311⟩,⟨Z2065,(R Z5393 u84 84),Z2065,Z2065⟩,⟨(R (R Z2786 u86 86) u126 126),Z6220,(R (R Z2786 u86 86) u126 126),(R (R Z2786 u86 86) u126 126)⟩⟩,⟨⟨Z559,Z4078,Z7232,Z559⟩,⟨Z1480,Z4931,Z7709,Z1480⟩,⟨(R u107 Z2228 107),(R Z5495 u86 86),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2970,Z6592,Z2970,Z2970⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4368 u86 86),(R (R Z7351 u16 16) u80 80),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1731,Z5043,Z1731,Z1731⟩,⟨(R u62 (R u45 Z2335 45) 62),(R Z5604 u90 90),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3211,Z6821,Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u64 (R u62 Z3278 62) 64),Z6870,(R u65 Z26 65)⟩,⟨(R Z988 u87 87),(R Z4426 u90 90),(R (R Z7385 u16 16) u80 80),(R Z988 u87 87)⟩,⟨Z1807,(R Z5210 u86 86),Z1807,Z1807⟩,⟨(R (R Z2484 u80 80) u128 128),(R Z5639 u90 90),(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩⟩,⟨⟨(R u1 Z200 1),Z3593,Z6978,(R u1 Z200 1)⟩,⟨Z1159,Z4734,Z7484,Z1159⟩,⟨Z1982,(R (R Z5322 u84 84) u86 86),Z1982,Z1982⟩,⟨Z2651,Z5825,Z2651,Z2651⟩⟩,⟨⟨(R Z400 u80 80),Z3854,Z7147,(R Z400 u80 80)⟩,⟨Z1360,(R Z4837 u90 90),Z7613,Z1360⟩,⟨Z2091,(R (R Z5428 u86 86) u87 87),Z2091,Z2091⟩,⟨(R Z2839 u87 87),Z6306,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R Z617 u80 80),Z4228,(R (R Z7294 u16 16) u80 80),(R Z617 u80 80)⟩,⟨Z1516,(R Z4959 u86 86),Z7777,Z1516⟩,⟨(R u43 Z2249 43),(R Z5523 u87 87),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u107 Z3035 107),Z6738,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3399,Z6913,(R u65 Z63 65)⟩,⟨Z1005,Z4488,Z7413,Z1005⟩,⟨Z1858,(R Z5231 u87 87),Z1858,Z1858⟩,⟨(R u113 Z2516 113),Z5684,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z277,Z3671,Z7007,Z277⟩,⟨Z1207,(R Z4769 u86 86),Z7518,Z1207⟩,⟨Z2017,(R (R Z5344 u84 84) u90 90),Z2017,Z2017⟩,⟨(R Z2680 u84 84),Z5859,(R Z2680 u84 84),(R Z2680 u84 84)⟩⟩,⟨⟨Z463,Z3885,(R (R Z7181 u16 16) u80 80),Z463⟩,⟨Z1403,Z4873,Z7649,Z1403⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5449 u86 86),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2869,Z6404,Z2869,Z2869⟩⟩,⟨⟨(R u78 Z716 78),(R Z4280 u84 84),(R (R Z7312 u16 16) u80 80),(R u78 Z716 78)⟩,⟨Z1590,(R Z4985 u90 90),Z7827,Z1590⟩,⟨(R u45 Z2301 45),(R Z5559 u87 87),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3076,(R (R Z6773 u16 16) u80 80),Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3467,Z6933,(R u65 Z118 65)⟩,⟨Z1096,Z4540,Z7432,Z1096⟩,⟨Z1887,Z5257,Z1887,Z1887⟩,⟨(R u113 Z2549 113),Z5729,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z335,Z3716,(R (R Z7062 u16 16) u80 80),Z335⟩,⟨Z1278,(R Z4795 u84 84),Z7541,Z1278⟩,⟨Z2053,(R Z5368 u84 84),Z2053,Z2053⟩,⟨(R u62 Z2743 62),Z6056,(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨(R u43 Z522 43),Z4036,Z7206,(R u43 Z522 43)⟩,⟨Z1429,Z4894,Z7689,Z1429⟩,⟨(R u43 Z2210 43),(R Z5477 u86 86),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2916,Z6556,Z2916,Z2916⟩⟩,⟨⟨(R Z772 u80 80),(R Z4328 u86 86),(R (R Z7333 u16 16) u80 80),(R Z772 u80 80)⟩,⟨(R u96 Z1656 96),Z5023,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u109 Z2322 109),(R Z5580 u87 87),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u45 Z3117 45),Z6797,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩⟩,⟨⟨⟨Z164,Z3553,Z6960,Z164⟩,⟨Z1112,Z4648,Z7453,Z1112⟩,⟨Z1955,Z5299,Z1955,Z1955⟩,⟨(R u113 Z2603 113),Z5795,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z365,Z3765,Z7103,Z365⟩,⟨Z1315,(R Z4815 u87 87),Z7584,Z1315⟩,⟨Z2069,(R Z5405 u84 84),Z2069,Z2069⟩,⟨Z2797,(R (R Z6236 u16 16) u80 80),Z2797,Z2797⟩⟩,⟨⟨(R Z587 u16 16),Z4104,Z7239,(R Z587 u16 16)⟩,⟨Z1490,(R (R Z4938 u84 84) u87 87),Z7728,Z1490⟩,⟨(R u107 Z2233 107),(R Z5500 u86 86),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R (R Z2994 u90 90) u126 126),(R (R Z6715 u16 16) u80 80),(R (R Z2994 u90 90) u126 126),(R (R Z2994 u90 90) u126 126)⟩⟩,⟨⟨(R (R (R Z930 u84 84) u86 86) u90 90),(R Z4376 u87 87),(R (R Z7357 u16 16) u80 80),(R (R (R Z930 u84 84) u86 86) u90 90)⟩,⟨Z1755,Z5050,Z1755,Z1755⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z5619 u90 90),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3237,Z6837,Z3237,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3321,(R (R Z6885 u16 16) u80 80),(R u65 Z30 65)⟩,⟨Z993,(R Z4448 u90 90),Z7398,Z993⟩,⟨(R u107 Z1827 107),(R Z5215 u86 86),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2496 49),(R Z5644 u90 90),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3620,Z6988,(R u65 Z226 65)⟩,⟨Z1163,(R Z4738 u90 90),Z7493,Z1163⟩,⟨Z1986,(R (R (R Z5327 u84 84) u87 87) u90 90),Z1986,Z1986⟩,⟨Z2659,Z5834,Z2659,Z2659⟩⟩,⟨⟨(R Z404 u80 80),Z3864,Z7155,(R Z404 u80 80)⟩,⟨Z1366,Z4846,Z7623,Z1366⟩,⟨Z2095,(R (R Z5434 u86 86) u90 90),Z2095,Z2095⟩,⟨Z2843,Z6314,Z2843,Z2843⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4244,(R (R Z7298 u16 16) u80 80),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u62 Z1526 62),(R Z4963 u86 86),Z7783,(R u62 Z1526 62)⟩,⟨(R u107 Z2269 107),(R Z5529 u87 87),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u107 Z3044 107),Z6742,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3420,(R (R Z6919 u16 16) u80 80),(R u65 Z67 65)⟩,⟨Z1009,Z4498,Z7418,Z1009⟩,⟨Z1867,(R Z5236 u90 90),Z1867,Z1867⟩,⟨(R u113 Z2520 113),Z5698,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u78 Z288 78),Z3680,Z7027,(R u78 Z288 78)⟩,⟨Z1214,Z4777,Z7523,Z1214⟩,⟨Z2022,(R (R Z5348 u84 84) u90 90),Z2022,Z2022⟩,⟨(R u49 Z2694 49),Z5867,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z484 u14 14),(R Z3996 u87 87),Z7188,(R Z484 u14 14)⟩,⟨Z1410,Z4879,Z7654,Z1410⟩,⟨Z2177,(R Z5455 u86 86),Z2177,Z2177⟩,⟨Z2876,Z6456,Z2876,Z2876⟩⟩,⟨⟨(R (R u78 Z720 78) u80 80),(R Z4298 u84 84),(R (R Z7318 u16 16) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨(R u96 Z1601 96),Z4994,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u45 Z2309 45),(R Z5563 u87 87),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3093,Z6779,Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3496,Z6937,(R u65 Z128 65)⟩,⟨Z1100,Z4592,Z7438,Z1100⟩,⟨(R u45 Z1892 45),Z5267,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2553 113),Z5740,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z348,Z3733,Z7068,Z348⟩,⟨(R Z1302 u90 90),(R Z4801 u86 86),Z7567,(R Z1302 u90 90)⟩,⟨Z2057,(R Z5383 u84 84),Z2057,Z2057⟩,⟨(R u62 Z2754 62),Z6088,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R u107 Z545 107),Z4056,Z7217,(R u107 Z545 107)⟩,⟨(R u96 Z1445 96),Z4900,Z7694,(R u96 Z1445 96)⟩,⟨(R u43 Z2216 43),(R Z5484 u86 86),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u113 Z2934 113),Z6572,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z776,(R Z4344 u86 86),(R (R Z7338 u16 16) u80 80),Z776⟩,⟨(R (R u96 (R Z1675 u80 80) 96) u128 128),Z5029,(R (R u96 (R Z1675 u80 80) 96) u128 128),(R (R u96 (R Z1675 u80 80) 96) u128 128)⟩,⟨(R u109 Z2326 109),(R Z5587 u90 90),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u109 Z3147 109),Z6806,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨Z172,Z3569,Z6964,Z172⟩,⟨Z1117,Z4672,Z7457,Z1117⟩,⟨Z1962,Z5306,Z1962,Z1962⟩,⟨(R u113 Z2614 113),Z5801,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z377 u16 16),Z3794,Z7129,(R Z377 u16 16)⟩,⟨Z1319,(R Z4821 u87 87),Z7595,Z1319⟩,⟨Z2078,(R Z5412 u84 84),Z2078,Z2078⟩,⟨Z2815,(R (R Z6248 u16 16) u80 80),Z2815,Z2815⟩⟩,⟨⟨(R Z591 u16 16),(R Z4190 u84 84),Z7246,(R Z591 u16 16)⟩,⟨Z1496,(R Z4944 u84 84),Z7739,Z1496⟩,⟨(R u107 Z2237 107),(R Z5507 u86 86),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R (R Z2998 u90 90) u126 126),Z6719,(R (R Z2998 u90 90) u126 126),(R (R Z2998 u90 90) u126 126)⟩⟩,⟨⟨(R (R Z934 u86 86) u90 90),(R Z4392 u87 87),(R (R Z7363 u16 16) u80 80),(R (R Z934 u86 86) u90 90)⟩,⟨Z1772,(R (R Z5193 u84 84) u86 86),Z1772,Z1772⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z5624 u90 90),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R Z3260 u128 128),Z6843,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R u64 (R u62 Z3266 62) 64),Z6850,(R u65 Z19 65)⟩,⟨Z960,(R Z4408 u87 87),(R (R Z7368 u16 16) u80 80),Z960⟩,⟨Z1779,(R Z5201 u84 84),Z1779,Z1779⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z5629 u90 90),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨(R Z188 u84 84),Z3577,Z6969,(R Z188 u84 84)⟩,⟨Z1152,Z4696,Z7466,Z1152⟩,⟨Z1969,(R (R (R Z5314 u84 84) u86 86) u90 90),Z1969,Z1969⟩,⟨Z2636,Z5813,Z2636,Z2636⟩⟩,⟨⟨Z385,Z3821,Z7137,Z385⟩,⟨Z1324,(R Z4829 u90 90),Z7601,Z1324⟩,⟨Z2084,(R (R Z5420 u86 86) u87 87),Z2084,Z2084⟩,⟨Z2827,(R (R Z6278 u16 16) u80 80),Z2827,Z2827⟩⟩,⟨⟨Z607,(R Z4202 u90 90),Z7255,Z607⟩,⟨Z1501,(R Z4949 u84 84),Z7764,Z1501⟩,⟨Z2242,(R (R Z5514 u87 87) u90 90),Z2242,Z2242⟩,⟨(R u43 Z3009 43),Z6731,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3339,Z6897,(R u1 Z36 1)⟩,⟨Z998,(R Z4460 u90 90),Z7403,Z998⟩,⟨Z1840,(R Z5221 u86 86),Z1840,Z1840⟩,⟨(R u113 Z2509 113),Z5658,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3639,Z6999,(R u65 Z237 65)⟩,⟨Z1168,Z4744,Z7504,Z1168⟩,⟨Z1992,(R (R Z5334 u84 84) u87 87),Z1992,Z1992⟩,⟨Z2668,Z5843,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z434 65),Z3875,(R (R Z7174 u16 16) u80 80),(R u65 Z434 65)⟩,⟨Z1385,Z4856,Z7635,Z1385⟩,⟨Z2101,(R (R Z5440 u86 86) u90 90),Z2101,Z2101⟩,⟨Z2852,Z6336,Z2852,Z2852⟩⟩,⟨⟨(R u109 Z660 109),(R (R Z4260 u84 84) u87 87),(R (R Z7303 u16 16) u80 80),(R u109 Z660 109)⟩,⟨Z1583,(R Z4974 u87 87),Z7789,Z1583⟩,⟨(R u107 Z2274 107),(R Z5541 u87 87),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u64 Z3059 64),Z6758,(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩⟩,⟨⟨⟨Z88,Z3437,(R (R Z6925 u16 16) u80 80),Z88⟩,⟨Z1051,Z4512,Z7424,Z1051⟩,⟨Z1879,(R Z5242 u90 90),Z1879,Z1879⟩,⟨(R u49 Z2525 49),Z5706,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z309,Z3691,(R (R Z7054 u16 16) u80 80),Z309⟩,⟨(R (R (R Z1250 u84 84) u86 86) u87 87),(R (R Z4785 u84 84) u87 87),Z7531,(R (R (R Z1250 u84 84) u86 86) u87 87)⟩,⟨Z2046,(R Z5357 u84 84),Z2046,Z2046⟩,⟨(R u113 Z2718 113),Z5994,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u78 Z496 78),Z4008,Z7193,(R u78 Z496 78)⟩,⟨Z1416,Z4885,Z7663,Z1416⟩,⟨Z2199,(R Z5460 u86 86),Z2199,Z2199⟩,⟨(R Z2887 u128 128),Z6502,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z736,(R (R Z4314 u86 86) u87 87),(R (R Z7324 u16 16) u80 80),Z736⟩,⟨Z1610,Z5004,Z1610,Z1610⟩,⟨(R u109 Z2314 109),(R Z5569 u87 87),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3101 u128 128),Z6784,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩⟩,⟨⟨⟨Z150,Z3512,Z6943,Z150⟩,⟨Z1105,Z4620,Z7444,Z1105⟩,⟨(R u109 Z1925 109),Z5284,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2558 113),Z5747,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z353,Z3758,Z7078,Z353⟩,⟨Z1308,(R Z4807 u86 86),Z7572,Z1308⟩,⟨Z2062,(R Z5389 u84 84),Z2062,Z2062⟩,⟨(R Z2783 u86 86),(R (R Z6170 u16 16) u80 80),(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4068 u87 87),Z7227,(R u107 Z556 107)⟩,⟨Z1466,Z4928,Z7703,Z1466⟩,⟨(R u43 Z2225 43),(R Z5491 u86 86),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u62 Z2959 62),Z6584,(R u62 Z2959 62),(R u62 Z2959 62)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4358 u86 86),(R (R Z7344 u16 16) u80 80),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5036,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u45 Z2331 45),(R Z5599 u90 90),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u64 (R u62 Z3171 62) 64),Z6814,(R u64 (R u62 Z3171 62) 64),(R u64 (R u62 Z3171 62) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u64 Z3272 64),Z6854,(R u65 Z23 65)⟩,⟨(R (R Z984 u84 84) u87 87),(R Z4420 u87 87),(R (R Z7378 u16 16) u80 80),(R (R Z984 u84 84) u87 87)⟩,⟨Z1784,(R Z5207 u84 84),Z1784,Z1784⟩,⟨(R Z2457 u16 16),(R Z5635 u90 90),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R Z192 u84 84),Z3585,Z6974,(R Z192 u84 84)⟩,⟨Z1156,Z4712,Z7479,Z1156⟩,⟨Z1976,(R (R Z5319 u84 84) u86 86),Z1976,Z1976⟩,⟨Z2648,Z5819,Z2648,Z2648⟩⟩,⟨⟨Z392,Z3837,Z7141,Z392⟩,⟨Z1328,(R Z4833 u90 90),Z7607,Z1328⟩,⟨Z2088,(R (R Z5425 u86 86) u87 87),Z2088,Z2088⟩,⟨(R Z2836 u87 87),Z6300,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R Z614 u80 80),Z4212,Z7279,(R Z614 u80 80)⟩,⟨Z1513,(R Z4954 u86 86),Z7773,Z1513⟩,⟨(R u43 Z2246 43),(R (R Z5518 u87 87) u90 90),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u107 Z3028 107),Z6735,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3392,Z6905,(R u1 Z44 1)⟩,⟨Z1002,Z4472,Z7409,Z1002⟩,⟨Z1850,(R Z5227 u87 87),Z1850,Z1850⟩,⟨(R u113 Z2513 113),Z5676,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z263,Z3653,Z7004,Z263⟩,⟨Z1202,Z4748,Z7513,Z1202⟩,⟨Z1996,(R (R Z5339 u84 84) u87 87),Z1996,Z1996⟩,⟨(R Z2677 u84 84),Z5853,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R u65 Z449 65),Z3881,(R (R Z7178 u16 16) u80 80),(R u65 Z449 65)⟩,⟨Z1391,Z4870,Z7646,Z1391⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5446 u86 86),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2859,Z6364,Z2859,Z2859⟩⟩,⟨⟨(R u78 Z705 78),(R Z4268 u84 84),(R (R Z7308 u16 16) u80 80),(R u78 Z705 78)⟩,⟨Z1587,(R Z4980 u90 90),Z7813,Z1587⟩,⟨(R u107 Z2278 107),(R Z5555 u87 87),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3067,(R (R Z6769 u16 16) u80 80),Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3463,(R (R Z6929 u16 16) u80 80),(R u65 Z115 65)⟩,⟨(R (R Z1091 u86 86) u87 87),Z4532,Z7429,(R (R Z1091 u86 86) u87 87)⟩,⟨Z1884,Z5247,Z1884,Z1884⟩,⟨(R u49 Z2530 49),Z5721,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z330,Z3712,(R (R Z7059 u16 16) u80 80),Z330⟩,⟨Z1261,(R Z4792 u84 84),Z7535,Z1261⟩,⟨Z2050,(R Z5362 u84 84),Z2050,Z2050⟩,⟨(R u113 Z2726 113),Z6044,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z509 u90 90),Z4032,Z7198,(R Z509 u90 90)⟩,⟨Z1423,Z4890,Z7678,Z1423⟩,⟨Z2204,(R Z5474 u86 86),Z2204,Z2204⟩,⟨(R Z2892 u128 128),Z6528,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R Z749 u16 16),(R Z4322 u86 86),(R (R Z7328 u16 16) u80 80),(R Z749 u16 16)⟩,⟨(R Z1624 u87 87),Z5009,(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨(R u109 Z2319 109),(R Z5576 u87 87),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3105,Z6793,Z3105,Z3105⟩⟩⟩,⟨⟨⟨Z160,Z3531,Z6950,Z160⟩,⟨Z1109,Z4632,Z7449,Z1109⟩,⟨Z1939,Z5291,Z1939,Z1939⟩,⟨(R u49 Z2579 49),Z5790,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z359,Z3762,Z7087,Z359⟩,⟨Z1312,(R Z4812 u86 86),Z7578,Z1312⟩,⟨Z2066,(R Z5394 u84 84),Z2066,Z2066⟩,⟨Z2787,(R (R Z6233 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z565,Z4080,Z7234,Z565⟩,⟨Z1487,Z4933,Z7710,Z1487⟩,⟨(R u107 Z2229 107),(R Z5496 u86 86),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2975,Z6596,Z2975,Z2975⟩⟩,⟨⟨Z883,(R (R Z4370 u87 87) u90 90),(R (R Z7353 u16 16) u80 80),Z883⟩,⟨Z1742,Z5044,Z1742,Z1742⟩,⟨(R u62 (R u45 Z2337 45) 62),(R Z5605 u90 90),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨(R u64 Z3216 64),Z6824,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u64 Z3281 64),Z6872,(R u65 Z27 65)⟩,⟨Z990,(R Z4436 u90 90),(R (R Z7388 u16 16) u80 80),Z990⟩,⟨(R u107 Z1815 107),(R Z5211 u86 86),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R (R Z2485 u80 80) u128 128),(R Z5640 u90 90),(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨(R u1 Z206 1),Z3594,Z6980,(R u1 Z206 1)⟩,⟨Z1160,(R Z4735 u84 84),Z7489,Z1160⟩,⟨Z1983,(R (R Z5323 u84 84) u86 86),Z1983,Z1983⟩,⟨Z2652,Z5827,Z2652,Z2652⟩⟩,⟨⟨(R Z401 u80 80),Z3858,Z7149,(R Z401 u80 80)⟩,⟨Z1361,Z4843,Z7614,Z1361⟩,⟨Z2092,(R (R Z5430 u86 86) u87 87),Z2092,Z2092⟩,⟨Z2840,Z6308,Z2840,Z2840⟩⟩,⟨⟨Z618,Z4232,(R (R Z7295 u16 16) u80 80),Z618⟩,⟨Z1517,(R Z4960 u86 86),Z7778,Z1517⟩,⟨(R u43 Z2250 43),(R Z5525 u87 87),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u107 Z3037 107),Z6739,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3401,Z6915,(R u65 Z64 65)⟩,⟨Z1006,Z4492,Z7414,Z1006⟩,⟨Z1859,(R Z5232 u87 87),Z1859,Z1859⟩,⟨(R u113 Z2517 113),Z5686,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u78 Z282 78),Z3672,Z7012,(R u78 Z282 78)⟩,⟨Z1208,(R Z4771 u90 90),Z7519,Z1208⟩,⟨Z2018,(R (R Z5345 u84 84) u90 90),Z2018,Z2018⟩,⟨Z2681,Z5861,Z2681,Z2681⟩⟩,⟨⟨Z475,Z3886,(R (R Z7183 u16 16) u80 80),Z475⟩,⟨Z1407,Z4875,Z7650,Z1407⟩,⟨Z2155,(R Z5450 u86 86),Z2155,Z2155⟩,⟨Z2870,Z6416,Z2870,Z2870⟩⟩,⟨⟨(R u78 Z717 78),(R Z4288 u84 84),(R (R Z7315 u16 16) u80 80),(R u78 Z717 78)⟩,⟨Z1591,(R Z4986 u90 90),Z7828,Z1591⟩,⟨(R u45 Z2305 45),(R Z5560 u87 87),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3080,(R (R Z6774 u16 16) u80 80),Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3489,Z6934,(R u65 Z125 65)⟩,⟨Z1097,Z4542,Z7434,Z1097⟩,⟨Z1888,Z5259,Z1888,Z1888⟩,⟨(R u113 Z2550 113),Z5731,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z341,Z3718,(R (R Z7064 u16 16) u80 80),Z341⟩,⟨Z1279,(R Z4796 u84 84),Z7543,Z1279⟩,⟨Z2054,(R Z5369 u84 84),Z2054,Z2054⟩,⟨(R u62 Z2748 62),Z6068,(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨(R u43 Z531 43),Z4038,Z7210,(R u43 Z531 43)⟩,⟨Z1433,Z4895,Z7691,Z1433⟩,⟨(R u43 Z2211 43),(R Z5478 u86 86),(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨(R u113 Z2921 113),Z6562,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z773 u80 80),(R Z4334 u86 86),(R (R Z7334 u16 16) u80 80),(R Z773 u80 80)⟩,⟨(R u96 Z1662 96),Z5025,(R u96 Z1662 96),(R u96 Z1662 96)⟩,⟨(R u109 Z2323 109),(R Z5581 u87 87),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u45 Z3121 45),Z6798,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨Z165,Z3557,Z6961,Z165⟩,⟨Z1113,Z4652,Z7454,Z1113⟩,⟨Z1956,Z5300,Z1956,Z1956⟩,⟨(R u113 Z2604 113),Z5797,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z366,Z3769,Z7109,Z366⟩,⟨Z1316,(R Z4817 u87 87),Z7586,Z1316⟩,⟨Z2072,(R Z5408 u84 84),Z2072,Z2072⟩,⟨Z2807,(R (R Z6242 u16 16) u80 80),Z2807,Z2807⟩⟩,⟨⟨(R Z588 u16 16),Z4108,Z7240,(R Z588 u16 16)⟩,⟨Z1493,(R (R Z4939 u84 84) u90 90),Z7736,Z1493⟩,⟨(R u107 Z2234 107),(R Z5502 u86 86),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R (R Z2995 u90 90) u126 126),Z6716,(R (R Z2995 u90 90) u126 126),(R (R Z2995 u90 90) u126 126)⟩⟩,⟨⟨(R (R (R Z931 u84 84) u86 86) u90 90),(R Z4378 u87 87),(R (R Z7358 u16 16) u80 80),(R (R (R Z931 u84 84) u86 86) u90 90)⟩,⟨Z1756,Z5051,Z1756,Z1756⟩,⟨(R u109 Z2360 109),(R Z5620 u90 90),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3248,Z6839,Z3248,Z3248⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3322,Z6886,(R u65 Z31 65)⟩,⟨Z994,(R Z4450 u90 90),Z7399,Z994⟩,⟨(R u107 Z1828 107),(R Z5216 u86 86),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2505 49),(R Z5646 u90 90),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3632,Z6990,(R u65 Z227 65)⟩,⟨Z1164,Z4739,Z7499,Z1164⟩,⟨Z1988,(R (R Z5328 u84 84) u87 87),Z1988,Z1988⟩,⟨Z2660,Z5836,Z2660,Z2660⟩⟩,⟨⟨(R Z405 u80 80),Z3866,Z7158,(R Z405 u80 80)⟩,⟨Z1371,Z4850,Z7627,Z1371⟩,⟨Z2096,(R (R Z5435 u86 86) u90 90),Z2096,Z2096⟩,⟨(R u64 Z2845 64),Z6316,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4252,(R (R Z7299 u16 16) u80 80),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u62 Z1528 62),(R Z4965 u86 86),Z7784,(R u62 Z1528 62)⟩,⟨(R u107 Z2270 107),(R Z5531 u87 87),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u107 Z3045 107),Z6743,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3432,(R (R Z6920 u16 16) u80 80),(R u65 Z68 65)⟩,⟨Z1010,Z4500,Z7419,Z1010⟩,⟨Z1869,(R Z5238 u90 90),Z1869,Z1869⟩,⟨(R u113 Z2521 113),Z5699,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u78 Z291 78),Z3682,Z7031,(R u78 Z291 78)⟩,⟨Z1217,Z4778,Z7525,Z1217⟩,⟨Z2032,(R (R Z5349 u84 84) u90 90),Z2032,Z2032⟩,⟨(R u113 Z2708 113),Z5870,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z485 u14 14),(R Z3998 u90 90),Z7189,(R Z485 u14 14)⟩,⟨Z1411,Z4880,Z7655,Z1411⟩,⟨Z2178,(R Z5456 u86 86),Z2178,Z2178⟩,⟨Z2878,Z6458,Z2878,Z2878⟩⟩,⟨⟨(R (R u78 Z721 78) u80 80),(R Z4300 u84 84),(R (R Z7320 u16 16) u80 80),(R (R u78 Z721 78) u80 80)⟩,⟨(R u96 Z1602 96),Z4997,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u45 Z2310 45),(R Z5565 u87 87),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3094,Z6780,Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3498,Z6938,(R u65 Z130 65)⟩,⟨Z1101,Z4596,Z7439,Z1101⟩,⟨(R u45 Z1904 45),Z5278,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u113 Z2554 113),Z5742,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z349 u87 87),Z3735,Z7069,(R Z349 u87 87)⟩,⟨(R Z1303 u90 90),(R Z4802 u86 86),Z7568,(R Z1303 u90 90)⟩,⟨Z2058,(R Z5384 u84 84),Z2058,Z2058⟩,⟨Z2763,(R (R Z6108 u16 16) u80 80),Z2763,Z2763⟩⟩,⟨⟨(R u107 Z547 107),(R Z4060 u84 84),Z7218,(R u107 Z547 107)⟩,⟨(R u96 Z1446 96),Z4902,Z7695,(R u96 Z1446 96)⟩,⟨(R u43 Z2218 43),(R Z5485 u86 86),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u113 Z2937 113),Z6574,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4350 u86 86),(R (R Z7339 u16 16) u80 80),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R u96 (R Z1676 u80 80) 96) u128 128),Z5030,(R (R u96 (R Z1676 u80 80) 96) u128 128),(R (R u96 (R Z1676 u80 80) 96) u128 128)⟩,⟨(R u109 Z2327 109),(R Z5593 u90 90),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u109 Z3150 109),Z6808,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨Z174,Z3570,Z6965,Z174⟩,⟨Z1119,Z4676,Z7458,Z1119⟩,⟨Z1964,Z5307,Z1964,Z1964⟩,⟨(R u113 Z2616 113),Z5803,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z378 u16 16),Z3799,Z7130,(R Z378 u16 16)⟩,⟨Z1320,(R Z4822 u87 87),Z7597,Z1320⟩,⟨Z2079,(R Z5414 u84 84),Z2079,Z2079⟩,⟨Z2816,(R (R Z6250 u16 16) u80 80),Z2816,Z2816⟩⟩,⟨⟨Z593,(R Z4192 u84 84),Z7248,Z593⟩,⟨Z1497,(R Z4945 u84 84),Z7744,Z1497⟩,⟨(R u107 Z2238 107),(R (R Z5509 u87 87) u90 90),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2999,Z6722,Z2999,Z2999⟩⟩,⟨⟨Z936,(R Z4394 u87 87),(R (R Z7364 u16 16) u80 80),Z936⟩,⟨Z1774,(R (R Z5194 u84 84) u87 87),Z1774,Z1774⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z5625 u90 90),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R Z3261 u128 128),Z6844,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R u64 (R u62 Z3267 62) 64),Z6851,(R u65 Z20 65)⟩,⟨Z962,(R Z4410 u87 87),(R (R Z7372 u16 16) u80 80),Z962⟩,⟨Z1780,(R Z5202 u84 84),Z1780,Z1780⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z5631 u90 90),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z189,Z3578,Z6971,Z189⟩,⟨Z1153,Z4698,Z7469,Z1153⟩,⟨Z1972,(R (R Z5315 u84 84) u86 86),Z1972,Z1972⟩,⟨Z2645,Z5815,Z2645,Z2645⟩⟩,⟨⟨Z386,Z3823,Z7138,Z386⟩,⟨Z1325,(R Z4830 u90 90),Z7602,Z1325⟩,⟨Z2085,(R (R Z5422 u86 86) u87 87),Z2085,Z2085⟩,⟨Z2830,(R (R Z6280 u16 16) u80 80),Z2830,Z2830⟩⟩,⟨⟨Z611,(R Z4204 u90 90),Z7257,Z611⟩,⟨Z1503,(R Z4951 u84 84),Z7769,Z1503⟩,⟨(R u43 Z2243 43),(R (R Z5515 u87 87) u90 90),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u43 Z3015 43),(R (R Z6732 u16 16) u80 80),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3357,Z6899,(R u1 Z38 1)⟩,⟨Z999,(R Z4466 u90 90),Z7405,Z999⟩,⟨Z1841,(R (R Z5222 u87 87) u90 90),Z1841,Z1841⟩,⟨(R u113 Z2510 113),Z5659,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3641,Z7001,(R u65 Z239 65)⟩,⟨Z1172,Z4745,Z7506,Z1172⟩,⟨Z1993,(R (R Z5335 u84 84) u87 87),Z1993,Z1993⟩,⟨Z2671,Z5847,Z2671,Z2671⟩⟩,⟨⟨(R u65 Z437 65),Z3876,(R (R Z7175 u16 16) u80 80),(R u65 Z437 65)⟩,⟨Z1387,Z4858,Z7639,Z1387⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z5442 u86 86) u90 90),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u64 Z2854 64),Z6342,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R u109 Z664 109),(R (R Z4262 u84 84) u90 90),(R (R Z7304 u16 16) u80 80),(R u109 Z664 109)⟩,⟨Z1584,(R Z4975 u87 87),Z7791,Z1584⟩,⟨(R u107 Z2275 107),(R Z5551 u87 87),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3061,(R (R Z6764 u16 16) u80 80),Z3061,Z3061⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3439,(R (R Z6926 u16 16) u80 80),(R u1 Z89 1)⟩,⟨Z1068,Z4520,Z7425,Z1068⟩,⟨Z1880,(R Z5243 u90 90),Z1880,Z1880⟩,⟨(R u49 Z2526 49),Z5717,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z310,Z3707,(R (R Z7055 u16 16) u80 80),Z310⟩,⟨Z1254,(R Z4788 u84 84),Z7532,Z1254⟩,⟨Z2047,(R Z5358 u84 84),Z2047,Z2047⟩,⟨(R u113 Z2719 113),Z5996,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u78 Z498 78),Z4016,Z7194,(R u78 Z498 78)⟩,⟨Z1417,Z4886,Z7665,Z1417⟩,⟨Z2201,(R Z5461 u86 86),Z2201,Z2201⟩,⟨(R Z2888 u128 128),Z6504,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4316 u86 86) u87 87),(R (R Z7325 u16 16) u80 80),(R Z746 u16 16)⟩,⟨Z1611,Z5006,Z1611,Z1611⟩,⟨(R u109 Z2315 109),(R Z5571 u87 87),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3102,Z6788,Z3102,Z3102⟩⟩⟩,⟨⟨⟨Z156,Z3517,Z6944,Z156⟩,⟨Z1106,Z4624,Z7445,Z1106⟩,⟨(R u109 Z1930 109),Z5285,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2574,Z5749,Z2574,Z2574⟩⟩,⟨⟨Z354,Z3759,Z7080,Z354⟩,⟨Z1309,(R Z4808 u86 86),Z7573,Z1309⟩,⟨Z2063,(R Z5391 u84 84),Z2063,Z2063⟩,⟨(R (R Z2784 u86 86) u126 126),Z6174,(R (R Z2784 u86 86) u126 126),(R (R Z2784 u86 86) u126 126)⟩⟩,⟨⟨(R u107 Z557 107),(R Z4072 u90 90),Z7228,(R u107 Z557 107)⟩,⟨Z1471,Z4929,Z7706,Z1471⟩,⟨(R u107 Z2226 107),(R Z5493 u86 86),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2962,Z6588,Z2962,Z2962⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4360 u86 86),(R (R Z7345 u16 16) u80 80),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5038,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R Z5601 u90 90),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨(R u64 (R u62 Z3173 62) 64),Z6819,(R u64 (R u62 Z3173 62) 64),(R u64 (R u62 Z3173 62) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u64 (R u62 Z3275 62) 64),Z6863,(R u65 Z24 65)⟩,⟨(R (R Z985 u84 84) u87 87),(R Z4422 u90 90),(R (R Z7379 u16 16) u80 80),(R (R Z985 u84 84) u87 87)⟩,⟨(R u43 Z1789 43),(R (R Z5208 u86 86) u87 87),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R Z2482 u128 128),(R Z5637 u90 90),(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨(R Z193 u84 84),Z3589,Z6975,(R Z193 u84 84)⟩,⟨Z1157,Z4720,Z7481,Z1157⟩,⟨Z1979,(R (R Z5320 u84 84) u86 86),Z1979,Z1979⟩,⟨Z2649,Z5823,Z2649,Z2649⟩⟩,⟨⟨Z395,Z3847,Z7142,Z395⟩,⟨Z1330,(R Z4834 u90 90),Z7608,Z1330⟩,⟨Z2089,(R (R Z5426 u86 86) u87 87),Z2089,Z2089⟩,⟨(R Z2837 u87 87),Z6302,(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨Z615,Z4220,Z7288,Z615⟩,⟨Z1514,(R Z4955 u86 86),Z7774,Z1514⟩,⟨(R u43 Z2247 43),(R (R Z5520 u87 87) u90 90),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u107 Z3031 107),Z6736,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3394,Z6906,(R u1 Z45 1)⟩,⟨Z1003,Z4480,Z7411,Z1003⟩,⟨Z1853,(R Z5229 u87 87),Z1853,Z1853⟩,⟨(R u113 Z2514 113),Z5681,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z272 u14 14),Z3654,Z7005,(R Z272 u14 14)⟩,⟨Z1204,Z4750,Z7514,Z1204⟩,⟨Z2000,(R (R Z5341 u84 84) u90 90),Z2000,Z2000⟩,⟨(R Z2678 u84 84),Z5854,(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨Z455,Z3883,(R (R Z7179 u16 16) u80 80),Z455⟩,⟨Z1394,Z4871,Z7647,Z1394⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5447 u86 86),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u64 Z2860 64),Z6366,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨(R u78 Z714 78),(R Z4270 u84 84),(R (R Z7310 u16 16) u80 80),(R u78 Z714 78)⟩,⟨Z1588,(R Z4982 u90 90),Z7819,Z1588⟩,⟨(R u45 Z2297 45),(R Z5556 u87 87),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u64 Z3070 64),(R (R Z6770 u16 16) u80 80),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3464,(R (R Z6930 u16 16) u80 80),(R u65 Z116 65)⟩,⟨(R Z1093 u86 86),Z4534,Z7430,(R Z1093 u86 86)⟩,⟨Z1885,Z5253,Z1885,Z1885⟩,⟨(R u49 Z2531 49),Z5726,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z331,Z3713,(R (R Z7060 u16 16) u80 80),Z331⟩,⟨Z1270,(R Z4793 u84 84),Z7536,Z1270⟩,⟨Z2051,(R Z5364 u84 84),Z2051,Z2051⟩,⟨Z2731,Z6052,Z2731,Z2731⟩⟩,⟨⟨Z512,Z4033,Z7200,Z512⟩,⟨Z1427,Z4891,Z7683,Z1427⟩,⟨Z2205,(R Z5475 u86 86),Z2205,Z2205⟩,⟨Z2893,Z6540,Z2893,Z2893⟩⟩,⟨⟨Z750,(R Z4324 u86 86),(R (R Z7329 u16 16) u80 80),Z750⟩,⟨(R u96 Z1652 96),Z5011,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u109 Z2320 109),(R Z5577 u87 87),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u62 (R u45 Z3108 45) 62),Z6794,(R u62 (R u45 Z3108 45) 62),(R u62 (R u45 Z3108 45) 62)⟩⟩⟩,⟨⟨⟨Z161,Z3540,Z6954,Z161⟩,⟨Z1110,Z4636,Z7450,Z1110⟩,⟨Z1943,Z5292,Z1943,Z1943⟩,⟨(R u49 Z2588 49),Z5791,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z360,Z3763,Z7098,Z360⟩,⟨Z1313,(R (R Z4813 u87 87) u90 90),Z7579,Z1313⟩,⟨Z2067,(R Z5396 u84 84),Z2067,Z2067⟩,⟨Z2795,(R (R Z6234 u16 16) u80 80),Z2795,Z2795⟩⟩,⟨⟨Z579,Z4088,Z7236,Z579⟩,⟨Z1488,Z4934,Z7719,Z1488⟩,⟨(R u107 Z2230 107),(R Z5498 u86 86),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2986,Z6616,Z2986,Z2986⟩⟩,⟨⟨Z894,(R (R Z4372 u87 87) u90 90),(R (R Z7354 u16 16) u80 80),Z894⟩,⟨Z1745,Z5047,Z1745,Z1745⟩,⟨(R u109 Z2356 109),(R Z5607 u90 90),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u64 Z3220 64),Z6825,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3317,Z6876,(R u65 Z28 65)⟩,⟨Z991,(R Z4440 u90 90),(R (R Z7390 u16 16) u80 80),Z991⟩,⟨(R u107 Z1818 107),(R Z5213 u86 86),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R (R Z2486 u80 80) u128 128),(R Z5642 u90 90),(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩⟩,⟨⟨(R u65 Z221 65),Z3595,Z6982,(R u65 Z221 65)⟩,⟨Z1161,(R Z4736 u86 86),Z7490,Z1161⟩,⟨Z1984,(R (R Z5324 u84 84) u86 86),Z1984,Z1984⟩,⟨Z2653,Z5828,Z2653,Z2653⟩⟩,⟨⟨Z402,Z3859,Z7150,Z402⟩,⟨Z1362,Z4844,Z7619,Z1362⟩,⟨Z2093,(R (R Z5431 u86 86) u90 90),Z2093,Z2093⟩,⟨Z2841,Z6310,Z2841,Z2841⟩⟩,⟨⟨(R u45 Z634 45),Z4236,(R (R Z7296 u16 16) u80 80),(R u45 Z634 45)⟩,⟨Z1519,(R Z4961 u86 86),Z7779,Z1519⟩,⟨(R u43 Z2251 43),(R Z5527 u87 87),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u107 Z3041 107),Z6740,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3412,(R (R Z6917 u16 16) u80 80),(R u65 Z65 65)⟩,⟨Z1007,Z4494,Z7415,Z1007⟩,⟨Z1862,(R Z5234 u87 87),Z1862,Z1862⟩,⟨(R u113 Z2518 113),Z5689,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u78 Z284 78),Z3675,Z7018,(R u78 Z284 78)⟩,⟨Z1211,Z4775,Z7520,Z1211⟩,⟨Z2020,(R (R Z5346 u84 84) u90 90),Z2020,Z2020⟩,⟨(R u49 Z2682 49),Z5863,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z480 u14 14),Z3976,(R (R Z7184 u16 16) u80 80),(R Z480 u14 14)⟩,⟨Z1408,Z4876,Z7652,Z1408⟩,⟨Z2175,(R Z5451 u86 86),Z2175,Z2175⟩,⟨Z2872,Z6436,Z2872,Z2872⟩⟩,⟨⟨(R (R u78 Z718 78) u80 80),(R Z4294 u84 84),(R (R Z7316 u16 16) u80 80),(R (R u78 Z718 78) u80 80)⟩,⟨Z1592,(R Z4987 u90 90),Z7838,Z1592⟩,⟨(R u45 Z2306 45),(R Z5561 u87 87),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3087,(R (R Z6775 u16 16) u80 80),Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3493,Z6935,(R u65 Z126 65)⟩,⟨Z1098,Z4544,Z7435,Z1098⟩,⟨Z1889,Z5263,Z1889,Z1889⟩,⟨(R u113 Z2551 113),Z5734,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z344,Z3719,(R (R Z7065 u16 16) u80 80),Z344⟩,⟨Z1293,(R Z4798 u84 84),Z7544,Z1293⟩,⟨Z2055,(R Z5372 u84 84),Z2055,Z2055⟩,⟨(R u62 Z2749 62),Z6070,(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨(R u43 Z532 43),Z4040,Z7215,(R u43 Z532 43)⟩,⟨(R Z1434 u32 32),Z4897,Z7692,(R Z1434 u32 32)⟩,⟨(R u43 Z2212 43),(R Z5480 u86 86),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u113 Z2924 113),Z6564,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z774 u80 80),(R Z4336 u86 86),(R (R Z7335 u16 16) u80 80),(R Z774 u80 80)⟩,⟨(R (R u96 Z1673 96) u128 128),Z5026,(R (R u96 Z1673 96) u128 128),(R (R u96 Z1673 96) u128 128)⟩,⟨(R u109 Z2324 109),(R Z5583 u87 87),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u109 Z3143 109),Z6801,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨Z166,Z3564,Z6962,Z166⟩,⟨Z1114,Z4656,Z7455,Z1114⟩,⟨Z1959,Z5303,Z1959,Z1959⟩,⟨(R u113 Z2605 113),Z5798,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z369,Z3773,Z7116,Z369⟩,⟨Z1317,(R Z4818 u87 87),Z7588,Z1317⟩,⟨Z2076,(R Z5409 u84 84),Z2076,Z2076⟩,⟨Z2809,(R (R Z6244 u16 16) u80 80),Z2809,Z2809⟩⟩,⟨⟨Z589,Z4112,Z7242,Z589⟩,⟨Z1494,(R Z4940 u84 84),Z7737,Z1494⟩,⟨(R u107 Z2235 107),(R Z5503 u86 86),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R Z2996 u90 90),Z6717,(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨(R (R Z932 u84 84) u86 86),(R Z4380 u87 87),(R (R Z7360 u16 16) u80 80),(R (R Z932 u84 84) u86 86)⟩,⟨Z1768,Z5053,Z1768,Z1768⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z5621 u90 90),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3252,Z6840,Z3252,Z3252⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3324,Z6888,(R u65 Z32 65)⟩,⟨Z995,(R Z4452 u90 90),Z7400,Z995⟩,⟨(R u107 Z1830 107),(R Z5217 u86 86),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2506 113),(R Z5647 u90 90),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3633,Z6992,(R u65 Z231 65)⟩,⟨Z1165,Z4740,Z7501,Z1165⟩,⟨Z1989,(R (R Z5329 u84 84) u87 87),Z1989,Z1989⟩,⟨Z2662,Z5839,Z2662,Z2662⟩⟩,⟨⟨Z406,Z3868,Z7164,Z406⟩,⟨Z1381,Z4851,Z7628,Z1381⟩,⟨Z2097,(R (R Z5436 u86 86) u90 90),Z2097,Z2097⟩,⟨(R u64 Z2848 64),Z6320,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R Z4254 u84 84) u86 86),(R (R Z7300 u16 16) u80 80),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u62 Z1537 62),(R (R Z4966 u87 87) u90 90),Z7785,(R u62 Z1537 62)⟩,⟨(R u107 Z2271 107),(R Z5537 u87 87),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3047,Z6745,Z3047,Z3047⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3433,(R (R Z6921 u16 16) u80 80),(R u65 Z69 65)⟩,⟨Z1042,Z4502,Z7420,Z1042⟩,⟨Z1873,(R Z5239 u90 90),Z1873,Z1873⟩,⟨Z2522,Z5701,Z2522,Z2522⟩⟩,⟨⟨(R Z296 u86 86),Z3683,Z7032,(R Z296 u86 86)⟩,⟨(R Z1223 u32 32),Z4780,Z7526,(R Z1223 u32 32)⟩,⟨Z2041,(R (R Z5351 u84 84) u90 90),Z2041,Z2041⟩,⟨(R u113 Z2712 113),Z5970,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u78 Z486 78),(R Z4000 u90 90),Z7190,(R u78 Z486 78)⟩,⟨Z1412,Z4882,Z7656,Z1412⟩,⟨Z2179,(R Z5457 u86 86),Z2179,Z2179⟩,⟨Z2879,Z6460,Z2879,Z2879⟩⟩,⟨⟨(R u78 Z722 78),(R Z4302 u84 84),(R (R Z7321 u16 16) u80 80),(R u78 Z722 78)⟩,⟨(R u96 Z1604 96),Z4998,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u45 Z2311 45),(R Z5566 u87 87),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3098,Z6781,Z3098,Z3098⟩⟩⟩,⟨⟨⟨Z139,Z3500,Z6940,Z139⟩,⟨Z1102,Z4604,Z7440,Z1102⟩,⟨(R u45 Z1905 45),Z5279,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u113 Z2555 113),Z5743,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z350 u87 87),Z3737,Z7070,(R Z350 u87 87)⟩,⟨(R Z1304 u90 90),(R Z4804 u86 86),Z7569,(R Z1304 u90 90)⟩,⟨Z2059,(R Z5385 u84 84),Z2059,Z2059⟩,⟨Z2772,Z6134,Z2772,Z2772⟩⟩,⟨⟨(R u107 Z548 107),(R Z4062 u86 86),Z7219,(R u107 Z548 107)⟩,⟨Z1449,(R Z4921 u84 84),Z7697,Z1449⟩,⟨(R u43 Z2222 43),(R Z5487 u86 86),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2942,Z6576,Z2942,Z2942⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4352 u86 86),(R (R Z7340 u16 16) u80 80),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R u96 (R Z1677 u80 80) 96) u128 128),Z5032,(R (R u96 (R Z1677 u80 80) 96) u128 128),(R (R u96 (R Z1677 u80 80) 96) u128 128)⟩,⟨(R u109 Z2328 109),(R Z5594 u90 90),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u109 Z3151 109),Z6809,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨Z176,Z3572,Z6966,Z176⟩,⟨Z1149,Z4680,Z7459,Z1149⟩,⟨Z1965,Z5309,Z1965,Z1965⟩,⟨(R u113 Z2617 113),Z5804,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z379 u16 16),Z3800,Z7131,(R Z379 u16 16)⟩,⟨Z1321,(R Z4823 u87 87),Z7598,Z1321⟩,⟨Z2081,(R Z5416 u84 84),Z2081,Z2081⟩,⟨Z2818,(R (R Z6254 u16 16) u80 80),Z2818,Z2818⟩⟩,⟨⟨Z594,(R Z4194 u86 86),Z7249,Z594⟩,⟨Z1498,(R Z4946 u84 84),Z7745,Z1498⟩,⟨(R u107 Z2239 107),(R (R Z5510 u87 87) u90 90),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u43 Z3002 43),Z6725,(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨Z941,(R Z4396 u87 87),(R (R Z7365 u16 16) u80 80),Z941⟩,⟨Z1775,(R (R Z5195 u84 84) u90 90),Z1775,Z1775⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z5626 u90 90),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R Z3262 u128 128),Z6845,(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36695 ok36695)
