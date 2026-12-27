import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1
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
private def s38358 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16577847487) (lf 1071946878650122276) (lf 57349)) (node (lf 8633913991695749628042) (lf 102266125443130) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 125907840344261) (lf 7600959365160463040542) (lf 125907840344261) (lf 125907840344261)) (node (lf 6778560549) (lf 950360685572194312) (lf 6778560549) (lf 6778560549))) (node (node (lf 109960357789828) (lf 3457321) (lf 792727001495896106) (lf 109960357789828)) (node (lf 62126769446959) (lf 918844288233209928) (lf 62126769446959) (lf 62126769446959)) (node (lf 15906480331) (lf 1135017065582231592) (lf 15906480331) (lf 15906480331)) (node (lf 16846250155) (lf 8559928836122088685576) (lf 16846250155) (lf 16846250155))) (node (node (lf 10182981044251920580612) (lf 3473751) (lf 882803388063383602) (lf 10182981044251920580612)) (node (lf 105015642841239) (lf 116559775957016) (lf 105015642841239) (lf 105015642841239)) (node (lf 1080987069898653896) (lf 8264961095818015064110) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 70926084202545) (lf 1044909887320457224) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 352291) (lf 107212987154456) (lf 1044939575745380414) (lf 352291)) (node (lf 34638576148511) (lf 1135030259721961496) (lf 34638576148511) (lf 34638576148511)) (node (lf 2056395) (lf 9150485886046581620800) (lf 2056395) (lf 2056395)) (node (lf 7986798647) (lf 8560172033800502018062) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 1597575) (lf 14167680481138104336448) (lf 1098968477622763556) (lf 1597575)) (node (lf 61026184060971) (lf 864786796906020910) (lf 61026184060971) (lf 61026184060971)) (node (lf 44535120437257) (lf 9298113863140357341214) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047274535) (lf 1044951123033391140) (lf 7047274535) (lf 7047274535))) (node (node (lf 13624500363) (lf 3408183) (lf 855777396279197738) (lf 13624500363)) (node (lf 131954281685164) (lf 1117005970372755534) (lf 131954281685164) (lf 131954281685164)) (node (lf 131405666967755) (lf 927837192293302318) (lf 131405666967755) (lf 131405666967755)) (node (lf 130307900154029) (lf 8781388844198808289288) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 12282224791) (lf 3342691) (lf 1071957873766400056) (lf 12282224791)) (node (lf 66524279136281) (lf 864791188308672536) (lf 66524279136281) (lf 66524279136281)) (node (lf 8117540287063797563540) (lf 8855364992568851546158) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 132507192107241) (lf 8707800026287440527368) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 88859811120685952419553314) (lf 123156241842200) (lf 1098992666878574672) (lf 88859811120685952419553314)) (node (lf 105015911309471) (lf 1134993975837786142) (lf 105015911309471) (lf 105015911309471)) (node (lf 1810645) (lf 9298113881832055013440) (lf 1810645) (lf 1810645)) (node (lf 113643749955258445950943288) (lf 7674638249566820237332) (lf 113643749955258445950943288) (lf 113643749955258445950943288)))) (node (node (node (lf 13221568645) (lf 3408145) (lf 8560090982201348735014) (lf 13221568645)) (node (lf 91277957943850287122169870) (lf 927848737836482614) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 114912455598217) (lf 918829986595848232) (lf 114912455598217) (lf 114912455598217)) (node (lf 66527500509225) (lf 1062965521945559082) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 113811198697611) (lf 3408193) (lf 8707691961886615994416) (lf 113811198697611)) (node (lf 16443187379) (lf 783713199668314136) (lf 16443187379) (lf 16443187379)) (node (lf 5436465229) (lf 1080966176693944378) (lf 5436465229) (lf 5436465229)) (node (lf 9298240007367613317292) (lf 765686707470549000) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1269899) (lf 3342703) (lf 882809985133166652) (lf 1269899)) (node (lf 34638710399019) (lf 1135009369000722456) (lf 34638710399019) (lf 34638710399019)) (node (lf 1630359) (lf 7822284278442500816950) (lf 1630359) (lf 1630359)) (node (lf 1990771) (lf 6272640660667535507470) (lf 1990771) (lf 1990771))) (node (node (lf 31339370061863) (lf 900827138461597726) (lf 31339370061863) (lf 31339370061863)) (node (lf 4362592313) (lf 7379481342685233922078) (lf 4362592313) (lf 4362592313)) (node (lf 876645) (lf 8855446071655795523656) (lf 876645) (lf 876645)) (node (lf 1121531562716496056) (lf 7010510435711887654948) (lf 1121531562716496056) (lf 1121531562716496056)))) (node (node (node (lf 13355786375) (lf 3408159) (lf 8560145025396877279270) (lf 13355786375)) (node (lf 131404458746027) (lf 900827140743299136) (lf 131404458746027) (lf 131404458746027)) (node (lf 5167996939) (lf 900822184887795752) (lf 5167996939) (lf 5167996939)) (node (lf 1080992019110461640) (lf 8590614588) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 5436219407) (lf 3490125) (lf 882802292578353200) (lf 5436219407)) (node (lf 34638441930791) (lf 105557411561496) (lf 34638441930791) (lf 34638441930791)) (node (lf 7584096337) (lf 1117004869317623884) (lf 7584096337) (lf 7584096337)) (node (lf 132507191861423) (lf 7674647250169005228040) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 104464276209814) (lf 3449251) (lf 114357799878716) (lf 104464276209814)) (node (lf 1126004372998078618) (lf 927853678659469336) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16711885013) (lf 7600923351756606799930) (lf 16711885013) (lf 16711885013)) (node (lf 16712114419) (lf 801718803024461838) (lf 16712114419) (lf 16712114419))) (node (node (lf 89464347826477860678582280) (lf 107215269134376) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 106115624272048) (lf 7379535385880762466334) (lf 106115624272048) (lf 106115624272048)) (node (lf 1925315) (lf 8855446074954330406990) (lf 1925315) (lf 1925315)) (node (lf 70926889558077) (lf 8560081973902582349860) (lf 70926889558077) (lf 70926889558077))))) (node (node (node (node (lf 90119) (lf 16510730430) (lf 7674701308757696561188) (lf 90119)) (node (lf 11611234469) (lf 112163273670732) (lf 11611234469) (lf 11611234469)) (node (lf 8412634141899923931268) (lf 9150485867354883948574) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638241445) (lf 950373879711924232) (lf 15638241445) (lf 15638241445))) (node (node (lf 13422895236) (lf 3260715) (lf 828755793951522858) (lf 13422895236)) (node (lf 7583703081) (lf 1080973874818842696) (lf 7583703081) (lf 7583703081)) (node (lf 14832738501) (lf 1008919572671741992) (lf 14832738501) (lf 14832738501)) (node (lf 68726792478797) (lf 639585922467348488) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 14295408787) (lf 3440987) (lf 97865125298226) (lf 14295408787)) (node (lf 7010591510958326464662) (lf 138550008840216) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1728707) (lf 7527136368864564609070) (lf 1728707) (lf 1728707)) (node (lf 62129722695729) (lf 74775381114888) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1400995) (lf 13087637528) (lf 8707800059272789360708) (lf 1400995)) (node (lf 11732417495893935570990) (lf 94568603516958) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 6510321749) (lf 8265060184905422045248) (lf 6510321749) (lf 6510321749)) (node (lf 16712130743) (lf 8781587005880947834894) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 1597587) (lf 3252619) (lf 7231889380094826070054) (lf 1597587)) (node (lf 34637904994319) (lf 918841538044854318) (lf 34637904994319) (lf 34637904994319)) (node (lf 99135754527527676485877828) (lf 9150666011339979096094) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16040927463) (lf 792724800258048038) (lf 16040927463) (lf 16040927463))) (node (node (lf 1679493) (lf 3211577) (lf 8707800044979138199594) (lf 1679493)) (node (lf 11289668611578869858322) (lf 1080987066810892384) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 113813078204559) (lf 900819992575541302) (lf 113813078204559) (lf 113813078204559)) (node (lf 139104396091597) (lf 6567788562548890320904) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 3825410071) (lf 3309929) (lf 855785092860592184) (lf 3825410071)) (node (lf 66524279021593) (lf 954863182198259736) (lf 66524279021593) (lf 66524279021593)) (node (lf 680007) (lf 9150593962542034059310) (lf 680007) (lf 680007)) (node (lf 132507192074417) (lf 8707908112678497615880) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 100617059360903) (lf 136352529055768) (lf 1071984263253835880) (lf 100617059360903)) (node (lf 12819325087) (lf 864785697058848798) (lf 12819325087) (lf 12819325087)) (node (lf 794719) (lf 9150666030031676768320) (lf 794719) (lf 794719)) (node (lf 113643749955257345633878072) (lf 882786895388966932) (lf 113643749955257345633878072) (lf 113643749955257345633878072)))) (node (node (node (lf 11074183301) (lf 3178773) (lf 8560118003799113007142) (lf 11074183301)) (node (lf 97318524510351) (lf 864793393975787578) (lf 97318524510351) (lf 97318524510351)) (node (lf 128107668971721) (lf 1080959575597105192) (lf 128107668971721) (lf 128107668971721)) (node (lf 108807751456828358694338600) (lf 950360688256548912) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 113811198828687) (lf 3195205) (lf 936845484885508144) (lf 113811198828687)) (node (lf 12416491669) (lf 900806791724777496) (lf 12416491669) (lf 12416491669)) (node (lf 62128917192783) (lf 927847087897952320) (lf 62128917192783) (lf 62128917192783)) (node (lf 13503521126143666995246) (lf 8560054936911655288840) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 12550660251) (lf 3457393) (lf 1071961172301299772) (lf 12550660251)) (node (lf 33539064422427) (lf 954868679756480536) (lf 33539064422427) (lf 33539064422427)) (node (lf 6510288981) (lf 9298023804341949300790) (lf 6510288981) (lf 6510288981)) (node (lf 16443662515) (lf 747675607495917582) (lf 16443662515) (lf 16443662515))) (node (node (lf 57728185999399) (lf 1008895937332641822) (lf 57728185999399) (lf 57728185999399)) (node (lf 35738222010417) (lf 8855220868584682405918) (lf 35738222010417) (lf 35738222010417)) (node (lf 942187) (lf 9298276015816687157320) (lf 942187) (lf 942187)) (node (lf 2072827) (lf 8707610890496253411364) (lf 2072827) (lf 2072827)))) (node (node (node (lf 11208417415) (lf 3178789) (lf 8560226090190170095654) (lf 11208417415)) (node (lf 131403384938639) (lf 927848738507571264) (lf 131403384938639) (lf 131403384938639)) (node (lf 8634004080183119200394) (lf 918839882200645672) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1925227) (lf 1062965524495695952) (lf 1925227) (lf 1925227))) (node (node (lf 663601) (lf 3457359) (lf 936845488106897456) (lf 663601)) (node (lf 30239992635415) (lf 116553870016536) (lf 30239992635415) (lf 30239992635415)) (node (lf 123709085573321) (lf 1008922876307046484) (lf 123709085573321) (lf 123709085573321)) (node (lf 16040911023) (lf 828737102253850632) (lf 16040911023) (lf 16040911023))) (node (node (lf 253977) (lf 3219847) (lf 127551939608636) (lf 253977)) (node (lf 173727132655674) (lf 1117004865827602456) (lf 173727132655674) (lf 173727132655674)) (node (lf 1117015867454554312) (lf 9150449853951027707962) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 139104933028069) (lf 828740405352136718) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10994736874783047434250) (lf 113262784528424) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 106115624272048) (lf 8264979101420431556638) (lf 106115624272048) (lf 106115624272048)) (node (lf 1597603) (lf 9150593983432754987092) (lf 1597603) (lf 1597603)) (node (lf 114852675792889672658419804) (lf 8560090981101837107236) (lf 114852675792889672658419804) (lf 114852675792889672658419804))))) (node (node (node (node (lf 1106053) (lf 70926889590849) (lf 8707800041680603316260) (lf 1106053)) (node (lf 130304007577765) (lf 123158389948512) (lf 130304007577765) (lf 130304007577765)) (node (lf 13893181639) (lf 8265060166213724373022) (lf 13893181639) (lf 13893181639)) (node (lf 16443547845) (lf 950352989393338382) (lf 16443547845) (lf 16443547845))) (node (node (lf 5033517067) (lf 3178801) (lf 882798990016872490) (lf 5033517067)) (node (lf 132503030849709) (lf 1008918477656555596) (lf 132503030849709) (lf 132503030849709)) (node (lf 1695823) (lf 1117009263874179112) (lf 1695823) (lf 1695823)) (node (lf 13429734148749317144652) (lf 6125057697579801018376) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 14295408773) (lf 3408225) (lf 936846587618525234) (lf 14295408773)) (node (lf 9076653869361651826838) (lf 900815587817930776) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 64327672045589) (lf 8855301942174068244526) (lf 64327672045589) (lf 64327672045589)) (node (lf 70926084153425) (lf 9002866866674037407752) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 1315106069458231330) (lf 107214866432024) (lf 1044942874280263748) (lf 1315106069458231330)) (node (lf 106115691405471) (lf 864777994169024542) (lf 106115691405471) (lf 106115691405471)) (node (lf 8389369941) (lf 7822347334334842257472) (lf 8389369941) (lf 8389369941)) (node (lf 2023607) (lf 9003056021156922195982) (lf 2023607) (lf 2023607)))) (node (node (node (lf 2483101701) (lf 3350935) (lf 792724797909237798) (lf 2483101701)) (node (lf 25841409253391) (lf 1008913530592428078) (lf 25841409253391) (lf 25841409253391)) (node (lf 114912455614661) (lf 102266124582952) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040911015) (lf 950356289807319082) (lf 16040911015) (lf 16040911015))) (node (node (lf 3154239499) (lf 3178813) (lf 801737494722134064) (lf 3154239499)) (node (lf 12550856883) (lf 1135030262339436640) (lf 12550856883) (lf 12550856883)) (node (lf 936862535504150670) (lf 1008906383632629814) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 139104127590573) (lf 7674593206973476683784) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 3825410057) (lf 3244397) (lf 8781587028970692018232) (lf 3825410057)) (node (lf 11511308769138242289688) (lf 1135007169977434136) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 1777875) (lf 9298276001523035996206) (lf 1777875) (lf 1777875)) (node (lf 132507057660081) (lf 9003074032256896827400) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1035927981531652258) (lf 107212987236382) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 12819226783) (lf 954857689606422558) (lf 12819226783) (lf 12819226783)) (node (lf 8657838161) (lf 8265060189303468556360) (lf 8657838161) (lf 8657838161)) (node (lf 136905641238745) (lf 81372450881556) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 1006706695) (lf 3293461) (lf 882796790993616934) (lf 1006706695)) (node (lf 131403519221927) (lf 954870335869190202) (lf 131403519221927) (lf 131403519221927)) (node (lf 8560262142083443769540) (lf 864791188308672552) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 132506789404873) (lf 1044951123838697520) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 927837191354310794) (lf 3342661) (lf 1098975073886765104) (lf 927837191354310794)) (node (lf 101167016476820) (lf 1008893184392282136) (lf 101167016476820) (lf 101167016476820)) (node (lf 62127843418185) (lf 927851485944463432) (lf 62127843418185) (lf 62127843418185)) (node (lf 13503516619794991923246) (lf 7231916385199915925512) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 14765211796) (lf 3195253) (lf 1044942872669356092) (lf 14765211796)) (node (lf 105015911276699) (lf 1135012667535654936) (lf 105015911276699) (lf 105015911276699)) (node (lf 6510288969) (lf 9298077847537477845046) (lf 6510288969) (lf 6510288969)) (node (lf 2007157) (lf 765690006005432334) (lf 2007157) (lf 2007157))) (node (node (lf 57727649128485) (lf 1135014319085289502) (lf 57727649128485) (lf 57727649128485)) (node (lf 70922862567473) (lf 7084369466302363254814) (lf 70922862567473) (lf 70922862567473)) (node (lf 1990885) (lf 8265096220299510841420) (lf 1990885) (lf 1990885)) (node (lf 2056435) (lf 765702100633337892) (lf 2056435) (lf 2056435)))) (node (node (node (lf 1677795335) (lf 3309861) (lf 8781695105466144456742) (lf 1677795335)) (node (lf 8781505959783715651726) (lf 1008913531800387648) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 59928820162629) (lf 1080969471201902632) (lf 59928820162629) (lf 59928820162629)) (node (lf 7181262891) (lf 6124958618387998687240) (lf 7181262891) (lf 7181262891))) (node (node (lf 3422724115) (lf 3391829) (lf 1044931879163985968) (lf 3422724115)) (node (lf 105015777091763) (lf 138546786926616) (lf 105015777091763) (lf 105015777091763)) (node (lf 132505178579145) (lf 1080987067414872160) (lf 132505178579145) (lf 132505178579145)) (node (lf 62129856946281) (lf 8560117987306438590472) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 794655) (lf 3441021) (lf 130850474541116) (lf 794655)) (node (lf 1564735) (lf 1117005965339246616) (lf 1564735) (lf 1564735)) (node (lf 104576584825608356753915930) (lf 8265069188806141919290) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16712114389) (lf 1044913185855340558) (lf 16712114389) (lf 16712114389))) (node (node (lf 96218878664843) (lf 131952334995496) (lf 96218878664843) (lf 96218878664843)) (node (lf 1630403) (lf 7379562407478526738462) (lf 1630403) (lf 1630403)) (node (lf 7852597349) (lf 9298240000213807661152) (lf 7852597349) (lf 7852597349)) (node (lf 1139548161054703836) (lf 8560118002699601379364) (lf 1139548161054703836) (lf 1139548161054703836))))) (node (node (node (node (lf 1597573) (lf 70926621089889) (lf 8781695104366632828964) (lf 1597573)) (node (lf 1433647) (lf 136352529481848) (lf 1433647) (lf 1433647)) (node (lf 13893165191) (lf 8265069173412979130398) (lf 13893165191) (lf 13893165191)) (node (lf 1892455) (lf 116008409333780) (lf 1892455) (lf 1892455))) (node (node (lf 1663115) (lf 3195187) (lf 1071950177185005610) (lf 1663115)) (node (lf 1080969475564880044) (lf 1135019269370642508) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 100948774286038799349235726) (lf 1135030259721961512) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 132507057873101) (lf 7010501413119470108680) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 3691241495) (lf 3514795) (lf 882806686598266936) (lf 3691241495)) (node (lf 35737953558553) (lf 1008901980485435416) (lf 35737953558553) (lf 35737953558553)) (node (lf 102762974726248130400632852) (lf 8855337970971087274030) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 111225898279995991999184976) (lf 8781532959386884407304) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 1026915284114751620) (lf 109964249595928) (lf 1044949471350030416) (lf 1026915284114751620)) (node (lf 12953575607) (lf 954849988058611742) (lf 12953575607) (lf 12953575607)) (node (lf 16980386013) (lf 9298086860234290741312) (lf 16980386013) (lf 16980386013)) (node (lf 70926621122617) (lf 738671706776043540) (lf 70926621122617) (lf 70926621122617)))) (node (node (node (lf 4630814725) (lf 3547567) (lf 8560081975002093977638) (lf 4630814725)) (node (lf 61026049810447) (lf 1135014320159031342) (lf 61026049810447) (lf 61026049810447)) (node (lf 114912455614601) (lf 136350985551912) (lf 114912455614601) (lf 114912455614601)) (node (lf 1908841) (lf 950363986388828202) (lf 1908841) (lf 1908841))) (node (node (lf 5301985295) (lf 3326269) (lf 801737499285536816) (lf 5301985295)) (node (lf 16308986035) (lf 1135039060579942512) (lf 16308986035) (lf 16308986035)) (node (lf 1712209) (lf 900822191598796858) (lf 1712209) (lf 1712209)) (node (lf 9298240007368016167084) (lf 9002758780282980319240) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 3959676955) (lf 3211631) (lf 9003074058645175894072) (lf 3959676955)) (node (lf 16711688377) (lf 927843783054671896) (lf 16711688377) (lf 16711688377)) (node (lf 1728711) (lf 9150422830154240180278) (lf 1728711) (lf 1728711)) (node (lf 8892402629997261095088) (lf 6125057700878335901710) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 26940786663461) (lf 878301993499017246) (lf 26940786663461) (lf 26940786663461)) (node (lf 35738356260913) (lf 1135001674701570078) (lf 35738356260913) (lf 35738356260913)) (node (lf 15101296856) (lf 8265069196502723313736) (lf 15101296856) (lf 15101296856)) (node (lf 1121531563521933528) (lf 6494001601647080685604) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 4765048839) (lf 3473689) (lf 1071947978161750054) (lf 4765048839)) (node (lf 105015105904807) (lf 1135014320964337722) (lf 105015105904807) (lf 105015105904807)) (node (lf 8560262142083443769480) (lf 1008906378532012072) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 136904835899593) (lf 127557509644348) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 3288457225) (lf 3457353) (lf 8560145030894435418160) (lf 3288457225)) (node (lf 134152767963284) (lf 11543052312) (lf 134152767963284) (lf 134152767963284)) (node (lf 7583965261) (lf 1117002670294368328) (lf 7583965261) (lf 7583965261)) (node (lf 132507192058063) (lf 9002803816279254106120) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 86441664369572064459407374) (lf 3252619) (lf 1044949469739221052) (lf 86441664369572064459407374)) (node (lf 102816351084699) (lf 1008916274136809496) (lf 102816351084699) (lf 102816351084699)) (node (lf 5973286937) (lf 9298167919530025418806) (lf 5973286937) (lf 5973286937)) (node (lf 13724936101522781798484) (lf 7674638246268285353998) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 31339370061833) (lf 107214597963816) (lf 31339370061833) (lf 31339370061833)) (node (lf 8657575993) (lf 8855256897381701435422) (lf 8657575993) (lf 8657575993)) (node (lf 1990887) (lf 9298167931624653324364) (lf 1990887) (lf 1990887)) (node (lf 16846250171) (lf 6789194542823244169252) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 4899282953) (lf 3227943) (lf 792726996932493354) (lf 4899282953)) (node (lf 35737416622121) (lf 1116999922857476160) (lf 35737416622121) (lf 35737416622121)) (node (lf 12249124497688531386436) (lf 954873077803057192) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 15906726059) (lf 639585917903945736) (lf 15906726059) (lf 15906726059))) (node (node (lf 12013756563) (lf 3539285) (lf 1071953476928258096) (lf 12013756563)) (node (lf 135802505339063) (lf 105564659515416) (lf 135802505339063) (lf 135802505339063)) (node (lf 1008921229322191048) (lf 1135039059036438640) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 70926084202601) (lf 828737106817253384) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 6510092313) (lf 3383707) (lf 8560226103384309628990) (lf 6510092313)) (node (lf 35738356211759) (lf 1117009263874179096) (lf 35738356211759) (lf 35738356211759)) (node (lf 1810587) (lf 7600959383852160712768) (lf 1810587) (lf 1810587)) (node (lf 16443547861) (lf 78073915998222) (lf 16443547861) (lf 16443547861))) (node (node (lf 6862972516324592599178) (lf 138549404860456) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 55531042086981) (lf 8265006123018195828766) (lf 55531042086981) (lf 55531042086981)) (node (lf 7315693637) (lf 950349690455752712) (lf 7315693637) (lf 7315693637)) (node (lf 1139548161054703836) (lf 882795691481989156) (lf 1139548161054703836) (lf 1139548161054703836)))))) (node (node (node (node (node (lf 90117) (lf 16779231470) (lf 1098968476816998436) (lf 90117)) (node (lf 97318390292645) (lf 107214867365946) (lf 97318390292645) (lf 97318390292645)) (node (lf 117111478853765) (lf 7822320294045380313118) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906709733) (lf 828737104602660872) (lf 15906709733) (lf 15906709733))) (node (node (lf 109960357789828) (lf 3162411) (lf 8560090984400371990570) (lf 109960357789828)) (node (lf 7583703087) (lf 927851487487967304) (lf 7583703087) (lf 7583703087)) (node (lf 130306155323589) (lf 927853678659469352) (lf 130306155323589) (lf 130306155323589)) (node (lf 15772246187) (lf 8707502788712033533960) (lf 15772246187) (lf 15772246187))) (node (node (lf 1243039678052057092) (lf 3490135) (lf 936846584397135922) (lf 1243039678052057092)) (node (lf 135802505322675) (lf 123156845821976) (lf 135802505322675) (lf 135802505322675)) (node (lf 1728595) (lf 7084387489496965791790) (lf 1728595) (lf 1728595)) (node (lf 62129856716849) (lf 1062924286098374664) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 417827) (lf 10939072536) (lf 9003074061943710777406) (lf 417827)) (node (lf 34638576082975) (lf 1117024657037197336) (lf 34638576082975) (lf 34638576082975)) (node (lf 1663131) (lf 9298059838636526469184) (lf 1663131) (lf 1663131)) (node (lf 16712130803) (lf 8781532962685419290638) (lf 16712130803) (lf 16712130803)))) (node (node (node (lf 1204363) (lf 3162371) (lf 6494019617145101828134) (lf 1204363)) (node (lf 34637904994343) (lf 878307492130979886) (lf 34637904994343) (lf 34637904994343)) (node (lf 57730333745221) (lf 8855446048566051340318) (lf 57730333745221) (lf 57730333745221)) (node (lf 7449927719) (lf 116009483632676) (lf 7449927719) (lf 7449927719))) (node (node (lf 1417355) (lf 3424567) (lf 7674728333653995716650) (lf 1417355)) (node (lf 1466419) (lf 1135020368882270286) (lf 1466419) (lf 1466419)) (node (lf 114912858300559) (lf 1008901985586118702) (lf 114912858300559) (lf 114912858300559)) (node (lf 139104396091621) (lf 738665114269679624) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 12282159239) (lf 3178857) (lf 101163660181560) (lf 12282159239)) (node (lf 35737953443865) (lf 900819985864507416) (lf 35737953443865) (lf 35737953443865)) (node (lf 9003002018649834406036) (lf 9150512897748741242926) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507192107217) (lf 8781587002582412951560) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 88859811084653856798556166) (lf 123158389325848) (lf 8781713156148537688168) (lf 88859811084653856798556166)) (node (lf 12819325111) (lf 783720903766032414) (lf 12819325111) (lf 12819325111)) (node (lf 16980353229) (lf 8855446067257749012544) (lf 16980353229) (lf 16980353229)) (node (lf 113643749955258445950812216) (lf 792714906867990548) (lf 113643749955258445950812216) (lf 113643749955258445950812216)))) (node (node (node (lf 1220741) (lf 3457297) (lf 828753594928267302) (lf 1220741)) (node (lf 91277957943850287122137102) (lf 1008913531129298998) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 128107668906181) (lf 927837185984806952) (lf 128107668906181) (lf 128107668906181)) (node (lf 108807751488355205487820872) (lf 1071972721200316458) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 96217938911367) (lf 3522881) (lf 828759097049808944) (lf 96217938911367)) (node (lf 12013838485) (lf 819741997224149016) (lf 12013838485) (lf 12013838485)) (node (lf 53331750412361) (lf 1116994973712973882) (lf 53331750412361) (lf 53331750412361)) (node (lf 1957999) (lf 7010528434717234380808) (lf 1957999) (lf 1957999))) (node (node (lf 1532059) (lf 3375473) (lf 936853181466918972) (lf 1532059)) (node (lf 34638710399003) (lf 900825483422728216) (lf 34638710399003) (lf 34638710399003)) (node (lf 2023575) (lf 8265006136212335362102) (lf 2023575) (lf 2023575)) (node (lf 7852679219) (lf 6494001589552452780046) (lf 7852679219) (lf 7852679219))) (node (node (lf 26940786663433) (lf 918841536971112478) (lf 26940786663433) (lf 26940786663433)) (node (lf 70922862583865) (lf 7527055295275178770462) (lf 70922862583865) (lf 70922862583865)) (node (lf 942181) (lf 9298167929425630068808) (lf 942181) (lf 942181)) (node (lf 1121530463204868280) (lf 7231871364596804927524) (lf 1121530463204868280) (lf 1121530463204868280)))) (node (node (node (lf 10134610055) (lf 3440927) (lf 8707718977986822127654) (lf 10134610055)) (node (lf 131403384971407) (lf 918839888039215168) (lf 131403384971407) (lf 131403384971407)) (node (lf 13893214411) (lf 1008908577555300392) (lf 13893214411) (lf 13893214411)) (node (lf 1117020816129425608) (lf 14161018940) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 401417) (lf 3359055) (lf 8560226095687728234544) (lf 401417)) (node (lf 31339772698647) (lf 109955994943512) (lf 31339772698647) (lf 31339772698647)) (node (lf 114912858317001) (lf 1135019267827138636) (lf 114912858317001) (lf 114912858317001)) (node (lf 16040943823) (lf 8560090965708674318344) (lf 16040943823) (lf 16040943823))) (node (node (lf 104464276209806) (lf 3473785) (lf 1062977062656868412) (lf 104464276209806)) (node (lf 1126004372998013082) (lf 954875276826345496) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 15101272265) (lf 7822284280641524072506) (lf 15101272265) (lf 15101272265)) (node (lf 139104664576213) (lf 828740400788733966) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1400875) (lf 109962102112296) (lf 1400875) (lf 1400875)) (node (lf 106115624272048) (lf 7527109338470707314718) (lf 106115624272048) (lf 106115624272048)) (node (lf 1925283) (lf 9150593980134220103758) (lf 1925283) (lf 1925283)) (node (lf 70926889492541) (lf 792723702961012772) (lf 70926889492541) (lf 70926889492541))))) (node (node (node (node (lf 155655) (lf 137455464202430) (lf 8560145024297365651492) (lf 155655)) (node (lf 130303739125925) (lf 113261241720910) (lf 130303739125925) (lf 130303739125925)) (node (lf 8412670170696942895236) (lf 9298059819944828796958) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443613413) (lf 936823495659749384) (lf 16443613413) (lf 16443613413))) (node (node (lf 1138699) (lf 3326251) (lf 8707691958588081111082) (lf 1138699)) (node (lf 7583834161) (lf 1117002671837872200) (lf 7583834161) (lf 7583834161)) (node (lf 15906480325) (lf 1080977167783411752) (lf 15906480325) (lf 15906480325)) (node (lf 68727060930637) (lf 6789068426640514777096) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1220741) (lf 3473755) (lf 8560145031993947045938) (lf 1220741)) (node (lf 9076653869361651925158) (lf 819750793317302296) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1990867) (lf 7600923345159537033262) (lf 1990867) (lf 1990867)) (node (lf 70926084186193) (lf 7231979435594699227144) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 1466531) (lf 107214061027352) (lf 8781587035567761784900) (lf 1466531)) (node (lf 11732417495893667069982) (lf 783713199668396062) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 6510321741) (lf 8855355995265201438784) (lf 6510321741) (lf 6510321741)) (node (lf 2023667) (lf 9002947934765865107470) (lf 2023667) (lf 2023667)))) (node (node (node (lf 7158066364012550996100) (lf 3285391) (lf 8560054953404329705510) (lf 7158066364012550996100)) (node (lf 61027123601455) (lf 927848737299611694) (lf 61027123601455) (lf 61027123601455)) (node (lf 99135164195684672269221896) (lf 9298239963929923944478) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16577798375) (lf 116009617293350) (lf 16577798375) (lf 16577798375))) (node (node (lf 1679533) (lf 3227961) (lf 8781587021274110623786) (lf 1679533)) (node (lf 11289920815357227327522) (lf 1080987068958376032) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 131405532717199) (lf 918834391085056054) (lf 131405532717199) (lf 131405532717199)) (node (lf 139104396091565) (lf 6789149491433807593480) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1677893641) (lf 3342697) (lf 8560172056890246201400) (lf 1677893641)) (node (lf 11511056563710617518104) (lf 1008906378532012056) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 974919) (lf 9298167915131978907694) (lf 974919) (lf 974919)) (node (lf 132507191877809) (lf 8781695088973470040072) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 127005875364007) (lf 138549404860440) (lf 1099005861018108008) (lf 127005875364007)) (node (lf 105015642808479) (lf 900814494077878302) (lf 105015642808479) (lf 105015642808479)) (node (lf 778319) (lf 9298239982621621616704) (lf 778319) (lf 778319)) (node (lf 136905775554793) (lf 936830091722719252) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 13221666949) (lf 3195157) (lf 8707691956389057855526) (lf 13221666949)) (node (lf 131403519221931) (lf 878307492936286266) (lf 131403519221931) (lf 131403519221931)) (node (lf 119311039013001) (lf 1116988373152940072) (lf 119311039013001) (lf 119311039013001)) (node (lf 108807751488355205487591464) (lf 116010288382000) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 783713206178758790) (lf 3227973) (lf 1044931877553012784) (lf 783713206178758790)) (node (lf 16443187365) (lf 918821190502694936) (lf 16443187365) (lf 16443187365)) (node (lf 6510223439) (lf 1008911881190768704) (lf 6510223439) (lf 6510223439)) (node (lf 110620845065368920025317422) (lf 6789194527430081380360) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 12550627467) (lf 3482023) (lf 1098982770468175932) (lf 12550627467)) (node (lf 67624059232299) (lf 1008911876090232856) (lf 67624059232299) (lf 67624059232299)) (node (lf 5973385289) (lf 9298059833138968330294) (lf 5973385289) (lf 5973385289)) (node (lf 16577880243) (lf 7010510423617259749390) (lf 16577880243) (lf 16577880243))) (node (node (lf 57727112241161) (lf 1008913529518686238) (lf 57727112241161) (lf 57727112241161)) (node (lf 4362575929) (lf 9150368773764572102686) (lf 4362575929) (lf 4362575929)) (node (lf 106994141370981130044981282) (lf 8265069198701746569292) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 16980599027) (lf 8781397866791225835556) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 13356032135) (lf 3195173) (lf 8707800042780114944038) (lf 13356032135)) (node (lf 131404458745999) (lf 954868685058244672) (lf 131404458745999) (lf 131404458745999)) (node (lf 1679437) (lf 927847081589604392) (lf 1679437) (lf 1679437)) (node (lf 7449976939) (lf 114357799903312) (lf 7449976939) (lf 7449976939))) (node (node (lf 1225023082331226120) (lf 3490127) (lf 8707908134668730171440) (lf 1225023082331226120)) (node (lf 34638307581975) (lf 123151745089560) (lf 34638307581975) (lf 34638307581975)) (node (lf 132505178595529) (lf 1080980470345105492) (lf 132505178595529) (lf 132505178595529)) (node (lf 16040714415) (lf 7010591485112017682440) (lf 16040714415) (lf 16040714415))) (node (node (lf 4362330137) (lf 3375485) (lf 1071986461069115452) (lf 4362330137)) (node (lf 1423205656265465914) (lf 1135019264605519896) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 761931) (lf 9298023806540972556346) (lf 761931) (lf 761931)) (node (lf 16980582645) (lf 855761998687207438) (lf 16980582645) (lf 16980582645))) (node (node (lf 10994736881380117200906) (lf 116561319460904) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 12953518256) (lf 8855274911780210950174) (lf 12953518256) (lf 12953518256)) (node (lf 8929278100447367282850) (lf 9298239993616737894484) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 114852675792889672658288700) (lf 828752495416639524) (lf 114852675792889672658288700) (lf 114852675792889672658288700))))) (node (node (node (node (lf 1138821) (lf 70926889525345) (lf 8781587017975575740452) (lf 1138821)) (node (lf 15906250925) (lf 131952939393136) (lf 15906250925) (lf 15906250925)) (node (lf 15503794375) (lf 8855355976573503766558) (lf 15503794375) (lf 15503794375)) (node (lf 16443547813) (lf 116008006680590) (lf 16443547813) (lf 16443547813))) (node (node (lf 1171595) (lf 3211569) (lf 936842186350624810) (lf 1171595)) (node (lf 132504104607919) (lf 1008918479804039244) (lf 132504104607919) (lf 132504104607919)) (node (lf 61028331806735) (lf 1135023662652096552) (lf 61028331806735) (lf 61028331806735)) (node (lf 13429788191944845590604) (lf 6493992579054663139336) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 1237015) (lf 3440993) (lf 1044932978675613746) (lf 1237015)) (node (lf 9076653868811560468630) (lf 918829986595848216) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 64327135043605) (lf 9150449847353957941294) (lf 64327135043605) (lf 64327135043605)) (node (lf 70926084153393) (lf 855758704581525512) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 10773348921001831055364) (lf 105564055535640) (lf 1098986069808808004) (lf 10773348921001831055364)) (node (lf 12953575611) (lf 900806791724859422) (lf 12953575611) (lf 12953575611)) (node (lf 8389369933) (lf 8265069192104676802624) (lf 8389369933) (lf 8389369933)) (node (lf 2039929) (lf 1044913187466313742) (lf 2039929) (lf 2039929)))) (node (node (node (lf 4630585349) (lf 3449251) (lf 7010555472807673069606) (lf 4630585349)) (node (lf 61026049810471) (lf 1080971124630487086) (lf 61026049810471) (lf 61026049810471)) (node (lf 128106595147973) (lf 105564659515432) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577781927) (lf 950357389318963242) (lf 16577781927) (lf 16577781927))) (node (node (lf 5301723143) (lf 3195197) (lf 7010564485504485965872) (lf 5301723143)) (node (lf 12282388627) (lf 1135030264486920288) (lf 12282388627) (lf 12282388627)) (node (lf 1071971074416656526) (lf 1080963977670688822) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 130307497500845) (lf 8560036922513145774088) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 5973155865) (lf 3260781) (lf 936849886153408568) (lf 5973155865)) (node (lf 12953526455) (lf 864793387331960856) (lf 12953526455) (lf 12953526455)) (node (lf 1777863) (lf 7084387493895012302902) (lf 1777863) (lf 1777863)) (node (lf 132506789224625) (lf 1062924287440945160) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1035923583015338118) (lf 94568940027934) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7084410014100092207262) (lf 1008900885134966814) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 106390194929471084095537232) (lf 8855355999663247949896) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 136905641238713) (lf 1044916486001197076) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 2617319431) (lf 3326229) (lf 936839987327369254) (lf 2617319431)) (node (lf 105015240155279) (lf 1008913531397734458) (lf 105015240155279) (lf 105015240155279)) (node (lf 7969930299079227113608) (lf 900819985864507432) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 136904835915977) (lf 1062965522348212272) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 927837191354310790) (lf 3375433) (lf 96765613670448) (lf 927837191354310790)) (node (lf 134152768077988) (lf 1080950779503951896) (lf 134152768077988) (lf 134152768077988)) (node (lf 5436448841) (lf 954873083708735560) (lf 5436448841) (lf 5436448841)) (node (lf 16175194347) (lf 7674638242969750470664) (lf 16175194347) (lf 16175194347))) (node (node (lf 1302559) (lf 3228021) (lf 1062957271447273532) (lf 1302559)) (node (lf 138001528610995) (lf 918844280247222296) (lf 138001528610995) (lf 138001528610995)) (node (lf 8120967257) (lf 8855392018564662329398) (lf 8120967257) (lf 8120967257)) (node (lf 68727597867093) (lf 7674611224670521081870) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 31338833158153) (lf 95668450738216) (lf 31338833158153) (lf 31338833158153)) (node (lf 8657575997) (lf 7527091324072197799966) (lf 8657575997) (lf 8657575997)) (node (lf 1876163) (lf 9150539935839179931724) (lf 1876163) (lf 1876163)) (node (lf 2056427) (lf 7010528450110397169700) (lf 2056427) (lf 2056427)))) (node (node (node (lf 1677795333) (lf 3326245) (lf 1044926381605847078) (lf 1677795333)) (node (lf 8781505959783715618958) (lf 1080969474624847936) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 59929625468997) (lf 1116998268757737512) (lf 59929625468997) (lf 59929625468997)) (node (lf 16040960235) (lf 6272532570977943535624) (lf 16040960235) (lf 16040960235))) (node (node (lf 10134659219) (lf 3424597) (lf 8781713125362212110384) (lf 10134659219)) (node (lf 101717107957927) (lf 95669054717976) (lf 101717107957927) (lf 101717107957927)) (node (lf 132506252353741) (lf 1117015864433901664) (lf 132506252353741) (lf 132506252353741)) (node (lf 70926084202605) (lf 8707691939896383438856) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 6510092319) (lf 3473789) (lf 134149009473596) (lf 6510092319)) (node (lf 35738356244535) (lf 1135020364117164056) (lf 35738356244535) (lf 35738356244535)) (node (lf 1810643) (lf 8265096210403906191418) (lf 1810643) (lf 1810643)) (node (lf 139104664461525) (lf 1062927584633257998) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 129204361732267) (lf 131954482479144) (lf 129204361732267) (lf 129204361732267)) (node (lf 1663171) (lf 7527136360068471586846) (lf 1663171) (lf 1663171)) (node (lf 7047258181) (lf 9298276029010826690656) (lf 7047258181) (lf 7047258181)) (node (lf 139105000128748) (lf 9002839860469435924516) (lf 139105000128748) (lf 139105000128748))))) (node (node (node (node (lf 1138823) (lf 70926621089857) (lf 9003056033251550101540) (lf 1138823)) (node (lf 26941189349415) (lf 138550009159804) (lf 26941189349415) (lf 26941189349415)) (node (lf 1646665) (lf 9150512888952648220702) (lf 1646665) (lf 1646665)) (node (lf 7449944167) (lf 950352990869733412) (lf 7449944167) (lf 7449944167))) (node (node (lf 10403045515) (lf 3227955) (lf 93467078787114) (lf 10403045515)) (node (lf 131953275027628) (lf 954876383787122766) (lf 131953275027628) (lf 131953275027628)) (node (lf 100949364644900102929465358) (lf 1117024657037197352) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507057873069) (lf 7674584199774221926408) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 10671546515) (lf 3539297) (lf 936849882932019256) (lf 10671546515)) (node (lf 66524816023607) (lf 1080959575597105176) (lf 66524816023607) (lf 66524816023607)) (node (lf 134704738771141) (lf 8265060175009817395246) (lf 134704738771141) (lf 134704738771141)) (node (lf 111225898279995991998988336) (lf 9002893888271801679880) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 1368103) (lf 112163272884248) (lf 8781713142954398154832) (lf 1368103)) (node (lf 106115691307167) (lf 1008893184392364062) (lf 106115691307167) (lf 106115691307167)) (node (lf 1843421) (lf 8265096213702441074752) (lf 1843421) (lf 1843421)) (node (lf 66528306077753) (lf 7674584206371291693076) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 1122437) (lf 3178761) (lf 8707655927592038826022) (lf 1122437)) (node (lf 34637770711055) (lf 837769597188259894) (lf 34637770711055) (lf 34637770711055)) (node (lf 128106595147913) (lf 837765192095219752) (lf 128106595147913) (lf 128106595147913)) (node (lf 66528037642313) (lf 950367284923760682) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 43433863667727) (lf 3162431) (lf 828759092486406192) (lf 43433863667727)) (node (lf 8929061901273685835922) (lf 1135043458626453624) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 44535523156041) (lf 918836590108311610) (lf 44535523156041) (lf 44535523156041)) (node (lf 8855504637150434525356) (lf 747672313524437000) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 3959644171) (lf 3244399) (lf 1062950675720011832) (lf 3959644171)) (node (lf 136352328261814) (lf 954865381221548056) (lf 136352328261814) (lf 136352328261814)) (node (lf 2023635) (lf 9297996782744185028662) (lf 2023635) (lf 2023635)) (node (lf 1085498367919390896) (lf 738668408241160206) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 31338833174565) (lf 878304192522305566) (lf 31338833174565) (lf 31338833174565)) (node (lf 4362592317) (lf 6715398556030482104350) (lf 4362592317) (lf 4362592317)) (node (lf 15101296848) (lf 8855365006862502707272) (lf 15101296848) (lf 15101296848)) (node (lf 1121531563521933496) (lf 6567788577942053109796) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 9597689991) (lf 3490073) (lf 1098969576328626214) (lf 9597689991)) (node (lf 96218744414351) (lf 900825483422728227) (lf 96218744414351) (lf 96218744414351)) (node (lf 8560262142083443753096) (lf 1080963973643681832) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 136905372803273) (lf 129756532932668) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 5435940873) (lf 3375437) (lf 8707718983484380266544) (lf 5435940873)) (node (lf 1499191) (lf 95660598951960) (lf 1499191) (lf 1499191)) (node (lf 62128917192777) (lf 1135017068803883080) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507192058031) (lf 792708309798223880) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 105014032031887) (lf 3375481) (lf 1062963868517138492) (lf 105014032031887)) (node (lf 138001260109995) (lf 1080973869248479256) (lf 138001260109995) (lf 138001260109995)) (node (lf 8120901657) (lf 9298276005921082507318) (lf 8120901657) (lf 8120901657)) (node (lf 13724936103172250566740) (lf 8707655914397899292686) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 57728186064937) (lf 102265520603176) (lf 57728186064937) (lf 57728186064937)) (node (lf 8657575985) (lf 9150404802561591132190) (lf 8657575985) (lf 8657575985)) (node (lf 1892547) (lf 9150666036628746534988) (lf 1892547) (lf 1892547)) (node (lf 2072701) (lf 792723698397610020) (lf 2072701) (lf 2072701)))) (node (node (node (lf 40134926082057) (lf 3260711) (lf 7010555475006696325162) (lf 40134926082057)) (node (lf 3288719401) (lf 1135012670153392192) (lf 3288719401) (lf 3288719401)) (node (lf 12249124504285802504266) (lf 1008916274136809512) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 16846282987) (lf 7010402333927667777544) (lf 16846282987) (lf 16846282987))) (node (node (lf 7748434236364146507923) (lf 3359063) (lf 1098975074692530224) (lf 7748434236364146507923)) (node (lf 101717107859607) (lf 109962706092056) (lf 101717107859607) (lf 101717107859607)) (node (lf 1080978823360118984) (lf 1135043457082949752) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 62129856913489) (lf 855758700152324104) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 794689) (lf 3211649) (lf 8707800055974254477374) (lf 794689)) (node (lf 35738356211743) (lf 1135023662652096536) (lf 35738356211743) (lf 35738356211743)) (node (lf 1728715) (lf 7822320312737077985344) (lf 1728715) (lf 1728715)) (node (lf 9298276040563618513108) (lf 7674701296663068655630) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 8633913991695816810658) (lf 138551552344104) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 97926681079912863791333380) (lf 8855301933377975222302) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315693605) (lf 950352988990685192) (lf 7315693605) (lf 7315693605)) (node (lf 139104597410012) (lf 936838887815741476) (lf 139104597410012) (lf 139104597410012)))))) (node (node (node (node (node (lf 155653) (lf 16779231422) (lf 90168543903780) (lf 155653)) (node (lf 11879686315) (lf 109962706837576) (lf 11879686315) (lf 11879686315)) (node (lf 8412670172896167502018) (lf 8265042151815214858270) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16443580645) (lf 116007604027400) (lf 16443580645) (lf 16443580645))) (node (node (lf 109960357789828) (lf 3195179) (lf 8707664936990316838954) (lf 109960357789828)) (node (lf 4362477609) (lf 954873085252239432) (lf 4362477609) (lf 4362477609)) (node (lf 14027432133) (lf 1008918473160097832) (lf 14027432133) (lf 14027432133)) (node (lf 9224444023324234301610) (lf 8781289765007005958152) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1243039678253408260) (lf 3359067) (lf 1044932977064640562) (lf 1243039678253408260)) (node (lf 100617327796375) (lf 131952938975256) (lf 100617327796375) (lf 100617327796375)) (node (lf 696403) (lf 8264979110216524578862) (lf 696403) (lf 696403)) (node (lf 70926084186217) (lf 1071931485487333384) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1351843) (lf 13086556184) (lf 1071961173509652542) (lf 1351843)) (node (lf 34638307647519) (lf 1135039055815114776) (lf 34638307647519) (lf 34638307647519)) (node (lf 2056347) (lf 7600977398250670227520) (lf 2056347) (lf 2056347)) (node (lf 2040055) (lf 8560226076996030562318) (lf 2040055) (lf 2040055)))) (node (node (node (lf 1335435) (lf 3187075) (lf 765703200144965670) (lf 1335435)) (node (lf 26941189316623) (lf 900827139535339566) (lf 26941189316623) (lf 26941189316623)) (node (lf 57729259970569) (lf 9150593953745941037086) (lf 57729259970569) (lf 57729259970569)) (node (lf 7986798631) (lf 950352991003951142) (lf 7986798631) (lf 7986798631))) (node (node (lf 1679499) (lf 3473719) (lf 8560172049193664806954) (lf 1679499)) (node (lf 32439284424723) (lf 1008922877850550356) (lf 32439284424723) (lf 32439284424723)) (node (lf 114912858267791) (lf 837769597792239670) (lf 114912858267791) (lf 114912858267791)) (node (lf 132507057823949) (lf 6272640657369000624136) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 819742003734659206) (lf 3211625) (lf 7674701319752812838968) (lf 819742003734659206)) (node (lf 66524816023593) (lf 918834384642424856) (lf 66524816023593) (lf 66524816023593)) (node (lf 9003002017000365523092) (lf 8265096203806836424750) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507192107185) (lf 9002947931467330224136) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 88859811120682653817520134) (lf 131952334995480) (lf 9003074085033454960744) (lf 88859811120682653817520134)) (node (lf 105015911243935) (lf 819749700785061918) (lf 105015911243935) (lf 105015911243935)) (node (lf 1810637) (lf 9150593972437638709312) (lf 1810637) (lf 1810637)) (node (lf 113643491687329514818043960) (lf 828743699323617300) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 1351813) (lf 3490065) (lf 7010591501604692099110) (lf 1351813)) (node (lf 97318524510375) (lf 1080963977066709046) (lf 97318524510375) (lf 97318524510375)) (node (lf 119310502109321) (lf 954858784151683112) (lf 119310502109321) (lf 119310502109321)) (node (lf 108807751488355205487820840) (lf 1098994318964588586) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 113810124955783) (lf 3547567) (lf 855780690384879664) (lf 113810124955783)) (node (lf 16443138213) (lf 837756396002066456) (lf 16443138213) (lf 16443138213)) (node (lf 62127843434569) (lf 900825490133680192) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129856700463) (lf 7231889363602151653384) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 10671579283) (lf 3408241) (lf 1044939574134423612) (lf 10671579283)) (node (lf 67624193466427) (lf 918839882200645656) (lf 67624193466427) (lf 67624193466427)) (node (lf 1108004269683425430) (lf 8855301946572114755638) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 16577896691) (lf 6567788565847425204238) (lf 16577896691) (lf 16577896691))) (node (node (lf 57727649128487) (lf 927848736225869854) (lf 57727649128487) (lf 57727649128487)) (node (lf 4362592305) (lf 7822203200455068467230) (lf 4362592305) (lf 4362592305)) (node (lf 876647) (lf 9150666034429723279432) (lf 876647) (lf 876647)) (node (lf 2056315) (lf 7674593222366639472676) (lf 2056315) (lf 2056315)))) (node (node (node (lf 11208351879) (lf 3473695) (lf 855775197255942182) (lf 11208351879)) (node (lf 105015105872015) (lf 918841539252813888) (lf 105015105872015) (lf 105015105872015)) (node (lf 15772278987) (lf 1080966172666970152) (lf 15772278987) (lf 15772278987)) (node (lf 1117024664621465800) (lf 8590712892) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 663561) (lf 3408207) (lf 8707800048277673082928) (lf 663561)) (node (lf 65424767508519) (lf 112155286634520) (lf 65424767508519) (lf 65424767508519)) (node (lf 123709085573325) (lf 1008919577772163150) (lf 123709085573325) (lf 123709085573325)) (node (lf 16040943791) (lf 9002812823478508863496) (lf 16040943791) (lf 16040943791))) (node (node (lf 104464276177038) (lf 3506553) (lf 1071984262045827132) (lf 104464276177038)) (node (lf 1126002723126591642) (lf 1008918473160097816) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 16711950553) (lf 8265006138411358617658) (lf 16711950553) (lf 16711950553)) (node (lf 16980549875) (lf 7674674275065304383502) (lf 16980549875) (lf 16980549875))) (node (node (lf 10994520702000933650442) (lf 109964249595944) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 12953567416) (lf 7600896314765679738910) (lf 12953567416) (lf 12953567416)) (node (lf 1990851) (lf 9298276019115222040654) (lf 1990851) (lf 1990851)) (node (lf 70926889361469) (lf 801730897652367396) (lf 70926889361469) (lf 70926889361469))))) (node (node (node (node (lf 155659) (lf 70926889590897) (lf 855774097744314404) (lf 155659)) (node (lf 15906218155) (lf 113262785298510) (lf 15906218155) (lf 15906218155)) (node (lf 8412670172895966150788) (lf 7600977379558972555294) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906676933) (lf 1044951121154342920) (lf 15906676933) (lf 15906676933))) (node (node (lf 2885804043) (lf 3457327) (lf 828755798514925610) (lf 2885804043)) (node (lf 11216124835161333678120) (lf 1135017070347386952) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 15906611405) (lf 1008922871206674472) (lf 15906611405) (lf 15906611405)) (node (lf 68726792429645) (lf 666607515668217864) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 14295408773) (lf 3318163) (lf 8707718984583891894322) (lf 14295408773)) (node (lf 9076653869361651925142) (lf 837765192095219736) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1728659) (lf 7822284274044454305838) (lf 1728659) (lf 1728659)) (node (lf 70926084186161) (lf 7674701293364533772296) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 1351717) (lf 107214597963800) (lf 936856483223175236) (lf 1351717)) (node (lf 106115691405495) (lf 819741997224230942) (lf 106115691405495) (lf 106115691405495)) (node (lf 8389402717) (lf 9150503900445091135552) (lf 8389402717) (lf 8389402717)) (node (lf 16577880247) (lf 936826796409225230) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 1089541) (lf 3318163) (lf 6567833615037838524454) (lf 1089541)) (node (lf 61026184060943) (lf 954870335063883822) (lf 61026184060943) (lf 61026184060943)) (node (lf 99135754527527676485877768) (lf 9298275992726942973982) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638257863) (lf 950373881725190182) (lf 15638257863) (lf 15638257863))) (node (node (lf 112161729888388) (lf 3277113) (lf 936842189572014122) (lf 112161729888388)) (node (lf 11289920813158002606098) (lf 1117015863829921888) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 131405532684431) (lf 927841590339813430) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507057627309) (lf 747672308961034248) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 3825410069) (lf 3178861) (lf 882806690624864312) (lf 3825410069)) (node (lf 11511308769138242404392) (lf 1080963973643681816) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 581655) (lf 9150666020136072118318) (lf 581655) (lf 581655)) (node (lf 132507057856721) (lf 9003056017858387312648) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 127005338427527) (lf 138551552344088) (lf 1071986462277091436) (lf 127005338427527)) (node (lf 12819292335) (lf 918828892587393054) (lf 12819292335) (lf 12819292335)) (node (lf 778271) (lf 9298276011418640646208) (lf 778271) (lf 778271)) (node (lf 136905775554745) (lf 1044916484390223892) (lf 136905775554745) (lf 136905775554745)))) (node (node (node (lf 13221798021) (lf 3227925) (lf 9002839861568947552294) (lf 13221798021)) (node (lf 105015240155303) (lf 900822190994817082) (lf 105015240155303) (lf 105015240155303)) (node (lf 128107132035209) (lf 1135002771930857512) (lf 128107132035209) (lf 128107132035209)) (node (lf 108807751488355205353373736) (lf 950363986791481392) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 927828394254614662) (lf 3260741) (lf 1062946276330930224) (lf 927828394254614662)) (node (lf 16443187349) (lf 927828389891653656) (lf 16443187349) (lf 16443187349)) (node (lf 7583965263) (lf 1080969475228827712) (lf 7583965263) (lf 7583965263)) (node (lf 13503521126143666798638) (lf 792708305234821128) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 1269909) (lf 3506545) (lf 104462195081276) (lf 1269909)) (node (lf 34638576115755) (lf 1080969471201902616) (lf 34638576115755) (lf 34638576115755)) (node (lf 8120901717) (lf 8265060179407863906358) (lf 8120901717) (lf 8120901717)) (node (lf 16846315699) (lf 7674593210272011567118) (lf 16846315699) (lf 16846315699))) (node (node (lf 31339370061861) (lf 1080971123556745246) (lf 31339370061861) (lf 31339370061861)) (node (lf 70922862567481) (lf 9297942726354516951070) (lf 70922862567481) (lf 70922862567481)) (node (lf 1892581) (lf 8855365009061525962828) (lf 1892581) (lf 1892581)) (node (lf 16980599019) (lf 747687706687225892) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 7305658333200028598407) (lf 3227941) (lf 8781587019075087368230) (lf 7305658333200028598407)) (node (lf 8781505959783715651750) (lf 954870336271843392) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 44535388921925) (lf 954868679756480552) (lf 44535388921925) (lf 44535388921925)) (node (lf 7315742763) (lf 127557509841000) (lf 7315742763) (lf 7315742763))) (node (node (lf 1204243) (lf 3539279) (lf 8781695110963702595632) (lf 1204243)) (node (lf 93696104730989123407855638) (lf 131948911853592) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 132506252353743) (lf 1117009267364134996) (lf 132506252353743) (lf 132506252353743)) (node (lf 8855513644349823500462) (lf 7231952413996934955016) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 6509813785) (lf 3391869) (lf 1099008059235991612) (lf 6509813785)) (node (lf 173731159187514) (lf 954876376337989656) (lf 173731159187514) (lf 173731159187514)) (node (lf 680011) (lf 8855337977568157040698) (lf 680011) (lf 680011)) (node (lf 136905641205973) (lf 882783596854083598) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 90068884532267569981440010) (lf 123156241842216) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 565315) (lf 9150422816960100646942) (lf 565315) (lf 565315)) (node (lf 1876069) (lf 9298276022413756923988) (lf 1876069) (lf 1876069)) (node (lf 114852675792889672121417788) (lf 7010591500505180471332) (lf 114852675792889672121417788) (lf 114852675792889672121417788))))) (node (node (node (node (lf 1204357) (lf 70926889525313) (lf 936838891037130788) (lf 1204357)) (node (lf 15906218149) (lf 131954482970736) (lf 15906218149) (lf 15906218149)) (node (lf 13490512007) (lf 9298077834343338311710) (lf 13490512007) (lf 13490512007)) (node (lf 15369543845) (lf 78073916186638) (lf 15369543845) (lf 15369543845))) (node (node (lf 1269899) (lf 3244337) (lf 1044928579018129450) (lf 1269899)) (node (lf 132504104607917) (lf 1080976073842098252) (lf 132504104607917) (lf 132504104607917)) (node (lf 61028197556239) (lf 1080987063388209192) (lf 61028197556239) (lf 61028197556239)) (node (lf 13429788193594314358860) (lf 6789140484234552836104) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 2080579607) (lf 3473761) (lf 9003074055346641010738) (lf 2080579607)) (node (lf 1515577) (lf 927837185984806936) (lf 1515577) (lf 1515577)) (node (lf 102762974726248130400632900) (lf 9298023799943902789678) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129454063665) (lf 7674728314962298044424) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1315106069256880132) (lf 107215269134360) (lf 8707908152260916215888) (lf 1315106069256880132)) (node (lf 106115691372719) (lf 918821190502776862) (lf 106115691372719) (lf 106115691372719)) (node (lf 15101305045) (lf 8855365002464456196160) (lf 15101305045) (lf 15101305045)) (node (lf 66528440295481) (lf 9003074035555431710734) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 2483200005) (lf 3482023) (lf 7231916401692590342182) (lf 2483200005)) (node (lf 34637770743823) (lf 1116999921649516590) (lf 34637770743823) (lf 34637770743823)) (node (lf 110514274869385) (lf 123156845821992) (lf 110514274869385) (lf 110514274869385)) (node (lf 15503777959) (lf 950360687853895722) (lf 15503777959) (lf 15503777959))) (node (node (lf 3154370575) (lf 3244349) (lf 8560090987698906873904) (lf 3154370575)) (node (lf 16308953267) (lf 1117024662070427760) (lf 16308953267) (lf 16308953267)) (node (lf 1071971074416623758) (lf 1116992774689718326) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 139104127393965) (lf 8707610875103090622472) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 84628054252196339615170568) (lf 3342701) (lf 8707908139066776682552) (lf 84628054252196339615170568)) (node (lf 16711622839) (lf 900822184887795736) (lf 16711622839) (lf 16711622839)) (node (lf 2023641) (lf 8264979114614571089974) (lf 2023641) (lf 2023641)) (node (lf 1085498367919587536) (lf 1098953084459974664) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1035927981061849222) (lf 107213927727134) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1581121) (lf 1080958479173025822) (lf 1581121) (lf 1581121)) (node (lf 123709823844560) (lf 9150503904843137646664) (lf 123709823844560) (lf 123709823844560)) (node (lf 136905641107641) (lf 1098959681529741332) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 2617368583) (lf 3408153) (lf 1044926379994873894) (lf 2617368583)) (node (lf 131404458762415) (lf 1116999922454822970) (lf 131404458762415) (lf 131404458762415)) (node (lf 8560226109437932765320) (lf 927841584031383592) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 136905372803301) (lf 116010825252920) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 7600842271574514024582) (lf 3408201) (lf 7231979457584931782704) (lf 7600842271574514024582)) (node (lf 134152768077972) (lf 1116979577059786776) (lf 134152768077972) (lf 134152768077972)) (node (lf 62128917192781) (lf 1008916279237279816) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192090799) (lf 8560081958509419560968) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 2080563215) (lf 3277173) (lf 1071964470836232252) (lf 2080563215)) (node (lf 105015911211163) (lf 927851479636181016) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510288921) (lf 8855446061760190873654) (lf 6510288921) (lf 6510288921)) (node (lf 13724936103172250681444) (lf 792711603769704462) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 57728185999397) (lf 107214061027368) (lf 57728185999397) (lf 57728185999397)) (node (lf 4362543153) (lf 7822239229252087496734) (lf 4362543153) (lf 4362543153)) (node (lf 1876131) (lf 8855446073854818779212) (lf 1876131) (lf 1876131)) (node (lf 2056379) (lf 7674611236765148987428) (lf 2056379) (lf 2056379)))) (node (node (node (lf 2751668233) (lf 3162407) (lf 9003074048749571244070) (lf 2751668233)) (node (lf 8781505959233624260750) (lf 1080971125838446656) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100344827939109294114947140) (lf 1135012667535654952) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16846266603) (lf 6493893499862860808200) (lf 16846266603) (lf 16846266603))) (node (node (lf 12013707411) (lf 3473749) (lf 9003074054247129382960) (lf 12013707411)) (node (lf 105015777091751) (lf 100067101294616) (lf 105015777091751) (lf 105015777091751)) (node (lf 132506252353737) (lf 1135030262943416416) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129856946257) (lf 8781478916191355863048) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 532505) (lf 3506557) (lf 7674728344649111994430) (lf 532505)) (node (lf 35738356244527) (lf 1008922871206674456) (lf 35738356244527) (lf 35738356244527)) (node (lf 1810635) (lf 9150593969139103825978) (lf 1810635) (lf 1810635)) (node (lf 16980549861) (lf 1071934784022216718) (lf 16980549861) (lf 16980549861))) (node (node (lf 129205167038635) (lf 136350381572136) (lf 129205167038635) (lf 129205167038635)) (node (lf 1613893) (lf 7600923336363444011038) (lf 1613893) (lf 1613893)) (node (lf 7047258149) (lf 9298276037806919712880) (lf 7047258149) (lf 7047258149)) (node (lf 139105000128732) (lf 828752499980042276) (lf 139105000128732) (lf 139105000128732))))) (node (node (node (node (lf 1204359) (lf 70926620958785) (lf 1044925282094219300) (lf 1204359)) (node (lf 34637904994347) (lf 138551552737404) (lf 34637904994347) (lf 34637904994347)) (node (lf 57729259987013) (lf 8265096195010743402526) (lf 57729259987013) (lf 57729259987013)) (node (lf 7986815079) (lf 950356289404665892) (lf 7986815079) (lf 7986815079))) (node (node (lf 11476787339) (lf 3277107) (lf 8560145027595900534826) (lf 11476787339)) (node (lf 1080969475564880044) (lf 1008919579315667022) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 100949364644900102929432590) (lf 1135039055815114792) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104127639757) (lf 8560027915313891016712) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 12282159251) (lf 3162467) (lf 1044936275599523896) (lf 12282159251)) (node (lf 31339772715033) (lf 1116988373152940056) (lf 31339772715033) (lf 31339772715033)) (node (lf 134704470204565) (lf 8855355985369596788782) (lf 134704470204565) (lf 134704470204565)) (node (lf 111225898279995991730552880) (lf 882780302345797640) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 30239724216359) (lf 113262784528408) (lf 1062963869859545168) (lf 30239724216359)) (node (lf 12953575599) (lf 1080950779504033822) (lf 12953575599) (lf 12953575599)) (node (lf 14832804045) (lf 8855392024062220468288) (lf 14832804045) (lf 14832804045)) (node (lf 70926621024313) (lf 747678906030800916) (lf 70926621024313) (lf 70926621024313)))) (node (node (node (lf 10000343173) (lf 3293449) (lf 792724802472640550) (lf 10000343173)) (node (lf 61027123585063) (lf 878304194132918326) (lf 61027123585063) (lf 61027123585063)) (node (lf 119311039013061) (lf 864786790262095912) (lf 119311039013061) (lf 119311039013061)) (node (lf 66528037642281) (lf 950373881993625642) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 96217938911371) (lf 3211583) (lf 7010591507102250238000) (lf 96217938911371)) (node (lf 12416606373) (lf 86864103194648) (lf 12416606373) (lf 12416606373)) (node (lf 53331750412365) (lf 927843789363068986) (lf 53331750412365) (lf 53331750412365)) (node (lf 9298240007368015970476) (lf 6494019600652427411464) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1302683) (lf 3260783) (lf 1071957874974769208) (lf 1302683)) (node (lf 1531963) (lf 1008908577555300376) (lf 1531963) (lf 1531963)) (node (lf 1728663) (lf 7379562420672666271798) (lf 1728663) (lf 1728663)) (node (lf 1085498367650955440) (lf 7010501416418004992014) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 22542605918217) (lf 864780749256523806) (lf 22542605918217) (lf 22542605918217)) (node (lf 70922862583869) (lf 6862972508620426952734) (lf 70922862583869) (lf 70922862583869)) (node (lf 15101264080) (lf 8265096218100487585864) (lf 15101264080) (lf 15101264080)) (node (lf 1121531563521802424) (lf 6789149506826970382372) (lf 1121531563521802424) (lf 1121531563521802424)))) (node (node (node (lf 10134560903) (lf 3522841) (lf 91268055531558) (lf 10134560903)) (node (lf 131403384971431) (lf 900825489529700416) (lf 131403384971431) (lf 131403384971431)) (node (lf 1663051) (lf 1116992771199516712) (lf 1663051) (lf 1663051)) (node (lf 9150666052579048063176) (lf 130856044576828) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 401423) (lf 3391821) (lf 7674728336952530599984) (lf 401423)) (node (lf 34638441930803) (lf 100059182333976) (lf 34638441930803) (lf 34638441930803)) (node (lf 6510223433) (lf 1008918478260535372) (lf 6510223433) (lf 6510223433)) (node (lf 16175194319) (lf 6789203534629336137736) (lf 16175194319) (lf 16175194319))) (node (node (lf 105014031999119) (lf 3408249) (lf 1071971067906097212) (lf 105014031999119)) (node (lf 855786745484361882) (lf 1117002666804314136) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15101272277) (lf 7379562422871689527354) (lf 15101272277) (lf 15101272277)) (node (lf 139104933028083) (lf 9002803819577788989454) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 57727649128457) (lf 107214866432040) (lf 57727649128457) (lf 57727649128457)) (node (lf 96718788228421268288241712) (lf 9297978755151535980574) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1892515) (lf 9298239989218691383372) (lf 1892515) (lf 1892515)) (node (lf 68727732019261) (lf 7010555471708161441828) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 79791760605869319544422404) (lf 3309863) (lf 7674638261661448142890) (lf 79791760605869319544422404)) (node (lf 62125695688745) (lf 1135014321366990912) (lf 62125695688745) (lf 62125695688745)) (node (lf 12249124504285802504260) (lf 1080973869248479272) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 16040943819) (lf 7231763262812585050120) (lf 16040943819) (lf 16040943819))) (node (node (lf 1220629) (lf 3408215) (lf 8707691962986127622194) (lf 1220629)) (node (lf 135802102669479) (lf 112161729380376) (lf 135802102669479) (lf 135802102669479)) (node (lf 1080987069898670284) (lf 6863008546213539004462) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 62129856913457) (lf 882780298319200264) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 303139) (lf 3342721) (lf 8781587032269226901566) (lf 303139)) (node (lf 35738356146207) (lf 1080987063388209176) (lf 35738356146207) (lf 35738356146207)) (node (lf 2056403) (lf 8265042170506912530496) (lf 2056403) (lf 2056403)) (node (lf 2023543) (lf 855762003116408846) (lf 2023543) (lf 2023543))) (node (node (lf 8633859947400709554314) (lf 100067102187574) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 97926681115941660810297348) (lf 9150449838557864919070) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852564549) (lf 950356287525617672) (lf 7852564549) (lf 7852564549)) (node (lf 16846348479) (lf 1044925280483246116) (lf 16846348479) (lf 16846348479)))))) (node (node (node (node (node (lf 548869) (lf 16779165886) (lf 7231979450987862016036) (lf 548869)) (node (lf 130304007577771) (lf 109964250415176) (lf 130304007577771) (lf 130304007577771)) (node (lf 7822338331541218279556) (lf 8855337962174994251806) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638241477) (lf 936823494854443016) (lf 15638241477) (lf 15638241477))) (node (node (lf 13422895238) (lf 3244331) (lf 801734200750653482) (lf 13422895238)) (node (lf 62126769446953) (lf 1008916280780783688) (lf 62126769446953) (lf 62126769446953)) (node (lf 15906513101) (lf 1080976068271767592) (lf 15906513101) (lf 15906513101)) (node (lf 1941613) (lf 9002650693891923230728) (lf 1941613) (lf 1941613))) (node (node (lf 1220755) (lf 3391835) (lf 1062947375842558002) (lf 1220755)) (node (lf 105015642742935) (lf 136350985551896) (lf 105015642742935) (lf 105015642742935)) (node (lf 1745107) (lf 7379562416274619760686) (lf 1745107) (lf 1745107)) (node (lf 62129722695761) (lf 1098953083654209544) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1368227) (lf 11544059928) (lf 8560226106682844512324) (lf 1368227)) (node (lf 96111964126363120197550110) (lf 1135043453861691416) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1126020867216195738) (lf 7822338327135587500096) (lf 1126020867216195738) (lf 1126020867216195738)) (node (lf 16712130791) (lf 8707800029585975410702) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 1597579) (lf 3219847) (lf 7010528451209908797478) (lf 1597579)) (node (lf 61026184060967) (lf 918829992434565166) (lf 61026184060967) (lf 61026184060967)) (node (lf 57729796874249) (lf 9298167906335885885470) (lf 57729796874249) (lf 57729796874249)) (node (lf 6912794663) (lf 950356289538883622) (lf 6912794663) (lf 6912794663))) (node (node (lf 1417349) (lf 3506487) (lf 8560226092389193351210) (lf 1417349)) (node (lf 63225878470707) (lf 1080980471888609364) (lf 63225878470707) (lf 63225878470707)) (node (lf 131405666967695) (lf 864791195556511798) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507057823917) (lf 6494001586253917896712) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 31337759301653) (lf 3228009) (lf 8707718987882426777656) (lf 31337759301653)) (node (lf 66524816023577) (lf 927841584031383576) (lf 66524816023577) (lf 66524816023577)) (node (lf 974937) (lf 8855446057362144362542) (lf 974937) (lf 974937)) (node (lf 132507192074449) (lf 936823497874341896) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 88859811120685952352403462) (lf 131954482479128) (lf 1062977063999078504) (lf 88859811120685952352403462)) (node (lf 12819325103) (lf 837764099294576670) (lf 12819325103) (lf 12819325103)) (node (lf 2072797) (lf 9298167925027583557696) (lf 2072797) (lf 2072797)) (node (lf 113643749955258445145505848) (lf 855765297222090772) (lf 113643749955258445145505848) (lf 113643749955258445145505848)))) (node (node (node (lf 1613957) (lf 3522833) (lf 7674674288259443916838) (lf 1613957)) (node (lf 105015240155307) (lf 1080971125167358006) (lf 105015240155307) (lf 105015240155307)) (node (lf 128106595131529) (lf 1008901980485435432) (lf 128106595131529) (lf 128106595131529)) (node (lf 108807456308923179341512744) (lf 116009886285866) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 113811198697607) (lf 3178821) (lf 882802288551755824) (lf 113811198697607)) (node (lf 16443138197) (lf 864777994168942616) (lf 16443138197) (lf 16443138197)) (node (lf 5436465225) (lf 918839888643194944) (lf 5436465225) (lf 5436465225)) (node (lf 13503521126143666995278) (lf 7674611221371986198536) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 10671579275) (lf 3441009) (lf 1062953972912341052) (lf 10671579275)) (node (lf 33539064487979) (lf 927847081589604376) (lf 33539064487979) (lf 33539064487979)) (node (lf 1777753) (lf 9150449851752004452406) (lf 1777753) (lf 1777753)) (node (lf 16846332147) (lf 6789149494732342476814) (lf 16846332147) (lf 16846332147))) (node (node (lf 31338833174537) (lf 954870333990141982) (lf 31338833174537) (lf 31338833174537)) (node (lf 70922862583857) (lf 8264925058224903012382) (lf 70922862583857) (lf 70922862583857)) (node (lf 942183) (lf 9298239987019668127816) (lf 942183) (lf 942183)) (node (lf 8389615675) (lf 8560036937906308562980) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 13355835527) (lf 3490079) (lf 8560172046994641551398) (lf 13355835527)) (node (lf 131404458746023) (lf 927847087293972544) (lf 131404458746023) (lf 131404458746023)) (node (lf 13893197963) (lf 900825483422728232) (lf 13893197963) (lf 13893197963)) (node (lf 1117024664621449416) (lf 104462195253310) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 5436219401) (lf 3440975) (lf 8781587024572645507120) (lf 5436219401)) (node (lf 34638307680295) (lf 113254932480024) (lf 34638307680295) (lf 34638307680295)) (node (lf 132505178595533) (lf 1117005968829251662) (lf 132505178595533) (lf 132505178595533)) (node (lf 16040911055) (lf 801715509052981256) (lf 16040911055) (lf 16040911055))) (node (node (lf 855771350710796430) (lf 3187075) (lf 1099005860212703292) (lf 855771350710796430)) (node (lf 68723839311931) (lf 1080976068271767576) (lf 68723839311931) (lf 68723839311931)) (node (lf 16711885001) (lf 8855301948771138011194) (lf 16711885001) (lf 16711885001)) (node (lf 16443662549) (lf 8707691943194918322190) (lf 16443662549) (lf 16443662549))) (node (node (lf 10994736881380318601250) (lf 112163272884264) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 12953567408) (lf 7822257243650597011486) (lf 12953567408) (lf 12953567408)) (node (lf 1990819) (lf 8855446078252865290324) (lf 1990819) (lf 1990819)) (node (lf 68727329366077) (lf 7010564478907416199204) (lf 68727329366077) (lf 68727329366077))))) (node (node (node (node (lf 77978150488493595035746308) (lf 70926889590881) (lf 8560226089090658467876) (lf 77978150488493595035746308)) (node (lf 11879686309) (lf 123156846370912) (lf 11879686309) (lf 11879686309)) (node (lf 5302198343) (lf 7822338308443889827870) (lf 5302198343) (lf 5302198343)) (node (lf 15906676901) (lf 116007604584456) (lf 15906676901) (lf 15906676901))) (node (node (lf 2885902347) (lf 3522863) (lf 855777391849996330) (lf 2885902347)) (node (lf 106114751783085) (lf 927853686511222860) (lf 106114751783085) (lf 106114751783085)) (node (lf 8707854109071898132676) (lf 1080980466318344232) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13429788193594314408036) (lf 7674512142180183867400) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 1745045) (lf 3375457) (lf 855781794325708850) (lf 1745045)) (node (lf 9076626847213796245654) (lf 864786790262095896) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1744981) (lf 8265006131814288850990) (lf 1744981) (lf 1744981)) (node (lf 62129722499121) (lf 8560145008904202862600) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1315073083908046852) (lf 102265520603160) (lf 9003056050843736145988) (lf 1315073083908046852)) (node (lf 106115691405487) (lf 837756396002148382) (lf 106115691405487) (lf 106115691405487)) (node (lf 6241820749) (lf 9298077853035035983936) (lf 6241820749) (lf 6241820749)) (node (lf 2023655) (lf 8781695092272004923406) (lf 2023655) (lf 2023655)))) (node (node (node (lf 1409359877) (lf 3326211) (lf 6789194543922755797030) (lf 1409359877)) (node (lf 34637770743847) (lf 1008901984982138926) (lf 34637770743847) (lf 34637770743847)) (node (lf 99135754527527676485861384) (lf 95669054717992) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15638257831) (lf 1098994318696153126) (lf 15638257831) (lf 15638257831))) (node (node (lf 1171471) (lf 3309881) (lf 9003074050948594499626) (lf 1171471)) (node (lf 11289920815357025861650) (lf 1117015865977405536) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1071971074416656582) (lf 954863188104085558) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 139104127590605) (lf 7010510420318724866056) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 31337759285257) (lf 3195245) (lf 8560226100085774745656) (lf 31337759285257)) (node (lf 11511308769138242404376) (lf 1116992771199516696) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 103367511432038938879508502) (lf 9298239972726016966702) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 132507057856689) (lf 1044909888931430408) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 819750800901554310) (lf 89620801191966) (lf 1099008060041363564) (lf 819750800901554310)) (node (lf 12819292319) (lf 927836091842150430) (lf 12819292319) (lf 12819292319)) (node (lf 1843297) (lf 7600977402648716738632) (lf 1843297) (lf 1843297)) (node (lf 136905775456441) (lf 1062930883168141332) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 1105927) (lf 3277077) (lf 855775192826740774) (lf 1105927)) (node (lf 97318524477583) (lf 927848738104918074) (lf 97318524477583) (lf 97318524477583)) (node (lf 128107668906121) (lf 837769590141796392) (lf 128107668906121) (lf 128107668906121)) (node (lf 136905372803303) (lf 950373882396278832) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 927837190347636870) (lf 3293509) (lf 1071953475719888944) (lf 927837190347636870)) (node (lf 16443023509) (lf 954849988058529816) (lf 16443023509) (lf 16443023509)) (node (lf 53331750395977) (lf 1116998272247857216) (lf 53331750395977) (lf 53331750395977)) (node (lf 13503521126143398363182) (lf 7010555456314998652936) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1810581) (lf 3178869) (lf 936856480001851452) (lf 1810581)) (node (lf 105015911276715) (lf 1116998268757737496) (lf 105015911276715) (lf 105015911276715)) (node (lf 5973385241) (lf 9150503894947532996662) (lf 5973385241) (lf 5973385241)) (node (lf 9224480056519836713138) (lf 747675612059320334) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 26940786647049) (lf 1116999920575774750) (lf 26940786647049) (lf 26940786647049)) (node (lf 4362575921) (lf 6863008537417445982238) (lf 4362575921) (lf 4362575921)) (node (lf 1925349) (lf 9150512914241415659596) (lf 1925349) (lf 1925349)) (node (lf 16980598971) (lf 6567806592340562624548) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 1122313) (lf 3260709) (lf 936839990548758566) (lf 1122313)) (node (lf 8781442908838841073806) (lf 1008911880586788928) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 59928551710789) (lf 1008911876090232872) (lf 59928551710789) (lf 59928551710789)) (node (lf 7449960491) (lf 6051171642093026263048) (lf 7449960491) (lf 7449960491))) (node (node (lf 1543675923) (lf 3375445) (lf 9003056039848619868208) (lf 1543675923)) (node (lf 93696104730989123407757334) (lf 136347495235608) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 123709085556937) (lf 1135023665873649748) (lf 123709085556937) (lf 123709085556937)) (node (lf 1974385) (lf 7674674271766769500168) (lf 1974385) (lf 1974385))) (node (node (lf 532511) (lf 3416479) (lf 129750962896956) (lf 532511)) (node (lf 173731159212093) (lf 1008919572671741976) (lf 173731159212093) (lf 173731159212093)) (node (lf 1007691) (lf 8265060181606887161914) (lf 1007691) (lf 1007691)) (node (lf 16712114405) (lf 936826793187835918) (lf 16712114405) (lf 16712114405))) (node (node (lf 102816082665643) (lf 123158389325864) (lf 102816082665643) (lf 102816082665643)) (node (lf 1614019) (lf 9297996769550045495326) (lf 1614019) (lf 1614019)) (node (lf 7315726437) (lf 9150666047623862812768) (lf 7315726437) (lf 7315726437)) (node (lf 114852675792886373586534460) (lf 7674674287159932289060) (lf 114852675792886373586534460) (lf 114852675792886373586534460))))) (node (node (node (node (lf 1335429) (lf 70926889394241) (lf 8707908128071660404772) (lf 1335429)) (node (lf 1062946280693907620) (lf 136350985904248) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 15503843527) (lf 7822347315643144585246) (lf 15503843527) (lf 15503843527)) (node (lf 9003074085041038983332) (lf 950352989795991572) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1400971) (lf 3162419) (lf 1062942977796046890) (lf 1400971)) (node (lf 105564995961004) (lf 1117004870861127756) (lf 105564995961004) (lf 105564995961004)) (node (lf 100949364644900102929465414) (lf 1117015860944044072) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 139104396091627) (lf 738665109706276872) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 3691192343) (lf 3490145) (lf 855785088431390776) (lf 3691192343)) (node (lf 35737953558569) (lf 954858784151683096) (lf 35737953558569) (lf 35737953558569)) (node (lf 102762089264516544363790356) (lf 8265042160611307880494) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 70926083956785) (lf 8560172030501967134728) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 15369347237) (lf 109962102112280) (lf 8781695128555888640080) (lf 15369347237)) (node (lf 106115691372703) (lf 927828389891735582) (lf 106115691372703) (lf 106115691372703)) (node (lf 15101305037) (lf 9150512907644345892928) (lf 15101305037) (lf 15101305037)) (node (lf 70926621122665) (lf 1098956382994857998) (lf 70926621122665) (lf 70926621122665)))) (node (node (node (lf 4630683653) (lf 3514795) (lf 7674638259462424887334) (lf 4630683653)) (node (lf 61027123585067) (lf 1135002774548742190) (lf 61027123585067) (lf 61027123585067)) (node (lf 128107132035271) (lf 131952938975272) (lf 128107132035271) (lf 128107132035271)) (node (lf 9076870068535266164902) (lf 116009885728810) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 5301854223) (lf 3277117) (lf 8707664940288851722288) (lf 5301854223)) (node (lf 12550824083) (lf 1135039058432458864) (lf 12550824083) (lf 12550824083)) (node (lf 1071970524325265550) (lf 1135007173199233078) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 9298240007368016167116) (lf 8781397851398063046664) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1269787) (lf 3162479) (lf 1044936277210497080) (lf 1269787)) (node (lf 136902151184567) (lf 918836583665713176) (lf 136902151184567) (lf 136902151184567)) (node (lf 1777815) (lf 8855274924974350483510) (lf 1777815) (lf 1777815)) (node (lf 1085498367919587504) (lf 666610814203101198) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 8486322024707295297670) (lf 819744752982736926) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 35738356260921) (lf 1116987276192055326) (lf 35738356260921) (lf 35738356260921)) (node (lf 123709823844560) (lf 9298077857433082495048) (lf 123709823844560) (lf 123709823844560)) (node (lf 136904835801273) (lf 6272640672762163413028) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 2617434119) (lf 3424537) (lf 1062940778772791334) (lf 2617434119)) (node (lf 131403519221903) (lf 1135009371618508858) (lf 131403519221903) (lf 131403519221903)) (node (lf 8560262138234951729288) (lf 954863182198259752) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 132506789388489) (lf 116011630624828) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 122889) (lf 3424585) (lf 7674701315354766327856) (lf 122889)) (node (lf 134152365310100) (lf 1134993975837704216) (lf 134152365310100) (lf 134152365310100)) (node (lf 6510223437) (lf 1080973873275338824) (lf 6510223437) (lf 6510223437)) (node (lf 16175194343) (lf 8707655911099364409352) (lf 16175194343) (lf 16175194343))) (node (node (lf 4228112399) (lf 3309941) (lf 107760730013756) (lf 4228112399)) (node (lf 138001528610987) (lf 954873077803057176) (lf 138001528610987) (lf 138001528610987)) (node (lf 8120901705) (lf 9150593966940080570422) (lf 8120901705) (lf 8120901705)) (node (lf 13724918087124272316500) (lf 7010555459613533536270) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 57727112224777) (lf 100066497314856) (lf 57727112224777) (lf 57727112224777)) (node (lf 70922862534705) (lf 8264961087021922041886) (lf 70922862534705) (lf 70922862534705)) (node (lf 1925351) (lf 9150593979034708475980) (lf 1925351) (lf 1925351)) (node (lf 16846315707) (lf 6567833613938326896676) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 4899151881) (lf 3211559) (lf 6567833617236861780010) (lf 4899151881)) (node (lf 1450033) (lf 1116998271643877440) (lf 1450033) (lf 1450033)) (node (lf 12249052440094493458500) (lf 918844280247222312) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 15906726091) (lf 6789041405042750504968) (lf 15906726091) (lf 15906726091))) (node (node (lf 12013723795) (lf 3490133) (lf 1062946277673500720) (lf 12013723795)) (node (lf 105015777091735) (lf 102266124582936) (lf 105015777091735) (lf 105015777091735)) (node (lf 8855446076609906966728) (lf 1117024660526923888) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 62129856946225) (lf 9002839845076273135624) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 794649) (lf 3539325) (lf 8560172060188781084734) (lf 794649)) (node (lf 35738356244511) (lf 1080980466318344216) (lf 35738356244511) (lf 35738356244511)) (node (lf 2056413) (lf 7527172407557188288576) (lf 2056413) (lf 2056413)) (node (lf 16980549845) (lf 1098956382189092878) (lf 16980549845) (lf 16980549845))) (node (node (lf 129205167055019) (lf 136352529055784) (lf 129205167055019) (lf 129205167055019)) (node (lf 46734412161093) (lf 7822284265248361283614) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852630117) (lf 116009886015530) (lf 7852630117) (lf 7852630117)) (node (lf 139105000063196) (lf 855774093315112996) (lf 139105000063196) (lf 139105000063196))))) (node (node (node (node (lf 1335431) (lf 70926084087873) (lf 8781713118765142343716) (lf 1335431)) (node (lf 26941189349391) (lf 837765199141748782) (lf 26941189349391) (lf 26941189349391)) (node (lf 57729796874309) (lf 8855392005370522796062) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047274567) (lf 116009483075620) (lf 7047274567) (lf 7047274567))) (node (node (lf 13624270987) (lf 3359031) (lf 8707718980185845383210) (lf 13624270987)) (node (lf 131954281685166) (lf 1080977173353726030) (lf 131954281685166) (lf 131954281685166)) (node (lf 100949364644899552838074382) (lf 1135043453861691432) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 139104127639725) (lf 8707601867903835865096) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10671546503) (lf 3228003) (lf 1062950674377441336) (lf 10671546503)) (node (lf 66524279136297) (lf 1135002771930857496) (lf 66524279136297) (lf 66524279136297)) (node (lf 9003002018649834406084) (lf 8265069182209072152622) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 111225898279994892218925104) (lf 8560226073697495678984) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 88858040197222780681601030) (lf 116561319460888) (lf 1071971069114302544) (lf 88858040197222780681601030)) (node (lf 12953575583) (lf 1116979577059868702) (lf 12953575583) (lf 12953575583)) (node (lf 16980353237) (lf 9150539929242110165056) (lf 16980353237) (lf 16980353237)) (node (lf 113643749955258445950943320) (lf 792714902304587796) (lf 113643749955258445950943320) (lf 113643749955258445950943320)))) (node (node (node (lf 11074084997) (lf 3375377) (lf 801731997163995174) (lf 11074084997)) (node (lf 61026049777679) (lf 900827140072210486) (lf 61026049777679) (lf 61026049777679)) (node (lf 128107132035269) (lf 900815587817930792) (lf 128107132035269) (lf 128107132035269)) (node (lf 62129453998121) (lf 1044951123436044330) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 113810124955787) (lf 3350935) (lf 8560118009296671146032) (lf 113810124955787)) (node (lf 12416606357) (lf 94568603435032) (lf 12416606357) (lf 12416606357)) (node (lf 62127843434573) (lf 1008908582655885370) (lf 62127843434573) (lf 62127843434573)) (node (lf 9298226494919463764140) (lf 6789167505832317108232) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1269907) (lf 3285391) (lf 1098979472739041336) (lf 1269907)) (node (lf 34638710399027) (lf 1116994970222805016) (lf 34638710399027) (lf 34638710399027)) (node (lf 2023623) (lf 7527136373262611120182) (lf 2023623) (lf 2023623)) (node (lf 1085497268139327664) (lf 7674584203072756809742) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 57727112241189) (lf 878307491057238046) (lf 57727112241189) (lf 57727112241189)) (node (lf 35738356228145) (lf 7084333437505344225310) (lf 35738356228145) (lf 35738356228145)) (node (lf 843877) (lf 8855392028460266979400) (lf 843877) (lf 843877)) (node (lf 9187586568371679461560) (lf 747687702123823140) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 11208302727) (lf 3359007) (lf 7674701309857208188966) (lf 11208302727)) (node (lf 105015105904783) (lf 900825483422752832) (lf 105015105904783) (lf 105015105904783)) (node (lf 5302231115) (lf 1135007169977434152) (lf 5302231115) (lf 5302231115)) (node (lf 1117024664621465828) (lf 134154579509308) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 663567) (lf 3457357) (lf 8560172052492199690288) (lf 663567)) (node (lf 31339772796967) (lf 102258474024984) (lf 31339772796967) (lf 31339772796967)) (node (lf 7583965257) (lf 1080976072298594380) (lf 7583965257) (lf 7583965257)) (node (lf 16175194287) (lf 801715504489578504) (lf 16175194287) (lf 16175194287))) (node (node (lf 87421510402190) (lf 3424633) (lf 1098992666072973372) (lf 87421510402190)) (node (lf 1126004372998078634) (lf 1135017065582231576) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 14564368585) (lf 7527136375461634375738) (lf 14564368585) (lf 14564368585)) (node (lf 136905641320661) (lf 792711608333107214) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 57728185999369) (lf 105564055535656) (lf 57728185999369) (lf 57728185999369)) (node (lf 106115691389105) (lf 7084387480700872769566) (lf 106115691389105) (lf 106115691389105)) (node (lf 1990891) (lf 9298276018015710412876) (lf 1990891) (lf 1990891)) (node (lf 70926889558125) (lf 7674638258362913259556) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 9195012228) (lf 3326247) (lf 8707655929791062081578) (lf 9195012228)) (node (lf 4362477615) (lf 918844286085726280) (lf 4362477615) (lf 4362477615)) (node (lf 14027432139) (lf 1117002666804314152) (lf 14027432139) (lf 14027432139)) (node (lf 16040943787) (lf 7674485120582419595272) (lf 16040943787) (lf 16040943787))) (node (node (lf 1243006692703223812) (lf 3424599) (lf 828760196561436722) (lf 1243006692703223812)) (node (lf 105015642841255) (lf 113261241024536) (lf 105015642841255) (lf 105015642841255)) (node (lf 1080987069898670280) (lf 7084369475098456277038) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 70926084202577) (lf 936823494652952584) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 319523) (lf 89620801110040) (lf 936853184688291902) (lf 319523)) (node (lf 34638576148527) (lf 1117015860944044056) (lf 34638576148527) (lf 34638576148527)) (node (lf 1728667) (lf 8855337980866691924032) (lf 1728667) (lf 1728667)) (node (lf 8121147447) (lf 7674728318260832927758) (lf 8121147447) (lf 8121147447))) (node (node (lf 8633913990596238000266) (lf 107214598930486) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 97926681115943859833552900) (lf 9298023791147809767454) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852564517) (lf 828737103797354504) (lf 7852564517) (lf 7852564517)) (node (lf 16846282943) (lf 1062939679261163556) (lf 16846282943) (lf 16846282943)))))))
set_option maxRecDepth 524288 in
private def p38358 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x48e635b921f8cea19dc2c349519d8e3b4c901821d05fe3c32428c28d104721d44b388908eaf079c33682151e410cbe43b82e392d22212156c20f05c60cbc786824d030a0ab4917432f85c648e491f832e855b0ab474786131e4a083c171921d0c121154428921f1dde3c7c3cd85ed0b9a48a476392391e2a00dc1f68185036206cc02780651cfe023491d923d1e1a0bfc77080f10e86003c3ab8951104548ee16d82ad1d1e184c792820f05c64874304845510a2487c7778f1f0f3617b491c832f1e1a0bfc91d5229830a091492081990b9a173c9145239841e06140c081831d8e3b841229241033217342e781b1056248e2920c011002606cc2eb81fca47f083c0c2833d247a3b1c122923903f2173c0098198a47b0d0477f5239848a07ea197c2ad041e487478a884b1e4a487c7778185008a0664304860f1e3e3c843cd9239065e3bfa91dcee10e8648ec3ab889712a3259c4a7432f9d1e144c2fe8eef076e1f9c3ad8951104e22a48db832ea473183c79085cd10963c94171820f243e3bbc0c282db036a06c40328219048a39fc7638eff011a0edc3f3923906d548ee07882a8a42708bc7638219047a08ec90948338c2620ca91cc1e5246f48b44585231830a066278cd1b701fd0b8e1718f251097184c1078833830a48ba22dc2c51dc10b8e758820f030a116c17192311e3d0b8e77f82e3083b1f8479342e587962be2171c20f243e3bbc0e486210f3617c41568e8f1096192420d88510eb6253c4128875041e487c777879b0be20ab474781c90c42212c324841b10a21d6c4aa882b119a191417282e3246e108c20e8f1488470fbc0268615081110761568e8f08362144107921f1dde07242f88e0b1c0e0fb41fa8037084610741ff852f11fe20cc4738f19115e3c8278cc9370dde1884705860f0d7619a433986791e463b1c78c885f0da2117c24c5237855a3a3c23592371e2a0fb401b83fea46f22bc2458f20915f1c1479348518a1e144c78a83ef009a1854205484b841e487c777879b0be20ab47478925104e24bc4a8875b0eaa143c28985c91e2a0fbc0268615081a11ac24586931e41116e75882ad1d1e083c90f8eef243a3c541f685fd006e144c91a8f1f0f3618840e492370eb61f6c22d8875104a231c49183ff0c8a11ac377868b0d7a3c8222dceef039218840bf8e8f0342116c10c800b10a21bbc3228925104e212c8db810090a33a3c7778299076a0cb48db88af020220b64168850a46f0724310817f129e2544412882710ea22a449281a1065a191410c83b50dde0a6291ac20f24670614918c609245f01140cc522d92ce220a156c20f030a01241568f210c1e0662915c87712d22262156c049041e487c777818505860b3c77f8ee11e4a1f9c0c187430bee06642e685cf0c123c7c3cd8755129e209443a8897055a3ac491582ab067a0d1c763809703fd48ae16d82dd0362093478642ad8306072416f845b00160ab2914c1b3003607f2913c55f244b1684291522392b2232a90fc185243a3c5490f8013005a012474782bd05963b847928eff030603c43a18513020621244128897055e0cf41a3833f1d8e3c34910c24703f1487e90e8f15030a066416482bd0596173c2f6860f1d1e3b847928eff1e4203c428981830e861f9c3ac894f104a225c157833d068e0cfc7638f0d048e07ea90ec185009a18540cc521b926248664ac886ca42f17ec01a8194a42b1a0c05081fea42739fc791809d0cfe07f2908c88312ce24b2360c5950aba16da35ec6bd0b9e1b0242fc18100aa08c40d140d392f2217a068c0d10036034a904d209242236cc2608dbaa42313642668daea41f0c9418d832715b9483618f83291641482e77f8f27079a3bba904c4df09a6131c6e64ebd8f2e3af2903c0530c42068a767c3ed00720ffc1fd8ecf083e144c7474ecf9e4a107c78d4c39987218fc66c4ec3993a326c3a98c8e9d7b1c143ef8df491b323647528ebd04463b0a46cc8d91d5e087475348d9845e086c767485b8142161a41bc09d0cf20802333c6671726302431e8c06906b258c4b28835106e236442d842d0a5a04d2902c94b11b1480e7588ed304363b1a78cd20304663c8c20f8f18a4073b1c20f8ec48ccf199c5cf863b1739199e31f86411851199633385cd0cc948060e281b91d3947fe2b285b8a3fb139423184b0a3f704f40af51f984ba47d28fbc443086615128fac67f0dd947ce34081fc8faf1f643eb85eaa3e3051c015445b8c42069222ac45b0a6611528f7c3ef0a3a184420651ed843202d48f451eb8cfa19ec2c351e9958202e456651e7827e050401551e5922219364b788f08c9719342df864aa3c725bc488447788be11da233c467096d47862a287fd0b0d23ae41b88eaa3bf104423184e3096147763e791db83de0d8a8ecc4110969475e3ea880689df13bc8eac5970b69474e7538ecb03923b528e8c67f04010d7e0fc81fd02861a04341858686bb0d7c2c2835ca39f19b434751cd8c3619bc36551cb8dc61b9406751c984d206da8e3c6050cb91a7634e86af8d5e17aa8e2c69f0d6217aa8e1c14902c147062ad83210f4546fe37d86f522c546ee8dd817b237b05bc61251bb97fa05c46d251b9827a05828dbce8f025a3bba8dacf231e421bdc76940998b1616a426b85550b65025604a80990b0d46ce0c082370682079a8d8c17d0325) (ReplayFast.packedGroup 6 0x21b40ca40579da6015c926833d250a086493b8ec70eb24a340808e9b0c6218bc7918f1f0bea4a0293bced300ae4934942821904ba09647918f0d1dfe49dc3808f26a50b0bcc0c58759035d4a060808e9b02fa0884337928503cd1d6619e81011d36019473f8eff0eb221a4436896712b2220c45a92811d8e087c0469278a50b221c4ac886d0321493602b82f30316493494285d903614a160c582f3057600740d752738316175c2ef81b7003a0aea926ced300ae0bcc703818b1c124a44947801d00d601a403282bb1cfe17443a58eff0a8a1d644348967110649347638259250a3c343db927324ed4a46769805705e6381c0808e9b02fa18c43178f231e3e4a1437e85f51d8e064477f927710d23c344b38265110639fc926c08d24994a3e02b82f3031606d2946ceff05e6062c3ac886912ce220c926808d1cfe4724132928b9e463c348d9c66f23654a1678f8ed300ae0bcc703825d04b23c8c78686fd1dfe49de3ac83b924b321ac924828ca49b040474d817d03d249e43378341249a3c8a703c18b0432381c705c01b004606dc2ec82ba9c0f08640c58e07036e007403282bb1cfe177c10f92769c0f08642eb863104023c8c1108ec680af3b4c0c58eb100ae08641129203044e088c73f8f231e1a027433f834f0401015e02b896710d21d660808e9b0a220b04792445b8c16040474d802d007200d478a8e8f07de147422d451182fa17fc0c840579d620c54151818b02023a6c0be887511060afc1608e8f1dfe3c9401a818f10da2564498928524b23b1c941834b06820d24945841d02023a6c0be8035031e21bc49f89550bfe382c703928d03d217142e486710342068c3aa875900ae1dfc28882ed0ae222844b78906a51b040474d85ff02fa00240d185c70c421d6478f85130c063c540238756a517040474d85ff1da63c843f391cf0e1a3c9a92cc1011d3605f477f8035031e21b44ac89310bfe4a2c33f867924b24a22945ceff02023a6c0be8ed3006a063c4368959116a24c42ff809703fe08041068f210fce4a241308f0d07720dba944cf211e4646d4943c66b0d1d4a160808e9b02fa3b4c7478035031e21b44ac88b51d620cf494192811d8d4a0e441887503ce07942e2800903454a0619e834f1e1a0ee41b4527f867a040474d817d24763b1c1a78f0d1dfe0ee43f3836aa4fb21b493dc959116a0da293cc17d03c949de1008ec6a4eb1bbc35b52738dde197a938c55f0a8949be3d98eeea4db47dc33047ab8e421982182c62f030e040474d817d1c1206542f685fb0bfe18047908f251e2a1d241f785eb0d36197c33087ab23ee0c1403481b4a4d705f42fa8194a4d301ac0da47c3809647ba3ddc7bb0a6a1f0a493c959124d499e0c088751106068c932c00903d1498e0b4832aa4c33c8c1358e7e904f221441389390d91497e4bc895aa4bb221c91e885ea4b719bc79152598fce3c8292bc22b0519495619e83691dfd253e10c885d00aa3c344a781a2a4a71d24792525192b222d2927c5a70ff1490e0ae80ca92af05fc10c81a103460b9c02a8f0d04be39fa4a7c62304c23c8a42ec21902fe0b840d0819f0c46015479182631cfd20e63408586905b2564498482581ba39fa3abc50f0a263c542fbc3ef08b7122c20642ad87da17f428983fe82030114080420b92ce225a0ccc83910b904060808eef1dfe116c79282ad1da606149278e8f04163c843f38f270fe61c3415e8ee103061d0c07885f7104a225c15783471d8e066430481970e7e33e20ccc20903311a563ac8103105a255a2fbc45b1e4a3bfc1058f210fce17dc9278e8f125a253c3ac850f0a263c541f78615081a11ac34a420ba49e3a3c0808eef1dfe116c79281850c1e066410582bd1d8e490c7708181068e1d0c07882af0eae226c4ac8886a49f04041648eeea49b099c78647f38fe615dc3fd4c3791062094458836892a70fbc206469587de116c7928eff1e421f9c2fb82ad1da6061470486930d2a19a43778709236a3c7c31485eb0cbe1e0c499c7d10e9d20ce314865e90572334414c93f12a904061568ed31dfe0f2422d8f25008a20cc10482151d8e490c79081810fce040474782c31dc20d1c3ab923706d504061568ed31dfe0f240228833042a116c7928f210fce065c2fb82091d8e19b4080850f0a263c541f7840d08d61a4c499882b116e0dba080c2ad1da63bfc1e480451066085422d8f251e421f9c0cb85f704123b1c3368181248630dc0ed81c11e3e3ac4926868f125a24c44128829110621344a981e90eb6000c006832902014936317845b1e4a3bfc79087e70bee19b40c082ad030a1bbc8da865f0f261d6c4a7882511061d5c0f48341011a3c3473f8267249530de22d8f251dfe3c843f385f70cda0ab47698c370dde1c248da8f1f0c52197c3c9875b12a620a445a836e986f1a3c1469249125d20ce1568ed3030a0664304860f1e3e3c8438481db0e7e30da22dc45b041220ca925c065036549264b48892a48f3c8c73f809d23a149160d781b10036175c100522f8c5e3c7a22dc613030a48bc9218ec703020ab47698eff08b61d5c44182cb104a3bbc45883c906d1116e763834708b5490e76382ad1da6480c10f924300ca39fa921cec7055a3b4c0c28219240608840d986311e4520c64188934a47f259c43a523d905221e2490c5cb1062248291dc66d03cd)) (q (ReplayFast.packedGroup 6 0x7a2182c3d91d620c1412782051d8e3bfc917c065186f30dc767886912ce220c0c581b3035e18c417f928aa397093c317924a986f0054777818b02023a6c0ea922f03650c161ec8eb1040a3b1c73f8305046a08e48e58f0c860b0814763808d07b23ac40808e9b02fa3bfc1828c371d9e21a44b3888303d219bc8e5cf230c624a52767c1011d3605f48e54c3782023a6c0be8f0d06820794443895910da06442fd82131e410c1600a8eef02023a6c77f83d91d6230dc1028ec7031605f40ea8f1f0c5e4a5478683b706820794443888312b2259c43688b1060a0dac01c82131e2a3c841f786070fce494c2f543d9840a3b1c00a8eef07b23b3a905c055046205f490581a30b7e17140c880572535482e0be887510ee259c4b48869110a06442e0929a9d9f040474d81bb02fa3c341708eff1d9e259c43491cb832214440c785fb1e4a116c79043d9802a3bbc0808e9b03760f64793801502023a6c0be920b04263c842fd819110d625a4454929887b33c9c94e82db002a3bbc0808e9b03760f649508321236e4a9419e8eff239614443f092a790de0dac45bc93f116d4a9607a818b02023a6c15d87410e923c9477f85ff0a221f8443788290ea94a8677783d902023a6c0dd8ae0a53b005477781011d3606ec14a8f27253a2bb495085bb15d620644098aef15e24a8e3b5929ea5434a8457588130b4e2bc2950c5bd0aca1664577880d15e14a76950859b25394a862dd929ca53f1f243fa529d802a3bbc0808e9b037605dc0b4839f17354a6600a8eef065a0cac3cc91b723970b1c7924c37802a3bbc0808e9b04263c8477f8c371d6206ec8e582db25314a6e046823103d14a660808e9b02fa17ec00a8eef032221b44ac88b510d625a445483cb065646dc1638f250fce0dba8e5cc371d62084c8e58f20a4cf08cc93351cb82023a6c0be80151dde17ec0dd819110de24fc42785df0316472c19e82bb01da03d478c52678c46499a94bc6230d913c660808e9b1d1e00d478c51cb82023a6c0be8eef1dfe17ec0dd819110da256445a8f2724161f8c1b540f985c203e261bc0151dde040474d8eff04263c842fd86690bae0814763817d2396065400192951e1a0edc1a08c3703d54a560c5824d05fe06c28e5ceff0cd2040474d817d10d2259c44191cb03d60cf494951cb90d2259c4418eff0bae062c045808d1cfe019412781b705fe3c348d991cb1e454a4e33481011d3605f40f581e90682086478682ff24e50c1600a8eef02023a6c0be8195031e17d40dd8f1f060a3ac2948c5950a4500b60808e9b048a091c7588f0d0376217200ac015056200b2947c59b0b754a1e30592858b4e1fd2767c875110603e2467c1011d3605f48d981e51e46023412b8e7e915f17140d3435b82ae0e1a016c02d1e42040474d82c11e4a17fc00a833d02fa3bfc3f388af02024a1c74d4057a45a21a2016c01500ae050c0164057802a015c0808e9b02fa19d41ad87cf06a63bfc7638f0d057e0b047478f25006a17fc0ca886910e2259c4868883119e46cc79187250426040474d8f250bfe1ae435e860d0c0611ac78a8ecf1e3d00b670487570059485648688ce805b015c109802c883b1f6c35b860b083a3c92016c18b005a19e490a809703f9485600a834f00ae092c8eb41f7a47e21a2016d215005a00447638015067a015c0c5836307be07dc942886912ce220c14c928d82023a6c0be821904aa496c0f3528582023a6c0be92851e3e180c35d85d70cbe1ecc79285ff032907de0808e9b02fa1cbc3928f1f1e464a14337886912ce220c0f38219046607da90ac0ad01163b1c00a833d00ae040474d817d242a1af439787251e3e3c8c33781eb110e25644369285250f00d415f8e8ea50b04049358e9aa50305f40ca5215815a38242d38094915f06544368959116a0db23abc481091a161a178c1bf1d6107de0d78eb0802b040474d82c11e4a17fc15f8e8f006a3bfc02b818b02fa0654434896710ea220c0fb801505760b6c17882f31e1a3ac407c8ec7040a025c4aa81f9242619fc1248f231cfe188c206c055034d03e6117834103ce07942e28009034d00560808e9b02fa17fc01a819510de24fc427818b01da03e40818029002a008c704850f0a263c5420687571d8d10361028955242a173c340840d0912161a3abc5131e2a040474d817d0bfe00d40ca886d12b224c43ab86070c1a3c7c79087e7115e473a3abc5131e2a143c014801502023a6c2ff840d0eae11ac79087e724ff19b434952778c5617aa926c3df04a60a7a4aac20503fd1d66378928683ef015c15f8e8f1dfe0b04792875902023a6c0be85ff006a06544368959126221bc49f895503ee3c7c3cb8f268eb31d040808e9b02fa17fc01a819510de24fc4aa875883ef1d042ec85d102023a6c2ff81f70cbe1e4c3acc41d0ea907de0808e9b0bfe1bbc394872f1e463c843f3928680af062c0808e9b02fa38247698057037207447588f1f05e618bc0da801d00d601a40fb82bb057e0b042e8874b1d1e3c942a280350bfe06543db88710cc6243420d91f7119e3c5415cc3ed0a260ff20fbced302023a6c02b81b91d620bcc0c581d11e3e18bc0da80651cfe00840d8821902fa0cf415c82bf05823a3c79280350bfe1d64763819503ee21a443685eb12ce25643018883116a49fc790475982fa02340f2888712b2) (q (ReplayFast.packedGroup 6 0x1e00385ca81f3005477082611e46188c9568956802b040474d817d002a3bbc1728ed3039a0d4c434896710ea08a475880f906a23c341c58ec704be253c73f438b86a23c3407c82291d620d4c4348967002a3bbc0808e9b05ca3b4c0e6928b241649821a8c0f9043208a4758835310d2259c4418875002a3bbc0808e9b05ca3b4c0e6817d05c221740d0819f1d8e171493240f9820200541148eb106a621a44b3888310ea3bbc74d817d06a23b1c1c58f0d01f23bfa1c5c2291d620d4c4348967002a3bbc0808e9b05ca3b4c0e683511d8e4a2c791920313aa30bc4358969112621d40c5817d07aa0a3437782170ce60e2c0d186190c423c7c40086030bd6197c33087490ace1ef21c5c38b1cfe005477781011d360b9476981cd04520d44901835301262754437893f109e062c027800b1e3203d461bc04300550d461c58e7f04523ac41a8835310d2259c49b82e51da6062c04e8837040247448da86691e4625461139296871708a4758835106a621a44b38875002a3bbc0808e9b05ca3b4c0e6818b02fa089490580551d8e068c3118f23012e4742114c35106a621a44b388830316040474d817d04523c3417f895124e6382c1c582011cfe3b1c1ec8f230c6206c24a8c2291e1a0d4c43489671106040474d817d04b2099c13292531d8d0e2e03281ae8453254477f82291d8e0e2c16d835310d2259c4418c3692a30b94769835107160b6c70380151dde0efc0808e9b039a0d4c434886b12ce25a44418893051a3824763922f1cfe09a44a8522f85ca03747694e0986a20b940c5825d236646d21c5c0151dde0b9476983bf06a2040474d81cd031605f41c582191c123b1c12e91b31e4246d42fd828d083a06428d9c679012e08340ff4e0987160b94769835310d2259c441895104d220924a8cf2323663bfa349c481095d0e2e1728ed304523b1c10e80151dde0efc0808e9b039a0d4c435896911520cac4348967117605a41c54229802a3bbc1728ed3077e08a404b8351002a3bbc0808e9b05ca3b4c0e6818b23a2080433c91b524b20d4a20ed24910d508a61a882e51da6062c1158229248d0d4600a8eef05ca3b4c19e83511e1a0efc77f927d06a50d6e31792a886a7005477781011d360b9476981cd1d9d0d4619e80151dde040474d82e51da607340be834f06a60d447638ecf10d2259c441835b1e46088433781e686b7005477781011d360b9476981cd1d8e3b3c434896702fa0d6c10c826725063ac21adc0151dde040474d8eff05ca3b4c76383c9039a3b3c4368959116a0dac4358969124a21a44b388831c120d6c33485c10b8a19b479086930eae1072349c0151dde040474d82e51da6073437787211e4e3c7c3ce864486b70b940808e9b1d8e062c0be81eb03ce0234901895125550c16123867903f50b961ad818b060a0b949108ec70d263bfa910c09724411a4e9438ecf10d2259c441835b0d2646de12a925b236d1a4e3498f21250e3b3c4358969115221a44b3925124aa3c8c3379267245e3ac292ac09305ca4a1c1ad83050ce61c9414e83b51e4e4a6416d9255073e032a92ac18b0022007405682bb091a17443a687490fea1ae2928c6931e424a1c1728ecf10d2259c441835b060a062c0808e9b02fa39fc046920b1d620bfc94983d91e4618c439281b70dda007403582bb0962174424086ba9c17062c7054693a50e3b3c434896711060d6c0c581011d3605f433691b70d26006c045809324aa07a28dbc1011d3605f410c825303d2023473f4693802a0c143499287015a010c8db8ad88d2719b40808e9b0bf64a1c767886d12b224c434942e5a50e0d6c182801502023a6c0be833d069e3b1c77f8ecf10d221b44b38959110624c494692511e4217ec33681eb0116023473f82e50d2711ac34987e31e4d49461ad834f1d8e040474d8eff067a00549438ecf10d2259c441928d06a20d4c182817d1c121d5c92881e5011602341728e7ea50f0d6c00a8eef02023a6c0dd81d51d624a5478f52519c120d6c1a983510eae0d3c7638305002a062c10c92510036024c92ace7f047208c47918eb10c620bfc0db525184323bfc1728e7f047249443398f2285cb3bbc05680110086032c1c891b705c9494611c8f230e4a1af494386baa427182c3fa43b7843209144678ec686b70d6c15883b69863494443643b7876e0ed41ad833d18623bfc93e8ece98630cf400a8eef0316040474d81bb03aa3ac478f862f0362091476392131106259c4588c30994f159c2a24c31876a49521dbcf0d060a00547778c311dfe0edc6538c33063a2be2909c0151dde062c0808e9b02fa06ec0ea8eb11e3e18bc8e581b11cfe086404681e498630ac41adcf0d060a0054777818b02023a6c0be8c310376075494e8eb11e3e3b1c8e58e7f046a023477f83b706822bdc0f2831d110a25a445e835a98633c3418292131d8e3bfc1a08c30a4273c3418280151dde062c909802d255b21d44b388691d9d484e61781f903f6484c00d85d703663ac294ec305002a3bbc0c581011d3606ec0ea8eb11e3e18bc94e52ab8c6239fc954c065036d4a9639786030c5e197a950c7850f7d4a7612281f9003606ca94ac18b05fe18bc12681b0a51719bc9334c378316040474d817d186e06c400e80650bb218c415d8e7f1e460cf4046866f047207b2929cf231cfe0f663378239011a) (ReplayFast.packedGroup 6 0x21b632a886c8f5718a430187aa9d1f09441884e098dca1ba42f54e078ec21dbc2f54c2f8ec21dbc47949d585620d724abc7c706ce1faa4a7c39f127b0ce41f249358b4e1fda48fc80311e71b4c36b85ea872f0e5c090816091e3159c32d87c091ab19e40fe48cf8b461aa43fb48bd8b3647fa45dc41108b122be4b7896c9153166c2dc489d885e2266478889792de2352444c96111e522161d0812123852156478896f10a9220e3ea87850726201243dc565107521e6314880290eb478c4b6486d8f0a193c2f587d30da6200a433c75d0ed217aa42ec91910cd20ee2cc85b8904b245c48c89648b8f1e142e1c7710ac21ef20c9c039032516fe2af85a10a41116e43a89671075103631a86330a890e1e3ea81958f22201207cc5f10f2e1912016c1870c6a49a2005c5e30bae017c0d9400781f200b47698219002a3b840808e9b02fa002c75880071e3e0744767886912ce220c44b8195055e003493c840c832b00b476981011d36001c78f81d11d9e21a44b389371106002c75880f9043205f42e485c703ce3b1c12e8f230dfa1b22003c1011d3605f422d80070bda181c0ca80391e29001e22d83871dde03e42df8e8f000e005477081011d3605f441282af000a06542ff85c2904b005477087430b870b347924007805a3b4c0038f0d1dfe0ee407c927b113516fe0168ed308b63b3c144800b1d620e1c777862f01f2086400a8ee102023a6c0be803501e2485c0ca8f210b7e17042e185ff055e3c9444e87b3127e197c49e87210d923c8a22dc0071e1a00b47698eff077203e493e440d9d8e096c4124387800e3c340168ed31dfe0ee407c8219002a3b840808e9b05ba0734767886910d6259c4b488bb1152498c1c343c38e260a32005c02d1da6040474d81b9002a3b840038f0d05ce03e410c817d1d9e21a44b38875112e067c00582a8876f082c434438b8c06197a1c4c5bf0b821b221a9c6050cbd0d4630391f70cc508a630186ba81f3001c786801507863b82016c0071e1a005477083c3002a3b840168f250e86040474d85ff043205f41148ec701f23ac412783531cfe02340f6888712b221b444d838b055d03e61148ec7002a3b840168f250e86040474d80071e1a08640be82e70556227449f887b11120d4473f82571e4619bc31180f886a3023402a88af03d908a600a8ee1005a3c943a181011d36001c786821902fa0924122824b1cfe3ac479182e700aa188c155922b034d00b60808e9b071208a42f686010bf617d478a8f211e3e1cbc01682070cf2122c35d402d871208a40038f0d002a3b840808e9b1d8e0d340168e7f049e3ac41db82e7110e25641a843b7800e3c3400a8ee1069a08641db43518b8605f41a8402d800e3c3400a8ee11d8e0d3420681011d360e2411485f51e3e17ec790821902fa02bc046827503da4a9444388850f6625644b48eef1e4e21e445e802c881b0e2411485bf000e3c3410c80151dc2040474d817d0496094412b8ec71d6239fc1a682e700aa02340d3832f03d90e260038f0d0432005477081011d3605f42e283531d620b9c1c48f230496095c7638e7f069a01540d3887712d222141dbc8cf1dfd0e2600a8ee1000e3c341e1821902023a6c0be83531d62171400a8ee1000e3c34173866f1d8e092473f8055034e21dc4b488990b920aaa1a9c24504a2496c7634229800e3c3410c80151dc2040474d817d04520e2417382dd1d623bbc1228251049e3b1c7918e7f069a186c0468f1f03da1ecc44392a512b23c844368352871318640038f0d0432005477081011d3605f41c48f230496094412b8ec71d6239fc1a6862100aa023478f81ed0c0a1ca4443895910f2067c0dd926f0cbd0e262e380071e1a086400a8ee102023a6c0be86231d6209141278ec71cfe0d3404681ed110e25641a8c89b055508a61148f2107120d447914389800e3c3410c80151dc2040474d817d0496094412b8ec71d6239fc1c482e700aa221c91e81a686a308a479080071e1a086400a8ee102023a6c1a8896910d6221444c83891d8e0edc1e1c33f1dfd0ede00a8ee1000e3c341228eb105ce040474d817d05520e2e0028194871305f41a6923a805b001c7868219002a3b8416e802d07863b1c1a6838886a308a4790821912723c9c37986c885cb21e44ac893b0d9108a622d8eff002a3b840808e9b000e3c3419f821902fa0654434896710ea220c0f383b71d8e3ac412482e7081a39fa07cc1a7001207b2003c0f9000e3b1a07cc0f902023a6c12382591da606e4758400781f2040474d817d000e256444391b71da606e4758826704ca494a003c0f9002a3b840808e9b02fa21b448f822905ca093412a8eb11e4606ec33786231dde001c792835306a23c82003c17d0e86001c0ca435382023a6c0be838a85cb08a444d886d01f2040474d817d1da607340dc8eef1d62099c1328f231cfe0f6444588bf126a0b94790928906a63c941c5c2cd242e3a3a1a9c7e71dfd0b9600a8ee102023a6c0be83531e4a1d0c0ca800505c90d4e0808e9b02fa0d4622d81948453226c00a8ee102023a6c0be85c304523a3c07882e5855e0d1c77f422982023a6c2ff8f250bf63c843008f150096122c8f740f982023a6c0be80f91d62096413382651d8e3c8c73f83d9110e25644368ece81f303e476381011d363b3c90588691cfe259c135928b1e45)))) (q (q (ReplayFast.packedGroup 6 0x162440787530b52479428c5217823603ea906c52508460b62903c7c9100d005600a810105a547263038408999b47243cf497d921a25f466683f50ea21492900c80f0ea647028e4c52b0851333631d88190f5125f646b890d0c762064214852b0f4d25e63e4880292df4bb4401449788be125a4b4c6070809259e030854492c3182c30687b90a7e11424afc11d005520d62ac883486bf06241af49598a96333247bc4eb11ed064e300819292ab062492247598bde1d624a5c20524410c160c48304928306244aa493f82fe4a6a192c325241924de0e19200925f072c903492b830248ea48cc189248116ce0be9216833f05fc0cf42ab830e47220c1c18305550abe0c182ae8553060c15441a382fe068a0d3c17f034d06860bf81a083d306040f441e5830207920f5c18103d5079e0c081e683db06040f643fb87da0fea1fec3ed07f90ffe1f683fe832305f40c844998b56126228cc5050a31145628285148b5316a42d941598b5a056224fc5ab093d12762d5849c892f16ac24b449b8b56126a0c7c17d031d23f648c88fc908b2464422484d92b22132455c959115523264b488c8916725a4459486b92d221aa48ec969125d237e4a588de9087252c42148819296220247fc96111fd24364b0895e920325bc48048dd92de2372481c979120522fe45f897c921722fc4a04909917e24aa468c8bf11a120f6486883c915b24fc456484f927e213a2e5c9670b95241e4b389368b9724742e54571921615c2482c9090ae1240e48285709203241c2b8452f920214ba47fc8ff0a5d23f6481852e905f23f4297400f905e003a8fcc621034b05fc0d251f38b5249528e0c77f238147463e492aa8b7f141c2df42ad806e0ab21adc18706b50f660c083d8a397061c9254837831220da8d9c63123f13a6e0c491f2999f06248e8440587de1012205c3ef08151d3e285874e81f7143407d41b5830e06d20dbc187036d07e60c481f88367061c0d941b1830e06c20d7c187035d149628385248a43141c290446987e611a2203c3ef080d10261f784088403062410041fb831207ea0ffc18903fd07f60c481fc9997040474d42bb83160aea664c7c92539331e1cc929292671e2c4994cc5831246ca5d4c18723952be6101922889df158c27748e395b2332c2cd88bd199e2be49378cc50b7216ec29b84b9255a13b427992b311a633246638ba912f216ac207845f23f6238c0578498999b134c9624af995f222f46678ad9199a18f4150807505124c0c984c59b260f158c2dc53058b3649ba981c0870cca3b52980c7d30fa21b5c4368e070f754bfe09083ab02cd148e2b085a10a0e043c29152fd8aee054297dc3f708554be626a868b2339148e3b88522a547169c95152f78cb61ee297ac03b00fd4bce302877b25e3176432f52ef822e0bba43cc78f10f14bb63b9876311e54bae3e492c2a5d34b8497287f6a5cf1d944794ccb95f205dc66543a38b42141c08783a2a5cb1a5c93d52e38c56198a970c6a30ff71dd43fd52df88221512465c43b0a8920b641688ca91c3246447048c5918a25d244bc40f08ee10ac44b88dca5bb182433052db833a417296cc7bd0f821d8443652d7a5121e9296ac31f0efe1e8a969c59725a3139424752cf8ed61ef2966c6410f4d4b2e3e687cb0bd5235e4b088d6a5931664937489b92b2226a963c31f0efe1e9a962c64100f20fdc21752c3875e065228bc5050a2d4b06339927aa57f18f43208cd6a57b0fdc8c852bb881e10b295cc71f12be25844a352b3897216b493784ed09e64ab46628cc9198e234c05b840f08be25e495952ada4de13b466292ad19914ade0c282d2a56b1e143de4eb783be3a8a47bc411236d21669028858918b246447b4847918a211a750cf2b1d4206fc75b52b391c61262958c97911c54abe03a807915f523560c488d4a55b19042ab8079081e131c21652ab8dbe201a4a4c94b12914aa60de8ecaa53b1e1440251d3a072077c8e9488f918a223a94cc19d05dd25b627591d8911b252c446430b861625b2460c8af118147be94487a2986f041c61b4111822247ba94bc14902cd4a5616c82f305ad0c2e4b7895c86130c242a1830aa49349243cf52938f22498a948c5770af20d82946c5050ea614621d1c7770a450e1e1d18386a517129c06852898c9a2572941c7910732201292fc13d244f04841d781609713141c9134ad995b24a0c5c44c358a0a0fdc28a4c33a4be0bb244fc979113d2b666198f250a6e2b644548c3495b305dc56c52878dca49ea941c16915b1497e92f889ea4fb050c93248fb92f223ec297527b8f161e3c2f552799e4a0e7c2a18804a44b141c912526f89ea49a62b185b4a4cf1bf43d348c3918a230a932c5a702a123a64a588e8986730cc0ba8ad8a4c71f2440252618eee167c3fa525b87260f9a8e1c3a9238549662ab863b0f4d0e5e09e8396a4ab154426d85b2a4a7142c2c352518c5e1982924c52b0859491e2a1922f8722470a915c50725210e861d091c291472584451485792c2215a901c68b235d47de3c387830bd547be084802aa3c7169c3e787f4a36f1b7425751b5873e20142c281609e4b0e7c8dc4f238fa61f442f549338a1624ca790c239219d3c663ea83a910153c5628385229dc3180c35c451f8a0e147a48bc919122d3b3e1d88eb18dbe2022044c4150a89021e04380110111) (q (ReplayFast.packedGroup 6 0xdac2fa8039116a48649404c65a922084c6324c318bea06fc6184c65876a525480490d722860744389834718c952561a6949306d622c491681e70432087411781b1206d524e8648ffb03a21c4c632549184220b2c1f1548f85960f92a46c02724f5522e40c93eca12b522c1a6833f2129522e8a283472139522612e81b0a7e74fcca43c177287952169e3865e82971f24403836106ba052c33f81fd0496496aa41ca431032291aa40c24b28f951fe41287a6a8fb19fc0fd547ba01a0b9c7e6547983963ee2a3bc017003249ea155c631055551d62ca855d0b7151ce26b84e116cd25be4b787f6a8e3201c404878f1e4551be2c585a8a8db162c26a85a8a8d7031405f802aa8d313e4a33c73f094e1cdaa32c5db0bc21bb2a31c5cf0dd951862d0851ea8bf1684a0a545d86ba0d840a581fc8adb219447488630b5a02dc20788ff0ada1262a2dd1c50fed51662bb857906c5515e33b8468a8ab157c22c5453873e0f9a9bac04326e925be3e492e512dd090612082ec8a5f1264474852ea3e305140b28163023e47c2a28d27b1011513e2d091b9028a04f429b811f02c6148404980470055513604980cea8973c8c943c805250e201aa24c4eb0dba1cf2a23c647288b24244395353827a4d4aa21c39107cd51060a48162a87f14dc2a08456a87b05c45624145828a046c0b0543ba7160feaa1cc53508ad485e0a29216a86f229c42e81588fdf1e8c18587eea86b169ca19c13d02a11abe33986aea8631f549238804a85f129c27e542d88be126aa15c6ab0fed50a60f7835ca84f160440352c5823e4b12a12c54d0aae2d5aa11d41f0b72508629a8537236923f647e87a6a83f15e42bb839f266a50761cf8804a8371b7c39b53db8b2e4f6a98dc5ab081e4c6a96bc54d25ae1462a0cc7c70d161fb2a0bc0c902c5127624e8158a82b050c0a8537d8b1e0fdc9be541382ee2b5aa08c77f27bd503e3e9880aa81b03cc092540b82da2fb2a02c553280950260258952a80f256c3d254058a9a156c5ba54038b1e146221bc449086e1512a00c62d0c5615126f4cb790aaa37a29ffcb7d02d2308a9fec58f08f64c4428c53fb97b605a459753c78c0a4f1a9fcc181032530c60c88c3106dd4fde35486ab01594fd6595816917ad4fce5f4816916794fc62c79340a7df0fdc28b4dd38b22164c6e953ed8f46209641285a8a7d74fac56a817116fd4fae0bb93e982d2309274dc3611d360d729f3c3f726f54f9627685baa7c7083446a53e1970e05a461653df8a9a4f763a9859126814f6e27985baa5fb161497e53d9882213ac22c539b82864e6a201c403021a16fa9dbd3b708a14f5e3ba87f2a7ab20c4348531da592166427986a9263a233a9e9c385016a3df29e8c32117494f3e3a987a2a6031e14402930110114f360098080801f234400753cb813a00aa9e4c76b0f754f1e30187f2a78b1f243c287f51006168c9a353c3819212da038c92100e2003a9e0c5cb118d1276990849ca7734ee43f953bf812e07f29dec6e109cf139c25953bb80be4bd29dcc72f0f75247e972891ea76f01044a953b5a74a169c3e487f70c16050c1c991d706c6498c33981890a7649ec9d9c3f30b0d4ec6309877aa75f1b7c8eb53ad873a1bac40453ab8c523c8a9d4c54302cd4e9e7918802a71f20649c74241868e0902960d3a50f92169c3fb860b24c64b0440353a58f924a129d1c6730bd54e861ce8804a73f48541fd539d8f221b9c9ca539b8faa0d829ccc2510dd94e5e194863d0f514e561cc8f2310094e4e0e790c2a723203467a538f902633ea9c6d281271723444395389a1c2144c7d153878dce1b8c2f553858c1a10220a3c147017e057a9c1c6c50e354e064b587e8a6ff02dc98a537d8a2a4c4423e537b8b1e11dc9888514a6f31f1c481537791b611ea47ec8fd12c94dd60238520a6e710442575371921a235c666536f84c647d2972c6a325c94db622f8902a6d7169c3a887f4a6d3011c20353678c22102a9b2c40f092d4c2e2c48549099e0fdc985536382ce4d8605e80c300550aae03282aaa6bf1904963535da3ce0542924c0790c82492296cc78525b14d6e3e493598f0a200a9abc61512a54d562b98150a6a716940a8535191d224529a7c607269b011c4a9534b8a76161a9a4c6c310154d1e33986baa68b0fdc44b53438a7e12da44ec3f70b1e227428b5341a3de146299fc12d0f454cf60878520a677011c20448c5918a1fa299cc0c523f54cde04980aca66b150c0b05333824247ea998c05b23f515be23d856f0fd14cbe1668150a65b1a1c39b532b80820202994c791075e202a98fc1430f9e4c7a993c05b01014c961d493238faa2012987c1430faa4c3a990c8e910c902260318088a63f1fdc3fa85870c1619dc35d531d8b02123c023840a856b1e3415a874e812b0254056531b8a5e48142164899885e047644c851481f7047407d5319a4f6200a98bc03b015a006c04044aba3d612ac2345315881e12624afc041080d048e091895ea62715942da51e5a3ca1452988c8df11e94c3e40184a10b0d4c361d88cc8a617145c32689110b514c0e2ae883a91d723ac4a652ed821e1dea962c11b00554ace345871aa55b14dc8fd42b38c721efa07dc2b301f54aae3088408a53720d43d35255a5121452925c5990b75491623184aea483159491dc59b0b6d48a62fa91b0a443) (ReplayFast.packedGroup 6 0x51de37e945d8c36191a9d0c055047e4dc29bed21903214dc631181a2a5f31bbc80446a18d4217aa960cb9102e231ba95fc09d199d317e16f8c5ea54f068c323920b921221fa8c3c05b0199442e8598b9b216b05dc55e50b382e205a4575509d8c62472a84ac1d103ae3b2a83bc0312361419e90d8690a083098c0fe449b8d8a132424d502b8a86200c402863104ce0c1c0db5029a74251926ddcdbb1b66130c6e64daf89aa36ba813c4bf098a36c26d7c4c909b636ba6ddc4bd099e36ea804c6730d6d401e28084ae9fd3204c97c4fe7888e181c020840a9fcb152c9be4fd78c06182c3dc45518aa216342d44fd38efe19043d24fcf8aae18ec9b84fbb812e08027dbc0410c0e111c204493582e22b0a002c7c9000a24d279ecaab155e290c4f78a3118b718f418f819d2091276631e827d033a40e2002c5a7000926be15d82d6800b26bc96085e10ba61f24403800507ce1c9410986ba86b327dc40c89ee8297052c7f88fc7038e3a720a5c14b0376074c759414b9de206f482440058f9226bc96083f324c614ec2c385d3100e1ad40028fd306b2052a002c7c90fea523c3e488cf135e4b0493187f500320084002878f0a6a332466384870b6a0f940da82c106ba49e4a42807f27e6287c62d89d91fc9287e4f78a0182ee26124ebc949122926be931878f0f92201c6648fb7000a3cf40c4818b06ba061400b80250f92331c5008277143e275c4ed8ad9042e4fdc4f892790e2626bc1c0910e943f06140c3818b03a207147dd4a01800a06240c5835d030a061c8038fe91fae3f3c7f28fe71f7608bc4ec8a1f051e2802803c18903160d740028cc713ae276c56c900906fe401c4e9828f2161402666489f50316001493185352166443c14a89f1103220ec4f650078312062c1bf834113a60a3c83b4fe9802e061c0c5801f00fe316a79ec18903160d740c281871fd24104882910b21060d041178a0113b6287c0dc828f21693aa630686110fe53a9e75381d1038a07747484ea79d52075c0df8ea69d5351e47494d398cfe4efa69bc6dd09f21cfa61ccad9257e30e467b4c5b98b6075c0df8ea898b741040de8ee2989f00f40424a3b89621bb2501c2d901eb03d415d49d99fce0d047e7489b837e06421e1c28f036100163e488071f8619cc1e180050546498c3c78cc707ce2764501889b04a206c2501c2a30f92201c0028fc30ce60f9c4ec835d1402280c960489b9e7a409c19f902487871f2449a92630f1e1f244038cc90d5e498c00287c9100e19cc44d83c305ce0a8c29a8cc9198e0f9c39289d906ba20ec51d9095194928ee1738a3b069a0cfc84d8fd1037e317462d881918b128ee51d8c4e98cb06fc0e28fda947728ec51e8d3925ca18f469b43c398ca0f0c7e146af8e420e2a1e1c7c9100e19cc00282a30fb60ed41f389d90d5e4f1c307860d07864272357d2630f92201c33982a306ba00143c7878b19921c9435d86af07164252357ca0114061aba7e9c1890cfe52340ff4fc38f9224d27dbd4850e520f9a632c7c918ca24d27cdc347198131963e48807000a0f9c392829b05461f24403800507ce19cc4ec835d24c6150c29a825711362b640df8ff71fa60d1c41d816527e530c6557863b150d2766125945d290122d69ff8aed02da2e72458c01f004249ea44dc60f28ee48c2154c60f246100163e485a70fee001410383e6830706fc0e28fdc800b331c931878b0f1e1f242d387f7230e3324355838b0fea524435886b50eee201c339947712a61f6c1da8005030640ac81390251f6e5254814418385460d743fb87db03060aa47e98c31211d0aa617392a7067e3f440df89d713b247120c1c2a306ba427484a9492800b0a8c1ae8cc724c61e2c3c787c90b4e1fdc8c38cc90d560e2c3fa94910d621ad43bb88070ce651dc4a9853f0a6a1f6c1da818308a231941549497000a0f0e44d900a800b525c35587db11620d1c00292a728f60f0c80348b18c42525ca4c88b10bea06fc43989092282453420f87110c8d0aa615488b51e7b0d1c1a6904e916b22d40028fcd07863f0a002c5f5000922d682e905107871c4420f8d6c8553419c82a83c31f8d060e151835d230e1aac33987db0552060c84a92a711360b9c83383c320a9226e8a291770787180400241838bea0014458886910d648b4105889303060d34827914d037e482c7b584a70dda086412b83c32189060e44d85c903060abc00681e504321bb425388b505ce06fc9058f6a916b413c11a8f48916317d49408191007206fc828489b83d6079c04682190dda129c7b5822f1e9100161a3836b000a22d44589219245a4a0400181ea8553461c35586730fb652641a3836b201222d4458889b245a07ac0f3800d011a086415486ed094e3e6c79e54999fee3efca4bc34d29270b9c953ca3b147a47128c3c187036a00848e250098b9217141a3836b116a22c444d923d245a0abc0c1800d03ca086437681b1094e3e6c7e08f3d033a217a7cdc2e7046a3ce2632c2a306ba52441da918718ca17249538ffb20120d1c1b588b511360abc0c180f105ba3e6c1668feea54f17242e083b5000a453c8a1916100720d34940949310d20a3c10581b103060b9c82940058b9217041a3836b116a486444d9281000a0aba8c3d18722b2403c01c8601250242549534c65a9220ed4632916122fe40548c69495867e))) (q (ReplayFast.packedGroup 6 0x4ac447d8155093110be2c783f70ab6496431d895d12c619349028517025610baa98c56309d216daa97c59307ee47baa96c7512a514d263e29348aa53166ca94552b82de2b5aa94c55d021e3c52a93c121075646e2a92c16f157d4fbe2c793eeaa47047c079802aaa4318f431d8ae2a9eb05bc0bd8ad0a8f30744a3c4fd3863e3f4aa0cc59328314e5e2ad9396895715d4255489d8a9622724b0c60312c11e962ad87a4a97f061ca5f4dbb9b5e36ea813c4c9204d42560ea9094913717d444d5431875250c26f4d4051bd152262c494f48d5f18a435754258c625222815c0692055503602e940c8327156ca12417d82fa064a4a5c18912950c161038304a9e71574a7951f3a3e6136c48a951f92921c7aa8ec78f0f163c8c4798806a4e3141c93851ef8ea647bc28a55198b0e12ae04f84aaaa2f0b6416887490ef51e963bf83210f4954461f7933d8b424cf2a87d50f102e203c53c550f94fa207455d550b86ce50628d2c76b0fe541c65048a1c9f1718f48d24a999e8226d2540c5930add28362b09460941328243458a14940f3d041f785e50ba622f4a8595111e824b4c2cd8a0d260e281a506c8bd2a2d281e45e85d30bb61974013815300422a04066950f2a2a2a640558a07016e2832503cf910c76281a54cc02702a6008406684fb24122a3c05b8f8a9503543c45e90711e82176c2e9923b0cba4b44a888a992a32545454055119e825444969c16913594b461f783f325a52a06406859b25a22a04a8dc63b23554b461f783f325a154661f783f325a62a5aa88c8bd2a22545e0b489a8aa235454a88523b8ac613a491d551587de54343a9951382d2267aa88d50f101a1a2c83891aeaa1f05a44d3550d8aba165428f550baa0e1deaa84c3ef2a0f15742ca933ca31f1d4c8d549f78c7e27da7e5c5d30bb619742f2877b07de2ad454a8a8915722a9c1fb8753231e3a9e32089f29d433a9c75081cb03ae3f2a838c5d30bc23d0435c80ab0d6d23163a988c49f03465487186f7232d3d0683892a30ba6176c2d3931d260e197400c8021010216ec0138f4102a216143fb8487015a084c10a83eb0666541a7a0d31d20e24a8c2e985db0b4e4c1c32e85bb107614d41f780270042054c08787c90fea0b341f28169134e3cac4cf8999073a3d04065898b09ca02d44cd83f71f01541e0da893702d2261298ec17102d2268a838c019004e174c0b89071021e4fdc3f982cd07d60a54056931d142141c62d38019004e05442c293f70fed40a62c287f6a0331f243fb4f418f9240a44014f2b935218ec4cc4ea79e5641c40de9018986330c455549379d4e3d0449b8fc7039e3aca1aac3550b0d54162698fe4aa073eec10b55018f9e1fdaa7fc29507d553f62d383f30a12050c3e78586a36f1f241f985090b4e04f42c351b587e60fc48db4f419d4e3b547f081bd20710d662f583591e82204c40f91b529fa4a8c53c54fd8bd64a8c002839f02e2273a8dacabb14fa1e14a7e8537135a05b48da89d0a9fb0ce43c2850900520fc4010854529f60ce41f28399024953ee1cf83e4a9371684290548382420c429f1d3e306c93d062f58359155e3d04538881525462aca7a0c5eb1e820d64557833900520f944418f4587320aea7a0c5eb06b22abc44185eb06b22abc49e839d0bd6294c0138021146208044f7949b07320e7c52189cb0196067405a8f491e820d1c7a2435987e60fc40138021103620644068a71156600141cf839d139628c4a4194fb06b21b1454e80cb096d520e40c881b14e220345598005073a28c41cf89cb0d8602d41acc819103629c44068ab3000a0e4c529839f139604e43778cc7290604641ce8a3106e20564432888d29fa0fac40c880d1566206c5388005073e272c3778cc7290604641c98a5302720dc40ac886311461dfc1ce8a310f260c54177819d06b153f613b8243033a27baa7dc3f307e202bc05d84b7153953e60b489ca9283025c4a054f7a0121adc33a8802a9eb15242d448c58b22231428c52b389b24aca162c2c506b953ce2ca8520a9e30e9c99154ef8c5219ec2f54ca1816e02d465052218aa64882820c09d0cfe4102a76c45f098211ea07ac0f505a54f8e04b93e3071e3312a75c0110db7006c05645f7808e18342fb46d58db61b542f554e998e631b43a98c74a9cf28dc51c85eaa9cb05b457054e3812e4f8aa70c18b03120d92497c6850bd50ede0bf892e855f0edc15754df80be01faa6ed4450c890aa602282a8a9b7025c0fc54d982d62ecaa6bc16b02e62c0aa6ac2f529a718bc0d854d18e860abaa67c609299b00fc91854cb920e248aa64c83d10e1531e2eb86baa98b1cbc150549986824fca0f8c1f303e252fca4c81b4a987017c31881b4a983113404154bf8bb606b401554bd8c5e06d2a5dc05f00b609baa5cc0a3005552de5fb83f717e1015e1ec8057250152d631794b380be06d2a58c66d03d152be43988310d1d484690883d8a46f48dc1b654ad8c6206c2a55c065035d52a616583ea9793349c0b88bc8a94f19ac34854a589264732a51c05f0365528602f81aea93f18bc0d9549d817202d45cb52cf86724b3a3aac5ff0e861d52a4dc1b3293300842f5549780a64dc2a4ac6310365524e11a808d03d1069602981a4a923121ca17548f8056041c0a8548d8cde07a2a3dc4d70982134c6dc54798bea1bf430d94470321) (q (ReplayFast.packedGroup 6 0x50c190846b0726567ca1f939b0dbe1b7429d8bc718320344ac880b90b423da460e82c10ea63e5a99fc9cb13924cfc48f8c26a5cf4b9c401533f97d2164cace8b9b267e2f1c1ce9562a67f01d408b83210ab61dfc0ce827b05de2284452889f0c9a22044ad81e123824cfc32087512aee3072acec37106fe558c5e35577971230129e9c2b1241a0264abb93d30726569cacf53d3a7a64ed41c9959d2b3d4f4e190814308d60e4cacf943f27361b7c36e853b01a256442d093d31a4a347c3a980b71f2e0b047b4556f971255baad4c60b0ef5569e36f86dd163203441c291ed1ef9567636f86dd1a5603449e95577aaee05a44d189a1123e2e0298cc6dd263155de08c85ad0efe11ac2c981691346268459e838102721f1c58182952aee0e7458c80b502b2218443188af2ad224344518b750b42567478a87510ef21d9c3f488f30d0e1cdc31c87a12b470c7c575559d862a0bbc0ce8aeaaaef56745815291883212da4b7c5a712de4e92158d20d013255dc5eb95a3071a0ac49489414ab472b4419995a2ab4b16842c355a3a2520ca45cd559d852a0f9aabbd20d2aee2cac04c83332b2a0a5458152cd862a0ca496652558c82163c1fb9254ab171d4c7f25577a41a02649fa833308d655dc894932d865242ca894c3990f225654894880922460a54a40908d068232fa966d595052a2b62063c0c700554836ac58099265a05c42a981771592162c26785a9121e4ac4ace877f1592244c48692cd08d6483496a8abca41b1d443a98acf0b424832966c315259956862d08524a65b562c04c817102ee154c2c584d70b52243c958932d2b3b2b5c2d38de792fe2604ace8de6a65b1dfcad08abf052a244c48687a3062a243c958959d148a4cb43e38ac4ab431d443a98b89159d4cb6489890d122222bc3cf87e90c724cb298cc8f72892160423286572631567e1c991d6ab3b1b0c36f86dd15822b348f6942cab3715d42c18150a59b4b3455e4d4b80ee352a294c52909315666209863692df1f244b75597852a56561cc83e2ab271a6c2f54d379a6e1cdaac8c3930faa475c42d85870da61b7423440fb827e03eaac7c5770726201c1f394590dbe0a5469c558d87260f92ac5d5872a7156260bb8aceab0f0cccac2533f8ea64cfc946558587320f92abbc333071a5614199838d2aed5616158835d04120b42abbc2b106ba0b4404b9565808a02b2ab1c29307cd54e60b88177158550fe1c99322a6171b746f3c7c925d2200a48fc5a7274a1f249708765123e1fda6cac4eb2a7129161c983e28133558c04c8da302ee2d324b2c4bd1b2902661cb809912ca2df46aa8dc10ab60c8452280fd072e35543bf810f2aee379c6f8858f2aca4d02522c3971aaa1dfc09e94351be254bc6f385a102a125964b28a45287d2596522813d02a216844b24a45ab0a03f49858a44ab0b154c2c59435148a47943a9811a948b05dc5ad409981322df45228de7021e2aa4555839f289d29161cb8d550efe0c842ad858f148a03f4abb93412aca37c2a91d33723f529161cb8d550efe0c842c7855b15522aac09e846b286a05446f8857723de0fd409e839f1e4a05140b185370a82150c08f8093101600aca178a448133548ca1f952301321d445c48964aa4702643a98751274a046aa5cc13d2a4646e208dc177170902661cb811b013252e2a91c1630126548aa5cc13d02a250fe087896582ee2dda04cc5a116ee354c8e08965122e0262523c4d72441046e2a9811b2ad9291601d84528237154c2c583971222244c792864d121a047c08d851507ea154c522877f23821e7c4d289a70c7250fc582803b297129165228a471966029ca5c558382e22feaac0c535264555fe1fb918caae7017c0415569915e19342c9854d0ea61454ab987a8a3cb133c1fb91e50b51558eab19568aafb05dc569557b896612dc2088500aaf3182c804d009281e1adaabbc0fd021e4f7c6f3485b8faa216c1b15575851e0f8aab8c07718f93c56ab88f14aae711bc3f455718abe4832ab7c4230a4955b626b946eaad70614168556995a605dc6115567873a00121d1c55f074555963a893a4aac705c49ff535d814e4d72ab0c30b0f41557e3a887532a522ca2475c6c52ab623ac38d555d89b21b14aad88eb2565556e362942caab3004400980caa6931a2c2c9894712e24acc9a487e8aaaf158c27488baa5730a1456c47a7a5721e9aaaac3ad252543f688f908b068e43f2886c3a70faa427a883cbff02d22d4284fc14323b54216842909f221a0d1c8a35085a20e425c19f9084a20f0d341a09106aaa70fc42848544aaa305a45fd52558a9a4952aa7c251049a202aaa6c5cf0bae198aaa5d4bf03690f561fb864123210f3e2898f9e87830f041e583d521a50f0686183cf22450eee1dd83cb07820f5486243bb877642f41e7911687770f141dd90baaa93116422995478c0e254aaa2c05b2a8700ec04155418f921b7c4015111a15a44441a39160aa7f085416b553d827e062c15d85e523cd1ea6282858f120110a62ab859307ee1d4c08ec11d08511e863d085270f5154ee268863b113954e63709372a4ab49543d4553782724de2462c54d118926e616c82d10e920aea233c0c108cd26de4db89b9005510be268842e986f30dc9324a81915e23743a98a80aa6b1684a99c1430a2f043c0a841558b5a117c207842911a6) (ReplayFast.packedGroup 6 0x4e6c6a989412109354e59e8c630c7a0ca489a4cb3821e064a63ec4a30b0d14b630686770d6d100e01c860107fa485443891b08607180c32e82d98bae1ada158c0fd0fb60ed40a987930562166c08782d9062a0c0ca8b84030ea63b0c1998b771aa61dfc2dd9307097235b46df440385b2043c1da81530562100c181859b08d61e4c1649307204219949b491ab2326021c79a81d7084a31f2181c10f08060ed40a982b10b364c149f28303052a0f9c6598753073a03440b48b6d15d22c5c05b852c9adb190403d929a9967021c79a80e321f50c0e08783030ea631560b48b0086070ed40a982b1260a021c201846b1e6a042c06b93371f2d0b66087840305b253fc1f283992b220c0c89f42d9821e100c16c83e5073232cc62a875319d531566de913e85b3100c1da81530562166c9f285bb07d60a4c398873305b231543cd91690fce469a62ac15301a232847cb4403876a054c158859b01fa1f6c23587930ea21f0c087953f058e0b3498383e507320e741c9840318aa028c10092f3010e0c0c891912d21fe423489b8ef9068e10946b64c5583f631546598dbd86422c1262ad12321fe3e6c846440387ca0e741cc859b0b72151c2dd84b907d64c1c2c993e5052a0b6420189af251a23d4326920512ba2b649248afa935f2ba418f8b2888070c841948c5318ae315403b934485b3054c0688ca11ed1064e3ed846b0f26064c6de859b282a5454201868b02a204fc16c833326ba49f46f38215135d4d762cd87db0f261af493ed3070cca55da7e5c05b00fd100ea8a8dbd0b36505420181930fb611ac3c9959702a2161419985bb0b724c1c7e585330a6a14dc332880510060f7c1ce94ad24fa029c27d8087094e01b49ae953d030a0b5a93ec1410fb611ac35e956524f9565ea8a82d91b7956463a9816916ed0b662cd8151028211ac16c804507d6083c0565537842a1af2a8acdbd0b36505420181930fb611ac3c993f102a216140a0951506660b2c9799536aaef4c1c8d3955f82d25482a9fc5cf0bbe1deaa9bc59b0b724c1c29a880324fa54be1ef8804a4fb0f9c1ce8ccf295a085c043927caa2f15342ad8b76aa2b36f420183eb1096166c3c987db02a204fca0a951705a21744ac282baa933084435e4dbd876a054c1b0868b0806064c3ed846b1b7a517c8d790b3259a0a2487d545f8ea605a45ba4dbd8fb61e4c9f892f31b7a469aa01c2051ccd4d36308934ca7e3379cad453d38c7a469a201d47508050c0e0b48aed063e2cb2180c30306021512201c5a1282a0ed40a983610d1611ac2c9819308064f4c18a87932166449c31e8751234e2e2433253d38b4250543ed85a11e8a1adc33a86771bce1af418a85070666161c09f82bb27a54f8e2d082cb2add4f4e89387512a7d4e061418b18a67f1e44404532d8f8e291c9c050c3a18644f437e9136a59b084c35e512782a64fcc85987c70c7a55843f4508b8fa607fa7dacfb52b462caa7a2c60b0c1a14926f3c5d10bbe1ada201c3b502a60d8434585a10326164c3ed846b28be05442c18f150ea21de43b38403014e379c4d189a1167a479c3e384d90fd225d4470847b08fa117c1fa8b6f0b7e4e1c20c90069bcf04fc6f381531e8a0e641f08205265a447c893949921153d1609f82bb05a208247a28fb586420ca462c4f45a1fa4fca6f3c213042a0f847a282d08807168478a87670ef205440a0813f0b0a517c0a986bd015a004400b8019008a4dd420182d10a6a14dc28082bb07320f8440583112a9e4e1c06592091f0e055c8bd4dbd8c7a42ca0c9c3b502a61bbc158859b260a4f94a0a85bb28ea16e40c985330a6a14dc0a88585028236f418a8333010e379c3bf8fb5259a0a541f38803073a333c39194ad01a2085c036818526ba2664a97899ea59b0ed40a986ef05624c14a3a859b0b7616e429a81510b0a05046de83151bce1dfc0438fb5259a0ccc23580ad008a2014401839d07be1c9ca568936a59b064c574952f15c53ed6199859b02a205042c285b90a6e14d429985bb282a4f940a992cd052a0f9c401839d199e1c8ca5680d1042e01b40c282cb26ba545479a812b1f694b36199859b02a205042c285b90a6a16ec23580ad008a2014401839d07be1c9ca56927d926e2b626f3c3b502a61bbc15893050b3616eca3a85b90a6a05442c28dbd0666064c25c93e502d2557c5948b2327ce2c9a6dec3eb0e56200a523c5ad2a6d127e2a685571b790ac604c82b106c2127c523817715ae169c2a9858b09ae16a448792b11bcd48363a89402a2530f7c8914a4781fa05dc0878a47159d25be33c81fa893f03f4568855b093e1dfc1909129184e272c4e493a512de1d449f88c1ca2530c843bf80fd27be043c60e449f97ae0cccacb8bb286c305c424f82b1013244a40b48b810b4e48340a191e30f9e1fdc16393e306c1483608c80fd167a0e0409c85a71342268c4b793a5000a4c2c1ce940516ea1d445b78b19280602ec47780d302b144a60b4877f01fa043c5ba93df062a53fc581449f82e2127a733c097015914b613d8f5e893f16b404c912916560e1c1cc8791198e2cf47588809100a2e0409c8b190d861b743e2859307062dbc733845f0176240443088e502b214b424f5129813244a41c393f490af215c09a5129a7ea0ccc96691288563026490682b127a62b4499f957724fa309aabbcad1267e))))) (q (q (q (ReplayFast.packedGroup 6 0x16c01553cf8a9a4f3aac8c75319994d7e2ab935ea5ab15343a992d4ab1712149b455818ea6255aabbc37d19f9212642480feaad3180494055658b365052aafc065019523a61fb88e926c9555e27685750aee12bc29f8802aa832ce425d8b34a6cb12ec9b2552d9c125452631c59118c523f62ab863b081e141447e551f8b22255a63bcc771b6619046434c778c7a18ec63b53ed921621ca9bfc55327d933362688ccca65b0a7c88682a091d323a4996536b87ee4cb2666c58f07ee18ec666532d8a9a163c28a485b90b6161a981d3030dba1b7c68f53039bc21bac6935205850a325289ac2091ccd33362ab8ccc91830674695449991820f7207ac0f509324daa58ac0b5162938563ba87650bd512660b78498962b02dc58a449982d2166c24c9307168512660b4920509321f244c989950b364b845a4841b0f9211ac3c98b4d0fea1fdc1b0860b1c2a44d2902d3030931385643c865c999b145447a864d240a2574666449982de126242dc7d510b60d8c472c68308d111de26084768a5f0fd4a8345298b364f9224cc16916a2164c24c8b4d0d1614a45a485050ea6238c2978b4708be02dc99688eb16664434587452982d22d4424c8b4d0d1613642c988e30a5e2d1c22f80b711d62c3c294910d166514a6a8f896b256214a4523452fa47605a45a88499169a1a2c26c88e516851266982816916a2126459993750a5d2396472958b169123962358dbc8ad7134c22f937e8a5f05a45a184d30aae1264599859b0b5a054c58780b527ca0e1c5a380d11642117c2078e150efe04642974499a60a05a42cd8b4309a64f945a3845f016e103c24c88e50ad651d45a4551f8f8e54b43f453af8a76200a9bac3a7275d48ae2ae922a8adf2374457856e91d7136414188ea9b7b043c2cd855d26ea36f23b1d2cb0ec54ede27484110ac64edcaab55178c1a180c22855158f220eb440554f98f220eb475854d7a70e200aa4cc68b0fd1517e3c88802a7a7240443047a38efe0c6c3d1536b81ea05a49b553978c0619729b5c15329ea2d2a970c5a70fee4b949704287a6d6349c1438c46a6d709e41408c948ef3043c3bc47eb8ea61faa974c78f10154b9e3e492e92a814b863e485a725c24b9c942535d8eea1d9470447798ef248929abc37d06f634029a4c4370cc54c863e4942aa38b12fc05d81592642556a3b1c7f70fea1d8c8e25345999e315c0a0858691d323a447a5341a9ae238a99bc3831a1d4af620681b4a537174c2ed865e85b3173416c528d8ba6176c32e5289a8060a3c99b8274913b01e42698641113949f62ea85dd0cbd49262e69408a27f15349a04947802202b23cfc09306091c66aa284eb019915ae2d681390f8e55a21eac2070d790c1602d80ca85630e7475840f588d61e4c07a856b060a166c1ea86ef02d244fc41d85350a8e158c2dd83610972331c9d287c90ea21fdc40186870d8654843328719128e24343d0879f05621dfc89a8b22a39301e4574513f81ea15ac182816907aa1bbc2cd846b0f262dec9838b5f26d2199489a5139809a4d5a89ac63b2579423609681312a75241603c8f2e87ab166c235879302d2241441d85350ac60d848468b7707aa2d6a846c5bb12b31f243fb8723100524162cd8b8516f64c149f285bb16be2dcc25c845f016e103c24c88e711ae256457843d595da19941ea440591fe24121b0cea908090c1607a83b502a60d841828169170200141ef908d2ace2c62846caeb0c7a1bbc3c9827d0f9243c47cbc879290930ce2e785d70cbd0c162b5816907d63e5c2d39405276a331c00287c9167a4dac3fb8b2b06e20c1408c8fb50efe448c84687a3068e30ca893c44d0cc943fe09f82ba9407280c16950fd8126032a7a2c5a10a4a2e247a2933a9f3753e44d14f9781ea1f622b5d4750ad53da60d781b100d21032761c16915e136f62ae922b255653ca6b9c14d0b0d32ce308933a98af028410049af882a49c2462c67903fd15ae07a87d908fb1ddc9d2447988f215ac23e47d982d22e020c9c5350a6e0c3a07ac193118a32cc3ec859b01ea0f0e1c995810b710ac64d783290642315a07ac59b0ea60ac434586ef0f2603d4983866527a635b207ac59b0ea60ac437787db08d61e4c35e80f505920ccc2dc93070a6a199404394f70b9a35b431e901d1e5e073c0de90f1078641ca6b6c16915d103d615886ef08d61f6c6f3875107d60f94a4c839901e9354ea8f89728fb32314659945e8a5b14b430685870fb21ada629c43f239123160c98cb3118a314c2cd82b10dde1e4c98386652abe46aa629c59b05621a2c37787db08d61e4c9f892f3059a4c1c1f2913b234e54841cc863b0c7a0c846294c638a9a4a32462c593032603f41588cb30d1623143e38c631aa60e4c15f939a98c750146b98b3d18c64a349449396918b23143f48b75191a25c448693969aa7354c659940503260ac434580fd0b2636f489c8fb51ada0e1c94688c50c9a1f1c4ae8b3d272e318a6decd531b7a0e647da913e9b7b064c15886ef08d61f6c35e8cb301fa0f8413b82071b7a36fe0a187d506c536f6a02868b0b26449c7da87911ada4a3444493489adb2dd41948c8c9aa732cc0c982b10d161bbc3ed846b0f264fc4979953f058e0b346b6839907260e747da8d531f7643f26b6c19305621a2c3c9846b0fb632cc37793f125e60b34163953f07c2) (ReplayFast.packedGroup 6 0x4172aecc3b10192202c2c08585096e15040b3424384f6090a9e2c06504b606ba9dcd5d9101e20646d552b991c61dac19c91a50b820fac9dc93c488f30fdc23c513f803e00940674ed78b1e44fa2b7c58f0d164f3c3a9856f12b92ef695c88e29777035c76b409f813e033a1bdc37b177a2f3c1ba8bba977b0dcc1bc8bbca8fb060c8194ddb827a26fc4de91e69a07367c1fb8d8098ef31dcb1d8ddb0c7e36d21bdc37706f533f60c3818904dd328e6818bbf070233fa63ec34d045e0b9c67e4ba382b631f2579cca315e605d40b488e328462e8a0fdc38703f651f44014ca78cc2197c3c48ca6a37f5a548df91590de2456ab4ad15d22ca1c1c8b55693a24640140dd905cad1f5a3c5e356918e524972b47c16916315a0e58c839f2d055a36b46879d0f32459ab46d1730f3645a2b45c1d3038e3efab44d05303763feab43c0392d0b4e341fd4f978f923e5ab41c169178d5a061cc87910a8a15f4402567f89a622661fb8898a7af1a8c9eb449d881e131c05b849cacfb1c9c92e41a580620694b3dc1f7236159e601e8fcaacef089c36556758f92169c09e883b0a6214d429b88032a3354648fd56738d1633aab37c59b2cdd256610d82ee8eeb16643e495f312f225643fb8775268d59c61cf813d283e59be0a894b9821652e2b36c809256a20143e086e90c0a3c8ab35d2e50e4a25e28eec149074a4772b34c06b0365497643687d126b11f3e09091b88b931f3c0a185c88eaf04f43ab45c98eae57c22e0c76f0c061eea157d25d127d079e3c2880883cb07940f38003001a17042e482af2501472612d862f239524be284850b0af615f4497475b8bfa1d6a63cd1c900ea31e28e4d1c916ad599e303840aa92719b4a49482b88e210841fd475b8a260ae4415875a886f1ccc21b8664accb14dc17d965cacc7205c67841eb8cda07aab30c62f2cb9597e22788caacbb00b40da80690a89596e397838aacb3486c940550faa1e595e5388ab310222abab2ad6552cae34a44088d0eacaf205c4078d12acab34c4695881d1a29594e1ef829eaca31c0438b870d23354f3600d93cc8027006c009807eac9f17ec9408869245a19b449f564d85f21ebc1ce833aac971bdca5356498dea529a7d4d649006a00e47d456499f3200dc7fc564785fa52d2b22c44f010d590e437884f020559063db84490cc958fe2ff8035236121fe43f888b0013068c00481e8ac7b16140b3563b95de58ec64b817502d231cca118b9eac7705dc5775639873e0012b1bc05b289958d60ba9524ac6703c407f5631837a073c81e54f5a9ea2b1c0b88b4aac5f3c242129156ac5b009c00c80acac57009400b80acac53159c2b2850088cb119425b5627850a0a246885625803a008c06756238dfa1c248d65621ac3a31bc64b881b19294f4e09c87c72c26117c9e9561dac3a20644078c9cac3f2e845ce868b1729587664d8813193d51fe2a9947eac3702741005619903230aab0bc09d03f15856b0a90f10df643a2b0ac7030dfa4662b09c13902320e040ac56118bde188421387070c8d583e2f983b72c1b0fecb05c8c910ed582602d80810026033a42dc7d510b54ea6a8c93a8ac0f04f4b02c5a10a2d580e65181711745580609e93b2abff01e498d55fd86660f92121c19d048557ee25784b30832032aafcc055044a068aafbcfd91fe207147de55f5827a058aaf9c7c90b321fd20fdc68103f557c62d39500abdf0a4436a8736a5331dfc18f9298abdb1e4440555eb870e1e441008681100557a63ea8802a76310941fd4e9b869e333a341c17511c507f634181fc85ab4ec416a40a5828602940558e9aabcf34544098d10aa5b3c8ca9655e58cb2194c791555b803e0094065553d897e556aa85c1432a794fbe40a950a9fa7155c7e944ab8b0612aa4b0c56712c1127e2a9849ea4e7152c9f74c578d06315a705c2ff04b20d3c7059273040107c60c381f09e7b4a6c79e497d8aae25f298fc5a7263d522e2a9948a8adb131c2b648998a9622629cac7912729225e25d8896aa17164ca8553438f0a0ac28bed3431011348e05b80b51a4545ee8be917b0de245e2af1c19d1e9d578636f9358abbf18fc8f955dd80f218fc7974c7980ee31e2aedc6530f8157666d688131b51575e32d8454abab008401383f1019612c2ae9c33907c54b863e485a725c21fdc012801727ed573632b95ccaba3011489a55cf870634caae6c6510bd54ece28493b2ab9716343f653b1a7620b42ae4c4cb1af155ae3098ffa89cf062cab5446388c6139a9dec46327791a4e0438665126d031e24386928183030406355c791922492929c0d91ec503ee08380fa89c7118c27193728faf17ac3eb9252ab8b1e441cc88089e3f3c7c80781bd20d1570e31d91f2ab83199489b52c7a802197a4b2c4d512c924ce49988f28857239c46b842aa11b18f496348cf8f92233a217d08d085d5476a8e8804a41b062c0c282d105a603f490655bf8c1a254aadec14329c156ee43c9397238e1fc2abbc31b064e2caa1bdc37b2aed56e6485887e82ab0fdc0aa55b78316061c18955b581ea2d4aad9c83b0a6a498aad8c1c3292d56be0888b88ab5b062c0c4835cab573aa44a955a78c0e197a215c40f097610aaacec06503694aee25f8d92a53304641c2929890b304d442c92ba898b131420780bb2b39568e0b68b44ab3b0e0c362849cab2f)) (q (ReplayFast.packedGroup 6 0x238c4ff8b09102e2c0a4ffc0bb06721a0a4fed4ad1ed215f49ac48a783a23f0242ec19d204640c41a3902c84fb099ca5641fb8e424d1a0aad2a30175035617a94ac817727fc66f80bb02aa2b6413e8cf30c7a33c40fd8cb113fe2bcc0ce8f4b02aa02ec5088a0f2ce227fa05dc9ff02aa02ec50e9639153102ee4ff8155142e4e3cb1c80bb19c65baa05dd40713fe4e3cb1c81fb02aa559cb0193b504fa285c56c864101aa32a45028cb92532229c42e96130176169c9858cd081ab501c4ff938f000a0f7cb1c81fb02aa559cb018cf904fa18e456c9449123e007c012818513fa282c06a819d01763d0c0e88f38a80f27fc9c79639142e20645da89b3123d4e3e50b880f13fe055450d81712ce22ee2677c5852669285e4ff8a1719de4a4ca9152e98c662022949ca17123d33be4ff8cf7271e58e40b88bb693ff0554b71427d82aa5b8c677827d03f64a4c4ff89fd123d4a4e66f815519de58e4b01827d15b20c5454c891f1366283c50b85530efe4a649d2889f0ea2501a677ccdf02aa07ec56c9293143a286cab1819d25d233d4b388cef1771558eb389602a5d3055450d8a1d03f64a4c13e8cdf15b2558c6798af32ce23d2e5d983852532229c42e80b52c2632fc3ea959f07264ba436e80d11e95558e4078155143a286ca91d671176e055467752af914e2174b094cef82da335a13ec1552dda07ec0aa92af19be2b64002963907be580c7cb8cf9033a40e413e8cef19e14abe65a8cb110322cb267cc1b1295a1e3c4bc4cef82aa58e4b7596dd19c7055440c96e899bf559c0aa9391073a337cab18cf899bf05541ce93912ac633dc4078cf09437283c50b880f143528765088a1d101e286266dc1b1295606bc2ed801123e1335e5818b09101e2c1a61ccaf502322afa0aac1fb02aa21661da833a82ab51d40fd8ad9062a238c2cd88a9260e16ec2a384b90eea0554b208c3919a6335c66d850519be139442c942319c633ae582880d1611338e3bf96ee90b32c1c673811700ea216407e816926a62eda66fd47519b6166c9838cd718722b649b48ce319be20345838ceb19c1337e56c8b0519be33ae03d960899b733b4677880d19d5335e66c8cdb101a335a671d2af19c5334e65a8cb7101a2cb20aac59b0b7612e445485470a6e4c1ca3a93db27ca548c0aa8ba502d22bd20aacad92dbe33b46698bb10efe0552b6fcad90a0a5b7c3bf96f115f6055455f56f18efe2b64b77c11700ea05a4b7341558c820552b73cbab175e190498d5523827a548cb72c04302a15b7e5838cfb1ba633646708ce700f65abe1fb889682ab3154282816915fa055457f47758b3616ec3ba967f8b36121c80c47758b3622a429a87750b754abe56c92af2c130fdc0438f16aaab0fdc78b52c9903a5b9a949ccb51962203c65b52838b1e59fa0fdc3332506238c40d881d03f6582494996f3160a0ebc0b58bb4a5272b6496480872aaa1f2494995f3052e0bd416596af126d58265088a0f2dc94a0e58383330d0507ee0fd88d98666238a42ac85502690df62bb928283f707ecb7096de83f707ec1d7963483f72b64b7794f90b5e2bcc13c83b5267e1b740fd96f106fa034414b8ca11ead07ee3c888050aee49bc2c2933f0dba2b64a7c85af15e607ec1da812102ce0a5cb04909d255e2362b79d2932ddd5bc65db881117715bbeb778cf9103633eab77c811102a33dab31d66319ea207c67c5663902a598ab76d39119ee33c44078cf8a7234e3c9c88cf2add72c1c581881916095ba6678816d17695b8e47196e12dbe5b8c67996e79422283c40d96e5923e33c2b71d6e12dbe207440f8a171432247c67b56e1902e204467956df99ea207467d56dd82da2edab6dc6030e421ae2b6cc5f3083e1bec1fd95c70c855b5e33987250d75026e0ad809b2bf60342b6acd111a4e207440b8d2d26b634bab69cc4d187a205c62356d1890a314ab67c7c90b0d5b36303933aa92b0944a4a56cb8a8a0bf495e520b8c42482ab64c61b0c8e248c91f8233076d482e323920b10bd5b1e48386caad8b0cf415d56c389c602b215cc03705715936394964cad83017403f564dac9a09d2953c1bf0c42015495356bf88820202a68c0f129a12e2602384091712254a114c72f04513dfe3108f7ead7b01049c256bb88360202b5cc513006e1a5607887430d295ade127955ead6b4e2c0be40738abe021a038c07300e15a8eb519272a653489c2c29328ad67206c07a56b1a58a1512b57c6052d5b21e433156ab873a0f8ab54c31b07b94c862d39320ad4f1e1492e87b8ad4b016c97a56a391de4ac49b256a18f0a4c8aa13c785264945f6a13917ca7cf155c3a993e6a9af15cc2a24d458dd6201a3abc5a70f9259d43ab87f697b3043c912467d8cfa11a2596cb2d17b205d46a24d558672159c3c292b50f821dbc3b095e529ad2f666aa8bd902d22cb2b4fc5670f813556596942302ee3552b37c13d072259ba963c609258d5a76623817715b50c260c5818706114ec62f993b0ad3705243ea83a906c50026311866f04660022851d23f245a217c2e2893e9f1f14cc2a08539280210ec3304f839f063f140e58f1e9f0706340eb8f1e9eff068c90586449d0b131c742872b1efe3e12742cf8f1f0610947424f7f9cfe10947bf4ec7a146109476352e9836252b4974569987523322b4bc6030d6d5a568b8909b0466) (q (ReplayFast.packedGroup 6 0x240c9bb4cbf901a564265bc54b10aa49ca658c537115132be16587b899573b345dac0dd1cf1251e049894728992c465888adb00ee30fa588c07500f22c425d7d0d3038a4172490c17f0c4624825d5ce9703863efa4ffc33907d50df61be8fa502623a321bec12d02563ba205eca1b06fa2eac43d80bd02ea2c1c4ff8b05a7b659d24ffc5af15e609fc18483b501760a740ba8cab160915b618c831b160d02f62cc85b90a6e05d44c48987027a47ec05e80c3186d0df650d89ff1152151c29885990b7621ec1848baf160e2afc57a8c390efe0df427285c915fe2bdc05b856c975f16ec25c88a90a8e51d4184841b00ee05a45db8bb1174a1dfc2828117175e4f94b738ad8975f14145db84b9083602ec5da8cbf085e4c6c5d684e5175d32b63e495ba93ff286c3e492c3198e27fa655c7c90f26106c31d90f110f24e5c8e3924e995301dc650c58f2d5d2ee60dd90be9613161c23f809494372c2450d81691771286e5848a1b19ea05d45d5d42311c52bee2b0922486134c2457d83090d0523a612b82552be91dd60fb907686134c24184437d8b5e02ec57e88bd01ea2c1a184cafb02d2508c5d540bb8176238c0ba80bb11c61dd46588b0710222c2205dccab06fa0c24a1185af260a32b46578ca90dbe2bcc0688cd3196e32b46558ca90dbe0c24a11837d260a32bc2d78af301a2334c65086c30176131c7b2816909e61c8ca3a8b0111d23d9a669c30901762ebc55f84c7017201dc7b28e7709e64c5a654ccad195e32a4655830928461dd4ae28cd317722ebc5d28abf0b56103c3bf81170aae0c24a3a93db17622eb4282875311f623bc9b54cd3ab8a567c6548cad195e155c1849423196e02dc0b48af515ee30e43bf856d8ada584a65bc16915fd32b66568caa995f0c24a118cab260a2eac0b48afa995332c41849423195132b636e8cee99570c24a118cb119521dd4184942319ae05a4675437d8612508c658837d19532edc0b48b06942732d418e8ad886fb1dd41be8cb10176284cac28cd294271dd41be832119d50df6509877506122b64a3a930527b633643ce8799063e0df4ae28ce5196e32bc6548cab19be32b21beca1315b2336418f8309284632c439585bb06fa335266cc30927b64c142d7829315e62b64a118cb1176e33646708079016a134c673872b0dba03440438e7e99cf32c4184947519da1414a118bb70b5a1dd467d93db1ba63384acf95c519ca330c65a93d319cd335666a8af499df0c24672d55727c9338e29a880299bf164c08e4cd7977220345da4cd582d23352474c77519622c245838afb15fa2bfc3ef88e899ab2edc9e88abe8eeb1dd41844cbf976a2edc31d8baa8eaf22a42988756996322f4184411d8a960fdc25d840f02392866360922b2a1a181c0258c53087e13cc3304a0b8f1215124dac44d0a010e561ca94a293673b2c75581b91d29247e0b88177157d0c261848a1911c658e45058cb102e226cc4da891e9963282c6588819061228644719639197e4ae45db4cbf99620c24505881902da4a8c5834cb18612286450588e32c722ed40b68b049433282c40f8a1902f22c1250cca0b06122864951830898b7486c0be4a19903a286494943098612282c50dc1771611282e1848cf514164a8c6794a0b861233d450596392592238a50ac0332761282e1848cf525460c2467a8a11141e247c1848cf50f92282c4018cf3017633c440d88e3198e559cb018cb115b252b47cb8c5a941733cc50d8cbf176604e41848cf50f922844507853f0f221e3c3c58cb10702046450a8cf11036238cab380052c06200466a869d274a2ecc678811919ba47146728a11141e385433b84b7015e282c0ac4cd5997e04e45088a0f0fe61fdc70a85750b461a1466e9617238a12dc6724a1d8da61a1250dcb03061233d49da88e3142a33c440d8cf32d32536250ac30919ea2844507891e86131f6c1848cd7142a5b844718a1b143a30be0b49671176528563ed830902ee335a184c3091026205c50a8c2f02ee238c3c280bb157e33dc4c489872d222c12617c17106112856184881714290fa60108029024a554a184c0bb185e4ad42b38cd50f762c0c1848af31422283c03b8ad9010e09ec1f4925d0dba59f43948ce5098e3b4a1f4c7db06122c0c05d96630536238c67783e8985f30bc3ed83091606338c0ba88e31422283c3c280bb19de20143e987d11d1e33949c386050f82508466f4e8f8f0a02ec24881690dda2ecc3148cf7a8421f02617cce31422283c6174ce39606079c0ba8ce3160533beb318ce391c60e7c66fc169176533463c285672bca1f0265ccef51d7e08e473b4a99a09207448174a17ad163ab250ac8e3142702ec1f54a0b90c6228c94c8ad8940b1e140f393ab10090c263ed80bb140a0eb4a7c8791267e0c24b3188e3142628446788a0b2721284e47180bb075a0c2499f879129f2204c4078cf7142a282eb3685371d1e0fa2502c0bb140a204c40b880f11c6282c471839d017633dc5828a13142a1e14b3694212dd128163ed80bb141e28446588b03022e2814b318cf111c64e44441839d0f0a32fc0f3966d275a1b0c2b38ce519aa50845d9813907021272502ca17140a2eca50bc6df07623b3c6778806940b02ec50296e111c6282e14996aa940b4d0c9a049ffac6a238a0aad0311eaa08c483c40bb817622f40aa80bb0672) (ReplayFast.packedGroup 6 0x270e4f289eb13ce4f9c4fd49b19362270698e8310937f0c447a0817293630c445038172893f127c31d8ea6893f127c5444957933e1d4c4d648e9954e1d4c55c48cf8ea62a323f6d3210b4e006428488cf0f920252188c7ed0622049400c850911d227442d388cf0f924c8404a48e9930205dc4e593db13861f6c4c083ef003217942e98021091e54244e08081138e1dec1fb80770ea63c6a3f6c31102e6009c01094530526033c3d1c39f2be916760b980210f4622a2188c1730622508c2ce47a38a6e33d22cec125062254242f285d3139a271c2ce89d10ef620343a9930913824a34a8d459d939a0494188859b260e4a342cd9307138218ec2dd89812a12271c1f789b100f65824b3f89c286230c442a8c9cb02ee2602188c1731e4a150c1cf880928ca23a41f34173862239ec0ba89a3261205ca185c30b2b0114962af9460891f0fbc00c83f10042158c27a89be86170c2c9e7417386221e8c2478173134605ac8db89ca82e705e40b991b71301130e2f085e50bd2176c2e98359156a2074555449f8c7a2792247c7a3024a293c9468311073617842f285e90bb6174c24784c306b2127c5458abb13ee0d9c8b4449f8bca17a42e987a30bc2176c1cd81250622293c24784c306b21dec946849f18622acc8c78aa4893f0c4473f839b024a0c4452787a3091e130c264849f0bca17a42e985e10bb60d6494683670b1a16a448888af12ae1d4c542863b22d1130e5448ab515562ae455384c3103a52243a98a2b1221123e2478aab02f2269a247c12507360fbc1f985e10bca17a42ed85d306b214945578a8b157613242a887c706ce163448888af27de1fb454b86870b3a13fc24745258a4a17942f485d30bc2176c1ac8125251a0e6c4d189991e56130c27f91988a4b17942f485d30bc2176c1ac850f024a4a341f783270b42043c2928a69147e44da534c179186128fe51f83ef232217942e992ed05820b2c7d99113203a00dc0789643250128fe1f791910bfa18048d582cb2039273e0ba89a88f47293c1888125139e2a2c544899910361e8c8db816b13811e8e4cc8a8b0ab654245468a8502d61d4ca8f89c112e2497c48687a3147d273e5278311004e00844e78a69019e0ec4658ccb1237129a665891fa939f0084092839b004e033400c802101024a344e789a91302269c05b881b1e563e4a4e7c16b139e273403b881b0c763cba527c3111ba629a40138021115214d429b8ecf149d3a160b489ce9cff05e44d649ef93de261273dc17b0621374e188817b1ba539ce08795a09ba70c44550c175134526fe03f845286230c445508a70862327844ca8075024a29e41948021003201fc4df85db0ba60c4492f8a750cbe0cec31e8ef0937f26fc0b4899499f7157ca884cf78ea629b2677d4f3059e5432262c13909892a0e0bb8a708623265400c802700420c440b489bf115214d429b8ecf019e057a188c1691bb50496541831115420e6c18884cb117a0cf41f780190bc2009c2ed8021024a02046778999130a01e44e28201019e06cc4c580b904f639fc7398e711cea13fc11987331d0933be0bb831093df01dc03a89e4824b1e142b39553024a0ce44f7412580520084ae28809073e04924f7c7850ace554c67b85e10bb61bb41ce83e486231e1445e8a83067a00642f085e5005217a41f885db0ba6008453889a31f360e7ca0e81e70b0a0c4415d8cef0ace33ac67b8aab06b201fc52185db004227bc0da80751d763c4c1738ee699ef159c1f7801907e2196cb60845699df22f43c28a8314e20e6c7cd839f03ce50742c283111486268c00c80270042020454384c700ee27140678a3101720dfc73d49c5a6862712188c02700420cdc090831102ce33b613480ce954705dc0b88980954305dc4ca4a9d8a92479254dc39d2ae92a3e0b88a7091b7164c28283f70a96291c46d88ef08ea1f7c28a4a6982de29a2541c17b02ea22f44d14a6982ea2602527c0cf23f510ae1fb854f2d464d94095842a948301d478449c589fe001a4cec7851d9d0e6e54d839b117a2a821cdca9b151e26741cd8a6907de0c9c54e89c519da293c8db8aa324be29043bf9507150533b654d8a9f8faa166c0a193b2953b26741cd816b14d12a6e4ce839b153629a2547c99d073629a45478a9b82f22a72547c99d073629a445e8aa110222a8c8db816b13892a0e54d93cf0ea62574515c8af2a3d27a60a493b287370e6c6778aa2873733b45508a83153a203c1cd8a2b062a33dc54d89e901fa4f7c3be943e93d333dc4f48ced15422a6c3a987db0bca174c3bd839b028617842ed81510b4a2a3cac78a9f0d6e197c3458f8a99ef2a0c54e839b2a22267429b816d245e2712515d58d073728ac4e29607073528ae4ce8a8302da2a721cdccef154633b45508a9b0ea617942e9877b2b0e290401482bb133a00642ed802113d206d403f80751dca3ae4173819d02d23c44515839b13892a0e6778aa319da2a841f7950715361d4c2f285d30ef6166c00c85db004226749838a8313d2198c042864100f63cb267ad1b923f60e6ca264cef9e8258e44e24ced867233b4a7d89c499db22f40b88a9c99d715f42a24ce78cd617ec347921b20ed1b3e2bc90288d9b1b342e286ce99cb1a9cac94ce1849e472a66fc5990b693366485888a8be317c421282b899af15943dc4cd584065332669c5ab08be)))) (q (q (ReplayFast.packedGroup 6 0x1efc3cd963a8a073e2c06e8e1087fb106c21284271c76562c71e432d809e3894a3c80d91c8609a47084133884a31fa027c5071f263e6c43788b70a16143402782db05be38cc15d833d1c6e0f2c1b4412d81ba38c2027c04f1c6d04a60738e3c809f3e6c3248e3b007221bc45681bb079604b4196832b1c2e04c40998129008637ec2bf853d0ae614c40278e3f1f96021c0af844d0b6e442a027c871242a21a491f83151bee140c8fc8795009e016402a8081105e384420d864d1f160fec90683fc825b0f2c096464990e62424438883d0376141c02386491c7a3e9471f8fe72cce37ec20d803100a604c403e4649808e141cb6884851c7e4d3420386211c8a106c3cd86489f4b141c2fb8e41008e188438386470c8a106c3cd93671c893e6e0dd81910a0e3e4e30085fb1c7617dc7204f919bf63e2e01d85090a1a024cacb4f678a62161a7b2c1bd1e97188c9d095b90d953d0e30d803103ae109c52a4f418c9a30d26d9c4dd09c236ca79cc5072b493cae010802701953c6e0b78c10986b152c61a4f1989b213846d84f118a7e20042574ded87ee37b2254c5390952161a773cdd91022362251cd45f076528d66c183f71b4128ce31181a486af05f45219152865f19bc1199497065e07a21aac35706a928c63c69276945b107c5284a29945243b438290f294531bcc37c90ea944b4e1c9ad487b946200a42948029146221ec514898b89ca165c2dd487b946228cc01483ef0032008451c887b0b3220ec51a95310aba32b44c58a25145a18ec1fb80811dcb01dc78b4a39946228cc0148a391dca28d42cd95092a6228b465f8a249dcb22f4518ca3102ee262a511cee514ea0a0c5114ee5851609fc5194eb38e5e4b321b5c32d06d60b6cb624ced8126129c0328cec9d4f1caca17475b806e1d6a74dc5432cc9328e1bd8ca29d2700ccb074dd38506374a67dc59119f5294601c8a508bfb17f4b5c411d8b1e047250ec7d3143920ae2fc882a9d1f17ec93f4e858e26588a54ec58b15392a163008a8499af1e1466b40d584ce035273fc6732db50ae62fe82b8953f098474d48e587e62a7a255c57b09550aa610a82a88143028447241fd814207f273dd1b5005139ce968802892fb19fc9a244db89b625f26e9c0b92ab933ee2a691ee99eb4e74ae24c319032570a475c0b911d52ee6aa581ae953f57540144a998b3250aa546c10f27c52a1601c83fe8e3b1c744eb9488872b18bc1ca94b494d30f1c92b4a598bea00d452ad447031d294e2d285a112a52946300943b02f9293e02f94949497011c2fb848b28aa4e12134c2692139290e2fd91b0947f087c04694b0947b24b4498922d243252c4001928094573fd47f887971fe528067f881cb1f7926ce0e181c1136527de9c490fa93d327a44fb8fdf038a403a4fbc1bf0372438a4f4d069206e07447e249e593ca27a48e981db03b23aca4f4c9e51d5640bc0ee904893cb27944f481c3038a3bc24f4c9e51d96072c85f49e5838207240e38ed493a327944e895f7038207247f049e593ca2a640e681d5207127967de8fb903b63f1a4e8c1b9037e2ee24e3cef91de61bcc77a49bba8e62df426c8b64936317ec83b49ad82563e824cfc263257d04b6096832a933730746138753184926465ff8bf70ea62ff22cec5d125e10e6e37595d886230ec4a0b412586222aca014c029024a4c72151c0f51525049654f812482e714d44bc4125805204940b48990805305cc09282a31322156c1cd8a53005204f42cd96010b3a292c19387c9244e2964a848a3d102229443bf93dd01fa05422cec029024a0e6c151942314a50a8e0149431153e0e6c01494fd156605cc4d1879314e2595c193859d14861dfc08b899b154a4f3c4ad889f07524e6c15182ed06f228448868a30933716843ea89e88b3b2214014448fa9e60b34a86439b805226c4092839b091d149e3bf811711f5148628f82cf0a410e6e1c89441110a149c0138021019e006404085af02e61e4c1cd85db0ba61674149824f051e198c500849f09fe132c9188f1e8b3b006401080810f26176c2e983e1036a198c5008937057a50a4918452782ee149c2ce81731376267c3a994fd1359149e67d859d0722149c0b9839b00320e5ca7e8177135a267c4c6858d0efe271c4cd84bd24424dfc07e8315282a0f84a019458938f53f44d6935301fa132c91049bb8ea20fbc29249b1805204944db89b0919f233c542452b8a563c62293c173024a20742938a4b136f4c94295c5432385149e0b9880f024a50c4b1c8a58805305cc293812513760e6c01480190042009c4e5898129fa27442958387136d14ae2c6880f0aa6132c2d48913121a0fbc90091c1138e1d447394527824a2a7c4dd417393ca05cc4d181750a4d05ce45e81728a4f05cc45e89e514e227940928a53110605ca24bc4bd0b16149c29585a926a2125a4f5c1db03aa3a4a4f3c7852bd127960b9859d02ee05ec44189949383159c22b49bf852a574a4d8c17b14951676092848f82ee26420b9c12514aa2a7c2ce412582e60494247859d955e05dc4d4448f82e604944d48173024a167474243118ea62a920b9c173024a0e6c01380210622054c4d889bf138203349ed8019004e123c4e1c2950159123e2ed859b0bca16ec25c85d32a121dec24793db0cc6270ca8989e502d226624f2c64125a61d4c87780dd1f21) (q (ReplayFast.packedGroup 6 0x1b7425b451f8a3e1db43dc457390ea1fa228fc6070c0a147a1e6c3cd20a9140e155905c87fb08c411c9058879b075c7df43c98d16354c9f743b78bf65964348439582560412027c227009d0d96220895e861f0c9c2b68af4861b387c0e88e5885bb0b740e881cf1c190b766fc81dd1c4106860e287f082530bfc094418d8bfe4a02099c2f5025b0994a5541298c62099c0db404f8c460682024c221291900f60278e31007a386c0c2857d0ae638dc1db82cf05860b247228049042a065c72087f90fce06340968dfb025238fc317892f04d23a4a096c049007a386c1db82c91c6a38dc0278e31079215cc2be82cf042a1fe47228e410fce0b74161818d0afe0d9409983951c7e076c3244049807a386c1db82c91c6a0b3c096804885cf1bbca9b42dd809e38c401e8e1b030a31d40ed81c103b238fc7128dfb1f160f3470841299bf6013c718803d1c3618e40ee83fd025232020c6ce331c6a013c718853b0a7a389418781c118bd04ce7198e350a7614f471c830d05ba0cfc69d412d809e38c401e8e1b299e2b640ed8e3e8253141c29c853108ae11642429138809f00f470d820f007a386c425804f1c8a04a4024c03d1c3601247228dfb0a7214ec298921d059248c471d8e350c1238fc3df84570f36077c0994129807a386c09492331c7d04a670b803d1c36487471d85130a7214c4027863908ae37ec71d84250a0e04ac5ab404f807a386c2be857302520b3c722804f299a183c71b87f91c821f9c50d4129807a386c1078e17025238d401e8e1b0a0e14ec29894cd299e48743098e3f1c7639143df85130f3632440e493bb1c4904a601e8e1b059639141648e17009e533490e860f057a38ec7208e371c661f9c2fe404f807a083c70d403d8a7614c40278e350252063471f85031c2e0b3415f8e33007a59e49dd8e111c4a06fc02a889b10d248fc8fc82db05ce38e41ef87b9067500f62818e17025200f40968fcb1c211fc631095f88f2b0104adf46858bea06fc3108646831b06342818e16831b04a42838fe71c76180401c818d0afe14f42b98531007a021c03f8fcb0836113402f92811c7a3894438921507f611c472082131c6216dc0af81b92215140e07e83b78afe4d52094cdfb0f2a38f409480db1c2104a66fd83b7025238c45d48e25037a140c018818f10d248fc4148873106221c490a87951c7a15f42bd850b0a12141c29c829f0e5e1ca47208e43095e1a142fd882b2c9244fcae68e3b08d625a2281c1290a0638c23cac1291c62013c71a857d0a7654bc6fd83b7025238c4399829f115a37ec0de8e25025238c42be853b2a9e0a7a1dbcdfb1c7e0ff471f8dfb0062075c0c78873121217d40948e31031a1e5471e83b71c86186c32386f10fe11e566fd803103ae063c43989090bea04a4718818d01b638441098e410e0e58443238e250c3233821dbcdfb0f2a04a4718872b1c7e37ec0eb88bb1c8e50ba094cdfb025237ec1db8e9381b238421dbcdfb076e0ff471f8e930e4e106c45d84a709fd3a4e6fd83b707fa03647498e10876f37ec0e780d91c2222ec1db8e3f1c8e3a4c7c8c727285d3a4e71f8dfb0062073c0c78869247e15f472188d91c4a18bc03294bd2a2a06ca1dbc1cf0062063c06c8e1110e62424434923f0bea51dc7218ced1c4a18841db82830c8d391e235848514a238ea6fbc6030e5a198246cc2272b6122ee2b985310b7122b6018818f10d248fc3ca88298432095c1278e43292e38923aac6290ea91fc61098e4087fb141c1fe43b98836021a0c6c82907721d440c6857d0a7615cc401880504aa22b43f88725053122b62be853b100a200c0c6825510520a640278e35031a0ee42be853b100a200c72387510a621c943948e411c7e1ee406a87df0f2e327c0df8e24905f10947494829831a140e0278e350afa14eca9743b99c8a013c71a832b8afe15cc997418d9c62063471f81d115b106360c68e2503722b620c6ce37009e38d456c81cf1bf652d417a8e3907722362027c04f1c4a0cac281818c8eab142c28486032745140e7188187079a38440718f90879b03640708dfb1c7a0cb601d805f298106361958e31039a0634196836b842e2b62196c32b1c62013c7128187065a140c6fd432d9c7e0cac7188507065a10942fb8e3a8657013c71281870a1614246fb8e430c62293c6fd803103a63e6c1da832b0ce617ac2f686030c1646c471f8e4510de1e6c456813106610cae7cd83b5009e38946fb8e43149e37ec0e98031105e063c43788ad06d60caca69436b809e38946fb8e43149e37ec01881d31f3638dc0c7886f105222dc4568e41076a0f34285850d1c7e3e9471d88bb1c8a1e6c3f3875506d638ca45dc5070a624d34023848511764d9a7d2c04f1c4a37dc7218a4f1bf600c40e9818f10e24854720882b1c7a33b43ca4f9b9c6e0f2c0278e251bee390c5278dfb0c62061c18a850b0a1214e429d85311f3619cc2f586030c16183471f8e450f7e38ec22b879b084a36027cdc04f1c4a37dc7218a4f1bf6074c7208e370afa15cc72387f70fc631d21e6c04f1c4a37dc7218a4f1bf6074c318882f1c6e15f42b98e47079a3e4c72087f70fc631d429c853d0a625a04a564f938e4a19cc376432b85b60caa6fbc6c318ff15f49d7432b82620caa417c04f1c4a15f429d954e8f2b035c70846499c8a0c5429d85311c7e) (ReplayFast.packedGroup 6 0x4f4e320807903c14f4640d88111be14f2633290caa78709fc62453b58efe0c2e2c8830aa767188cb3b41a5837a0692712c5ef1c4915b61da856ca74716449d1539d8df64e7274dc53d1d35386e0e596108dab0fc436a47838062386a3a7c7830e9d20ae019882aa763011cb6853af84ae4a2a2b7c80d0add4eaeb23964c8617204418553a983965b22293c55b0a4d4e8e408958099b7061c66d52a78bea4a9a9cec2392949026e2c1809a9f0701bc7c1539b89764f9a9cbc31b064e2b0a9c9c493047e3d2a9c8c3b11135306e6918bcb0172306a98ac45f26291b562e985e50da94e3eb3593898e6239ea943c3f107e644aa44dc89b250d3d8e890908904723d8a9c2d2cb15314dde562837515814c5625d9314a6db59cc50d5205851648129b5c72b22c14d9e3c483350f7d4d967dd88baa6ab4d5440f88171bb94d566ea88151bb1483e345920ea6a715dc2db53458b564db236ac6d507e64f0c0145045833a41129a0c4d31bb14ce6142827f188d4c868ac8ffb037e414a724c19d1c923da4817531b89ca4912206c545081a59a2159c2b30e3d476e0a483a523b54c5e18b8b2ca617181c33046b3984a205c61646a18d661a8297bccf920b90efe8a683bf22454bc6992852b0f1e47d2969c54310114b463c883af29054b261d88fb3873605140148fb287370ec41cd80c90a86059295fc7d32c354ae6314946310654ad64bc869f24f53c867aa8f2120f14a5e40488070a8658f2949d3250752150c94b528d8c365b62942c9a1102e26aa2bec3f30af90ad619a87bb0c9e19544368f23056949feaa08b36a4ef1c2c8644e098dd600a470452579e464d62921d38701a148ae85d90c505c240c290dd21b1d1d126e05c849aa44f159c3dc5225a44a207c40b8c2aa44b309c40a8c22a41f135438d520d8b024d620a3c147018a00aa900d4f10a6a47528fcc1b91ff547be31e90389a8b0e746a251e58f0a474e7eb94f6a38f55ec27e51b5aa9a07fa8c8c6fb21951db63b6951ca31f0ebc3b692c28b47168c35a9018a25712dc0144dd18f0a202a607c21305352d8e6078dd102ee2d8a6c3c2932835303e607918f1b0d14ee3ea853a981f44aca118c0ea31f05d45b151818dbe0ec4403512b82d22d8a29dc14907524c9429d91d68a7309948e54521837e3aaa050c0a106a912a62118520813f019c29c85870952027a542d6b51509444e0c4818b071e0d72877c9e309ba27b285fcf09200a075c8b4509da11208c47b15049899e3f9281cc77f28fd40b629985350c6d40a684c822d1ea11d6e3cb875a9fe718bcace4ff19fe23fd47f181d91d453fc67f88ef9039a3b6a7f8c1d327253f861f883f3095e00a27e3c339279130d62c78c3493d312f44f446d58dc200a436a4fb9844a40927d9d36123e111e626884789f4b154c2d44f9b8c9e219a7bec4c515b13d063c2969e82e705cc41d4ce399c63da24c1c983270d3a4e03b8b929c77138438f4985a58a3c92262c4c5130a53ea6b6d42309892b6e98484fa898b2614ac284c4943f0b444dc8151003a542a262c985051e0a548859309098a51d46b6958d117a166cb1d8665143e021c2dd84e526d22b6c71d8b93157a199c03b83211de138ee45e86652c7605a405a8adf15da2b94a908ae31c76584c2c78e93225621843cc8f40898b0a5414789852216563498480d1010e22f450f84c515b72e2c0b48ada898b52747be816902322b7c5768ae3098a2b9a7bec66517262af403b86671d013a4e2d788bd1cb303d4b1d4e4782e2311a6b6cd6d1731391664a817715d9390e27084d7190d39060b88ba09c7f55c45764cb19962325c002961c99630014b0e8c99101a325250fcadd02d22e324c2ce3f06660ce41ef828f052a26146589423143e59c40bb89ec9963442c14a828f07be0ce41998e3f130a22a4984859b014e028c29985350a6e021c1e185bb10122014a56928b0b0a01b40a88107196221ec4e9802a996332c40b48b8d06fe2e3a658c66523023df405a8666930b58ec6588adb15ba39044c2910b26121994a909180930b26144c196709c830dfc1c28adf28622af271fc29507be38fc658caed02d205dc5ce8cb1192938fe19c83df2c762064406800515e232640b49423174138f62e685d728a138ee57283f715d138e62c087ff096d32d665a81d303b23f8265ad0bf039e3fc2651d4f5194605dc0b48bf8994705d4a7a437b86f6328c65a837f070a2f7a65ad5cf17a115b6628920f1c710c3e187856d196938e61918317165d14ee29d93a89c6f159c3c292f6986f04f49629339186d38d670a8e33a5964a12718c26300b6129c62e4e258de2529a62ec09d019d31466288ae1241e2bba628cc5d18a20c846394c5d8632483c62e4e21894e13ea70dc5f503ae46c270bc5cd298d1d3e3ae874e9aa7354c6878d27103634a2708c5610815383640a8d2a9bf715842a242f785ee15126fcc063248537a643392849aa7354c688881d1a59354e40c881f1a2534ee33996969923159c2294c5fabce205c40f8d2e92bf00a4a2586ec91e737a4a0285490a9e2dfa45dc217017522b65bb880d16f1226e3e887d31c12514243ad4ab1ef120a61bf8bc68ff3188415747f19e0e3c243ef8f028c93453432491088edb1f443e988f328a119261a6909a879b0f34756457f8d16368a28fc5610a3d15f61f880291e56))) (q (ReplayFast.packedGroup 6 0x19482e899f1e12455c37787330e56252c8b49171213658bc2f993a8933f038c86949599e120a54399820f282e42fc570450392b2021c7848075175d08760ae86ef0262140c1cb94f9075e4ccc994914d0dba267c84d821d18ee458475389c298ef31dc1ba8d6f098235c263bcd1b09824c0a10ecd0f1b12364c10e84c126d6434a281c13102ba140c767899d0a863c946a6899d1696350c6d2832118ed140e098850302b9270e99c90d28a070d8428189c3222a05d4692cb2b29564b6c5754959810e2bac4ac8f089a2f346c68b83f71a49270e1b08f7923f657d488a85410a86270c5dcc6dd1c72200a4e1c17501722dba281cd0f1386434c28180e301ba426c7848f792c36267c02d85d722e206dc113905c9387343c6b28d4306fe45344e18d431a1e52ac96d8c6e97471e3c0db49c39ef202e406b8d931e121b744a593bb2d290d8609e87a3283e0e7c0a883e70086024c4e1415d82620d840ae457f81f600aa1b0c13d0b36054402188a90a6e057c2b1944b01924c9c784942101c62ee2188d0271b7213446e5415d88da04c41b0813d062205742bf8da282bb0d840ae8ba28aff0a1c5dc415d8afe1e142808e632c524b7c09e831106c244540ae95f5285e079a0aec15d225115fe1b0857f174745844dd90b302ea36222bfc36124be2e8c2bf8d4d1b112e8eafa91b9285e4b4a2bfc361027a0c4488a925f0a0212e47319129017e35345d180c50afd2e8e3e485a717451fbe0ba8b7e8aff29bc5388d431b4a369c5a5877f0642156c2bf85930fde15bc3a895af1b3544a62808411027a3de40af8e3920564174112823121a6252c84d51159a1e05d458c50b389b245825dcc29f21a50d861b0846d89fa45842368dd509823782236c4fd22c21364a3f4361872e04f4b1c941f0f460e7c50d80a302a203141f38145098a010c10796791772401478481bd20b904c61b0813108d93a4eada8b5c9cb32d0c03c8ae09c2b385456480791579385603a8e929a9b15b463bc33b22452ece6c480f51b4911b6651859b260a51d48ff936922ae2ecc236943a976751d49b4915702de05d4a324a418b4e4b9a38cc0dd01c63de4aa28f08856303a406e80e322c23de4784805b01261c62098c131117a0d840988a4105612ebe03b8c7a94834d0c3c293f3216635349fa8381229a2904478865b0ace0f7c8b489fd175d290685980871e1205a44acc07916b10ac61b0813112b22b449a18b9b1a062902098c361176604c429488a90a6a0ac40688f7902d247b463b4d87873a0f9a098c5290b364c24454947526d214d42dd9157056251940688f7901ba434c395880907be021c89181311e112ece1b08cdd1765353637795c529f21b7406893e71ef12ece5688959176630145cd807b010e3c224acd5c529f21b745e38c1901a225625d9cb9b1392272c03a8f091a060e7444d865717661a9c6c34d0397362f5c5e394a125b532b60ab914d016a5a0a4acc0b91ef111b60b48cf286c311b44ac8ca306c232b40b58959289132b66518cad06c133ce5a280f5169d32b60b78d0316890d86656859928ea4c1c1b0915702ea50ea656c59928ea4c1c1b0947898ef2c4c07a8b1c955b0cdc1f2497d98460a0c5e3495988da25f44ac45038436087c110850292fb16646639567000a4c2445e8cad22d24bdc63b866701ea58ec0e281c92252434a4acc46d12fa4a8c9d287510b4e40640028371198e559c5568b651bae346c6a68959213625bc33c80a304012ab607a8aaf155a33ca66ed36d01ea4faa4bed3a50b4e40643058751198e559c3e480051cc62b444e589c917ae2f1c5d992b512fa426c4ac92a31849256608b8371064247043bf912312b60f7c44f895921a5291e07a8a46955b1f242d387f70d3e182c07a8def1aea2ab46ab8d2902724ad408c91c51bc61b9c70a4a4782de3622236d46108da39645f48c23222a25c44b9890d1292309c66e916f143630446118ad109b2458427e91d327d6156c5238bc70506434c38f863d0989291e54d828f275a1bac18a90d30efa499c8b8446da8c239642364a1b8d7a286c8b7446da7e64ffc9b680f527d61f6473085930d1650648b7896b08da291a9b6c16916c9396698488a9117a14d45d6916f060653dc9b6860f1cb14db6181936ca3a71e14b1491d288db1e14a7b8fd70c1a58a48ab846d22c151fe27e8dcb099a4582a3cd15728cb2b2c56783f71591518e3a99560a8c3328ca3a944902de166c98491ff28c205d456b8ad515a62b3cac88ac8a8c305d45655449994651d4a30930926d25122a30d4551a0751d42cd930926d247fc8ab80f51a0551560b48b44a897482427d9160a89350ec8ab544797e61a2c5ff4e59a2d2021c33390bf1cb14db663b9168975b51d4984936922ae2eb46b680872307434c0718f08975b2eb48c18b6702d2304a8c1d36d07ee0c225d6c0bd0d162bf40b48bac9adb35b498488bd010e199410790bea22b309ca0c8c10a15f085ca81883998ae20e2678d123200a5a4c0e98a4f1e113376611868b1821286e66e8a1a8aff15fc6c44cdd99e21a2c66e4c7da15e44548c18c7d20e950eea5b8bf2a863070c7e6542b850609ec64a541780ee01d4633540781724c52a02c8eb1671140e8b885031ef14f9e05a80b726054f8e018807d29921e0a9efc66f00a6188c11982e585ca068a9eec5851005) (q (ReplayFast.packedGroup 6 0x3be869800f1cc6401407781cd03a206e4891916920ba017ca5a964705f6597caa1461d80765302077d16f21a640140078131010e03bc8b79005010e106c8b0812722ae3edc2e2c73f1c85049e2388a5081df106c2fd8e611cca12e4220844d22ae45a401c817d08061c2443788730a92522442788311212243c48986470c9624342e2861d0c3e1a3c47d9221279e049c07780fe8c4f135c6d940f19f6e455c23884dd14a101460d094a320b900beab9905c801f3c243138045005e083c91a91690ff2072c0ef884b243a48c482e912322e6455c2e68af9057a0b241f6803319c2426c8848fb11ef2060404680f10be2014400747f9841e2b621dfc7f920b900be3138f090262434c1df81dd03b245a4891860905920af41658fb1221245cc5c4802f01e2455c289810300f2214c46882b8877f434c78485af077e1b6c8698f09107a106c63b892ba2de45a42f790d30e12011404980ad0412426c336887d20ba33b48b8873728ee186c11084fd12461244b63487d84361884323890910fd20f68698cad1e1120aea348500877f434c784916f0db6434c7848c770b5e3c241df841b2762455c019804501263e448b886f71056417431791cb10ea0fcc0148d9513e520ae02988d910fa20f44154875830a01942bf8ff2877f31dc3048045030a024c28084f91f2202b4377849122e219ac43a905d0c5e01947f986630a7203ec4df833500560efc4f0487591b256e49d946279e1245bc09890050bf6189c86981cf136221cc4848875083603647bc892b22d21c24a3b868512b124ae36d81cf1362106c06c8f7910d248b42d78e611cca12e49d8915714a2100c2c5846f2912243c7c891710dee339c5d9909b00920884047937912552ece0e789b101b23de4434923f11b2472482e48759e1204c431385af10ea2ecc8698cad8a0213e4a338c7781b23de25d9c131200a434c0e7916f136221d44348907247e16bc28084f90dde1c9c248917111b241745d9909b04421b325d9c0d923923de243ad0d30db7039c8b04627a2de40142fd8f090b5e189c8b08bad13621b6c43488732762011c483890922d2500c84d8bb308362ab48b88ea710e92ece33691610b5e140427c86ef0e5612448b88baf8c361b1a5d6d0051e12398c85f81bd03a61ccc82e912309fa14045d4862f2c823a6c208854505fa3da4128824d22f91b6e36d80a715b12ab6378945c8db7455c8b085af1e1217ec0be887312121b6c280841b155a45a48b085af01ae3de40498ea702f605dc0569171098a1bc45a64aad82fa21c441e8031155a41745d48874955b014c415c17700f91b6e37787330e5645a48b8842528b9189e8028f091cc612e44159157008e189c85f81bd03a65b3430384430866417489195490c5e3a6c93887af05fa197c7b492bd05221b6a313c0470bf63c244d888731062135c27094030c4e1a42415d0050bf63c24018938d1055252e10f821b12963de2523c723285d286e7538a4f1ef241744b7c1bf214621a40be4207840e0f5498f948112de119c46249c3883e0fea4cfc03f264d1c6631492dc8c4f19b484d446d8c1a4cea162cf09200a42fc0de860324a241720abc7af2cb904c60ab859b026211b493780871e12189c38c82c521a62b640e781dd200a48cc8b442c5858a1cc494742c58e3208642cd926f010e3c2419e916f15b2267c82e824f049a09441228f7906ba45c484d808d0cd607b4445883113864874162915719de45cc63c851313ab0b0c7d849c38dde401485f85fb0e665b34348916108e2455a4cfc1bd0396401491a91688e330a4438c4959a2e2252e134905c8c4f055c098846d0c4e166c93780871e124f944a3887581ae3de2313c13102ae11b43138719a1a6166c93787188c4f084c2cd926f010e189c102820f1e12401485f81bd03a6417489194d329aa2752313c205041e45bc84d82950b3649bc0438f09067a40144d88869245a07ac0468f7923fe16ec9f2895901a222146a6446d9cc611b4313931f0d7a45bc838887505422ef48694875a22659bc5d646278c4e11b40f78219067a084c84d916f1256221c90c9309010e3c2410790050bf600c4940446d9cc611b414d931f21a61af45de916f28862eb2236c46d0c4f434c984871888db35b414f438da0ba19ac7a543798faa201c99184a10a6a16d2158cd431a1e0674637421d883613e20abc131136e055a02cc62700b2068a0abc13102ae087415890d2843b4dd41c3838d06f211b414b821d148e46ec4f386dd04fa034482e8f790462252a1c6d68f10ea267c1c68aad19b9267eb478875195a3de40b48d2490eb21d41c695fc90eb2e6c5eb8d03033a3c2482e80d710e925f6253936e8a0736246cd83f71af908765cd8bc71cc62f5c0ce905d04fa3da429a95e882af04c410e910d02ad12ae9028da3051231ba0abc1570956434c143c2871b460a0c6874379a29a0de41c393572d422eca1bccbc717f20de41c38bd68957055c14f446d978e05bc687415788da08749ff815721a625f40b4938082af140c2088393229a055c7bc95591f96050ca1f959f0faa14d49d784ab1e7255220abc157178e08d44a5c20521350876731931f143505761d886df252d04c60ae8131027a0874454928f0b364c1429b855d09da05448dc91fb26d2010c9938f091296094c4cf494b82a2010c9938f09289a) (ReplayFast.packedGroup 6 0x5f420d8f7922ae016c995400ba00a1e0c784802f048a002c0f4c205277d015e017923500ad029688482ad0e864f0202bd16f22e200bc00780571e1240142fd846b014a426c0f48f7907b2222c4189649012a45820f4c5fb00b6551430e841b088e45848ab9649007220b41fd40a5a00a17ec335846b1cc6081404b85a506be086412482451ef24174311809522c21bd4b2484932d8e24b204ac44d010d015e80285fb22e200bc04a909b00ae4174b4a8053037a188c3ba81a280af00c42fd8ba900ae3de204ac02f040a025482e81bd15b1025604b802f040a003c1228ad903f2534c0e9912305ea0bcc052402f812a0aa40174095a00a434c04a916903a2081c8b0802f001e11ac0f44095a00a003c8c1802f012a434c174905d037211ac245915714a2106c3d542e98e4218a43018673030e1eaca51826923be04aa04ac02f0552081c8b0802f21a6003c2359005012a45a40e881e9891628b48ab4095a00a081c8b090d303d2434c8b8802f2306003c23582e920ba06e424582eb22ae426c528841b01290bae1068ad885d3081c7f0802f2306003c73194b50c5e061c301803b01265514091843b089e329c2a286990f1a5732103c08b005d016690e915680a300fc7e5402f80a200bc8c1800f22de45a42f790d30e1211ac098905d038a188402c909b04122b620cfc9070d9104c601f94de80a3460c0178051299d0166336821b27aa21fa017d0d30db245bc86990050bf6460c007846b007612148ab803900b245a438481d1148629444348873083648fc4188e250d2245c4336909b1c623de40d0802e80b3401401c916f21a617ec31c832d20ba06e45218a51150a21a4439854b247e20c4b25917106d612e40378e611cca025c7188f79044a0154afc8059033e189421688d311f60bac174914d153e4422095c26712bd022e243800e80a302ac007c131001e022c109805100760efa045c2a900a2022c8b090d3007604ac056809303d303847bc412b80a2022c8b0900521a600ec10680a3213604ac8b4871503a2081c20d81e922ae0fbc2fb860d14a611ec236905c88f7074410d845a88db061c02f91e70222054222dc5f50c421a144918925247e21ac0d18229800246c2103c1d12d7a455c20f81e88093012400191b08257083484d803b1cc63edc8ab812b22e21c84313843b089e390c0e686af22461ebc103412b8076398c095841b0876113c0f481cd0372448c82e9647040f5b042a241e989ae2942095c03b012a06e40174095a7f221a491683d92a8a3de2045d00521a600ec34385af097201f48b481d103d2399c056909b0116024c04a8f7922e2087c39193470a021af4754841b025507a62d7807d22d2074425c8687041a426c04a91710e4650bc2808f790836110410f808d0257455c9fc840314a221a42c49489245a24440f488dd0ce211ea04ac07d22d217d40e8809508361104a3b9157124a21ac9fc4095844201f48b486fd03a213e4b5e849122ae47349f693f880fb1cb44da40518552401409591690bea42fc03e91611e1201441098e632c5a58ac1038455008e18345258a53012a104c33a92cb0d7d081e21385af0c4e11b478c872522ae45c430d8647124a232426b8a14825701f48b08f0900a2084c731872f1d6608a42d3921f029a3ec4095947280fb401402882130b5e1cc45d6850109fa4b342d3807d2dae182c94f41fb93ae51b203ecf090062106c2088e63040e4b342d3807d22d2084c0fd860b1d5245cc3fa91570b0255ec04980ad00863ec4b1f938b0be107ee96685a70426398c35d921f027a442a03ec2131cc6180c0fd822922e2487c232814d17523ec482e96950256014ca4b845b00f901461548f0921a61b6c78490d3200a073c01885af00a245a42fa861f083646c42fa81cf10e6242406c94771ef2291c8b8461fa00a17d478490d3039e1404391917108da455cb178461a8ee03c6492886b02f9014680290d32762455c30085af0e5a140420d84b9039e1a1c83b840314a221a42c49489247e48b448880d911ba3de423d8a4708c245c402488d92136417412d94e2801f04c4007803b00a203c410783bf802602b2078d16f200a03c41df9169037e4eec82e43bf8b5e40141df91610bf63edc8ab803908e2187c20d96848c3f3edc8ab84710076500c84d866d0c4e551437787291ef21a449089170877f00ec73180ef22d207540df861e871b0bf42a240f1a2de17ec2d7838d22c203c48b48707077e106c7218735149e4174342892510d606421dfd16922c245bc01d9403213619b431387352a8a293c1df8f78871b00eca01909b0bf619b40779169071a106c2209157143605f48b887f990e62424556438d81de45a401d94032136140439591710c3655140418f7900be0abc82e40ef8e6626d2028c00f22de04c42d790d301de01441c686d981d245821c6c03b1cc644d484d838d22d207140ed861fa0ba448c02f85c5ad82020c21c844b2d950e36336844d0c3a140427c954500be1bbc39384911ef241748b88a3f19b24eca028c5af00a2458401d9135213617148b090d322de3edc8ab8e4308e21cec4a584cb18821b846414051a1a6014420d844d125603747bc4051807644d484d90d322de140427c8491133e3de41c68a3f22d21cdc44386d90dc248f4028438d8dde533c30e87270412017c8b896950719)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3bec1eb825929aa3ba2114c00b0406003c45d818906d60d7c781840906ae415c113839504be451c53488951122486491e890726e20e24114439580b6029c04b8189060a033c43d84a3005605141ca839f0b365b521abc05b1176025c12d812f065a033c8b184a30bea0e542cd814f0a023ebc20d8441006a51dca2283568813003c78183ed80b6187439b435f801622ec0c4800f06d6029c101866b06be0efc1f6821904be07b41fa84090c46067c521800105c90fb645d820303120dac1df85fb014e0fb42cd814f0a02106c236841d20aa1184204446da76211347d48ead06ae10b63118227033d0fb645d820303120dac1df80a707da102420ec227189110268288ead08824c9a1f6c66b117606241b5809702fa21a448389511d5a0c1409e853b215d0efe04b825b025e019406784a3072a15dcaf58ba310050e5609e8189215e0544a218355144652e21b5cf8b1c090d7e0058203001e22ec39b802f06bd07b60f68623033e05f45219141000229a44119370833f19ac0cf886883db41440f6904e86bf4ec4053835f1dfa1134993435f8cd605f4434890712a23ab42269544805f00bc39b435b8b4a0d7a105c20b21910ba605580ba801f038c005800f219e11ac7ed90cd0cd61bcc17442f387e244aa174c5fb20ce26c2162c5fb2c950ab620d8408825f096caaf400f8016003c0718fdb219a433c8658a290bf6339c4d887df10e643444848aad0836109465990c680b3067c448400f80b204bc007429d81ce456a097c12f21923f6c86690cf0dea26c433585fb0c4621a443989071062592426086c6825f04bc073915c825f236443b886b01ce3fec4d8915a801f002c02c88bb025e40c48648097001e082e06d8f54825f0164097817f81ce03647b7412f8016016445d802f01ce414a02cc00b00b2038c8678623219a1bcc33593b1218e0fb47ed85fb0062066c0bf88bb04160d5c6738a33217621a443787df05b60b7c91585cb109e43448588741058e0d3c7cf82bb025e03b407f420ba762038c7ed90c7219a433c01883570bf60fb4379866b10de21cc4908ce7109e20c43a087db030218143d9877b059a143c1ca8f9e80b3002c02c80e3040f035c7aa42038e1a1c048b541ed82fa10745344181a19a433c868866b0fbe1a3a045c7df1eed016645d91c901c640c202bc0d91e7500be04b800f84b657ac1ad400b80ae0aa4005802f00ae1c940078e63200a0164678808b1e12293c82e81bf22d2180c7c787ab0d5e113c3d78545014b00ecb60408ba00a19cc392806f037a42fc162905d0c522ea48ef939880b3015c005802f001e0164784808b2136293c82e9005042602947bc818122d21884101960b10bd060639294c51cfe559c14d40a584261c9412b829a80b3016407291608117015c005802f0496538a02cc08b00af002c017800f22de02948b485ef08d607e484d81810cda081c802820f00b2212c90e917322ae0fb40f68f09149e4174310805683db48748ab81cb03be285482e9123118e035416482bd04163ec4884864929a101661039005041e01140fc909b0cda17bc23580591e12293c82e921d0c42455c0f6829b0dde1cac8b0841f24160ba20f6c20f243a455c4259173149e41740fc909b04325a9412a8f79011a217c43b82e3119207b415689d50c9101661039005041e11ac179905d053a458470d89251192285402c429d83f2426c235848522ae20bc1188f7904ae1cac25393af053a513408f8f2485e709441348f7901b64dac14d420783f2426c336846b040e3c24527905d037e293c82e862103f2426c33685ef055e3de412b805b289a129c8b087070d224df449842078bde11ac3c1887110e648544188a150d22455c383848522c10296005802f014a4174314872922de48d480281f9213619b417981bd1e125a947bc893f110e0dac01c820685e748d480281f9213618a439482f31ef2428c43489b102fa3c241b5d157088e4c2a179c72904ae3df414f41f9849619fc0f440a5801600bc394800f04a202ac14d400b80160aa40059171001e4014052916903f24174243848b040645848ab92150df6107c4948684840717d42358487091645848ab8039138507e68b880a522d2186c80285f5001600bc007846b0406426c243848b22c2455c37d8039083e0fec4639215120e24a49ce86471ef207e485f420385e6002a052d005014a002c8b8802f001e11ac3978603077e41741019695090e122c246916122ae10b47848f8f248a0bacb4996a51ef2124c2dd836a885b180401c81bd00a61084b069370877f2ea47bc848722c2036c9dd8f0886d7322c2708c8885e700bc12294e285d70a6c15096a507be09d2101c02f00161cbc052800f1cc619e41018ee0840f4864ab442038b923312052c00b042600ba02bc1c922460b2415e80a51f61002e8b8916f005e003c235805722d238944968931245a488c00582071e1200fc179905d05d6335410186130c2a2b648b9915703920ab489182c91f610bce01f8af905d7426c1ec82e99f963de2103c00b22e2003c2358e251262488c50a9157005e083c90e400ba2e2003c2358e2512624864496922d247e00bc80287831e12002c84d83d91ef207e482e81bf001107e6127805b289a138caa2400b801e11ac7128931243240143c18f09124e24b491f86f1001641740df86852742) (ReplayFast.packedGroup 6 0x55e1f58c71078e0f5c13f911704ca3122045c0452466028c0458fe110ea05fc73c80e10201022e0228609226a0614317892f040607b416587f304e63fcca6980f104e2022c42c862f0f6e055a17ec811103a3262045c28d112248b4186808b073e0ce4331910b09ea197a045cc7501b2022c7b942738c5e3a6c17e8335269107b691980a30c5e0114139812f0a7207b41e3911684e748cc0518045226a080c1eb81ed01e209cc1f58c7084e70f5c101828d112a22ac9d883eb04e50c367608f03147e39e2162ce47171509ce6348c3d04e61e4ca7c8c5084e731cc198865b0a46319ca0b8c6d045b0fdc77e41ed8c5e14e443a83e313c106466c58da909ae49046d1412fa4a63ba2078d0290442087c7ba402f9e0203647b84001801622ec000802f1fb6064407881ed206231940dd90cb217604bc86496a503ef037c7aa412f9c9602ac09740f1805e03c4864800b0322433486786f30cd63f6c00081ed206231948658fb7218e00e423883b683db4eec0c840f1832200bc00080f12062319404a90ca81e300bc0c88e4b1fb6000407880f92196075485d4191805e3b34005802f11763f6c00081bd2062075c86591c9040d04be04b803b06b61694b60964508fe1874226806100b6151413987af06aa46d2017c001005e04bc0c88fbf18ca3ff40f68f3b012a03847fd41ed80b618740748ffa83234eec017412f800207440dc96a5025e3d2482a809501c2414a0c0d59b096d04be00096a5039a07440788f71061a447407c80e122b103e602f803b0b8903c600588bb296a18bca518259267d016673c80e11dfd015e02b8e9703ba3ff202bc1d1039e3c02017c02f00b2015c74b4059805e00040e78bb4805f0004007800b1176025c12d812f278a01940d981210bae0e84100400f9756073c0dc8eac80030004005800f1d9a02ec017873b219202ac86690cf0de63f6c02c90cb1f6e431c2388c8680b3433486786f30bf6186c1ab90c700b2249407c8aad21a2106c6594059a19a433c37985fb10d624745218181006a1f0c7cf402f8016003c0008ecd0076433486786f30cd63f6c02c802f1eaa03c439b90cb0322017c818823f1e96116c248819f883613ea0c8c5fb2d7e0204863841b0ff205f2078d3b1065a431c0fb903080b317ec23584850d22316c863402f801e0004766805b007643348678fdb0bf65afc863817d10e62424993841b089a2ab4865400180160ba4017873b0016080c45d80011ffe40043358ffb00b2038479d40599ff603c47df835f0c46016416240f181e23fea000c00b005e003c0c88001033e45740708f74833f002c007802f0322000410193bb045603a42fd822d20a63dbc3118055033e05f4521914f006a3edc0f6422ba2b603847b941279a3a13042698d2123b23462000c03b0e76080c45d809703120dac02d800122d645741159059024e45547db91652a8a106c22d8219060a033c9b985750a76315a093c395024d08ae8ae80f184b60efa000c03b11763f8439d8203045603c47db835f0002458c82b845b072b106c993435f844e03a482940018bf619ac7db841d00b6025c0c4819f1486000401a81ed058a097c1af80cd09221b2c49d8907247a22449b88a69209d0d7e06494b924123e747d6841b08b50b161af8d1c83db45648298fab1efe1f0c3cb915e81e303c4074915a81e303c41629051229e089c0f6825f06bf4a3c1c442c582fa11c421690528457016c39d8fe1040622ec04b825b2392033c947849107f608ac1af83ed0c0205f4162887322b6458c484841f28ed0d7e45d8097025e4a3c12d803b0312016c0158461072a0d7c8a144619176025c097928f031200ec96291c904b6016c01591e701760fac230846d0c3611ec7059217029e470c857447b807652e40408fa708362962236d11d07ae16c46d14461a2b2450c88d8e0b0f3a0f5c90b8da90f861eea1fdc25b18910fb612d835f229d0b16335817d10d221cc4838831058a11c45d79158832300bc0078eff0322038473c4191801e002c101802f1e063c140c88ead0e7622ec12d8eff077f4a3c1af439584b601940c48e0b05ea485c0db811124910e2626b8d2686bf390ca158c4886af107c09341918bf6188c113819f032108a6300803907f6571c342402f80160ba401740f1858a24b4498923f243205f452190510002089c9b8402f845200bc06e8f74805f002c00782291e0a22ec01d80bb1cba4004101802f20b24c9c20d844d088245948aa80f10d0900be01783be8453002c05d822906ae037479d435784523ffc335800f1d2e387c005820311760d5c1df8fbf0c46089c1ca805984be3fdc02c8a6886af003c11483ed1d2d08a60058203001e22ec11483570e6e0d7c204822d083a067c1c4422d844e08b47a4438982fa2ed41c4844126d251d4280441d8c36188c82a435f91760d5c1af840981ba3dca1afc0a7012e06241af821904b210240be8389176a017cb5f440990d6067c449861b14d245121afc5fb06be05f45218035189208b473c8f6d1e6e017c22083ef02224da21afc66b10d221cc4838909189208b47b8861b28ee106c27d84910d8d0d5e9d8835706be10247b9915303ef4e840fb817c8813089c31193b1033e05f41c4c0dd1ed90d7e8288f4902fa08b4435889307b60a321abd3b1065a3bf473c817d045a21ac4498a69051a)) (q (ReplayFast.packedGroup 6 0x24cc0cb80ba877f166c36e80290dbe06149458947027a05441618197059e24ca1d0c2bd059624ca179c0dd1ee207147a442738c62528a097c12f1ea2086c7a4421f81c60efa097c21f1f7100be139812f005e0f5c3ce8c7284f318a43048662819b000400588bb0cfe033436f8d3924b6540a0bfc26107cd01660bf8058819b03342cd88bb012e19fc36f86dd1a72540c33e87d50286071e7b385b882371c9c94740cd8dbe018eb2a806304f20e82031c27b0b490006179811b0b2e002c0008063038e47fc06684ef219a433c37983952791046e17981c700c6002c000846d13fe469486690cf0de6144c24684f7059643443ef811b1be113de86584f7217511b617981c700c6002c000846d0fe6184c02280ab246111b686690cf0de60d7c1f5848d21963af42bf42f38016000403181c705e622f486691a508d913de0ef81c91d9a04c4818446d88da0ce41f5846da19e1bcc9ac835b09ee11b416590d10fbe37c45c281791b5511b69ac85810f0a433c0c28cd10f8211b4299900689ef16040c286092bca3c8c211862d218e401c27b90c91b7611c46ea451398e2325440b8c9c88db432c3c9818519a211b421184f71f3e431c864803708e24a321adca751572205c55542f3838e018c866800b219e1bcc00082f321960e541ad90bb07d61e742898c9a872b3af486894a902020e54289c79d1b520c8c5c144e386b60faa1fdcebd295243421cac2cb21750d7e7e1808b8116138c6f788171be90bce0e382f326121992179c063038e0004304800b219e197c31790310c564334919820920f208cc17982038592080c1658b89218d0bce86690cf0de642ec1f583fb2daa3f0c23093170201071e39b81c700021cec03190cd00160d7c85d87370c9e196c86690cf0de606149198209010e41e4766925d03ce0fcc17985390a2640c21afd3b106bd071e0008737091a000439b873b00c6433400581c7072a10fc1af457f859643421cac00b08460d7e863820385920d7c7cf41c787d61cdc000848d00021cdc39d8063219a002c0e386090592080c1648f9f001610fc863835f8bf200dc16582bd21a20d7c8584203a5fa5ab20e3c7370c121cec86690bb040613d433180870c5e3b3481881c7219e40c43798045226a4f7c83c4203a1761cdc304873b219a433c33586f3030a080c3ed85a70fee48cc9d887cb0f9a0824863839509f241e42fc86630922473c30c862f125a40c448382330d95080e39b873b219a433c379950f0afe080a2dec3a10b4b31bc1d08c75101e31ca2bfc609030a194421f8f231006517c3c5857f21a20b3c2df877a8aff1e643ef8dad193e0c5c6ad42038e6e18240c2876d0e76433c33192e309f218b43178203177240c483c899f1d9a144e0e393de85cb188c172406380160ba403144e3903a4f42254c04d0a46102a246c0ab246511fe1ce81e688f7587464a446d859e1eea230c3ad267d110e29985350c6e4e9a216c5610b4212a21fdc9790115080e3b68803177257a412f92be82af153c654406382ae018c000800b0e6e080c022913506d601fc7e594bb01e20fb658d81771a4d0dae9848086838334b4693880f1a5d055e03180010016533c10482030146025439d80cd030a055c4ff8fe10c120614332865f2612175cb389451073a0c140788bc882af3f840ab93592bca021a0abc665089e16f4b1082850115049e6388dab169a35fc03d830c8203327463888111935033636787f3059e4992045d3b91b45018e04580010016055c03180cd1e02071475640cd83ba070c82a4063801600040458157008a44d410181850c1248cc051803307de108c89c8c530886141c291873b258e197c962887904f616049b9806304de05fc093810080c7018c066403380663ab477e81c11dd20b2c16482bd03b30c347838e8d0bfa3b7a019c1c303b2415c8289043006617e416582c9057a416c7ce903f06bf144c3ef869482af011489a820302ae09bc0788c4918821cec39b93b106d63f0c1af436b89ea541c61f8b11045a31121afcc4d18925b4c62383b5101e0d7c625865b16210d6e16587f282af011489a815701c6080c7608f031e0a3c04756835f046617bc336861b10fe20c44848759102219120abc157008a024c10181850c120b2c1648a8d0fe62e241df835b06720dacb0e8665261232521b5c73b06d613d42cd92e327ba05421b5c73b06d613ac014898522150dae4f78c790cc615a41b59401258a442a1adc7f3077e080c1ad89f3193a31c44088c9b26b22bb4af2957086b71fcc39d83db06b50efe746830d1e0e3bf42898c9287430bf464b8817193d0d6e634835b18e9055e02291350406055c071835e872b13ac01495cc86d7397c72b85131c310d7e7608f051d5a086c1468895112248f4004d22d00110d6e4f0835b24ba31ca1adc80f18de13b427a950718d6319c9cd8c6c82af080c1eb8ee92242410c9ef90888117022c000800b02ae07b21abc35701b22ed21abcf731eda3cdc7bb8f6106631f7c2fe430d9e061f7c78341a9835215fa0abc045012602b41868133050a0f9c10181570e6e04cc0c28a7504f6589c0cb889a861b055c139c2731e02076488e427383ba076c774415780ca18bca5e8539267d022e000800b0406022c39b815703db038c5da415782ae0b2c09987f3193a07b41e383e718e107b68a587df228d) (q (ReplayFast.packedGroup 6 0x22ec33f8097014202ac05481911a71028645d8fdb219a049c8658ebd21a21c142cd8e4b02ce46cc0509031043205fc131841b254e3d520b3cfdb219a17bc2cd8e4b0dd654c42cb8cb302861f5486385870072128493590c910e211c420f939e824f18a4093859b1c9622ec33f809706f21bac0b380ab015206460ff814324021f5458441678b362b6c86485b50ac64822093c609077d046e03188bd0002018c08d873f09da13cc27a80132196002c36f8e4b219a166c050842328ea431c0b390d1059642ec3ce81272c75028645d85970286028442d41678f2e1f7c0b38ded1bbd05fe10c90cd0bde22ec7ed825d04c651d49b490311eaa431c632862100aa00e4b3d81a282cf1e5c3ef8dc88237000408d8062824f07240ef903104e63b32031c06313fe059c00580010026018c0bf8fc30f0a080c86690cb0e0a144c3c9804507b6159c0c880ab010e48c43b78ecd024e01e4179420380c6002c000801302fe059c3c28fc3219a16fc31486090cc2123410185670a461ef489c8761218e0b0c27e90c90e1611c413042c38dc64e1c1ac835a84c34d546c5421fa6aa362c6c788131b1106460c8850124ed06462118501218e0644864416780160004009806304c21b7401486d70da6432c0bf90cd02ce0d5c10f90d10f76431c3ef80871d9a0b24212875b1f3d098600980010e4e43248668063001605fc32d821f218e11c42df848d085a2d8c3938e7b0da61954314835721a224cc16183ce82ff0f5c45d817f04ba40c41318f5500aa098410c90cd1fb617ec04b867f0f2616fcb5086e90dd607fc4af80ab09fa432438592090742196486543d78dbe05fa1d0cc651efd06460c8847126a905fe2cb88830742165a031c01300160004031817f09fe138c0bf84ff219a0f5c1fd90ca82ff13fc45d817f095115fe0de8ecc895312a427fd0cd06be1c1486583d7219a0d7c38290cb0c523f0c38590c911763f6c4be8f550afe1bac12e903109fe113476681bd0b7915fe45d8fc306be165c6a98d39252602ac05a9225288d018e00086df00160004009857f095243342e590cb1f861b742f88f5500c617e486840638c26018a2fcc7970fbe34c405c8de48be3432ca3385f907d658ec165879721a1172e0098001001615fc25490cd07d6080e2468609040517260728ecc8aff000436f80130002002c2e585f121961cfc7e186dd2caa16f42bf90790bf23d540aa8235017243142e480d50f3a42ea2fcc2692c6e17e22bfc5bd2caa17f47aa80b90b921e743cb857f217517f61348e310bf340c40e58ecc8be31c9c86486dd01ca3b3406f96371ea9172e2cb8fdb2be216f436e8387295a26dc81880d1037e3d5486580df0e4e43222e4cde51b2e205c6f145c59b6236d44078db68b7f06140c488ba8b2f22ec33f936480273f0c009442b885606e40e28ffc88573efc0e890548027002c1748012820348cc91883390ede1eea009c101117a004a1e3c3c704f6589a1e3d3c318e108ae829847120a1004e0058001002604043c28793045622ec0c283c70dd61ba4372802909fa0d5c2158597073a257c30487b90ace021c90489c522b2077471f45978856144c1428dab0322456c3ef915e8457002c000801302021e4c0c4867f078e097413082630dd61ba44af84fd0856574c2898285045636ac0c887df20a6457c0dc956a878f27fc2558c5f050609ec28942f39b8e205c6e042b5825e50bc10dd0930436414a080c0130002002c1e383d7056a0bcc2cd8045030a5744080930911520dac1f3928f0a6214cc29b87ff07320e7413e84fb094e12842c3812f00da21ec8f3410187ae0ad40c28101177a0a1413d8a75169a34440cb93912aa10bce045847b07ae09ec17981c0878f22ec33f85970b8a16fc45d867f0b8a1c3438b82b522b618a41bc8353224e09741308a1922da003c8a383c729d117162cd83e707860e749b245bf917604045de828504f6029c5a68d1104ba0984007807f00ba46e4aa84597917619fc2cb85bf0e1a1c5c15a8fff22b6025427e8f030dd6073c9b28393196116fe2cb847b04f6361c0e045a581c23d240dc8f3a8b2f12ac0458539903e4ee227bcadb251d13be4068da686f3166c45d867f0c5247d49b2814306f2200494785b90a624c3a1bcc7d506f24d2c99144a9917619fc92d936485e70f9c135826705e511b604b818903fe58b43eb442b8e1a1c5c8ad43db995e1f021ebc60910650efe984865c856b1c3438991628027002c1748012843f185425441678f0a38dc16588f080672d145b2881716d5004e00989ff00021b7401480130dae1b4c005816724821cfc32a865b26760efc0c2842d06ae1db415a893304fa021c1618033043d0efe36986df11763eec1d0d4271945059e36e80290dae1b4c1d08185077e1b7c1d08167030a1c9c36e80290dae1b4c361842d06ae335c41582b507b652b40978d0b1a12341c686842b161d0e8636e80290dae1b4c45d818907420efe7038e3687431c9c45e8d3686af06147034279a58a47ea0b3c2091a7103369628166805f26bc4a9401380160ba40058001019a00bc36e86df008a018c30a861304f2251c05683eb057a0b24009835684f30334000802f032e018e36e8029030a0e841f5402f8016000406686df00c6166c93782790e7e166c937808704f21b74014818500160efc01782cb057a) (ReplayFast.packedGroup 6 0x26c11b403d807a384c1188e2a8347068c7a4822f1ea1068e11d8235204905fe7b5904f0462423a0aecfd11f7e08c479d402f805e08f2011cfc3004504060808ffd1d2e077c7f541018202074c0ea8f00820344740eb8ee8819b035c06f800681131fcc367932e805f07240df8fea804700bc000800b041e0114a0194eb015a008c04980cd052648c408087a30b9a17440d981272b8a567c15d80a500fe0004107804502020222052cc4b188e203c62640898002083c90e884b001648d405282c927d65a3488e80892085033601780a9808a000410780ad01260004107829702ba328a052c2d703b202940e5916322ce3eb41989104814b415c82d8f9d066240fa04dc09b079900be005800102fe00ba04fc461049a38f40da409b861a06fc0e58e96805f002c01780ba8113072c77440338aea160cb7280ac805f02a4005800101361cd43778295006645ac8b18fff212e186c0448793013e3c0c0d28f73005e08e482b81bf2da5027e2fa81d729ba1e0a044c5bd2caa075c11c8f03034a3dca019c0a700020a54054800b01361cd437780330f26022401781272da64d640f38785013e03342b38439014a33aa066c4f90106018471c409f824e3a84186866b083a17bc364893b1272249c48e82e30c86068c20d82f325560b5c2128ec107b239e2017c0a3014e0a549dd928726b2079c4f381fd0b0a13e40178567013e0eca017c567030e0334962809f005a06c40d784570b9a1e1c017409f8f120bd43e040898146029c14a809b0e6a1bbc0d28c7f03ce1e141018df9013e0b7c27585670112513216fc79309f2124425282df080e08dc750830d05ae19ac20e85ef0d8e24ec4938643084a3b04161c2331d5908de1618357046d0b0e1618aea86af205c0bb8ae0813f1e4c43d96d31d420c34335841d0bde1b2449d8939124e247432181a30d22106c27c809f094a0b5c16f8d1707ee205c686430d9ffa3c040de905485e71f7c186900303ae459a16fc5071bf50b5e8a88efd03964142161c17502ee31ba11bcc9902f631d20ffc23703fe41641179098846f423c8a48233209d00ce05180a700020a54054800b01361cd4b2a950f0066049c0fe84f9046e06c40d785cd0bb21e3c03489af0ef657a419d8a02846f4ca465141fd82ce061c63f81fd28be1e440918e390a6610320fec02d03621e3c5dc416798fe4cfc40485351ed100ce0008295001631fca8796550b7a028c05380a901361cd40b381fd1bf200cc04f84eb086210f489f80d12c4a151409e93290f160aec11b857508d205442e787c317b2254a11bc545143a49ec30891e1029e0b5a04fd33b09f2101c2ea85a11946051c09e810902a100ce005800101361cd40d280330aea16042c184a3013e200ca1c84f8834b551427596368067000414a8ca30002002c04d873501460a5410185bd1d42107405480a72caa07f46fc816718fe543c377813d265200cc0a785870ffa08dc275913f289a0224221833b0bda08f4119819d1fa20694760423da0aa3efc0ea9042846f04f427c84a523c2043c2b4403380164ca409e866b1f5205442bb88030a6a14fc22b833b09f20df424880330d8e24ec49c9219109a24740d1868d13724a0407680ff1f31080ea5593292d6d07f699f94ab1f963a840fe81ff847a08dc81241fda28a413c0e58efa834719ac34787590bf63ff20b3d69b1945046e25b89c109f102a600082050406081404b811b048e4dd4845880681433b9c6eb409b8e661bbc04d916b22b63ffc05090970cde02a414a829329d6527c82b823302ce3dcc2498f6525ea3c0a0b3c29529d60a4c1b090fc8153425c337873322b6396c37780a904320a44a75816720ae068c7b9849327263d940dd8f03223e00ec041843b089e02949d5854483470864b528f03037a014c1724167a9f252f2054c73322b602a482b82332caa5b4c32d81bd010e3c0a054cba90c5e528c7b980db1e05028604d8fff0e66456c8b586ef012e0814a0194eb00763c0c0508293123207a4a6d81fd20ae19a40ff81bd27263dca050cf030e66456c08d824901b63dca04dc19102fe0a5c0d180a10e66029c9ac945f1006201cb2a94d30a6a14fc0b38127013602a432b8fcb014e114caa4827394a6145a054d4d32caa049c2de96cd25c65514302822b033a02a46a78d51102234fa115c0e51d59068e10281a304070a4cacf94da83ff317406584af0a8248ba0d1c0a10236091c403411b840a0a5a050c7330b02028432d93730cae194408d81a3030e58ac14a82912caa44fc093c12720b2409411c8f4883473f84791411b8b0a16042bb8681040a11b2050c7332d9a028400f818b0baa17740c38017031258ac14a82910cc6020c08d8a27152229fc26e8166823708ac05487b3023611c47fc915522323bf488085fb0c460b7c0d240a18142064614a80ba81431ccc7f09691014205fe14880ba81431f543e989410b0a16042bb8fe1052e595405380a302ce02842578419291d059e8ae9093047208cc7b78ba920a5049e09383fd04663dd208dd15d2126446c82996890235049e84c823f1ea102a605484711ff245548488efd037a046e11996d2815345748498eff1ff6457c11981bd0fbe3132050d47b0b8a13742638dca8003018c00080138b324062000c11b00c6004c00580010b3647fc866812721961c141ca859b1c96)))) (q (q (ReplayFast.packedGroup 6 0x4ef44b68c8509a631ea1bec493103a1374366893b124e48f432593a120a90de6377812718de0d7c829909300aa4574172c66f05c90d7e26b84cb18d2118c635435b80021cbc398835781be4c82110d05922ca06fc800404984420a3444a8891243248b4024425d9b8a371c4078dc0841718bca4240338066567cae289548067097401940f181e23c8202bc0571fb63b340eb90ca80b301641058ecc86a71e4467c42078b6208ba0f6ccab03da081a198c41b0a010c36072915a834318a425391f480bb01744b34155844a21440d0412f825e0552179c9790b790ba63d787b72d82232c04342d7837606e485d42c3801e15fc7ed41c187ae0702115c4c519620e7414d41fd8f0a4d6412a880483b30cc41ad419198e231bc40c8c7280c7018c289417fa6b60954664415d8bce178ca738a21102e28ba077c0e5047902a662f8e0d1a1d018e0318815103e3262031cc6f102631d2019c631284a00cc0d9403d81420a7a019c01b070e333a005cb8516fa203c5c1400180160ba40318001041e0642000c001006600f40bf803300c603bc00080a9007a0a6c051815d238e15ec2c095c519c505fe31880ef09fa140420880a9295a06cc0348021030e0e643c893952d02201421e84490aee16141f2932f0c2d00ce03180ef000213f42808411015200f41478251049e471c233803281df002c0318001007a02a41df80ef02fe0d5a077c00100c6002c01e80a9077e03bc0bfc63104d252b40d983990f2201ac40285810cf628ea077c0ef00c6002c01e80a9077e4eec031800105360b0c0f383df02021312077c063001600f405483bf2776000400580631f8603ba0aed4ab072e5ada077c47b2b8a059ca6983df020102a60008063053e002c000835f007a018c050c251049a079a01ec00100c6028401e81d901de02a40ae8501089a0df449e415d80c6002c19c84c504561c2c7ff90570376447a054c0ef0142018c0ec803d000213140548501089a0b5a054c0ef0142018c0ec8205014e0f3400080a907da3f2c0bf40a9840a028c1ef822b05e602a41cf8304815308ac054815d037607f2179c3891a3908aeb44911a81df028403181d9098a0284077803c8407311c4098c4c83b30f34000829b00c503be19c830c807b0284000800b00c63f0c115803d077e0f5c1ca829b01de08140ec8ea706f205fa0ecc203098900f6005822b06ae00041e6806303f23f0c050829b014e00f47e5806300020a6c00582f30cca0d5c41986070c520d4c29292b9082255241e785370aee16143ea87ff1e4a32c41868151057e4fcc842870b03b23bfa1ebc3d71a52204c698403d80c6000414d800b05e619941ab92b90f460f6c01e84c487b7002c9f583d79032203469543cfaa9214d4402837987be0de2115cfc301420004005806304560f5c0e0829b08f60e54051820501de0f3c1868f912ca605fa1ebc4fd073a351437585770b0a5b94944422b80023f0c00580a100c60f340e0822b072b0a6c102839484570f340008fc30142018c00581c1053611ec33280a3014e08141e792b9007a3f2c1868333165a06741159052807b104401e87a302fe12c41ef8399100215d42c1830d02a2113ca0692de879f07fc09383df073e0c1418643cd8016028403183bf851e02ea1cac29b014e0df4658817f1f96026a1bec3df005e13121bcc30d09890286000806301420a7a1afc35f1f860d8629c83611b4a20546f94361903613ba1a6d053212608cc8ae43318662205440f8ab0866329bc4098a7a84c3137c78c40a181420004031850109fa104413083310002002c7e186eb2c42118419d802e84c3000428084fd0822018c077826106631bac0f3935904a638e2186c30d142e410a186c30d037a5a2c7f5430d9d2e06ec77442618002002c1af8f970b7a1bac101c2030de63ffc82b81bd1e05080e82c9001037a3c12050c0630016000410c80a11f860bcc130835f0a26026c990803b0542028c26084d72606080a179c2f322b61c148ac42f38e161c448b142038002002c0318fe106ae079c28982530406026a050c0630016000419882f31f864cb41b082550dd600a40508659140a062c1ad830d09b2456c849914322061a2c1a68a56861b4d5453140a18002002c375806304ae0d7c41980a10c0e0c321b0c00100163f841ab835f0cb2194c92b835b956e2aa440b8a7286af0d5c8ae86f322b5028626c80a086af1bfc385916a866307e41028097048e201c8eb908a85e7000400583311f860bcc375920922b6456499087050a250bce000800b00c646fc179835e8663000400580632d9a199417982570dd64824186cffb20a6456c849914f1ede00e4b2742f384324d640f3858104a612cc904905322ba456c8498f6f0de6188c337882707b10b8e0328c5c85bf079c2de42d7867200ba161d5c529a508f676082c31e0900be11e802f223a06ec7fe4001800202ac0c8423ba592328a0eccffb037a414a0c8c0bb0015008e032944c8003000400581910045068e0ec9151084e3bf2050c0a10996361440e8dce82ff068c0bf41d9883e108478040a9a13a410a011c0a9001600040c8800b0002076401142379ee206fc79d41d983b21b7ca568269046b4ccc651422fa2b23fec0eb8efe83b31cac73d86dd0dbe0764b1b8297014600ec101c07f1946007c13c41fd81be3d220eccfc30e52) (q (ReplayFast.packedGroup 6 0x135c6c9407d866e5652007c0010136003c150807c801f00bc00782b5000101f604d800f05e6018a007c09b00020aa40078f9703220a841bc400f80020aa404d802f02fe003c1bc82e90532524417583c7192a40c47ed90c92196135c26e82291c86122c863400f8002026c0bf8cc90f0a0aa43e4802f0ce618a43d5856700fa1bb4208800f012637e496f829b0eaa0574162400fa9c60aa414c812f001e589c01d81a480fb0004017809b02fe01f43148603055219cc37580290586003c1be803b034a16c425542c3858a0b0a03ec2a9090e50bc27e807d0dd6003c14c42e981360004154817f06f20b143e4802f0ce61bac37480291bd10a66a71812f1892311c40f8c3c82ff084c0bf8298858b277c4f8881f13d90ad63399697015639fa14dc7b30f6e535c3fa42379b7637046ea84bb1bc1086e10d90c884472d2c1908d428137088c04d8225981e0002111c09b005e000411b8223044a07fc14d848b07d60ad497a803b00c2007c3aa82e8856b0a6c0078059056a0bac72242b58ce618a43d586ed095a324214dc6af05d60de423d42258446000435a80ba8447088c11b802f00021abc17581ff06f232c41cf88b4844708dc04d802f00021e1444182c505360bac1bc8c49192a390c0b890c920a62e7415a8223044a0e7ca0e92bf1ef50a6e3c286732d2e0a6c3d542c58ce6183c35b8fc70f0a1c6414dc567259d08de0008487000200bc04d8237058a50bc0ff83790536312c6248819188d0b16314838a846f00042438237000200bc3398fc7058a1ada11bc7850136000401786730c0618a437684a71bee477c22492cf0d6d026e000802f0ce6559c1ce86eb0dd20c446c38257051e39fc35c835f013608ac1ab8236813700044b087a3010e026c885435faace00046c3828f090e1af21a6c785244d0c4633981850c1e257a182d1591dfe10948a742eb85d61c5c38890ca85e707fc1bc42eba1921c4c8ac42d79b5e0c42030c08725ea159c03084508537538c097402f800200bc14d959f19890a6e000802f0cf2062414d80c705ae027412f88d5106e1f54af493590f161e3c041835b0d6208f216bc29b000200bc16b80830f0a57a466242d7a50e06244bc835b0f161e3c34e82d68537000414d8001005e025c46a937511890b5e66286790d76182c8f142c586721702161c8671c650a6e106802e847b0d642618a74844312bc7888417274d00be01781ff855200020fbcd7d0976364a077c0e90b91032e0718006818f079c903808281531c4437f91648117471c04585750b02484a045c6bb0cee471a041c361011500be041802f0152000406581f701de04bc0ff83bf0126031c9ad9359073e160406895fb024f121c8e940c781de0e7c79590fd2ab6034403380c729d60d6c141847a81cf0e7c16240cb815200bc04181f70196049c0f340cb800202ec355869b0d4e029409781ff077e31fc049839f060a032c6fc857d2ab608f403388b10a8a039c221872d0699080e972897883ef02a4017808304da049e1cf910a81df311c624820310324d6c6254083805e020c0008213053602a423f822a810700bc0548083052a0a4c01d80ef024e5514b1b80932d85020e054802f00021cc404180ef85265a72041c0ef069900be017800f00760de404180012d8208840fb81a505d238ac0dc8e1e83ef0de4007927d224e07dc1be8f8b1c2603847254221815200bc1f541f787161994227940082bb38ac70f81bb1ca900be0418001042600bc301815d1dc2175c2f185e124ae596a0aec0010106084c14d9567015100be04d82eb005d020e0548083001e0b0c01d96c102ba3c943cf415d8002020c1bc872d06fa16940fb4083800202a4397873105260a5404d802f26420f7c0ff85b1145e00ec7f0876d10121a9429a853f29d6545c04140a982ba02a4031935b032102a6110815d01525a9400740a9825e09bc05441a586f2003c72590311fb60ba416b415d84420d7c0ae81a485cb0bcc17289de834b0e24b6985bd025e0efc1ca834d034a038c11e438980021aa434b86ab0d4658b4b15935b05e749ec179415d800208841bc872d1fc2180c1af838902ba09ec1dfd03120f208cc867415dacaa193c0ae925c8713000411083790e5a3f8400786a90d2e1aac01d962b29d6020cae6878b12f10d7e110835f04da0e241d892c1077e05bc5cd43bf902e39021cad3590fa212e439e8fe10cb643bc436438980021aa4355962d2c5629021bed0c923f2414a1bcc42b20623194865435f8442003c161d6a504dd003e161800f20610886000822105f90d6e35892b485fb084c14b42e593da20744fa422185fa088412982e523a20b7a172c0010e5e5a9404d4221824e0b9411080a9adaa354c9ad80a88443000411096d313a64e3a110c0010e621cbc110932106b6124c11bc2371e910d6e000872f0e624c842d88a2f1a3e4e3c259920d2ca906460c8835b1036207c64b435b992a207464d42e585ca0bf600082a184260a82172c12700021bbc397873105ca3d247a88f751e763dbc7b886230cde17d40df835b06be27b437786c9271e24ec17e89270c890d7e40e84cb0d9a532c322435b86be31ba172c0010e621cbc377812706b60de4172905922ca40048ae80550bea4a9c7bf84dd09a60bf43548c8485cb1bbc093837d20a6424c02a82e486fb1bbc249837d1912) (ReplayFast.packedGroup 6 0x10660558b64882f19045ad440d95a6206456a4405863e09ec0ce93d287fb09ec72443fbac3230b21f6c63d063e44da1f2c289050630f21f1c4dd2b910f6e8bf834121590f5e0c592b6879f0dfc82243cd8de2439a1e4c18b0baa06142f3877b05a50bae09083870f220f2417541a5875206921e4c5cf032e1a9ca8143c7873e0f8a170d13305c245fa0d2c52b034a5a6a191c58f1131088eabb822285af06fc22d426380825afa0b3c32102cd086e191821a846f0b5c11b41a184c606820cdc27703350efe2fd8a3c87431184af542e384b60b8a011c24f00450e662f486d4872b505450f438d902a0f221c5c1bd1465066e0cd89b287130324014936086fb0a0c71d43799026483a1b0c00121a50d7e539881914ed0d5e0b58c1086a7132c6c243378232141409c854b081e23fc2028863092a584a192c17702f62d42134d32904d24cca188c7710ac21ee2182c4c90d8a1c720f0c31f26be190403c89631102078217ec17517010bee6d3817716a10be60bb8b4e85ef14142c8890085e705d459e42eb875e56dc8c742e987624cd476742e5902203d211fc23f01e90b7e40680f4858b01dc44b42c382ea2d7215ac17515910a8605c8e74853720346c542998a96328214bc1bf1d750a4e0b78aca845f16ac117423f88be12ec46d42358ab201dc26992fa845f103c293422b901a359a078c59101e108961128b86845308a401095428453550c9e68011003e016c13c422595ae03d45b5421b864a0c746a340a9a8c602a2105d2c52371081e5dd8f5a8407096412d95f483ff01ec65b41f7972205a457041c1a8aa2fca0dac4df0c7601dc41a9258834b4104a2041a38b5623f20c8c0771811059e3bf92ee82bb1d449b3411b823636f2099c127170504be0b7817515a504ae17c82f6824f2b4c07a8b668237541c24286c0820305d456740f18b262d8a073c1751599036e1928c50818f33cc56340b382ea54aa054c5910fd502962cd92ad0b6d02860ba816f1579027e0ba816f15a9017e02f84b480fb01f4740408b847208fc752407d9ce206fc737405f896614cc2ba85b6806701d403c8b5c801f106c3314001801e017c0198001049e0bf4007803300be093c13495c52955017e01996a5001e00cc032818700be01f48e594ab293e17342ed808b03fe015c031918f21f9022e007803300fa09a4097407d801e00cc1348461001e00cc13281872b3a17342ed889a80bf003c01983eb02660f9a02cd1b7186d00f60d183048067003c9dd805f001e0004045803d00fa00cc9528167181e1cc404f94e30552084c14b83df01520294b1d879d1ec500ce03e803d0116017c000803300b2538c154872d01e2015c052403380fa00f4045805f001e0704041803301e101f601e805f001e000403e80a10e621cbc0b382a904260a5c1cf910b015308bc07280df1cf1028603e805f044901f601e92870116017c0078187000202a40b3925d03ee538c07880e72da500f6045805f001e0004a56803d00fa1c94607407d8d5e01f4391805880fb020c0fb8399196100f602f800f0c6206cc01094ad0002061c03e87251f26028401e407d801e017ca56807d046902a604581268143057467a409f9ee23c0406d91588117003c0c3800101164e3c000808b0d2e1aac35486a3013e017c00780a1055258b4a75949f0366015c31882e48143000404586ab0d52017c00794eb198e06ba045c05f0002303c000805f013e003c105808b03ee52b46638190811700040078187250e022a04fc05f001e000404f86a90d5653ac0d98631025d027e02f800f0002061c664812f19f21f2433986310dda035417f81b30b821d3c0108a2480bf003c08d8251250e09340c380010426017c04f94710d4a53aa02fc11b00be003c128824d018d017e007811b04a24a1c0c380a100be027a050c11b051e0a4c00782510166000408086bd0552122c2438455014208ac11780a903460972050c0a1001d040608d8293001e094405980010552086c11581010916121c22a81a48203046c059800105520a4c10d822b02020a3c00783331c2e53ac0da411b8166003c0c380010236361c154812b2776015a095c5bd025606420aac2fb071904ae36f92870405046e00793bb0166003c000820702aa1cf411482a9090e015c09582df29f2578401685811c72046c27c85f70ee238da095c20702aa4a1c0954229a686055210dc0b31f8d081e36f815483ef0aa402b415580020aa40aa81278002049c02c40b3801e0004059872f0e421cb402c8461296902ce000800f0c5e0e2c301818701664a1c92b408b80b20d6c243808a8167180c33980b2834b08bc10380a9034637020bfc5070bed057619b85c082ab003cab387c92056055463f846126b625e40c88f970a6a015c02f92bc82ab1f24ab3800f000219cc13380b3199220149e381910f22530c02b40ef81de3622097c35312f104ae007818704060002077c1f7099e12f46bc40b38c62061c375812a805f14cc29f8fd6801f0004017800f0dbe1b7405980ef0d4e1a944a340ef805e003c36e86df016658dc00087230e425134049801127ee034489f872503fe0de4a718e7b0dae19cc791927b283a5b4c077821a816700bc000800f0e421c940ff83790dbe538c36e87230dde04bc6238c43099643247b791591ff6414c05985f502aa20741d0409b8982))) (q (ReplayFast.packedGroup 6 0x5a45bf8b1d260a0dac13d80331db5103613d8b1c83c30f9c1ce81e1081a01d40bb84230b364f941b580d108533b6c06e8e8888472f5c1cb8bc6881b2b045618397833a119a0f0c3e7073a05c407a8cdd260a05a45928b131d26067413d81e084bb00042cd93e506d603440f64225a53202d495741ff813207a412e839703fe08940ff840d17d201d498293db28ea2f845f18be70c821d4c941440d82d207fe59f8b3d0b364f9498293db28ea2ce459a927f03fd0e5e407940b287909760f4948704ba4fcc2cd93e5260a4f6ca3a85bb097208940b48be317ca2f845f3840f0c8210a212ecb3f158a2cf407a93db166d07fe59b840f0c8210a459d409986720262089c8bd2215034e3ec8c268133034ca118099022637cc0bb8b868227034c09e839703d2044c00094530fc21f8c1cf92790f46507c147814519b61f4495f932f0576084c63e41138132044c5c181771bdd044e06980a72c0e02641cf80ab03d20f9cafa828f1f9602fc8dc85430a8214dcafa8145072e49e440487d1257e50bc15d954904c2444205fcd7502ee2cfa04cc0d32846026406980bf014e27e44fd842e817f0264069813d01560c54b0380a7017e0e7c93c8f252842507c3d183e70fa61f4408985410a86047c0a8932f2cf20a3c10782131012513407e86e7285e552433293690c2e10345c28deb1bba07fc12e440d90322ac41ac40bf813202ac1da840d01a602ac04c80a70c7a581c1cb83150512108c03a80bf09c213646ec442396622e045bd89bb0b1240e204cc0d328460264211880d08f5108e0699607015602641cb8315076a10e4211817718b23214646877f0985108e56e8aeb095a2ba204cc0d32846108c06980ab076a110c04c880f15522aacb384099813205dc6ea44438846034c05580a7101a18f403a8289017e138426c8a91152659c2217c0a31309108e05583b507f610ac06980ab2c0e26ec1fd80a70c7a0a2405f806f28a60f7cafa91b90a6e15042a184231d4e2022211c423233102fe21783df2bea46e47e585370a7a15042a18f271e5e13f494d927d017e5ac2217d0e921e2449c76d4423aa921992069c33301a5103604c8ddc87f7203400541f5a8ea2b3a093c12702ee10ea093c1f51701034e0699475024d08960b48bec824f4fac0699475024e0894a9c8bd6844b108c093c0d328ea049c11283fb184e308c406855b0efe0c545cd863d051202ac2218c1087f705a4093422582ee049e18a812715a22b4c55e8ad7081a138431e8462824f02ac0b88b8116fa203422740d381a64fec09393e0832305a45ed412781a60fec078859b044a16e42dd930906d614d4b208127173e30a456a81910cce0a247808ed50fc20f7c7968805082f16149974127882e4c240f48169167e0e04093422587f6034c0788225173e2b5403a9309010e19943338f2e844b034c112841782d22e0a112c1e901a60fec0788169167e0e04984812795de0a2404380330cca12a45ae40f1a7d22dfa069c0d301e22cb44068b3102d22f72078c0d307f607a40788127184e2fbc5d08c2b15ae166c2dc85bb06d601d4144863d2c823b541ef828f091a3c3a093c80d183e308c5ce8ad300ea1d4c2cd85bb261212e43338c07064602ac60940f181a60fec3bf811902d20c5407880fd024e2e045788b8516f611842cd85bb261218f4282854d09ca12e45af95ff16e5049e456880d0ea616445be8aed25ae4c2420b40f181e22e045788b850b3616e42dd930906d60a2431e81510a6a59045af8585100a01e425240f1915a20343a98b7d15da166c2dd9309015612e45ad8b670c8201e419140d383d20c540698b2d01e22f745c68bcf17aa1f1c31e87530b221e844ae80ab115e52645e940f181a60fec07a816901562c92069c3fb0966034c093877f015603c46138c21185630542179309181503c618a80f1183e308c5ce8c130ea649549848c0681e303c42ad877f062a08945cc844916c508963e3877f062a1d4c9e7895d115e1fa4b0f868b0c7a304403a859b0b7216ec1b584c8824f034c3bf831515a22b5c5678cfb01564c24a3240d382d203d4259877f062a02ac112844f024e2b945b1859b0c7a4f3c4ad80d32c2616e42dd836b01ae1326b208f2e89671dfc0f4831509662fac5f78be701562f8c261c4d90add12ce07a816903d202ac59b43fb87f616bc9f543fb862a16bc259880f1032002c0b483fa896754e425984bb82e2504a259c1712afa56242c6877f0ea613849bf44ad8b1a1dfc2d7875326fe02ac4dd44ab89562f5c1c18d0089570e0441444a98c7e3c3c252c3df1da912862cc833906660014ab38cf92be60f7c98382cb0d2512568878347214112361bf8bcc88ff227c94c446d8fc63cc2233c27b207a2554a5694ab210243e411c8f5e88c7163481c445b84f60a24693445788b6115cb18943088c322f45b58b87261251d45af889d16f51126144844888b7115c75181b91d75115e76d96311fc50e3e93d932283d30e3c0f443938a9e14620f4c39303d1113e5bf8ad101ea2d920f4c1e907cd112631e84438d1613643d3443b82d2309a1c7c38f03de51641ae82bf28290e46053922f0a8214f429b9247072256b405196b08873026464341f582e22b5a0f4c3df02861f541b181f503d110b62c6880f104a4234215c09916cd108e0b893f4883b2b4c56089d91579) (q (ReplayFast.packedGroup 6 0x556c79592428133050c1b1408984c237042698dd48017002c0029584806705c4565400b8016508c002800b29fe00cc59688bd013202d4984808906d619940c8880d065218f46a58ef0816b02640058033117a0644005800529fe00cc5968099000a53fc45e930901120ca431e95c0813300cc5988005001653fc0198b2d117a02644068b2e8133002c019800529fe2cb445e8b2f261202241b58b230c7a199448240338016508c002800b29fe22f4019928f11524c241f5808906d614c429a8537051e10dc04c8ad7170e2c7cac68225168100ce002800b29fe22f4019928f11524c241f5808906d614c429a8537086e026618e80751de205a43334033801602ac00294ff117a16bca3a930901120dac9b48665013202d40198b82816b2034078409982660fb4019c0330225002e00294fb017e4fd4005800529f602fc0698883000a53ec04c81ff016a2f1c5688159023230120acc9cb13922f1c2b38d5513fa2e6c0688c19063a067405c8f46816b05a405a411981120c7403d819d010e3bac755895504fa52ac65c40b58232220c00294fb013207fc2918b3d16322dd409c80b502b22184432864d111a08dc00087e103d22d6461a841883d3268c4d08d5503d22bac5b786c5048508de04c8b19000a53ec11b8b59011201e40ce80871d1208fea558eba846f2c644d189a10ace35544fe8aeb01a2578a05fc0bf000a53eca9c40bf817e0014a7d84ba817f002c0bb800529f602fc409817129fe2b4a0f4c7850ace0a847a088f107d22bb432c89a50672090a05fc00529f605c404c8ac1000a53fc0448ad3033a02fc56480871c2a18fc75d94d31e5d02fe4c0897f0ace35544fe80d123d23d3a044c005098a0faa005c00b2c0e4fac005960701124fd4044800b000a02fc0008a9b03d20c8411b8c27101a1f846118295178e2e6c20283fd0abe301211bc16903d3001405f8a9b01122e045688b1907f60a545228b3d044a2baa05fc089001602fc0f48c27046e0f1c6114237821e0c842d080050132029c0558bc7072a3044141820f042a08fa0f4c08902d202fa044c177126a05dc0b88ad70aa60ed41e380ab28e610b455e400b800a53ec9f58089001607a421d8089001620341e393fe83d300145c094ff07f5002e044817710320014a7f800a8113022400281e9155e355c5bf93eb073e3c941c8809907c214dc29e8d751a5213147b4833283d3022400283c9060a02ac1cf81e91e4a029c04c95f507c2051429b853d0a82047c2628f6900fe3cf4a3584fd2a92199411b825d208e44bc0e58eee860b02249fa8305011210ec1e3830501121dfc19093ff02d2307405584c318210c1604480bf8156113a044c005079223cc1da8397015604f41cf81e91e4a05140b180a701320f8429b853d04ee13147b4808902ee00141f084c5027a058c053814501562cbc4d489bb163a06741c8946b017e0dfc27e905e81130224182817716622e144dd831f23dd0c160bb89bb085610b431e898d16162ca4182946b164d0e5e9f584bb02ee0e5a1e3c00529fd0e5e0b88ac3159e0e5c00283ea872f0a54262831f09590e16345857328d90dbe41c820086731b0c92b4333863a0f3a150c7870ace576a12ec329063e2caa11fc68b218107fe2558be9095634141c28d3483a7407489b81d31e5d07a60028295078d026654d8005813258e400241e1a1720d1c84040898b1616245b140058132169c00286ab011104de05780ea82272da45bc8b5d0c7e5552078cb6716ee2d6c03c86412aa9001604c92a30132169c80c86b10d0e4e943a885a30eee1d94002924b09424c240b984b909f603c45ca8b991fca2e4a078ca0702d2260a002c099198e07849fa81e101324e9408985a7265e04dcab38cc719f20b0405181e920321a7c100800507be0dc407881ff17362f1c22d885c83ff442c0b4839683c30264663953901323e5cab38cc719f200141ef817127d605dc20e411381324e943b285a720321ac42d181e927e6492c250930902e613ec4ee89db270d026604c829528a6078408981ff03c23b0c5d041ff83c2026414a81e9221616bc2cd93e5260a4f6c1b5947507ce4da41ce80d103fe2e5c5c98e15172a2e645c580b907ee39f20ffc1ff047e05a4577423f82d22b945738ae3047e2ba20ffc16915bd078619c81e101320a541f3839d03fe1bbc1da833304ba2b5c1b788b902ee0a82199c1e101320a541f3839d03fe1bbc1da825d02e220844bd88b306dd0a8645f882083ff07fc04c8295066602ac0f083e7073a0a842068ad5179601d40bb827b184a166c9f2836b01a2306c73a440da7d6166c9f2930506d6034469180331cea05a420642a187ce0e741b8880f084609743f287e10fc610bc2cd93e5260a16ec1b5947501a2385425c843905423f945e28bd5080b3f4c4b1888108090a8660082a1178110e65e18c0d054309ec150442f8afa30445eb8ad113922f1c0ce81671142229446e8881080a301498c94ed1831108e40783e7073a0dc43e3813904ba1f943f087e302d20e5c2cd93e5260a16eca3a84b908462c945918fe51651108e09c81690efe108c2178fd31fca256c23f8b16885f2d5c5aa850519a5108e08c81390b5a2d8c5a98b61066f0cdc24e439796562c6408c9299016a50da0f0c099052a02ac19981e907ce0e740f0842317b60e5c5e5442382e2) (ReplayFast.packedGroup 6 0x47da1e6c00526c50f26002876c878f001451843c3800a33921dac00519a10e7e0028a04873b00149624399800a5a9a1cbc0052d210e56002925c87230014b3e4385800a57ba1bcc0052b990d8e00295e486b300149704339800a4d7219bc005297104460028110824700140914333800a53ba194c005289d0c4e00291f0861f00149804309800a4e1a182c00525950bc600292d88567001470342a3800a49ea147c0051e45098600291e6848700142f5402b800a00aa10bc8dd08f1074e0e9821703aa075c77c42179d6e3fd210ad0c121d6072481d420b965a35243458d3e836f53945c841a3800a082a092c1a3024a13042658dd48347133426c84e11b9504966f084d71b99048635580ba822b1e440c3818b075e048418940f18faa56f205acf670b6d02b610b80ba814700140db801b00ca09e2040c0a3017500a684f80ba804f166ca194021a21a02ea00cc00503124f2a002c167000a542400c8aa114e100665519607000b098400282150032008440a88111569008600c8215000a02b41308abb10362ae200cc029016a0064010859b2a6202042e985db042a098432e80ad004e0454092824300ee03c479781a31575090e01480b50b3654c40568261119e2a2a078c027024a085408a84df00ee03c2092c0ad04c2255c4d440f1804e00a405a80190042166ca988081042a02b42f085d31e4e3c2427287e70d6e3cca013c029016a0064010859b2a6202042e985db042a098432e80050bca02b43bd83ef23563cd48c9842501e10016056812514fa001401380b5015a17842e98e7327b61ae2013c125015a009c53e4125824a085400285e10ba602b435c80b51ce6009a092c12504c233dc53c4125816a090c092828f1ce60a8635680ba851f059c5324125851e049412185e504c2174c056877b0bc2299435b82a0824b090c05a8261024a0a3c54b880d15290a3e14780b4848702d40148529048609841518a79101a29d2151c00508d658b2121c5d308d6085405a826100520a8c121929b276d0a8e2e980ad0bc21adc2f282610ef60a860028a09235d090e1308a7914da298465f8a74842b02d4092c529005102d6056826100520fcc0b3950f016a02ac0928a7d14f229b45328753153a298447b80ad02ce049453e826114f229b43a980ab14ca543c2f285d30ef6178435b920314e907ee0fd8378824b05ec05ac0b5015702ac05d40b584c202b40b3950f154a2abc0928a710bca174c3bd80b5152608541cc887b04fe0a84121802907de464c23883f7234213ac54342a184c202b40b3950f0bca174c3bd938921f5090e13080ad02ce543c2f285d30ef646ba10aca9304c22abc05681251566059ca8785e50ba61dec2f08aab0d6e480a0d1c0ad0c76233a08ac0ad04c223a455a40f182ea2662056c7c90a120fcc2d38587236e02b408a80190042090c5478dda816b098455782a3139502b60568029016a1bac0b940b5805214a40d185990f921fdc2f085d3236e02d435d80f10032008404085db04c2197410a82131fc63b6c87881d713dd02d601485e50bd20fc42e9931b23fa382405a41158fda58e4ab380050bc2174c7e186bb090e2392078c5992a6102b63f680ac804f006401382b2815b17842f285e90bb6174c08a80ad152a0a3c55591b702e203c2147c98b005102b62ed85e90bca174c2f08359005202b44c58261152e206c53240ad805200640138005251e1394056411584c200a400c85e10bca17a401385db0ba611ac08a83590b3254c432e82a1051e0ace00280ac8543098440d89ce851f0064010808104c20fbc53c8a6d14c2265431d83f71dc90456235811500522aac55385992a622a241fb85d30bb6098432e8ab507de00640108081134e01dc24f8f16822b09842f085d30b5e045400286bb1f8509861478261132a22f40bd89a2851f22f41474295883e3c3a147c26102ea2a0a130c8bd129e4c742a8424382de05ec4e5423d87a600020d2d07b206608c47ab41a39446059e00280ba822b17842f285e90bb6174c11e40bb817605dc0b381151312261cb38416791c605ec05d41398a9216241c24115923e02ea05ec971274502ee05d88e302ea02ec47182612a4a166c05e81a524be2bdc57a947523fe090c583830f276902ee13080bd022a1f1ca3a82430b224a3c1849423117a02ecac38167157e30e45838af50b5a03d409c83810efe2bf4272833715fd059e1309587117a059c509832915b1059e1309423117a059c0b48bb682cf0984ac3942302ce05a45d2416784c202f4a3a82430ea622a429a859b01764704a08895b01fa227c0a88585100a0dc41ce816715e6067456c411584c251d42cd83c3251e090c1849423117a02ec57b8cc3174e045407a9587197632949ed84e506421dfc66081a3197909861308683160509865818a0f142230ba12ec7510fce0aca121c24319d20974471942318aa2ec212ec1751601090e0bb8b00826709dc0998158846f359499b8bf8844b3cbc0de907283ff1bc437a919883d3585487c91a90e2a467a0c8c19121c643ac37a90ec8323064438386fb21e506461e690e482b33e04381870f234504ce37e871523350466380870d2345044e7c18f1f05e2332a077c3e301dd03c671a83591399034e2cf8762817f0bfc169400ba596516a002c00b000a0fac2d38213203102263138088816b))))) (q (q (q (ReplayFast.packedGroup 6 0x45e214ac2951e16109c8bb429588420a522bed0d9083e43522bdd0cd22c61bf48b5457580ca43f2100c201199e503a0dcd061037243622b9d377158d15be0bb817b15c104260848afa8137026c6c441c9829607540e445579de2425474a449f89aa127a2a8c5510e0e1bec80f4551a0221bc4809454f8c0e49b22a6c6b3103a2044613454b907e03aa1e6c39d0799076e0ed90f721f21bd4874439987322fca2a4c3712bda0dea29dc0bb169e20345a8453980d601a45058f6884e309c44d844c9830a062405641cb8992072a293c67305450306060929100550e9e1d38dbe8a4b0ef4000451985661eea28bc2a31005144e2428047280514262b385088993132483081bd1e1d13260eb84c88a131ee4acc82b28a0b3ad40df8f2889ff0cdc65141cba0163f040e58e9889f72f440b88d4283bf40747e681cb1d4507260e481df1d2113ce7e4901703963a7a115c811045513be7ec92a9205d13ae13f83df8cfe19cc05641fda53a0f7c0fe829e89cb4f6c05d40598102029c02c44e3810209e2265c05b0055130628380ab227112b6040802a88f311e414282891b3911e6636828b191d11de515847720421e7480d44778f361e6480e43f9918235621f9c1df13d50f9e0a283fd0625022625c812523b202221f1c41d02ee02ea176c05d25e90ba602e807e858b0cdc01342c383ae388a153c56727b10a962d381210fe61fdc3b4875d0f9a0f9c1c24299a4e64c4423c4139902604e20fdc81303f509fe7dd80ac83b759440ed41ff8de607fa117c7232921088608a83e2843700e4ab441a9830e12b2069c18901a5068639381a08333071443e415784420fca0a3c187035104d60718298822323d446f83f70b1e11da038c16700e204f42cd93db28ea16e49f2853723f605840578371022204d45b1814702ea2db40ab9315102223b4461853b05d2497c59d8b1716520d9c13f96a882af4f6cb3a8b7a828f51d409a930502ce01c40ba8b56826b04440b38071026a166c01380fd260a4f6c0a38c63111225c49d181750a762cd20a3d30527b605d4b3a8b5e826b04442cd85b90a6e009c8fd80af27ca059c03880fd026a49cc44e88ef25624c540ba8ae6826b166c01380fd27b604d46318175111225c429d93a3166d04d69ed81752cea2daa088d3db260a166c8ff816700e24f94a3a859b0b7214dc8fd80af0222009c07e82c3026a05d45b44135a4e623bc958931502ea2dc2088c17516f101c62cd91ff260a01c46c093db1b1a14a4a3a8b4f1b2e055c6cf4071804e03f416284cb18c623bc282930527b601c46bb852924be36145a2822f1a7d01c698282c509961d4c03881112a0a0fdc09a413b873a09e40838146826b4c149ed802700860b14265850f080e14a410d82291dfa1f8c78e41118a5235e2038c02701fa132c631864d12ba23e40cc88ef113e1d4c2c8854d0a0a4c142cd93db09824e6c22f937b14be296c52e93fd07f214ec92f83370d1235745a18d3d06e21f1c19081170efe0bb43d29345026a044415382a5027601c2265c13d2c0a009c07e9305027a4f6c5b18d7b0a520ba492f85571b2234345a48d41280e01dc190811710ae239a162c2c527b659d4a3a8da0858b4c149ed854d09962c146c785290b1e0fdc6cc82c516a1132eb3a8d82843735e403b8b4681b7036c2b6821b18a113260df8eae8437086c5a744c5a3da2c5456044c398c232041b38c668977505c72c446d8fe212ec2368f3489771f843f38f328217042c083802a896703ec19d4019820e042c00c44ad8126019401540d38c52034a1d0cccf0741076e0ed87030e1e46b20edd19d0dee467a0e8c1d103b607547ee41d19fda074485e44ab838a229a254c28f101507360e68ed4894b05d45ba44a182ce328a24fc4d11af9127665a849d03ae3f62138c00910d109be1378270893b077465a448d871209e223fc4d709b2107223dcbf702e2366a233cb4302f62d621ccd5a31b1109be17a826e85df20446ab41918dbe0e62088c7810c420bba086c10d0a0e044413c806707e105661ce815e82670644099870902b1118e16482bd242d02ee0b38b4d0176166c23d40bb88c602ec20e446388ce2e140b38b4d08c62b4c01391ff24be03f45c18b2d10220c6ca08810f16ed02ee0b380ba88cf059c5a6846308ce2b4a23dc17b0839119e0bd80ab2cea1072231c16702de2d3205dc17b1699001600280ba88c350a405d42eb85d602ea22dc5a301750fae1f580ba87d30fa405d444fa3b602ea1adc35b01750f0e1e180ba8893477405d4385870a02ea221ca99017507c60f880ba88771a7c05d4211842202ea104c2090175083e10780ba8427084c05d420d841a02ea053c0a70175081610280ba83e707cc05d44398d3602ea148c291017510de35880ba885f1a9c05d4197832e02ea0f7c1ef017510b635a80ba8017002c05d442b9d521dcca86441d82ce1072211c337286906561d68194883b368c0ba8b7c801348fc0044419800245ba206c14f1ae5034e33f8242800b0014069400b800a002a060c00501810ff6002946a871f00141c743fb800a54b2175c00505d508860028220835300140d443f3800a51c21f8c0052d6109e6002827887df001492b43ed800a4e421f5c00527090fa600286a086b700141ad4147800a051a1f3c0051f350f8e002918e87c3001471a43cf800a) (ReplayFast.packedGroup 6 0x20c06f91e50f0a07643e085c3016a4d641da89690a06035407c406382ce020c07287b300c503e68c486f3231503960b3808301be47941f180e50e0a1bcc8cb40e5a3361be48ca40e18ede1d8418493590b02055a06fc1670106159c10f800107a60f8c24f856101be4da407080e523121a2c0e440e582ce140c7f48a3481bf059c041878529ee182c06f40e182ce58a404140df80c6170206ac1670106479418881d907c613f4280841101aa4d641b183b51c72493404e40d582ce020c3c281d90dc61b9c159809e816b059c04191e507c6204c00087e30fc20c443ff878503b212841d88d0f050602d437186e705661ef40fe90f4816b059c1f188131a1e0a0c04191e500021f8c27e829f21c9027e03187bc810b117c24d406382ce000404f87e30fc20c4405a808300c6076432c865307de0f4c3db80df02ce0cd406a80a70476059c15880ab0109037e40983e2813f059c00083d305f502168f2907480c70f8c0b3809f02ce00041e98da70fc22d2c0318d7d00f6020c05a87b70f0a0c4419a80851945036642a8392810b059c1d882b129aa38bc75c80a700ba021205ac167010600041a6806307a60f8c05a8d7d1b4e18fc3f08167169635f403d80871e5902d60b3809f90260c9204ec119039502560138487090202d2027ce09009d016e0a2818703520c4a028d21b0b65013e1518808808b132439d873706f213e201fc09f102202ca011c419008a4334204803f008a4334264802322d6129c0278027066e038c13596371e05013e01f802322d6129c02290cd0126461c04e4045808a415c011916b009e3c0c028915b01be3dcc02d8257289a551491d841880a3083c7ff802322d607e484b80511ee6021c226844122c625bc8a9405180b6095c253944c809f008c8b580e501ae456c7b9872b015650bc9848e20808b008c8b58a4f1e06011467684bc808b008c8b58a4f061a3c0a011c023007f456c1b580e51e05008e0118f03009e038c8664023812a415c022805b009e433402890970cde008c01f86c3264e187420d844122c615ec8a985f3033102560988022808b014401180450262415a022cf73212e19bc0228623055d01461048022808b0114027c20f004501160228f73219a036401190cd008a3dcc098808720ae07148b1844d01c10116011804f1e06011410790cc808b01140ee81c322c6415c03294bd01f606a2027c05100473ffc11c818f0046013c781805b1cb618748b181bf03aa03e482b404f83ae073c0de829c8047008c056818f0472396c027815b20ae025405381a8812b0b8c2518575028a382c04a814f242d056e027823902fa3c0c0ad879e82fb008c866818f1ffe132c46c415b8046013c11c84c9219a056c8a382270c4602b40c78fff1cb6016c19996370922128c04a8263029e454c90b817d069e21a4b0d89070cd21b420adc37101c63c0c19981450f3d013e01180ad219a13240c782391ffe1b0c10c825b04be07bc82b9147078a038c7818333028a013c43b923f10d622440be828d22a64ec42bd404fa19a0f140b3804f172205a41c08b32813b038c7814095813a056c1aa836e804713b404a8f03031e08e47ff8167065a081443490970012415c0118493053d13b67ff80951e06063c11c8219049e415ca4b84cb90ee21ac196449389da106204ac167031e08e47ff96791f5e00d424986ef053e093c1249057212e002404a88692452458a249cfff047259e47d78035031e551420d844d22c617d430d8a54853b43348b18ba920ad063e11c818f2d4a3c0a0c7cfff031e456c3619163237e17d47a1418f853a433411c8fff1752415c0c78205212d063e0de8031001221a40c740d981b23c0a196c78302fa458c9d8915281f303e488f40e181c2456a11cc2390812433211ccf731ffe396c25e8f030076081484b83d9110e486491e823922b6124c82b832d2ae603e48b18441223e17d48a981d5007246c2249d3a1037e02548b14239897a3c0c11c86ff22dd08e67b98493040a425c1ec888b121608e433786cb0c464eec82b44bd80de3dcc06b8f0286d70dac20c44b18e4a200a05ac14d01690be617c8da4878308f41e0449da682370a0e4c32505fa369a0cdc1cf03363ef20a5c1c90295125e24e855688ff0a44a0d414b829611fc2908e9488ff075c500438f897a125c9bf42aba5260aac29543338076024c2654311805e020a08cca290e2604620e5c1cb2352469c37b90f083cf19fc1c741cb9d0a43dc378870921f106e68649191219d06962ea85e30d6e1322030c1b9201500be49e81e7034a1b743c28eb1005e22f4b508001066613ac395872908fe17540c38017062202ac4a980612bae072c1de80ef0226277a0e5c187052a072c4f1447f834a079c017929d08fe1b5c33d82b288ff4a742bb87850792147c0f38eb12d420ccc27587291c6e185c0559368866706140cb83c885af181419941a582ce4a742c2857702a222f466481d909fd00be15488bd1992059c0d281d9253a16040f3867b0156029c35b969723ca087c16c9629005e258423f823b0dda12c499391cb0226018a0d2c167253a1f440f388bd0f0a1bbc392872105423ac436e87230afe007c0c381850312513429185f7034a299c5378a6313d2277a0d2c0010a4a0f4486c8fdd2066069486b857d05ad15fe36b83c2852b0a547869175084a)) (q (ReplayFast.packedGroup 6 0x173c2068089117a4bb427f4089a38e02240658e4e82c3178c2eb85df015a0fa41e1867707be0cbc2cd8161238e022400380cd01c63d620b0c32f07f6175c2f185df015a0f0c2cd8579014e02041f4839d0192058409284fd04ca00221fdc32f0b3612821f9c50d24710cbe2ef803102a204f405c84a1006222f4168c0d505a100c62ef85d70b9e178c1fd4009815a19d433b83df000e038c72790e720fa3f7c81b840d006206f41978009135a3e840068848828f029c0408146839b125c1f98cb5039a3a720cdc19b09dd02fe0d882f5017d0a5614a81308a03270404a435797420d9c5c74179a1ba1094871404f8b3a30cc027403386ae05e401944f189e20252248d53101290d5e1ab8b64808b10bc02240158922005227fc0d51405064e2b2819301b5048e29b81232cc113ee0508071073112ce171868b056d0e66259841902ea2baa1abc357070105e62d781790731028605080b4807b115401e809489db05a40e7410d827a057c09e85a10ac20544049810c8823104404a43398ac602520b9d5f3067205ca272d2690129132e1d482c48987196c71b87850ace27f4041876f0a12175c1f744bd802657cc30592630a4e481a118c231296106ee89781bb20d10be6982809482cf059c17c41c182ce070223dc16708f512ee0b38572836f059c0db44b382ce15ba1f2c16707c911e60b38478895b059c2a4422b82ce08aa251c1672581127e0b3853a8733059c1cc449b82ce13ea06dc16701b512660b384b28927059c883449182ce12ea105c167041508de0b3823681df059c077432582ce0c92063c167018d12060b385bc88fb059ca23428782ce0a1a158c1670561119e0b3899086f7059c1bd446182ce28e222fc1672ca911360b394e8883b059c539441982ce31ba204c16713790f860b389de879b059c537429f82ce0a7a1e2c16713250ed60b38d488767059c5f943a582ce36321c9c1671a7d0e060b38d8886ff059c531437982ce365a1b5c167168d0d8e0b38d6086bf059c5fa435582ce364a1a9c1671ac50d3e0b38b488677059c6a0433382ce366a196c1671b3d0c9e0b38a6a8637059c6d3431982ce3682189c1671b590c460b38d8e861f059c5c8430d82ce31b2181c16718e50bee0b38c7485c7059c5a242c982ce2d3a15bc16716a10ad60b38b4a8567059c59042af82ce2b8214ec1671ad10a6e0b38d32851b059c6af426382ce2cca120c1671ac908ee0b38a488473059c68a422982ce30f2113c1671a19088e0b38d0e843f059c67f41fd82ce2c3a0fcc1671a2507de0b38bfc83df059c5fc41e782ce2fea0eec16717a107660b38bf6839f059c5ef41cb82ce2efa0e4c16717fd07160b38ac68387059c1d9419982ce36920c7c1671ad505f60b38d4282b7159c708415782ce0722098c4550129046e978969a81f34dcc04a40e182ce0a6c6c640a9875e0cd4187409582ce02540e58071031e119a04ac095031e02ea051c081034502560c78095014602a41d482c502ce119a054c1c51591025604a818f1669028e04a80f114990256051809502ea265a051c0e102b603e445e80a903961d5c04a80a306ce0662054c095063604c2051c1670146072c0ad80f9004e010c96481cf0102166c09e833d0dde0a7c72590bb06de0b2405640a382ce02ac0e5815b01f21d5c1148027008622f419e80a90dde025418182d904260aa40d292c9039e028c49b833b0ada130c85d40e1815202540ba8b22815302540b781c3012a03843c988150dde497c564832702fa03e40ab838717c21f1c08d80a9180505ae345802282af02541b3838717c103860ab816b24be038404a416b917a497c604415782ae22f40b541cf851602520e1c1c325d6072e04a82b5038b05bc04a41c3831e2d7a0ccc17516bd05ae0b58b5c831f05d404a417d82f202520b5c16b0129056e0bd809582ce025407c81771685055e0b880f8812b059c04a8bf102d22d0a04ac8bd02ce055c08d8d7b1b02009c07e8b430b36497c69e8321282202520abc1671b0201c46bf859b101a02566c190190f920254b3a4145874a56b41d2814308c20adc0538081079904c618c8b5c82330d9c9f78281093103e60b38d7d02ea2d62072c0a7095903860bd8c048153199c05440df85024e0a06ac167067502e60a190fe816b059c0fb409f82ce30ec62683671879026e08981670136135c1a940839c6e1b5c36982b280c713945b5400b815608f405a808300164fac40c8167016a560c005c16700c6169c3e487f50eca11f405a808306be3f0c305809f027a02e4184800b014e13f420986292b56114429885372a3102d6250816700c6169c3e487f51f86182c537813d016a02e433986e707c102e663f8803243e0a8a05ac16714de018c2d387c90fea3f0c30583ed1a1e4b0c6a180b51aca0dfc0418da50efe362420e80011b261b145a58223022e0a0c05c953d11ce23b4451888f048102d629583a903ce5a6a04fc167010608f417c816700c63f0c3e485a70fea1d44343809f016a08f440c8d9d1afe41246c540b588fa018a04fc167083a08f403187c9013e49846cd409f82ce3f0c3e485a70fea1d443438d7d1b12127c7f24083a546018e0b380630972037c10f808303b2027c11e80e107c6259495d409f82ce020c3c2809e80c708f40b382fb01ca037c05a80d500c503960b383e31026) (q (ReplayFast.packedGroup 6 0x6e48ac86fd22b90cfe0988295007a0d0419f812f21050d8e09284fd000d022e045813086b70d8c24a418983160624ad680c50c920d6c1b1c341067e421a1adc18b031256b406284950c910d6689d91370de244f21a9c3390aba0d6a179c52901750b9644280c4853b1124062429b866213f40d9841107e1022e26f808a813b027439b80ba851b14dc2a0832684c70dc41a08dbf018901261e880488483122c056423b868203120c6c5fb0fce52bc0c6422b8e7e02ea0e7c59b09c9063e1b380c4826704cc39c80ba823b0d74062c359117a0bcc17283bd07860a74120859b018a0ce42dc40c58176031414d83210efe04740da816901fa009c0e7411d817618ec2cd823b0456063c3ab84bd2be6116c0bc81c30ea20a3437586e906c6098c08e8352878703141de824100e213b21dec17701890e9e0ac84e487470c9c043809486b303140bb824085cb0b94179c17501890b9692f81cf02d20312020c0410699098e2158004818b098c17980c50176098c2d7807127b62b1459b88bd06b22cfc1728b40818b263c13180ab166e0e8c1d38b41102a1a2c1de8ac5004e029c083808101ca123413c8b0d018a50121dec26307460e9c5a088150b5e02ac59b80f5117a2cfa1d3c5af04c622f43ab845b167e2b14b598b3687470bcc13143a186b202ea1cac0ab05590bce0bd824185e60902192c4110969032e04a9547064902ee05d817501950dd619c88a8819702ac065841d07c6009c053808104f2041c1fe84f682330dd408c438f8b160e3a1abc357061d00c601882b48113178c044439183ae4f8a0f0c1e121a504561c383a081e303c42654083808e020a054c11501510aae1c382aa85af1d1c16b438585160f921bfc41b0ad10d6e20d840a869b106c203432f8836199204ac45901290c9e2288094864b114c04a431f887e0252178c44101290bbe21a809485d710cc04a42d588620252153c65b01290a5e200809484d3194c04a425d8cb2025211ec4470129089621e80948443112c04a41f3888a02520f3c55f0129077e20a8094838f104c04a41b38ace02520d7c7e104b905e61ad90188117022c793416183be08940eb829682bf14e40d9415989ea02520abc7512be505260b78169018d021e04385a7029201041d187fb12a505362a881bf20d61bc483641498f2a0e8cb5e412f9d8e107c2138ec4822f429c85284211d91036622a809501b2045c0bc8ed2822f107c2138ed081b3115404a90e31daa108486f40cb817604bc0b481e68137120cadf408ba33210948c64083890a254a03ed015037a41ba02ec4e9012900260f98008808b05a40ba81f7076607241af939b03b100c65c083671679007e00f80e301ae3d7200fce8701ba3b6200dc0e301ae3d7a00ac76b002304843f9400b82ee0daa000c00106b2002a000c23d000205dc03e4001847a000400f800b079a004436f8ecf23020e6c1f6878b0fa602ac02240118016007c0008031079a04f400a94ab035e004400d8158802b00540cc800b003e0004018817d09020c7c158845f00ba09ec8174031a9f20baa000c01f00ba000413492d0800308f400a800b09020a4422f8001006201740cc831b02fa0ac43f187e50fc20c7c20280950116020c07e810f066601f4479811700ea0362041c0830a0e157c7b482132095022e14885d90fa21e2c0d884b12095020e16a82bb003a06bc82695a92095007e11e801f02d201f2018c015011600c42a681ee806300c400587d5029253841d483c9085e0e1c155809b002a120402e80010fc6020c831904b077a0c7c0cc409b802a1204005937508be0e1c0ce808307f1022e0a984a081070bbc0be405d847a0174032c325063501762508065079a029c055805d002a002c24080d5093253e4994822105d64ccc1fe81a90e561ca40cb809a80cb0054032401f802a072400f81f680fb005415b82b5101e0b2203dc1f702da0b22032c80f02cd017600a80d52d4a4ccc250401f901e07ba00ac00b002a4bd400f805c802b020c0058523002a0cd400080650ace196c153834d059601ec23f84c313fa132489f80ab269a575c3958ea100fa01d494283c480fb0624077807d0fc6022c51b407b842617dc49b802d13810196041800b002a0cd4017878500020194065807b07a604b61e681770789032e1548213001624dc016827d0e7a121c06540658106025403c806508da055a032c083012a01e40058015066a00043d987b5059611fc4fe8937015603bc3f1806502261cac9ac8577082d03be28284f2810713ec005405d8f0a021c97a8567010631fc02e40cb89f204b45dc407b8e420e5200ac23d0029019604a84dd09390056005878511e202542e38015003e061c0c283d709ce0f341e283270ea201941f08c4f0295019631c83e100f602ac1bf84cf06450056005878511e20bc403283950f620e4436e80ab010e03bc00a40658016128406586d726b216142bb82f1205a14dc0af815100ca024c08540cb8f761dbc28c86d307dd018603084ab28f902262ef8439070900c611e831a80130f7c00494bb25e900262f185d70bbe02b41f483c30876173c0b0814d029e0fcc04480310bc6175c2ef80ad07d2029c04083c30cee0f7c06081a9024a13f40044089815a19dc33a8161029e05340e340318bbe0e9c01881610bc6175c05683e9078610ec33a867707be) (ReplayFast.packedGroup 6 0x93c14880250156060427e404b80d60c7c1788035017200d4035822505e20b5418f8001009602340e68485030e055406a8523269a0642025c035000202ec1448fe300d60bc405d828900023b6c035831f01760a2400081d721e10096035831f05aa0bc411280350162013405d8289004a0a7c0e680b30111009602680b1000201ac18f82d505e200d4025824f04a2091412680ab09fa12dc2c08029018a074c15f8024809702c4025800100d60bc400d810703510136058804b000201ac18f82d505e2089401a84f10f86023414881cd00ae0134087809a809b0a440c380ad04b6080c00f804d054a051c06a40b985ba02ce7288e1d03ae37f2058c06b063e00d400082f102c1024e568816f056902360e980891cda0b0c707408982aa3da2035c0830b4254cc046806b015608740498035010202242e785d5085e09fc02386e12c0a160c09f80c0811b020c04680930772168405980c500d60004058872b052200d402385130102022401285d10bda043c0c481a302a24bf405c84ad05b64a54806918520ca0e2c78940b3aa6a020a058c06b01261ccc1488001006a02242e68611017e0ee40b08398813316140a1813d08c1024e03580ab0661001600286e702f102363088089808e0e52041c04701560d32035c485008e0d3415686112a51019ea8086cf06dd01461de81b90e2a1c0c8b2401b803610a2026c127009a037407187e71d05013610387e7009302cc24940398752031201ac0ab2272185402682ad03ce294c2dc80ab2272185402684a1027a09ca015c63f00f23b8c78083471d9100363df82eb0a89000e024820f0092000c1098ef2800703a475f804900560a443778ee9001a3bdc74a85ff0fce19b48e7818d125a24c41df8003245a48640f58511067a0d0477580351d56052c11987291de900d616982ff017e1764501402b8092022405d812f1de600ac77a86f51dde1bc4778800d1dee3ba43f38e95009209dc6ff8e0327623bb410d886910de047c91688b708e611bc1ec836d01d60d2c1a488430ae100ae024802b1dd6095414f402b825e3bcc024829f001a3bdc77487e70092092c12b8ebf1cee0d0491b9492803b0a4405d400d801a03a475f400d825e3bcc33681311d2a17ec01c8611001a221c4459219106216cc745851d0f86020c2358eef0d221c2c77c400d80a204c40978ef303c600ac437800d015e0234118949300d607ac7558eeb02520cf417f801d058e26e2015c12f1de604c474a85b3019d00360988e7701261d240c58039008e3a547748e01109e003419e8341058e3bac74580350122143c28d810301da0aec0158067060102460238611011f02ac4a9400d825e3bcc0f58003001a22dc4278ee906d205d407f80ce80a300e40978ef302623a542fd8ee91dba0d1c0f58003250221bc42788b706d205d4b198e8b01561f0a01cc12f02623a547798ee9009209dc6ff8e031dda00e4238847308de014476e8347043621a4437922d116e07940f5836d011e02c43ee89030a9501460978ef31dda00e42388eef00a23bc477c812f1de604c474a85fb1dd219b40f1804900021c143f180bb0d1e0a443958529125a01c491680d100d501460c5812f1de63bb401c84711dde012439980bb138e0b5c08b8255013100e6776812f02623bcc0288e95007217ec774866d009209dc7018edd068e0edc10d968710d221bc43884df245a22dc90a81e503d60db41ff808f016202443ee82f7108203aa028c1311d2a04bc7798ee9058e3a2c0b180508263083c024412f8426012204cc1e31dd2026477540e9840a0122067c2c71d1502261028ebe80933ba47658049019e3bd40448ef30dee02ec77c800107a21f8c009813081b30dac0b4835e811302247778049019e3bd4765872d01761c0477c408981d23b2a024c0491d9603a4777404980920aa402481851de23b2c7748ef30e1202ec06c827b050a279409781590c82053c309808902c71f8c77c40898e6e18c41f582390626022428c414f9dd23bdc00887e70f760c4a098c071092504be0008ef880933bc40e6804901b30e647658ef11de61c2405d80710141012674a85f51d96083475f804901760e1414586fd07c23bd406c826b045e0b1405040499dd21bbc3918ef500923be208fcee910e620c41098ef30fce3a3a08bc0cf0e520a7a067c6291d96033c39380ab022e0f7c06e8e77094e06843768363015a09acad98d3a822f3b2c067872701760aa4779870d1df1036606e8e76819f3b2c77780cf01761c5c77c40cf9dde3b2c3148ee90e4213247798ef900021f8c1e886c127b64d3c776847106224f1c1f540cb82b202ea035ce771d7e0f6477a403d80d6061c15481330c620824067803d04fa045c33d874d032e090a01ec131019600f417f811e819f01ac1548133041203640678267070a08aa08fc263052901ae0c3804d0982185452982a9015604cc89c82ad0c62043cab7876703ce090c04a91eb00d6098208bc131019600f414a8099813208ea067c35d067e0312065c12f022d016e8dc8537115200040c48336804b0d6c3244019803202ac8dc811f0a8214dc09e804302c6513408782912d4a22a427e8363073201e40654019803202ac8dc811f0a7a04f40218337029e058c02d8025019e09b436f85e3004a11a4b6781a4803346e408f80192be90d6e1ad811c877b)))) (q (q (ReplayFast.packedGroup 6 0x63687d90d30fce43da007c33d001d062e377829a830f1bbc19841858dde067a05dc2f90175060637784fc82d71bbc1974163874e02ea078c6ef06c5005600a80ba818b03c40624031867a00c2054c0a90175038637780e0828b0514062415b85560312008c0110175056619e84ba82ab0cf4100414f8dde06920a6c6ef08f1052e4db80c482870cf4275413f8dde127a038c071017504ce22780c4826350540624121824202ea097c443017504ae377820a82530cf411b411b818a1bbc08d41258dde0a7a091c6ef050d047e377897c822f14ac06241138dde20ca084c33d06f5040e377957881ff0cf4b0d40f7a84e0312079c6ef247103be4ce80ba81db0cf450140e9ad360312071c6ef2d2d03761cb80ba81b74f5c05d40cfa64a0312066d5650189032637783d481831bbc16c40bf81764dd406240b78dde4022059c0c50dde14b2058c6ef1bcd029637793f0813f1bbc966409b8dde4bca04ad5350189008601080c4811f0cf44aa4087870e031203ec731017501a639180ba80bf1b7c05d40578e5a02ea027c1430189012e19e81c2808f011c40a881b193d011e17d880d060500b61c1837703f900a694980c4802f1634aef81b6801f031404f838306ad0036055800d008e009400786c10699003e025800d801a005c14880bb001e137c26c84e100520a5c092838101923c6a014c025001a0a4405d800f09be1364270801704a6011c01680ab024a254c1c0841103ce12bc1d182130b0237648df8029031d00b6016800d0522005c1298dd1009d00b600682910176003c26f82eb004a1604257802c809f49f4027400f801a005c1248253052202ec0128021018a015c3068607001d015e02b810f0156502202bc021018a003400b824904a60a4405d802525fa084c6e8880b001e18acad34055a02a41bc0df9198802f015403e910b00d2009403e800d00aa017c1dc823d002e0a4405d8035042602ac0a69195010e015a03ec04700be5b048fd405f802e009401a805f00d2001c03e80d71e9a3cfc7c48f871ea606f4138407d840a0032034c055001a0a4405d802509be136426684e1064a02ac6e5405f8426003202ac02500be00940528017001a0154102827480ab02840348017008e003414880bb004a00d4047807d00aa003403482910176009401a809b1e7e02c4807863d03ee02dc1bc4055801a091c03480170432009401a80a1012a026c8098f3f1f8a3f54311805507b2221c91e81a705b60c5c06a8fee81630cbc11e80cc813701a400b800d0522009404d832f047a001c0de80cd1e99026e01a8025001a005c0348247052202ec089809b0c7e07540df833905de38b4823812b01a9026e00b802500d208648cb90691f0a06ec853862300aa0f64443923d034e0b6c06a4095806a00940068047002e01a40478291017601f62b2807d000e1b0480a906f233e47547f381bf03fe1e548ca408fa4820a4405d83ad0b36035406d85b522623fbc823833906a61bcc0de83b9065e18340774069801a0a440344017801a093c01282910176005c26f8325005a01a605d84df009700940e7402d8156049200bc00d0426091412682910176009401080c5001e181c012800d052202ec126824504260084062800f030e4ba432f828f1ba1003e8df917b068242a485386f1215500360238025001a04cc0078069013600d4004820d04821cf435b400f804a026c007800d0266023c01a8009039a24dc0c385f7041a292c31a802d048609bc3af81090351003e012800d026600d4004800f002e18d45258035001a003c0048017035a012cb5d81f280970094006809b001e176401a8009002e06ac0258633035a18d42ee854501ca03cc07b82d0809700d4286850703e2012a00bc025002e177404d82a280d310b40434017804a04cc04d8637038e122c156400f801a023c01a800f13a2035401a800d011e003c49b80250136002400b850b006a003404789d1126e0094099809b091617dc10682ad04da079c177812a802f090cb528cfc801f00940068133013600d400481870486003c29f878d2966292a007c035004a023c006800f013600240c382430a16005c1a9965d0162096418382f5048215140e682ad05dd005e05d800103d1003e012809b006a00240c38243001a04cc1508953055a079c007853f0f1a52cc04a400f804a003409982a1001e026c4a982ad03ce00d400481870486142c04785452cba0bbc0e682f50161003e012809b12a60ab40f3800d0a8201a497a8094801b023c012809b006a00240078001008e00340558fb712a602cc00b8187048602fc0608e9b1fe103062838350817f0f1c3a5874501aa0b4a00bc001002d02e60cd8002816702ac7db800f0002023c01a862f08ad00360558047004a026c0ad80350012254c156850704d20a9c0598187079e090c3af800d1d36153a006c187001a020409140b39f6e003c000808f002f00d422b400f804a026c45e80b90bba005c93e800f01660e9a05cc025013600d4004804706a64d4c28b40b3891216544a9408f8142581c012809b008e023a058c2a30951026e3068607026501aeaf880c4804b01ac11288a9004902361b3816a811305d4149405780661a2c0244025804a0e62026c67308c9012e2fb80ac804b0004035831f05e200d40b0804b006a01ac11282f105aa0c7c000808d04a2) (q (ReplayFast.packedGroup 6 0x3f0c0bc86870d8601e2023cb1907360ec40c080d52249000e023800283ab57740014017802e000a0e9c3590005023604680028317076c001402b8056000a055c0030156062a0c3c0ab030e000a0c2c00301560612028c0510005060600180ab0301021604280028117022c001416b82d6000a078c003015603c2019c0ab0065073605584b30005037e06f80028233046400140e181560384001414f800602ac0a741c7870a000a0a6c14d0005070e14c8002827f04fc00141398272000a095c003015604aa0e0c1fb000506fe10b8002835f06bc001411b8236000a0dece3b000506eeaef800283730df400141b785be000a0dac1b5000504960928002835b02ac23e80028247048c001411f823e000a0d5c0ab0f29044e08980028207000c055810283530e3400140f3800602ac07941a7997e000a071c0ab01c6000a0d2d08d0005068e61880028193000c05580c88183000c05580c083433334001419391d6000a05bc003015602da059c0ab0166000a058c0ab0162000a0bec0ab1e89029605580a50005058e00180ab05cd027e055809f000505260558f148287430c00141359ba6000a097d53b0005026e04d8002824347cc0014111a566000a085d3ef0005041ea45800281ef3f3c00140ef800602ac97c40dd89b6000a06dc63d00050366144800281af0a2c00140d18d16000a065c0ab24ea000a063c0ab16c902fe0558b62817702ac1d940b981562da205ac0ab074902a60558392813b02ac1c04093897e000a044c4d1000501fe26a800280fb136400140798e36000a038c63b000501b6406800280d72054001406981560c42033c0ab05c5018e0558b6a80bf02ac56540418502000a018c2830005007e38f8002803b206c001401583ce526a008d607033d000e001925f002a01040188011032d000e0208031002200541e68169014e07bc2718015008200c4008841900ea05f418e80a702d207bc02f8003079a007c031801d0712118c7d9826508ad018e00880410062005420c8075003e0ac411f405fad824cc403f4057814e4b22022d16101fe0f6a020c177002900c60ba80158062010400a80ef03fa0abc13d80a9056606741e2801f0102029c13c94ab2d4a40f406e820f02c10056020813d2c0a02ac00a803105c6162c00f84d70592154c2d48913121a0e8415b834f00ae0acc96a82ae806305ec00ac0410022007c022801500be2cac07780f7163200c4575819d20ba52844fe8f0900f206ca02fc04501520102022c04500af497c0204045802201141d08b80808b0104022803900222dfc595877f1f6a0ad4020813d061658145ba404580222dfc595877f1f6a0ad44d0804100b60114185832916e901160a580418022024c0bd817103890046055801f0b5e01c42cd80452626010400880c7074202ec263916100be02fc1b38057170d017e020801f008a01c400880bb098e0bcc06884c51f19015e00f80710b5e00441d08ad701ea018a008c0ab0b36011498980710b5e007c0a4859b008a4c4c038817503ee156c02b80410b36011498980710672157400840578b3601142db40418156011403882f3003e015c02f8c0d0176134c03b86c11e4e305c020957e80bf05a402bc0ab0b360114989807105e616bc00f8acd16c203d45b8404580e20bcc2d7801f00ae011402f8acd01ea22f45b840458156015c022807105e605bc606405781560114038808900ae032c03888bd00be2b541d08ad7273607d202fc1750089015e0b78045815601c40e0807105e6036402b80ab019601142b58071280e072c00e81c500ee007c29181d9026a0fdc76d836521c1015e06580450ad601c40e285590022157403b883b0392164c2978896808b02ac03885af003e01140b488bd018d011647388d70196103c03881c5046a51d40ec403f86864d12008c0ab076607642c783f7022214543a8801108cd007e000859b02c601c4179928f28ea22f4041801f008a01f4009803e808b007c05380010b3602040b19475010616e40388057008a048409780110d9e036c93284c9058e4cbc18282cf020e042c03680ac808b000445e94750b36058c03882f3007f02ac1dc80a1008a00fc03c82e3045a0d3a02bc01f0002166c0b1807105e603441dc81ec803f0694000859b02c64a3c03883b900be015c154801f039a028200fc01f00024a3c02f82a900ae166c0b183b9034a22f403880d5028e035a00fc0ab0002166c04082f300be515c94780690242058c1dc81a528ea16e429888bd00e2034402487e1003e56a43a3840d0341017e0d280a70002166c04085b90a62058c03882f30992017c31c806b025e00449e392fd060a0b1c08582cf020e0b34056806700db0ee429b8533297e064c03680b904be0eec05a406b8156000494784b9117a51d40508049008a0f4c03c87e105c60c8c1a7405f834a027402f806a81af24dc050406b813a00042cd8163077201c417981a301ae04bc03592fd059e050a0d2c0010b36058c947807105e601f400e8013034702ac00083b901a222f4a3a80490fc6068c74180450989068e03c80a081af0004179807101a2004402487e30fc211b406b8f94834300042cd85b90a6a4bf4401419f83de066e0558001070203d40cc4159877201fc0ef8326805b00b40ac419782d207ba0c8c17102ee07120c7c17703f900be0178189073d) (ReplayFast.packedGroup 6 0x166c04381dd06421dfc0da80fd026100a6a3a80110016166c248803703ee0cb4013875701fa00a418940378b361244036805d00ee00dc0ec8757063101760e28757056d00de0088071011204bc19180fd0ea2009caf981c88037004402d81f7038a00dc2ae83390036069c0d081570391016e00580270eae497c07e8019021e004402d831300520cb202dc01100b60adc0d3834e80b7004403b812f06760c843bf81b4806f00442cd800b03ee10240e28037002657cc66f84370ea2017400281a1003500de00881f7038a102400581c9035a1f1c01b801b034e006201bc0110b264cf43bc95290ece0fd43a8830900fa1fa44ba897111c203dc01b847480ab05a4164400b801622a401cc339030a4a3a005c0110002000c005831b033e0d541e684230762088c0c986871f85002e00880010006002c01c8177056e004403e8177027a162c2d3815100b60ec416481fd1f4a4d4404240398022162c03e80390002126c0b881f71f4a154c489890d034a0c3a01cc03924be06440f7403982e2066a01bc45d01f100ce0c381de8057004403f94890f522442003c01100fa03641dc8006805303440e1401b82d2076200cc05d039d00560bb81968023005400c806900361d5c00c8010803700ac00cc01902f605d40634019803200540ba875700c500660b7817500bd005600c81750029006600d80c7117a006c06380b9003200a4a3a80be8053009c07e801518c6222405e80c4803705ec00a4019802a05bc02f40158022019c00d88bd016a019c92f8015064202a200ac8bd01c202d4013947524be03f405f94110151004604e817700cd000e008800301a200540cf819900fa006489d925f1f6900660cf8199079a1f6c0589607066602943a991a10302029c1f3803924be0aa40764015800603443ed83c1013e44ec1e58022802305c40018019006600dc00880150b2601fc7d28911115e03443f487c50aa604cc01480d701160702014c117023600a40ad8087007203a4373811f20de0b8410f4015806e004403f8033003203443a8875302f6051400a82268023164c03f80331f4a244445780d10f8e042c3f487530ea23e9448a8949002a0c340a68010806f164c03f80331f4a2444457800301a21f6c01b87c702161fa43a884670b42043c0a44037803205ec01081ca80330064019c17b02cd0066068807f0b263e9448a89490032000c0198031022206e40d186c3022e18e42c9807f1f4a244445780d10f8e1fa43a887530f36074c0a191330422009423b8403225900ce068807f0b263e9448a8949216a006613d801181b6007a001c01902f600dc00c87db006601040088073009e000c06881b72c0a266c04840378fb600640088073237a05ec00cc7db002201cc0cf8095003200ec2c9807f1f4a24440688a8080331f6c008807300f6067a008c0990032067c03d87db0132006401b819f0006004401dc17103b100de0cf87c7006e1d4c09c40378a1e1f1c3ed8199017604e200cc0190fb6015404d803680331f6c04c8003007602843a9801927d502ee0b8846681431f6c001809902ce004400c847a8023164c18a8bd90b42043c0f3808900223e9406e891280771f1c2c980d122e61fa44b58975122e00ec03f956d29123e942a38bd90659026e10c812481330c5408c803280e70154068813d2c0a01cc04c817b0fde1d4c2524099800602468d7809f21f501ce02a800301a204f4b02807303320ccc3a991af21f60324074407380aa034403e859300e624544a4807901171b0c08b4055827a581418a80d701b201543e38419089a04e4186405581ae00c403e8593028a07e411182270ea6041c3be80ce806f000c09e807d2c0a0d840c690e906ce00940c38037057e08340f04037a1c243ec7d189f7057200dc19988cd109e05dc0824015821e00540be919c80330064111805501a9006600c818e80e73e940b340198032015609e80fb25fe0eac061818901c90066001831502ee01f42c980d105660b243bf839b0762041c0c080190ea646740be834e8077088c01d803f83de05a415a403b87360ec403e818106aa45fc735803e806705ec019802102de052c5e3403381ae0c541b3810b12e625dc4a488c302220f740b786c306e20dcc40485430f2246e45eb402b80ce006e0b480ba801b0ba40ac817f1cd1000e00186050116006c0b5809b0226079c99e800d0249006e001860501160b3416582c10066000401d87670b420154071820d01de006c004802a80ab0004056801501a6062a01dc0030116026a019c0030116026c001848f27621b02015c099023900560c380250029006e30580a50a0e03ca001c08b0036035416682c10066166c01392fd019a16e40a88339028200ec0018195022a00aa01dc1d50141006e16082cb0066022c00080d5003604940a3952702c2028200dc001003600ec02a80d701b2128a02ac0011db643c47f181d7073100eea9382e5027a071c0f096052a7e03fa019c08b01aa00cc3c8809080670b2c045807303ca14dc1bf8221000200eca6f96a5073201548fd807d006507961dc8338812300ec19582e8811707943b887b303d2024445e808a823b0d6c324811c81f3017407c41e986561eb43da82ec8117022c0f1c18703c5079645e80008197182c0654007800e049476941e383020094208850083bf10440c041db8b4e))) (q (ReplayFast.packedGroup 6 0x1a1c00e800d15aa00040118fa5002224540178949032a001c56040058006005c004800d15aa00044bf85a70f923f0c3fa84370ea20014567802b0032002c56840018012005c0098001117a2b52004c00300121d5c000400980061d5c004800da546000a004c00324be002c5bf8fb5027a169c0a880fd1656003458c87c9001249845ba400980061dfc005802d0ea200249278b6f0d0e00a2006c00b00060a7410c925f00362cac00f800d16fe3ed4023400da61a000e018800f0b36000c0c280390b6d000e00680150006003c0138043010204ea018c375001d001e06f800680230e3c008402fa72e001a016ced7002100ae0d080108053064c0084025a85a0042011c58b0021000e00189aa8043035c003401f86e6001a00ec0930021006e03e8010802b05d40034013803a001a007c007000605ec17e400d80060122004c007000605ec0ba84a1134201645c04003800e00443ed80d1001a0024020800f00fa166c009804f000600948728e4f0165000e008800700d6002409a8003002a007a00bc16f000d0056008801300360032009c00700d60024007804106ce434a007c011000e00342cd806b001204d40688213011a003c001816f02ea04c456680292a0e2b3a007c00d004a1b0404181ce8013003c0088007001202340104009800e003c004836700410026007801500261f6c0b1809f00a2002407140138026003a00ac015001a0ce400b401f82de039a00bc8a9001900560c280070022009406b8015002e0fdc00f83670426431a00fc011001a009400dc015002e034401480cd0019005e001800702de040200ad5070019004e00880070d8601ac06b811100422514457810a801f001c001817502de2b02006c007000605ec0b7817515a1000e003801100d60034001807d01ae1f6c0a58367011a042c04c81a912ea18e4422800f0066061c0c081e3036601bc95080cb026e0132007c011000e01f406b821321910036003801101ae01ac3ed80c506ce023404f90d2801705ec003c00f024a002c9518013000e0f1415a80570321001e009800b002a06040bb841900ea001c0b481ef0762003412e802e801b00440098177002e00540058181083201d400381b301e21e14068807d014e003200ac0130736005200bc065002722f4005400f801622f400982b5032e004400588bd0026106400792a306360ad403a80d9002e01f4068852307360ec40c080f102ca439400381ab051a180c0154017801622f4009800f08320ad403a816903de0e6cb5280f08027002c0c8800f07624a8c0a7804a801f071c00592a3003e003c00981710391004e00f800b0026003c45e800100361e243e38031002e00b40114017802203440058017036500c619a800a8047002c2918022805b0044068807f0b16244448a88af12921fa40d795ca8047004403f8001291200ea00fc00b001e22f401f400f801e0ebc00d400f8016332400588bd038e004401a807f0b160004011800b006e003c31c8121003e09744a689172ada1554016802b21b500b60168012801f0d8401e8035006e008c0098031001d00f601a80370046431401884a2806f008c0d6816d039900c600880350b160004005801b0f1206ec0d980371c9a436c060803102be018201bc0350046006c0088013068a01fc2c58001005a1554a378127122222bc005815d0fd100d600880230016006c3c4801302520c6c20c812301a2436c018802b066a180c0e890d880471f3c00dc011001600d445e8001056201fc00980230f0a006c022802b0c1a33240818a0d007a522448a8949006e053c0e3801f009604240c184a28097029c0514045815a025c0aa401b802200d400588bd056201fc3c280230026012c0e3801b029e00dc02280ad21ca394c04b80a701550116008814f0d0e004c02581c7006a002c45e82b100fe00043c280230102029c1ce8279021a02bc01e81772912244448d8915037e211c4a480eb037a01bc02983910c72078c7ef4035801622f40e38001207a008c009800b011e52b40d880ad26b60302018c60f016d00ae3c28cc9016d008e00582a900563f0c45e80370022000401582b100fe00d401e9489122a25240e382a900260824018802320fe01e400f8347046618e485b8229057a085201ec227061a067419d4037802203440958239033a0bea01ac523001500ae0e382a9041200c401a800b1f8622f429180110002004c81a9023207638a4818834b06920344237831900560c6a018c00b29a6528401e88bd03c5004e008800b117a008400981230832021c15880370446006c18d80d10a460ccc0008785014e00c40d980450182058c0d88e2705d2115a022ce531ed240ea018c01107ee004404480830062061c86e403780420492014c01101fa070c00c401ba546002a009c14b0321002e00d81530052002c01b8013033d00de0b8801a8017006c0b8801100521a1c00580890036054c0cf95f30ea23f94a3a8169069d002e014801b02e2169c00d8153001612440cf4029802200a400d80370b5e03d40b4813e806f004400d81530002000c093402980aa006e00d8167003600a40e28177033d00a60088001000600a418d855300fa162c7d28913121a002c01b83b5034a0bea01bc011073601f40439329075e4ccc37184a7008900a609680590015006e00580190052016c00d81f7038a) (q (ReplayFast.packedGroup 1 0x25fc2d381790d86001c568800112864ac40128173098900060018017001225fc000802103b5001e00185a70f921fd43a88017001225fc0bc86c31f86) (ReplayFast.packedGroup 0 0xa80050006005c0048acd003a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38358 : (runProg 6 (evenMask 217) (s38358,get4 s38358 0) p38358).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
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
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1597 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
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
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2174 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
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
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 27] [40] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6165 := (m.poolC false [6, 63] [40] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6355 := (m.poolC false [18, 23] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6625 := (m.poolC false [30, 63] [40] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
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
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h70 h72 h76 h78 h84 h90 h94 h127 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s38358 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u127 Z3255 127),(R Z7458 u94 94),(R u1 Z3 1)⟩,⟨Z1094,(R Z4326 u22 22),Z1094,Z1094⟩,⟨Z1769,Z5278,Z1769,Z1769⟩,⟨(R u49 Z2532 49),Z5990,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3512,(R Z7577 u128 128),(R (R Z189 u72 72) u76 76)⟩,⟨Z1210,Z4592,Z1210,Z1210⟩,⟨(R u70 Z1979 70),(R Z5388 u84 84),(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨(R u113 Z2725 113),Z6743,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z483 u26 26),Z3721,(R Z7698 u94 94),(R Z483 u26 26)⟩,⟨Z1398,(R (R Z4960 u22 22) u76 76),Z1398,Z1398⟩,⟨(R Z2101 u72 72),Z5527,(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2849,(R Z6851 u94 94),Z2849,Z2849⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4056 u76 76),(R Z7811 u128 128),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1584,(R Z5049 u76 76),Z1584,Z1584⟩,⟨(R u109 Z2325 109),Z5758,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u43 Z3019 43),Z7153,(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z3288 u63 63),(R Z7488 u128 128),(R u65 Z27 65)⟩,⟨Z1152,Z4382,Z1152,Z1152⟩,⟨Z1850,Z5301,Z1850,Z1850⟩,⟨(R u49 Z2579 49),Z6330,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3574,(R Z7611 u128 128),(R u65 Z239 65)⟩,⟨(R (R Z1253 u72 72) u84 84),Z4664,(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨Z2025,(R Z5424 u22 22),Z2025,Z2025⟩,⟨Z2770,Z6790,Z2770,Z2770⟩⟩,⟨⟨(R u107 Z557 107),Z3774,(R Z7738 u94 94),(R u107 Z557 107)⟩,⟨Z1423,(R Z4992 u76 76),Z1423,Z1423⟩,⟨Z2203,Z5568,Z2203,Z2203⟩,⟨Z2867,Z6870,Z2867,Z2867⟩⟩,⟨⟨Z958,(R Z4102 u76 76),(R Z7842 u128 128),Z958⟩,⟨Z1610,(R Z5206 u84 84),Z1610,Z1610⟩,⟨(R u109 (R u78 Z2362 78) 109),Z5777,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3074,Z7232,Z3074,Z3074⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3393,Z7517,(R u65 Z65 65)⟩,⟨Z1172,Z4488,Z1172,Z1172⟩,⟨Z1876,(R Z5332 u84 84),Z1876,Z1876⟩,⟨Z2648,Z6434,Z2648,Z2648⟩⟩,⟨⟨Z342,Z3615,Z7648,Z342⟩,⟨(R u90 Z1337 90),(R Z4923 u76 76),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u8 Z2053 8),(R Z5460 u22 22),(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨Z2786,(R Z6809 u94 94),Z2786,Z2786⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z3825,(R Z7769 u94 94),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1468,(R Z5010 u76 76),Z1468,Z1468⟩,⟨(R u107 Z2239 107),Z5666,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2893,Z7082,Z2893,Z2893⟩⟩,⟨⟨Z994,Z4220,Z994,Z994⟩,⟨(R u16 Z1631 16),Z5226,(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u49 Z2491 49),Z5807,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R Z3103 u128 128),Z7403,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3462,Z7541,(R u65 Z118 65)⟩,⟨Z1189,Z4556,Z1189,Z1189⟩,⟨(R u45 Z1899 45),(R Z5364 u84 84),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R Z2677 u84 84),(R (R Z6597 u94 94) u128 128),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R u8 Z363 8),Z3677,(R Z7672 u128 128),(R u8 Z363 8)⟩,⟨Z1365,(R (R Z4942 u76 76) u84 84),Z1365,Z1365⟩,⟨(R u8 Z2069 8),(R Z5485 u22 22),(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨Z2823,Z6833,Z2823,Z2823⟩⟩,⟨⟨(R (R Z773 u80 80) u111 111),Z3861,(R (R Z7786 u94 94) u128 128),(R (R Z773 u80 80) u111 111)⟩,⟨(R Z1515 u94 94),(R Z5029 u76 76),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u107 Z2271 107),Z5710,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u90 Z2976 90),(R Z7119 u94 94),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨Z1014,(R Z4276 u84 84),Z1014,Z1014⟩,⟨(R (R Z1672 u80 80) u94 94),Z5259,(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,⟨(R u113 Z2516 113),Z5843,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3171,Z7429,Z3171,Z3171⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R (R u127 (R Z3262 u111 111) 127) u128 128),Z7462,(R u1 Z8 1)⟩,⟨(R u70 Z1127 70),(R Z4340 u22 22),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z1780,Z5282,Z1780,Z1780⟩,⟨(R u113 Z2552 113),Z6006,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z3522,(R Z7588 u94 94),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨(R u8 Z1220 8),Z4608,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u70 Z1987 70),(R Z5398 u84 84),(R u70 Z1987 70),(R u70 Z1987 70)⟩,⟨Z2742,(R Z6747 u128 128),Z2742,Z2742⟩⟩,⟨⟨(R u78 Z492 78),Z3737,(R (R Z7704 u94 94) u128 128),(R u78 Z492 78)⟩,⟨Z1407,(R (R Z4964 u22 22) u76 76),Z1407,Z1407⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5543,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2853,(R (R Z6855 u94 94) u128 128),Z2853,Z2853⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4064 u22 22) u76 76),Z7819,(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1594 u63 63),(R (R Z5193 u22 22) u84 84),(R Z1594 u63 63),(R Z1594 u63 63)⟩,⟨(R u45 Z2330 45),Z5763,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u107 Z3035 107),Z7160,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3322,Z7494,(R u65 Z32 65)⟩,⟨Z1156,Z4392,Z1156,Z1156⟩,⟨Z1858,Z5307,Z1858,Z1858⟩,⟨(R u113 Z2602 113),Z6355,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),Z3582,Z7619,(R u78 (R u70 Z291 70) 78)⟩,⟨(R Z1275 u26 26),Z4694,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2035,(R Z5445 u22 22),Z2035,Z2035⟩,⟨Z2774,Z6795,Z2774,Z2774⟩⟩,⟨⟨(R u16 Z571 16),Z3799,(R Z7747 u128 128),(R u16 Z571 16)⟩,⟨Z1433,(R Z4996 u76 76),Z1433,Z1433⟩,⟨(R u43 Z2216 43),Z5578,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2873,Z6874,Z2873,Z2873⟩⟩,⟨⟨Z979,(R Z4112 u76 76),(R Z7847 u128 128),Z979⟩,⟨(R u127 Z1614 127),(R Z5212 u22 22),(R u127 Z1614 127),(R u127 Z1614 127)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z5783,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3078,(R Z7258 u94 94),Z3078,Z3078⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3412,Z7526,(R u65 Z69 65)⟩,⟨Z1177,Z4514,Z1177,Z1177⟩,⟨Z1880,(R Z5336 u84 84),Z1880,Z1880⟩,⟨Z2652,Z6454,Z2652,Z2652⟩⟩,⟨⟨Z346,Z3633,(R Z7654 u94 94),Z346⟩,⟨(R u90 Z1347 90),(R Z4928 u76 76),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z2057,(R Z5466 u22 22),Z2057,Z2057⟩,⟨(R Z2809 u63 63),Z6813,(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩,⟨⟨(R u109 Z660 109),Z3829,(R Z7773 u94 94),(R u109 Z660 109)⟩,⟨Z1474,(R Z5015 u76 76),Z1474,Z1474⟩,⟨(R u43 Z2243 43),Z5670,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u113 Z2928 113),(R Z7086 u94 94),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z998,Z4234,Z998,Z998⟩,⟨Z1636,Z5231,Z1636,Z1636⟩,⟨(R u49 Z2499 49),Z5814,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R u127 (R u109 Z3134 109) 127),Z7407,(R u127 (R u109 Z3134 109) 127),(R u127 (R u109 Z3134 109) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3488,Z7552,(R u65 Z128 65)⟩,⟨Z1193,Z4564,Z1193,Z1193⟩,⟨Z1939,(R Z5374 u84 84),Z1939,Z1939⟩,⟨Z2681,Z6658,Z2681,Z2681⟩⟩,⟨⟨(R u16 (R u8 Z373 8) 16),Z3684,(R Z7677 u128 128),(R u16 (R u8 Z373 8) 16)⟩,⟨Z1374,(R (R Z4946 u76 76) u84 84),Z1374,Z1374⟩,⟨Z2080,(R Z5494 u22 22),Z2080,Z2080⟩,⟨(R u127 Z2831 127),(R Z6839 u94 94),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨(R u16 (R u8 Z782 8) 16),Z3868,(R (R Z7790 u94 94) u128 128),(R u16 (R u8 Z782 8) 16)⟩,⟨(R (R (R Z1540 u14 14) u22 22) u26 26),(R Z5033 u76 76),(R (R (R Z1540 u14 14) u22 22) u26 26),(R (R (R Z1540 u14 14) u22 22) u26 26)⟩,⟨(R Z2294 u76 76),Z5714,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z2983,(R Z7136 u128 128),Z2983,Z2983⟩⟩,⟨⟨(R Z1065 u22 22),(R Z4288 u84 84),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨(R (R Z1676 u80 80) u128 128),Z5263,(R (R Z1676 u80 80) u128 128),(R (R Z1676 u80 80) u128 128)⟩,⟨(R u113 Z2520 113),Z5854,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3179,Z7439,Z3179,Z3179⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3277,Z7475,(R u65 Z19 65)⟩,⟨Z1134,(R Z4352 u22 22),Z1134,Z1134⟩,⟨(R u107 Z1815 107),Z5287,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2556 113),Z6118,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3545,(R Z7598 u94 94),(R u1 Z213 1)⟩,⟨Z1231,Z4630,Z1231,Z1231⟩,⟨Z1996,(R Z5405 u84 84),Z1996,Z1996⟩,⟨(R Z2757 u22 22),Z6779,(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨(R u90 Z505 90),Z3759,(R Z7722 u128 128),(R u90 Z505 90)⟩,⟨Z1411,(R Z4970 u76 76),Z1411,Z1411⟩,⟨Z2174,Z5547,Z2174,Z2174⟩,⟨Z2857,Z6861,Z2857,Z2857⟩⟩,⟨⟨(R (R Z905 u22 22) u26 26),(R Z4080 u76 76),(R Z7826 u128 128),(R (R Z905 u22 22) u26 26)⟩,⟨Z1601,(R Z5198 u84 84),Z1601,Z1601⟩,⟨(R u45 Z2335 45),Z5768,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u127 (R u107 Z3044 107) 127),Z7165,(R u127 (R u107 Z3044 107) 127),(R u127 (R u107 Z3044 107) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3328,(R Z7503 u94 94),(R u1 Z38 1)⟩,⟨Z1160,Z4404,Z1160,Z1160⟩,⟨Z1864,(R (R Z5316 u22 22) u84 84),Z1864,Z1864⟩,⟨(R u113 Z2614 113),Z6402,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u8 Z303 8),Z3598,(R Z7634 u94 94),(R u8 Z303 8)⟩,⟨(R u90 Z1281 90),Z4702,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R Z2044 u111 111),(R Z5449 u22 22),(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨Z2778,Z6800,Z2778,Z2778⟩⟩,⟨⟨(R u16 Z582 16),Z3813,Z7756,(R u16 Z582 16)⟩,⟨(R Z1439 u26 26),(R Z5000 u76 76),(R Z1439 u26 26),(R Z1439 u26 26)⟩,⟨(R u107 Z2226 107),Z5584,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2882,Z6879,Z2882,Z2882⟩⟩,⟨⟨(R Z984 u84 84),(R Z4192 u84 84),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u127 Z1618 127),(R Z5216 u22 22),(R u127 Z1618 127),(R u127 Z1618 127)⟩,⟨(R u16 Z2455 16),Z5791,(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3092,(R (R Z7264 u94 94) u128 128),Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3418,(R Z7532 u94 94),(R u1 Z89 1)⟩,⟨Z1181,Z4532,Z1181,Z1181⟩,⟨Z1884,(R Z5353 u84 84),Z1884,Z1884⟩,⟨Z2660,Z6474,Z2660,Z2660⟩⟩,⟨⟨(R Z350 u72 72),Z3641,(R Z7658 u94 94),(R Z350 u72 72)⟩,⟨(R (R u90 Z1354 90) u94 94),(R Z4932 u76 76),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨Z2061,(R Z5474 u22 22),Z2061,Z2061⟩,⟨(R Z2813 u63 63),Z6822,(R Z2813 u63 63),(R Z2813 u63 63)⟩⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u94 94),Z3843,(R Z7777 u94 94),(R (R (R u78 Z720 78) u80 80) u94 94)⟩,⟨Z1504,(R Z5019 u76 76),Z1504,Z1504⟩,⟨(R u43 Z2247 43),Z5685,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2946,(R Z7098 u94 94),Z2946,Z2946⟩⟩,⟨⟨Z1002,Z4248,Z1002,Z1002⟩,⟨Z1640,Z5248,Z1640,Z1640⟩,⟨(R u113 Z2508 113),Z5823,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u127 (R u109 Z3143 109) 127),(R Z7414 u94 94),(R u127 (R u109 Z3143 109) 127),(R u127 (R u109 Z3143 109) 127)⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3495,Z7558,(R u8 Z146 8)⟩,⟨Z1198,Z4572,Z1198,Z1198⟩,⟨Z1955,(R Z5378 u84 84),Z1955,Z1955⟩,⟨(R u49 Z2700 49),Z6734,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3708,(R Z7681 u128 128),(R u1 Z414 1)⟩,⟨Z1387,(R (R Z4950 u76 76) u84 84),Z1387,Z1387⟩,⟨Z2087,(R Z5499 u22 22),Z2087,Z2087⟩,⟨Z2841,Z6843,Z2841,Z2841⟩⟩,⟨⟨(R u16 (R u8 Z786 8) 16),Z3876,(R (R Z7795 u94 94) u128 128),(R u16 (R u8 Z786 8) 16)⟩,⟨Z1572,(R Z5039 u76 76),Z1572,Z1572⟩,⟨(R u45 Z2312 45),Z5733,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u90 Z2988 90),(R Z7140 u94 94),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨Z1071,(R Z4298 u84 84),Z1071,Z1071⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5268,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2524 49),Z5864,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R Z3205 u128 128),Z7448,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3281,Z7480,(R u65 Z23 65)⟩,⟨Z1148,(R Z4360 u22 22),Z1148,Z1148⟩,⟨(R u107 Z1828 107),Z5293,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2575,(R Z6198 u94 94),Z2575,Z2575⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3555,(R Z7602 u94 94),(R u70 (R u65 Z227 65) 70)⟩,⟨(R Z1249 u84 84),Z4644,(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨Z2018,(R Z5410 u84 84),Z2018,Z2018⟩,⟨Z2763,Z6785,Z2763,Z2763⟩⟩,⟨⟨(R u43 Z531 43),Z3763,(R Z7734 u94 94),(R u43 Z531 43)⟩,⟨Z1419,(R Z4974 u76 76),Z1419,Z1419⟩,⟨Z2178,Z5555,Z2178,Z2178⟩,⟨Z2861,Z6866,Z2861,Z2861⟩⟩,⟨⟨(R Z932 u84 84),(R Z4088 u76 76),(R Z7836 u128 128),(R Z932 u84 84)⟩,⟨(R u127 Z1605 127),(R Z5202 u84 84),(R u127 Z1605 127),(R u127 Z1605 127)⟩,⟨(R u109 Z2358 109),Z5772,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3065,(R Z7193 u94 94),Z3065,Z3065⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3339,Z7507,(R u1 Z45 1)⟩,⟨Z1164,Z4416,Z1164,Z1164⟩,⟨Z1870,(R (R Z5324 u22 22) u84 84),Z1870,Z1870⟩,⟨Z2628,Z6418,Z2628,Z2628⟩⟩,⟨⟨(R u8 Z310 8),Z3604,(R Z7642 u128 128),(R u8 Z310 8)⟩,⟨(R u90 Z1287 90),Z4716,(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2049,(R Z5455 u22 22),Z2049,Z2049⟩,⟨Z2782,Z6804,Z2782,Z2782⟩⟩,⟨⟨(R u45 Z634 45),Z3820,Z7764,(R u45 Z634 45)⟩,⟨(R u90 Z1452 90),(R Z5005 u76 76),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u107 Z2232 107),Z5660,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2889,Z7068,Z2889,Z2889⟩⟩,⟨⟨Z990,Z4208,Z990,Z990⟩,⟨Z1627,(R Z5220 u22 22),Z1627,Z1627⟩,⟨(R (R (R Z2484 u80 80) u111 111) u128 128),Z5797,(R (R (R Z2484 u80 80) u111 111) u128 128),(R (R (R Z2484 u80 80) u111 111) u128 128)⟩,⟨(R Z3099 u128 128),Z7399,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3436,(R Z7536 u94 94),(R u1 Z104 1)⟩,⟨Z1185,Z4548,Z1185,Z1185⟩,⟨Z1888,(R Z5358 u84 84),Z1888,Z1888⟩,⟨Z2668,(R Z6582 u94 94),Z2668,Z2668⟩⟩,⟨⟨(R u8 Z359 8),Z3656,Z7662,(R u8 Z359 8)⟩,⟨(R (R u90 Z1359 90) u94 94),(R (R (R Z4937 u22 22) u76 76) u84 84),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨(R u8 Z2065 8),(R Z5478 u22 22),(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨Z2819,Z6827,Z2819,Z2819⟩⟩,⟨⟨Z750,Z3854,(R Z7782 u94 94),Z750⟩,⟨Z1509,(R Z5024 u76 76),Z1509,Z1509⟩,⟨(R u43 Z2251 43),Z5700,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R Z2971 u26 26),Z7112,(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨Z1006,(R Z4268 u84 84),Z1006,Z1006⟩,⟨(R u16 Z1644 16),Z5254,(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨(R u113 Z2512 113),Z5830,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u109 Z3151 109),Z7424,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3501,(R Z7569 u94 94),(R u8 Z160 8)⟩,⟨Z1206,Z4580,Z1206,Z1206⟩,⟨(R Z1966 u6 6),(R Z5384 u84 84),(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨(R u113 Z2714 113),(R Z6739 u94 94),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3715,(R Z7686 u128 128),(R u65 Z449 65)⟩,⟨Z1393,(R (R Z4956 u22 22) u76 76),Z1393,Z1393⟩,⟨(R Z2097 u72 72),(R Z5504 u22 22),(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2845,(R Z6847 u128 128),Z2845,Z2845⟩⟩,⟨⟨(R u16 Z796 16),Z3881,Z7803,(R u16 Z796 16)⟩,⟨Z1577,(R Z5044 u76 76),Z1577,Z1577⟩,⟨(R u109 Z2317 109),Z5754,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u90 Z2992 90),(R (R Z7144 u94 94) u128 128),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨Z1089,(R Z4306 u84 84),Z1089,Z1089⟩,⟨Z1748,Z5272,Z1748,Z1748⟩,⟨(R u49 Z2528 49),Z5970,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R Z3209 u94 94),(R Z7454 u94 94),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R u127 (R Z3258 u111 111) 127) u128 128),(R Z7459 u94 94),(R u1 Z4 1)⟩,⟨Z1122,(R Z4328 u22 22),Z1122,Z1122⟩,⟨Z1772,Z5279,Z1772,Z1772⟩,⟨(R u113 Z2549 113),Z5991,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3517,Z7583,(R (R Z190 u72 72) u84 84)⟩,⟨(R u8 Z1211 8),Z4596,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z1981,(R Z5390 u84 84),Z1981,Z1981⟩,⟨(R u113 Z2726 113),Z6744,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z3722,(R Z7699 u94 94),(R (R Z484 u14 14) u26 26)⟩,⟨Z1399,(R (R Z4961 u22 22) u76 76),Z1399,Z1399⟩,⟨Z2102,Z5532,Z2102,Z2102⟩,⟨Z2850,(R Z6852 u94 94),Z2850,Z2850⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4058 u76 76) u84 84),Z7813,(R u49 (R u1 Z850 1) 49)⟩,⟨Z1586,(R Z5051 u76 76),Z1586,Z1586⟩,⟨(R u109 Z2326 109),Z5759,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u107 Z3028 107),Z7155,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3317,Z7489,(R u65 Z28 65)⟩,⟨Z1153,Z4384,Z1153,Z1153⟩,⟨Z1851,Z5303,Z1851,Z1851⟩,⟨(R u49 Z2588 49),(R Z6346 u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),Z3575,Z7612,(R u78 (R u70 Z281 70) 78)⟩,⟨Z1254,Z4668,Z1254,Z1254⟩,⟨Z2026,(R Z5426 u22 22),Z2026,Z2026⟩,⟨Z2771,(R Z6792 u128 128),Z2771,Z2771⟩⟩,⟨⟨(R u107 Z558 107),Z3793,(R (R Z7740 u94 94) u128 128),(R u107 Z558 107)⟩,⟨Z1430,(R Z4993 u76 76),Z1430,Z1430⟩,⟨Z2204,Z5569,Z2204,Z2204⟩,⟨Z2869,Z6871,Z2869,Z2869⟩⟩,⟨⟨Z959,(R Z4104 u76 76),Z7843,Z959⟩,⟨(R u127 Z1611 127),(R Z5208 u22 22),(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨(R u109 Z2363 109),Z5779,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3075,(R Z7237 u128 128),Z3075,Z3075⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3395,(R Z7522 u94 94),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1173,Z4496,Z1173,Z1173⟩,⟨Z1877,(R Z5333 u84 84),Z1877,Z1877⟩,⟨Z2649,Z6438,Z2649,Z2649⟩⟩,⟨⟨Z343,Z3619,(R Z7651 u128 128),Z343⟩,⟨(R u90 Z1341 90),(R Z4925 u76 76),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2054,(R Z5461 u22 22),Z2054,Z2054⟩,⟨Z2787,Z6810,Z2787,Z2787⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z3826,(R Z7770 u94 94),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1469,(R Z5012 u76 76),Z1469,Z1469⟩,⟨(R u107 Z2240 107),Z5667,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u49 Z2902 49),Z7083,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z995,Z4224,Z995,Z995⟩,⟨Z1632,Z5227,Z1632,Z1632⟩,⟨(R u49 Z2492 49),Z5809,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R Z3104 u128 128),Z7404,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3463,Z7542,(R u65 Z125 65)⟩,⟨Z1190,Z4558,Z1190,Z1190⟩,⟨(R u109 Z1918 109),(R Z5368 u84 84),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R Z2678 u84 84),(R (R Z6598 u94 94) u128 128),(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨(R u16 (R u8 Z370 8) 16),Z3680,Z7673,(R u16 (R u8 Z370 8) 16)⟩,⟨Z1368,(R (R Z4943 u76 76) u84 84),Z1368,Z1368⟩,⟨Z2076,(R Z5486 u22 22),Z2076,Z2076⟩,⟨(R u127 Z2827 127),Z6834,(R u127 Z2827 127),(R u127 Z2827 127)⟩⟩,⟨⟨(R (R Z774 u80 80) u111 111),Z3862,(R Z7787 u94 94),(R (R Z774 u80 80) u111 111)⟩,⟨(R Z1516 u94 94),(R Z5030 u76 76),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u107 Z2273 107),Z5711,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z2978,(R Z7128 u94 94),Z2978,Z2978⟩⟩,⟨⟨Z1042,(R Z4278 u84 84),Z1042,Z1042⟩,⟨(R (R Z1673 u94 94) u128 128),Z5260,(R (R Z1673 u94 94) u128 128),(R (R Z1673 u94 94) u128 128)⟩,⟨(R u113 Z2517 113),Z5844,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3173,(R Z7433 u128 128),Z3173,Z3173⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u127 (R Z3263 u111 111) 127),Z7463,(R u1 Z9 1)⟩,⟨Z1128,(R Z4342 u22 22),Z1128,Z1128⟩,⟨Z1781,Z5283,Z1781,Z1781⟩,⟨(R u113 Z2553 113),Z6007,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z194,Z3525,Z7593,Z194⟩,⟨(R u8 Z1221 8),Z4612,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u70 Z1988 70),(R Z5399 u84 84),(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨Z2748,Z6754,Z2748,Z2748⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z3738,Z7707,(R u90 (R u78 Z502 78) 90)⟩,⟨Z1408,(R Z4967 u76 76),Z1408,Z1408⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5544,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2854,Z6856,Z2854,Z2854⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4068 u76 76),Z7820,(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1597 u63 63),(R Z5194 u84 84),(R Z1597 u63 63),(R Z1597 u63 63)⟩,⟨(R u45 Z2331 45),Z5764,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u127 (R u107 Z3037 107) 127),Z7161,(R u127 (R u107 Z3037 107) 127),(R u127 (R u107 Z3037 107) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3324,Z7496,(R u65 Z34 65)⟩,⟨Z1157,Z4396,Z1157,Z1157⟩,⟨Z1859,Z5308,Z1859,Z1859⟩,⟨(R u113 Z2603 113),(R Z6366 u94 94),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),Z3583,Z7620,(R u78 (R u70 Z293 70) 78)⟩,⟨(R Z1276 u26 26),Z4696,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2038,(R Z5446 u22 22),Z2038,Z2038⟩,⟨Z2775,Z6796,Z2775,Z2775⟩⟩,⟨⟨(R u16 Z576 16),Z3800,Z7749,(R u16 Z576 16)⟩,⟨(R Z1434 u26 26),(R Z4997 u76 76),(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R u43 Z2222 43),Z5579,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2876,Z6875,Z2876,Z2876⟩⟩,⟨⟨Z980,(R Z4114 u76 76),(R Z7848 u128 128),Z980⟩,⟨Z1615,(R Z5213 u22 22),Z1615,Z1615⟩,⟨(R u45 (R u43 Z2393 43) 45),Z5784,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3080,(R Z7259 u94 94),Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3413,Z7527,(R u65 Z70 65)⟩,⟨Z1178,Z4516,Z1178,Z1178⟩,⟨Z1881,(R Z5337 u84 84),Z1881,Z1881⟩,⟨Z2653,(R Z6458 u94 94),Z2653,Z2653⟩⟩,⟨⟨(R Z347 u72 72),Z3635,(R Z7655 u94 94),(R Z347 u72 72)⟩,⟨(R u90 Z1348 90),(R Z4929 u76 76),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u8 Z2058 8),(R Z5468 u22 22),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2810,Z6819,Z2810,Z2810⟩⟩,⟨⟨(R u109 Z664 109),Z3830,(R Z7774 u94 94),(R u109 Z664 109)⟩,⟨Z1475,(R Z5016 u76 76),Z1475,Z1475⟩,⟨(R u43 Z2244 43),Z5678,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u113 Z2934 113),Z7087,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z999,Z4236,Z999,Z999⟩,⟨(R u16 Z1637 16),Z5232,(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u49 Z2505 49),Z5818,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u109 Z3137 109),Z7408,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3489,Z7553,(R u65 Z130 65)⟩,⟨Z1194,Z4566,Z1194,Z1194⟩,⟨Z1943,(R Z5375 u84 84),Z1943,Z1943⟩,⟨(R u49 Z2682 49),(R Z6669 u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u8 (R Z376 u6 6) 8),Z3686,Z7678,(R u8 (R Z376 u6 6) 8)⟩,⟨Z1377,(R (R Z4947 u76 76) u84 84),Z1377,Z1377⟩,⟨Z2081,(R Z5495 u22 22),Z2081,Z2081⟩,⟨(R u127 Z2833 127),Z6840,(R u127 Z2833 127),(R u127 Z2833 127)⟩⟩,⟨⟨(R u16 Z783 16),Z3873,(R Z7791 u94 94),(R u16 Z783 16)⟩,⟨(R (R Z1541 u22 22) u26 26),(R Z5034 u76 76),(R (R Z1541 u22 22) u26 26),(R (R Z1541 u22 22) u26 26)⟩,⟨(R u45 Z2299 45),Z5715,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u90 Z2985 90),(R Z7137 u94 94),(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩,⟨⟨(R Z1067 u22 22),(R Z4292 u84 84),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨(R (R (R Z1677 u80 80) u94 94) u128 128),Z5264,(R (R (R Z1677 u80 80) u94 94) u128 128),(R (R (R Z1677 u80 80) u94 94) u128 128)⟩,⟨(R u113 Z2521 113),Z5858,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3181,(R Z7444 u94 94),Z3181,Z3181⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3278,Z7476,(R u65 Z20 65)⟩,⟨(R u70 Z1137 70),(R Z4354 u22 22),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨(R u107 Z1818 107),Z5288,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2557 113),(R Z6134 u94 94),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3546,(R Z7599 u94 94),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1236,Z4632,Z1236,Z1236⟩,⟨Z2006,(R Z5406 u84 84),Z2006,Z2006⟩,⟨(R Z2759 u22 22),Z6781,(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨Z512,Z3760,(R Z7726 u128 128),Z512⟩,⟨Z1412,(R Z4971 u76 76),Z1412,Z1412⟩,⟨Z2175,Z5548,Z2175,Z2175⟩,⟨Z2858,(R Z6862 u128 128),Z2858,Z2858⟩⟩,⟨⟨(R Z906 u22 22),(R Z4082 u76 76),(R Z7832 u128 128),(R Z906 u22 22)⟩,⟨(R u127 Z1602 127),(R Z5199 u84 84),(R u127 Z1602 127),(R u127 Z1602 127)⟩,⟨(R u45 Z2337 45),Z5769,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3052,(R Z7166 u128 128),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3333,Z7504,(R u1 Z39 1)⟩,⟨Z1161,Z4408,Z1161,Z1161⟩,⟨Z1866,(R (R Z5317 u22 22) u84 84),Z1866,Z1866⟩,⟨(R u113 Z2616 113),Z6406,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u8 Z307 8),Z3599,Z7635,(R u8 Z307 8)⟩,⟨(R u90 Z1283 90),Z4704,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R Z2046 u111 111),(R Z5450 u22 22),(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨Z2779,Z6801,Z2779,Z2779⟩⟩,⟨⟨(R u16 Z584 16),Z3814,(R Z7758 u128 128),(R u16 Z584 16)⟩,⟨(R u90 Z1440 90),(R Z5002 u76 76),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u107 Z2228 107),Z5653,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2885,(R Z6880 u128 128),Z2885,Z2885⟩⟩,⟨⟨(R Z985 u84 84),(R Z4194 u22 22),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1619,(R Z5217 u22 22),Z1619,Z1619⟩,⟨Z2456,Z5792,Z2456,Z2456⟩,⟨Z3093,(R Z7286 u128 128),Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3420,(R Z7533 u94 94),(R u1 Z91 1)⟩,⟨Z1182,Z4536,Z1182,Z1182⟩,⟨Z1885,(R Z5354 u84 84),Z1885,Z1885⟩,⟨Z2662,Z6478,Z2662,Z2662⟩⟩,⟨⟨(R Z351 u72 72),Z3652,(R (R Z7659 u94 94) u128 128),(R Z351 u72 72)⟩,⟨(R (R u90 Z1355 90) u94 94),(R Z4933 u76 76),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨(R u8 Z2062 8),(R Z5475 u22 22),(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨(R u127 Z2815 127),Z6823,(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩,⟨⟨Z724,Z3845,(R Z7778 u94 94),Z724⟩,⟨Z1505,(R Z5021 u76 76),Z1505,Z1505⟩,⟨(R u43 Z2248 43),Z5694,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2958,Z7101,Z2958,Z2958⟩⟩,⟨⟨Z1003,(R Z4258 u84 84),Z1003,Z1003⟩,⟨(R u16 Z1641 16),Z5250,(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨(R u113 Z2509 113),Z5825,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R u127 (R u109 Z3145 109) 127),Z7415,(R u127 (R u109 Z3145 109) 127),(R u127 (R u109 Z3145 109) 127)⟩⟩⟩,⟨⟨⟨(R u8 Z152 8),Z3496,(R Z7560 u128 128),(R u8 Z152 8)⟩,⟨Z1199,Z4574,Z1199,Z1199⟩,⟨Z1960,(R Z5379 u84 84),Z1960,Z1960⟩,⟨(R u113 Z2708 113),Z6735,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3710,Z7682,(R u65 Z434 65)⟩,⟨Z1388,(R (R Z4952 u22 22) u76 76),Z1388,Z1388⟩,⟨Z2089,(R Z5500 u22 22),Z2089,Z2089⟩,⟨Z2842,Z6844,Z2842,Z2842⟩⟩,⟨⟨(R u16 Z787 16),Z3877,(R (R Z7796 u94 94) u128 128),(R u16 Z787 16)⟩,⟨Z1573,(R Z5040 u76 76),Z1573,Z1573⟩,⟨(R u109 Z2314 109),Z5738,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2989,(R Z7141 u94 94),Z2989,Z2989⟩⟩,⟨⟨Z1072,(R Z4300 u84 84),Z1072,Z1072⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5269,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2525 49),Z5866,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R (R Z3206 u94 94) u128 128),Z7451,(R (R Z3206 u94 94) u128 128),(R (R Z3206 u94 94) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3282,Z7481,(R u65 Z24 65)⟩,⟨Z1149,(R Z4362 u22 22),Z1149,Z1149⟩,⟨Z1837,Z5295,Z1837,Z1837⟩,⟨(R u49 Z2576 49),Z6298,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3557,(R (R Z7604 u94 94) u128 128),(R u65 Z231 65)⟩,⟨(R (R Z1250 u72 72) u84 84),Z4652,(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨Z2020,(R Z5412 u84 84),Z2020,Z2020⟩,⟨Z2764,Z6787,Z2764,Z2764⟩⟩,⟨⟨(R u107 Z551 107),Z3764,(R Z7735 u94 94),(R u107 Z551 107)⟩,⟨Z1420,(R Z4975 u76 76),Z1420,Z1420⟩,⟨Z2195,Z5561,Z2195,Z2195⟩,⟨Z2864,Z6867,Z2864,Z2864⟩⟩,⟨⟨Z936,(R Z4092 u76 76),Z7837,Z936⟩,⟨Z1606,(R Z5203 u84 84),Z1606,Z1606⟩,⟨(R u109 (R u78 Z2359 78) 109),Z5774,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3067,Z7196,Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3351,Z7508,(R u70 (R u65 Z62 65) 70)⟩,⟨Z1165,Z4470,Z1165,Z1165⟩,⟨Z1873,(R Z5329 u84 84),Z1873,Z1873⟩,⟨Z2645,Z6422,Z2645,Z2645⟩⟩,⟨⟨Z320,Z3606,(R Z7643 u94 94),Z320⟩,⟨Z1306,Z4724,Z1306,Z1306⟩,⟨Z2050,(R Z5456 u22 22),Z2050,Z2050⟩,⟨Z2783,(R Z6805 u128 128),Z2783,Z2783⟩⟩,⟨⟨(R u45 Z638 45),Z3821,(R Z7765 u128 128),(R u45 Z638 45)⟩,⟨(R (R Z1464 u76 76) u84 84),(R Z5006 u76 76),(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨(R u107 Z2233 107),Z5661,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R Z2890 u128 128),(R Z7073 u94 94),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨Z991,Z4212,Z991,Z991⟩,⟨(R u16 Z1628 16),Z5223,(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R (R (R Z2485 u80 80) u111 111) u128 128),Z5798,(R (R (R Z2485 u80 80) u111 111) u128 128),(R (R (R Z2485 u80 80) u111 111) u128 128)⟩,⟨(R Z3100 u128 128),Z7400,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3437,(R Z7537 u94 94),(R u65 Z115 65)⟩,⟨Z1186,Z4553,Z1186,Z1186⟩,⟨Z1889,(R Z5359 u84 84),Z1889,Z1889⟩,⟨Z2671,(R Z6586 u94 94),Z2671,Z2671⟩⟩,⟨⟨(R u8 Z360 8),Z3671,Z7663,(R u8 Z360 8)⟩,⟨Z1360,(R (R Z4938 u76 76) u84 84),Z1360,Z1360⟩,⟨Z2066,(R Z5479 u22 22),Z2066,Z2066⟩,⟨Z2820,(R Z6828 u128 128),Z2820,Z2820⟩⟩,⟨⟨Z764,Z3858,(R Z7783 u94 94),Z764⟩,⟨Z1510,(R Z5025 u76 76),Z1510,Z1510⟩,⟨(R u43 Z2252 43),Z5705,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R Z2972 u26 26),Z7114,(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨Z1007,(R Z4270 u84 84),Z1007,Z1007⟩,⟨(R u16 Z1645 16),Z5255,(R u16 Z1645 16),(R u16 Z1645 16)⟩,⟨(R u113 Z2513 113),Z5832,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3158,(R Z7425 u94 94),Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z161,Z3503,Z7570,Z161⟩,⟨(R u8 Z1207 8),Z4582,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R Z1967 u6 6),(R Z5385 u84 84),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨(R u113 Z2718 113),Z6740,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z455,Z3716,(R Z7687 u128 128),Z455⟩,⟨Z1394,(R (R Z4957 u22 22) u76 76),Z1394,Z1394⟩,⟨(R Z2098 u72 72),(R Z5506 u22 22),(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z2846,(R Z6848 u94 94),Z2846,Z2846⟩⟩,⟨⟨(R u16 (R u8 Z797 8) 16),Z3888,Z7804,(R u16 (R u8 Z797 8) 16)⟩,⟨Z1578,(R Z5045 u76 76),Z1578,Z1578⟩,⟨(R u109 Z2322 109),Z5755,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z2993,Z7146,Z2993,Z2993⟩⟩,⟨⟨Z1090,(R Z4308 u84 84),Z1090,Z1090⟩,⟨Z1754,Z5273,Z1754,Z1754⟩,⟨(R u49 Z2529 49),Z5978,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R (R Z3210 u94 94) u128 128),(R Z7455 u94 94),(R (R Z3210 u94 94) u128 128),(R (R Z3210 u94 94) u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R u127 (R Z3260 u111 111) 127) u128 128),(R (R Z7460 u94 94) u128 128),(R u1 Z5 1)⟩,⟨(R u70 Z1124 70),(R Z4334 u22 22),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z1778,Z5280,Z1778,Z1778⟩,⟨(R u113 Z2550 113),(R Z5994 u94 94),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3519,Z7584,(R (R Z191 u76 76) u84 84)⟩,⟨(R u8 Z1218 8),Z4600,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u70 Z1982 70),(R Z5392 u84 84),(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨Z2731,Z6745,Z2731,Z2731⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z3733,(R Z7700 u94 94),(R (R Z485 u14 14) u26 26)⟩,⟨Z1400,(R (R Z4962 u22 22) u76 76),Z1400,Z1400⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5537,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2851,(R Z6853 u94 94),Z2851,Z2851⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4060 u76 76) u84 84),(R Z7816 u128 128),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1589,(R Z5052 u76 76),Z1589,Z1589⟩,⟨(R u109 Z2327 109),Z5761,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u127 (R u107 Z3031 107) 127),Z7158,(R u127 (R u107 Z3031 107) 127),(R u127 (R u107 Z3031 107) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3318,(R Z7492 u94 94),(R u65 Z29 65)⟩,⟨Z1154,Z4388,Z1154,Z1154⟩,⟨Z1853,Z5304,Z1853,Z1853⟩,⟨(R u49 Z2590 49),Z6350,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),Z3577,Z7613,(R u78 (R u70 Z282 70) 78)⟩,⟨Z1266,Z4676,Z1266,Z1266⟩,⟨Z2029,(R Z5443 u22 22),Z2029,Z2029⟩,⟨Z2772,Z6793,Z2772,Z2772⟩⟩,⟨⟨(R Z559 u76 76),Z3794,Z7742,(R Z559 u76 76)⟩,⟨Z1431,(R Z4994 u76 76),Z1431,Z1431⟩,⟨Z2206,Z5572,Z2206,Z2206⟩,⟨Z2870,Z6872,Z2870,Z2870⟩⟩,⟨⟨Z960,(R Z4106 u76 76),Z7844,Z960⟩,⟨Z1612,(R Z5210 u22 22),Z1612,Z1612⟩,⟨(R u109 (R u78 Z2364 78) 109),Z5780,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3076,(R Z7248 u94 94),Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3397,Z7523,(R u70 (R u65 Z67 65) 70)⟩,⟨Z1175,Z4498,Z1175,Z1175⟩,⟨Z1878,(R Z5334 u84 84),Z1878,Z1878⟩,⟨Z2650,Z6442,Z2650,Z2650⟩⟩,⟨⟨Z344,Z3620,(R Z7652 u94 94),Z344⟩,⟨(R u90 Z1342 90),(R Z4926 u76 76),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2055,(R Z5464 u22 22),Z2055,Z2055⟩,⟨Z2797,Z6811,Z2797,Z2797⟩⟩,⟨⟨(R u109 Z657 109),Z3827,(R Z7771 u94 94),(R u109 Z657 109)⟩,⟨Z1470,(R Z5013 u76 76),Z1470,Z1470⟩,⟨(R (R u107 Z2241 107) u111 111),Z5668,(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨(R u113 Z2921 113),Z7084,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z996,Z4228,Z996,Z996⟩,⟨(R u16 Z1633 16),Z5229,(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u49 Z2495 49),Z5811,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3105,Z7405,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3464,(R Z7545 u128 128),(R u65 Z126 65)⟩,⟨Z1191,Z4560,Z1191,Z1191⟩,⟨(R u109 Z1930 109),(R Z5369 u84 84),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R Z2679 u84 84),(R (R Z6599 u94 94) u128 128),(R Z2679 u84 84),(R Z2679 u84 84)⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),Z3682,Z7674,(R u16 (R u8 Z371 8) 16)⟩,⟨Z1369,(R (R Z4944 u76 76) u84 84),Z1369,Z1369⟩,⟨Z2077,(R Z5489 u22 22),Z2077,Z2077⟩,⟨(R u127 Z2828 127),Z6837,(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨(R (R Z775 u80 80) u111 111),Z3863,(R Z7788 u94 94),(R (R Z775 u80 80) u111 111)⟩,⟨(R Z1517 u94 94),(R Z5031 u76 76),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u107 Z2274 107),Z5712,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u90 Z2979 90),Z7131,(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨(R Z1063 u22 22),(R Z4280 u84 84),(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨(R (R (R Z1674 u80 80) u94 94) u128 128),Z5261,(R (R (R Z1674 u80 80) u94 94) u128 128),(R (R (R Z1674 u80 80) u94 94) u128 128)⟩,⟨(R u113 Z2518 113),Z5850,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3174,(R Z7435 u94 94),Z3174,Z3174⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3275,(R Z7467 u128 128),(R u1 Z12 1)⟩,⟨(R u70 Z1131 70),(R Z4344 u22 22),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z1782,Z5285,Z1782,Z1782⟩,⟨(R u113 Z2554 113),Z6010,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3540,(R Z7596 u128 128),(R u1 Z206 1)⟩,⟨(R Z1223 u22 22),Z4616,(R Z1223 u22 22),(R Z1223 u22 22)⟩,⟨(R u70 Z1989 70),(R Z5403 u84 84),(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨Z2751,(R Z6755 u94 94),Z2751,Z2751⟩⟩,⟨⟨(R u78 Z503 78),Z3756,Z7708,(R u78 Z503 78)⟩,⟨Z1409,(R Z4968 u76 76),Z1409,Z1409⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5545,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2855,Z6857,Z2855,Z2855⟩⟩,⟨⟨Z883,(R Z4076 u76 76),(R Z7822 u128 128),Z883⟩,⟨Z1599,(R Z5196 u84 84),Z1599,Z1599⟩,⟨(R u45 Z2332 45),Z5765,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u107 Z3041 107),(R Z7162 u128 128),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨Z35,Z3326,Z7501,Z35⟩,⟨Z1158,Z4400,Z1158,Z1158⟩,⟨Z1862,Z5310,Z1862,Z1862⟩,⟨(R u113 Z2604 113),Z6378,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R (R u70 Z296 70) u72 72),Z3585,(R Z7622 u128 128),(R (R u70 Z296 70) u72 72)⟩,⟨(R Z1278 u26 26),Z4698,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2041,(R Z5447 u22 22),Z2041,Z2041⟩,⟨Z2776,(R Z6797 u94 94),Z2776,Z2776⟩⟩,⟨⟨(R u16 Z577 16),Z3810,(R Z7753 u128 128),(R u16 Z577 16)⟩,⟨(R Z1435 u26 26),(R Z4998 u76 76),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u43 Z2223 43),Z5581,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2878,Z6876,Z2878,Z2878⟩⟩,⟨⟨Z981,(R Z4116 u76 76),(R Z7850 u128 128),Z981⟩,⟨(R u127 Z1616 127),(R Z5214 u22 22),(R u127 Z1616 127),(R u127 Z1616 127)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z5786,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3082,(R Z7260 u94 94),Z3082,Z3082⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3415,Z7529,(R u65 Z71 65)⟩,⟨Z1179,Z4518,Z1179,Z1179⟩,⟨Z1882,(R Z5338 u84 84),Z1882,Z1882⟩,⟨Z2654,Z6462,Z2654,Z2654⟩⟩,⟨⟨(R Z348 u72 72),Z3637,(R Z7656 u94 94),(R Z348 u72 72)⟩,⟨(R u90 Z1349 90),(R Z4930 u76 76),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R u8 Z2059 8),(R Z5469 u22 22),(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨(R Z2811 u63 63),(R Z6820 u94 94),(R Z2811 u63 63),(R Z2811 u63 63)⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),Z3831,(R (R Z7775 u94 94) u128 128),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1477,(R Z5017 u76 76),Z1477,Z1477⟩,⟨(R u43 Z2245 43),Z5682,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u113 Z2937 113),Z7089,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z1000,Z4240,Z1000,Z1000⟩,⟨Z1638,Z5233,Z1638,Z1638⟩,⟨(R u113 Z2506 113),Z5819,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u109 Z3139 109),(R Z7410 u128 128),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨Z139,Z3491,Z7554,Z139⟩,⟨Z1196,Z4568,Z1196,Z1196⟩,⟨Z1944,(R Z5376 u84 84),Z1944,Z1944⟩,⟨(R u49 Z2688 49),(R Z6686 u128 128),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z406,Z3688,Z7679,Z406⟩,⟨Z1383,(R (R Z4948 u76 76) u84 84),Z1383,Z1383⟩,⟨Z2083,(R Z5496 u22 22),Z2083,Z2083⟩,⟨Z2836,Z6841,Z2836,Z2836⟩⟩,⟨⟨(R u16 Z784 16),Z3874,(R Z7792 u94 94),(R u16 Z784 16)⟩,⟨(R (R (R Z1544 u14 14) u22 22) u26 26),(R Z5036 u76 76),(R (R (R Z1544 u14 14) u22 22) u26 26),(R (R (R Z1544 u14 14) u22 22) u26 26)⟩,⟨(R u45 Z2306 45),Z5721,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2986,(R Z7138 u94 94),Z2986,Z2986⟩⟩,⟨⟨Z1068,(R Z4294 u84 84),Z1068,Z1068⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5265,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2522,Z5860,Z2522,Z2522⟩,⟨Z3182,Z7445,Z3182,Z3182⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3279,(R Z7478 u128 128),(R u65 Z21 65)⟩,⟨(R u70 Z1140 70),(R Z4356 u22 22),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R u107 Z1819 107),Z5290,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2558 113),(R Z6165 u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3547,(R Z7600 u94 94),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1242,Z4636,Z1242,Z1242⟩,⟨Z2012,(R Z5408 u84 84),Z2012,Z2012⟩,⟨(R Z2760 u22 22),Z6783,(R Z2760 u22 22),(R Z2760 u22 22)⟩⟩,⟨⟨(R u43 Z519 43),Z3761,Z7728,(R u43 Z519 43)⟩,⟨Z1413,(R Z4972 u76 76),Z1413,Z1413⟩,⟨Z2176,Z5549,Z2176,Z2176⟩,⟨Z2859,Z6863,Z2859,Z2859⟩⟩,⟨⟨(R (R Z908 u22 22) u26 26),(R Z4084 u76 76),Z7833,(R (R Z908 u22 22) u26 26)⟩,⟨Z1603,(R Z5200 u84 84),Z1603,Z1603⟩,⟨(R u109 Z2356 109),Z5770,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3061,Z7168,Z3061,Z3061⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3335,Z7505,(R u1 Z43 1)⟩,⟨Z1162,Z4412,Z1162,Z1162⟩,⟨Z1867,(R (R Z5322 u22 22) u84 84),Z1867,Z1867⟩,⟨(R u113 Z2617 113),Z6410,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u8 Z308 8),Z3601,Z7638,(R u8 Z308 8)⟩,⟨(R u90 Z1284 90),Z4712,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R Z2047 u111 111),(R Z5451 u22 22),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨Z2780,Z6802,Z2780,Z2780⟩⟩,⟨⟨Z589,Z3817,Z7759,Z589⟩,⟨(R u90 Z1443 90),(R Z5003 u76 76),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u107 Z2229 107),Z5658,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R Z2887 u128 128),(R Z6883 u128 128),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R Z986 u84 84),(R Z4196 u22 22),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1625,(R Z5218 u22 22),Z1625,Z1625⟩,⟨(R (R Z2482 u111 111) u128 128),Z5793,(R (R Z2482 u111 111) u128 128),(R (R Z2482 u111 111) u128 128)⟩,⟨Z3094,(R Z7292 u128 128),Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3433,(R Z7534 u94 94),(R u1 Z100 1)⟩,⟨Z1183,Z4544,Z1183,Z1183⟩,⟨Z1886,(R Z5356 u84 84),Z1886,Z1886⟩,⟨Z2665,(R Z6534 u94 94),Z2665,Z2665⟩⟩,⟨⟨Z352,Z3653,Z7660,Z352⟩,⟨(R (R u90 Z1356 90) u94 94),(R Z4934 u76 76),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨Z2063,(R Z5476 u22 22),Z2063,Z2063⟩,⟨Z2817,Z6824,Z2817,Z2817⟩⟩,⟨⟨(R u16 Z729 16),Z3847,(R Z7779 u94 94),(R u16 Z729 16)⟩,⟨Z1506,(R Z5022 u76 76),Z1506,Z1506⟩,⟨(R u43 Z2249 43),Z5698,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R Z2968 u26 26),(R Z7109 u94 94),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨Z1004,(R Z4260 u84 84),Z1004,Z1004⟩,⟨(R u16 Z1642 16),Z5252,(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R u113 Z2510 113),Z5828,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R u127 (R u109 Z3147 109) 127),Z7417,(R u127 (R u109 Z3147 109) 127),(R u127 (R u109 Z3147 109) 127)⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3498,Z7562,(R u8 Z158 8)⟩,⟨Z1200,Z4576,Z1200,Z1200⟩,⟨Z1964,(R Z5380 u84 84),Z1964,Z1964⟩,⟨(R u113 Z2712 113),Z6736,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3712,Z7683,(R u65 Z440 65)⟩,⟨Z1391,(R (R Z4954 u22 22) u76 76),Z1391,Z1391⟩,⟨Z2092,(R Z5501 u22 22),Z2092,Z2092⟩,⟨Z2843,Z6845,Z2843,Z2843⟩⟩,⟨⟨(R u16 (R u8 Z794 8) 16),Z3878,Z7797,(R u16 (R u8 Z794 8) 16)⟩,⟨Z1574,(R Z5042 u76 76),Z1574,Z1574⟩,⟨(R u109 Z2315 109),Z5744,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u90 Z2990 90),(R Z7142 u94 94),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨Z1077,(R Z4302 u84 84),Z1077,Z1077⟩,⟨Z1731,Z5270,Z1731,Z1731⟩,⟨(R u49 Z2526 49),Z5869,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R (R Z3207 u94 94) u128 128),(R Z7452 u128 128),(R (R Z3207 u94 94) u128 128),(R (R Z3207 u94 94) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3283,(R Z7482 u128 128),(R u65 Z25 65)⟩,⟨Z1150,(R Z4364 u22 22),Z1150,Z1150⟩,⟨Z1840,Z5298,Z1840,Z1840⟩,⟨(R u49 Z2577 49),Z6302,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3559,Z7607,(R u65 Z232 65)⟩,⟨(R Z1251 u72 72),Z4656,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2021,(R Z5413 u84 84),Z2021,Z2021⟩,⟨Z2768,Z6788,Z2768,Z2768⟩⟩,⟨⟨(R u107 Z554 107),Z3765,(R Z7736 u94 94),(R u107 Z554 107)⟩,⟨Z1421,(R Z4976 u76 76),Z1421,Z1421⟩,⟨Z2201,Z5562,Z2201,Z2201⟩,⟨Z2865,(R Z6868 u128 128),Z2865,Z2865⟩⟩,⟨⟨Z941,(R Z4096 u76 76),(R Z7839 u128 128),Z941⟩,⟨(R u127 Z1607 127),(R Z5204 u84 84),(R u127 Z1607 127),(R u127 Z1607 127)⟩,⟨(R u109 Z2360 109),Z5775,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3070,(R Z7206 u94 94),Z3070,Z3070⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3357,(R Z7511 u128 128),(R u65 Z63 65)⟩,⟨Z1166,Z4472,Z1166,Z1166⟩,⟨Z1874,(R Z5330 u84 84),Z1874,Z1874⟩,⟨Z2646,Z6426,Z2646,Z2646⟩⟩,⟨⟨Z340,Z3608,Z7644,Z340⟩,⟨(R u90 Z1335 90),(R (R Z4921 u76 76) u84 84),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2051,(R Z5457 u22 22),Z2051,Z2051⟩,⟨Z2784,Z6806,Z2784,Z2784⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z3822,(R Z7767 u128 128),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1466,(R Z5007 u76 76),Z1466,Z1466⟩,⟨(R u107 Z2234 107),Z5663,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R Z2891 u128 128),Z7074,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨Z992,Z4214,Z992,Z992⟩,⟨Z1629,Z5224,Z1629,Z1629⟩,⟨(R (R (R Z2486 u80 80) u111 111) u128 128),Z5802,(R (R (R Z2486 u80 80) u111 111) u128 128),(R (R (R Z2486 u80 80) u111 111) u128 128)⟩,⟨(R Z3101 u128 128),Z7401,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3439,(R (R Z7538 u94 94) u128 128),(R u65 Z116 65)⟩,⟨Z1187,Z4554,Z1187,Z1187⟩,⟨Z1890,(R Z5360 u84 84),Z1890,Z1890⟩,⟨Z2675,(R Z6590 u94 94),Z2675,Z2675⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),Z3672,Z7667,(R u16 (R u8 Z361 8) 16)⟩,⟨Z1361,(R (R Z4940 u76 76) u84 84),Z1361,Z1361⟩,⟨(R u8 Z2067 8),(R Z5483 u22 22),(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨(R u127 Z2821 127),Z6829,(R u127 Z2821 127),(R u127 Z2821 127)⟩⟩,⟨⟨Z767,Z3859,(R Z7784 u94 94),Z767⟩,⟨(R Z1513 u94 94),(R Z5026 u76 76),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u107 Z2269 107),Z5708,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2973,Z7116,Z2973,Z2973⟩⟩,⟨⟨Z1008,(R Z4272 u84 84),Z1008,Z1008⟩,⟨Z1647,Z5256,Z1647,Z1647⟩,⟨(R u113 Z2514 113),Z5833,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3167,Z7426,Z3167,Z3167⟩⟩⟩,⟨⟨⟨Z165,Z3505,Z7572,Z165⟩,⟨Z1208,Z4584,Z1208,Z1208⟩,⟨(R Z1969 u6 6),(R Z5386 u84 84),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨(R u113 Z2719 113),Z6741,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z459,Z3718,Z7693,Z459⟩,⟨Z1395,(R (R Z4958 u22 22) u76 76),Z1395,Z1395⟩,⟨(R Z2099 u72 72),Z5521,(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨Z2847,(R Z6849 u94 94),Z2847,Z2847⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z3892,Z7805,(R u49 (R u1 Z840 1) 49)⟩,⟨Z1580,(R Z5047 u76 76),Z1580,Z1580⟩,⟨(R u109 Z2323 109),Z5756,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z2999,(R Z7151 u128 128),Z2999,Z2999⟩⟩,⟨⟨Z1091,(R Z4322 u22 22),Z1091,Z1091⟩,⟨Z1755,Z5274,Z1755,Z1755⟩,⟨(R u49 Z2530 49),Z5982,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R u127 Z3250 127),(R Z7456 u94 94),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R u127 (R Z3261 u111 111) 127) u128 128),Z7461,(R u1 Z7 1)⟩,⟨Z1125,(R Z4336 u22 22),Z1125,Z1125⟩,⟨Z1779,Z5281,Z1779,Z1779⟩,⟨(R u113 Z2551 113),Z6005,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z3521,(R Z7587 u128 128),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1219,Z4604,Z1219,Z1219⟩,⟨(R u70 Z1985 70),(R Z5393 u84 84),(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨Z2734,Z6746,Z2734,Z2734⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z3735,(R Z7701 u94 94),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1403,(R (R Z4963 u22 22) u76 76),Z1403,Z1403⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5542,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2852,(R Z6854 u94 94),Z2852,Z2852⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4062 u22 22) u76 76),Z7818,(R u113 (R u65 Z872 65) 113)⟩,⟨Z1593,(R Z5054 u76 76),Z1593,Z1593⟩,⟨(R (R u109 Z2328 109) u111 111),Z5762,(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,⟨(R u107 Z3033 107),Z7159,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3320,Z7493,(R u65 Z30 65)⟩,⟨Z1155,Z4390,Z1155,Z1155⟩,⟨Z1856,Z5305,Z1856,Z1856⟩,⟨(R u49 Z2591 49),Z6354,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),Z3578,Z7618,(R u78 (R u70 Z290 70) 78)⟩,⟨Z1267,Z4680,Z1267,Z1267⟩,⟨Z2032,(R Z5444 u22 22),Z2032,Z2032⟩,⟨Z2773,Z6794,Z2773,Z2773⟩⟩,⟨⟨Z568,Z3795,Z7744,Z568⟩,⟨Z1432,(R Z4995 u76 76),Z1432,Z1432⟩,⟨(R u43 Z2213 43),Z5577,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2872,(R Z6873 u128 128),Z2872,Z2872⟩⟩,⟨⟨Z962,(R Z4108 u76 76),(R Z7845 u128 128),Z962⟩,⟨(R u127 Z1613 127),(R Z5211 u22 22),(R u127 Z1613 127),(R u127 Z1613 127)⟩,⟨(R u109 (R u78 Z2365 78) 109),Z5781,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨Z3077,(R Z7257 u94 94),Z3077,Z3077⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3399,Z7525,(R u70 (R u65 Z68 65) 70)⟩,⟨Z1176,Z4500,Z1176,Z1176⟩,⟨Z1879,(R Z5335 u84 84),Z1879,Z1879⟩,⟨Z2651,(R Z6446 u128 128),Z2651,Z2651⟩⟩,⟨⟨Z345,Z3632,(R Z7653 u94 94),Z345⟩,⟨(R u90 Z1343 90),(R Z4927 u76 76),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u8 Z2056 8),(R Z5465 u22 22),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨(R Z2808 u63 63),Z6812,(R Z2808 u63 63),(R Z2808 u63 63)⟩⟩,⟨⟨(R u109 Z659 109),Z3828,(R Z7772 u94 94),(R u109 Z659 109)⟩,⟨Z1471,(R Z5014 u76 76),Z1471,Z1471⟩,⟨Z2242,Z5669,Z2242,Z2242⟩,⟨(R u113 Z2924 113),Z7085,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z997,Z4232,Z997,Z997⟩,⟨Z1634,Z5230,Z1634,Z1634⟩,⟨(R u49 Z2496 49),Z5812,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R u45 Z3115 45),Z7406,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3465,Z7547,(R u65 Z127 65)⟩,⟨Z1192,Z4562,Z1192,Z1192⟩,⟨(R u109 Z1931 109),(R Z5373 u84 84),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z2680 u84 84),(R Z6625 u128 128),(R Z2680 u84 84),(R Z2680 u84 84)⟩⟩,⟨⟨(R u8 Z372 8),Z3683,Z7675,(R u8 Z372 8)⟩,⟨Z1371,(R (R Z4945 u76 76) u84 84),Z1371,Z1371⟩,⟨Z2078,(R Z5491 u22 22),Z2078,Z2078⟩,⟨(R u127 Z2830 127),(R Z6838 u128 128),(R u127 Z2830 127),(R u127 Z2830 127)⟩⟩,⟨⟨(R Z776 u111 111),Z3866,(R Z7789 u94 94),(R Z776 u111 111)⟩,⟨Z1523,(R Z5032 u76 76),Z1523,Z1523⟩,⟨(R u107 Z2276 107),Z5713,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u90 Z2982 90),Z7133,(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨(R Z1064 u22 22),(R Z4284 u84 84),(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨(R (R (R Z1675 u80 80) u94 94) u128 128),Z5262,(R (R (R Z1675 u80 80) u94 94) u128 128),(R (R (R Z1675 u80 80) u94 94) u128 128)⟩,⟨(R u113 Z2519 113),Z5853,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3176,Z7436,Z3176,Z3176⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3276,Z7474,(R u1 Z18 1)⟩,⟨(R u70 Z1133 70),(R Z4350 u22 22),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨(R u43 Z1789 43),Z5286,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2555 113),(R Z6026 u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3543,(R Z7597 u94 94),(R u1 Z211 1)⟩,⟨Z1229,Z4624,Z1229,Z1229⟩,⟨Z1990,(R Z5404 u84 84),Z1990,Z1990⟩,⟨(R Z2756 u22 22),Z6758,(R Z2756 u22 22),(R Z2756 u22 22)⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z3758,(R Z7711 u128 128),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1410,(R Z4969 u76 76),Z1410,Z1410⟩,⟨Z2155,Z5546,Z2155,Z2155⟩,⟨Z2856,Z6858,Z2856,Z2856⟩⟩,⟨⟨(R (R Z904 u22 22) u26 26),(R Z4078 u76 76),Z7825,(R (R Z904 u22 22) u26 26)⟩,⟨Z1600,(R Z5197 u84 84),Z1600,Z1600⟩,⟨(R u45 Z2334 45),Z5766,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u127 (R u107 Z3042 107) 127),Z7164,(R u127 (R u107 Z3042 107) 127),(R u127 (R u107 Z3042 107) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3327,Z7502,(R u1 Z37 1)⟩,⟨Z1159,Z4402,Z1159,Z1159⟩,⟨Z1863,(R (R Z5313 u22 22) u84 84),Z1863,Z1863⟩,⟨(R u113 Z2605 113),Z6394,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z300,Z3586,Z7628,Z300⟩,⟨(R Z1279 u26 26),Z4700,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R Z2043 u111 111),(R Z5448 u22 22),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨Z2777,Z6798,Z2777,Z2777⟩⟩,⟨⟨Z579,Z3811,Z7754,Z579⟩,⟨(R Z1436 u26 26),(R Z4999 u76 76),(R Z1436 u26 26),(R Z1436 u26 26)⟩,⟨(R u43 Z2225 43),Z5582,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2879,(R Z6877 u128 128),Z2879,Z2879⟩⟩,⟨⟨(R Z983 u84 84),(R Z4190 u84 84),(R Z7851 u128 128),(R Z983 u84 84)⟩,⟨(R u127 Z1617 127),(R Z5215 u22 22),(R u127 Z1617 127),(R u127 Z1617 127)⟩,⟨Z2435,Z5789,Z2435,Z2435⟩,⟨Z3087,(R Z7261 u94 94),Z3087,Z3087⟩⟩⟩,⟨⟨⟨Z88,Z3417,(R Z7531 u94 94),Z88⟩,⟨Z1180,Z4528,Z1180,Z1180⟩,⟨Z1883,(R Z5352 u84 84),Z1883,Z1883⟩,⟨Z2659,Z6470,Z2659,Z2659⟩⟩,⟨⟨(R Z349 u72 72),Z3639,(R Z7657 u94 94),(R Z349 u72 72)⟩,⟨(R u90 Z1353 90),(R Z4931 u76 76),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2060,(R Z5470 u22 22),Z2060,Z2060⟩,⟨(R Z2812 u63 63),Z6821,(R Z2812 u63 63),(R Z2812 u63 63)⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),Z3842,(R Z7776 u94 94),(R u78 (R u70 Z715 70) 78)⟩,⟨Z1503,(R Z5018 u76 76),Z1503,Z1503⟩,⟨(R u43 Z2246 43),Z5684,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z2942,(R Z7094 u128 128),Z2942,Z2942⟩⟩,⟨⟨Z1001,Z4244,Z1001,Z1001⟩,⟨(R u16 Z1639 16),Z5247,(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R u113 Z2507 113),Z5820,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u109 Z3141 109),Z7412,(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩⟩,⟨⟨⟨Z141,Z3493,(R Z7556 u128 128),Z141⟩,⟨Z1197,Z4570,Z1197,Z1197⟩,⟨Z1949,(R Z5377 u84 84),Z1949,Z1949⟩,⟨(R u49 Z2694 49),Z6733,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3707,Z7680,(R u1 Z408 1)⟩,⟨Z1385,(R (R Z4949 u76 76) u84 84),Z1385,Z1385⟩,⟨Z2086,(R Z5497 u22 22),Z2086,Z2086⟩,⟨Z2840,Z6842,Z2840,Z2840⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),Z3875,(R (R Z7793 u94 94) u128 128),(R u16 (R u8 Z785 8) 16)⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),(R Z5037 u76 76),(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,⟨(R u45 Z2309 45),Z5727,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u90 Z2987 90),(R Z7139 u94 94),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨Z1070,(R Z4296 u84 84),Z1070,Z1070⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5266,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2523 49),Z5863,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3184,Z7447,Z3184,Z3184⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3280,Z7479,(R u65 Z22 65)⟩,⟨(R Z1143 u94 94),(R Z4358 u22 22),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R u107 Z1827 107),Z5292,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2574,Z6182,Z2574,Z2574⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3553,(R Z7601 u94 94),(R u70 (R u65 Z226 65) 70)⟩,⟨(R (R Z1248 u72 72) u84 84),Z4640,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨Z2017,(R Z5409 u84 84),Z2017,Z2017⟩,⟨Z2762,(R Z6784 u94 94),Z2762,Z2762⟩⟩,⟨⟨(R u43 Z522 43),Z3762,(R Z7733 u94 94),(R u43 Z522 43)⟩,⟨Z1418,(R Z4973 u76 76),Z1418,Z1418⟩,⟨Z2177,Z5554,Z2177,Z2177⟩,⟨Z2860,Z6864,Z2860,Z2860⟩⟩,⟨⟨(R u90 Z927 90),(R Z4086 u76 76),Z7834,(R u90 Z927 90)⟩,⟨Z1604,(R Z5201 u84 84),Z1604,Z1604⟩,⟨(R u109 Z2357 109),Z5771,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3063,(R Z7172 u128 128),Z3063,Z3063⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3337,Z7506,(R u1 Z44 1)⟩,⟨Z1163,Z4414,Z1163,Z1163⟩,⟨Z1869,(R (R Z5323 u22 22) u84 84),Z1869,Z1869⟩,⟨Z2626,(R Z6414 u94 94),Z2626,Z2626⟩⟩,⟨⟨(R u8 Z309 8),Z3602,Z7639,(R u8 Z309 8)⟩,⟨(R u90 Z1286 90),Z4714,(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R Z2048 u111 111),(R Z5452 u22 22),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨Z2781,Z6803,Z2781,Z2781⟩⟩,⟨⟨Z618,Z3818,(R Z7762 u128 128),Z618⟩,⟨Z1446,(R Z5004 u76 76),Z1446,Z1446⟩,⟨(R u107 Z2230 107),Z5659,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R Z2888 u128 128),(R Z7044 u94 94),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨Z988,Z4206,Z988,Z988⟩,⟨Z1626,(R Z5219 u22 22),Z1626,Z1626⟩,⟨(R (R Z2483 u80 80) u111 111),Z5794,(R (R Z2483 u80 80) u111 111),(R (R Z2483 u80 80) u111 111)⟩,⟨Z3098,Z7398,Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3434,(R Z7535 u94 94),(R u1 Z102 1)⟩,⟨Z1184,Z4546,Z1184,Z1184⟩,⟨Z1887,(R Z5357 u84 84),Z1887,Z1887⟩,⟨Z2666,(R Z6574 u94 94),Z2666,Z2666⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z3654,Z7661,(R u16 (R u8 Z358 8) 16)⟩,⟨(R (R u90 Z1358 90) u94 94),(R Z4935 u76 76),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u8 Z2064 8),(R Z5477 u22 22),(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨(R u127 Z2818 127),Z6825,(R u127 Z2818 127),(R u127 Z2818 127)⟩⟩,⟨⟨(R u16 Z732 16),Z3848,(R (R Z7781 u94 94) u128 128),(R u16 Z732 16)⟩,⟨Z1507,(R Z5023 u76 76),Z1507,Z1507⟩,⟨(R u43 Z2250 43),Z5699,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R Z2970 u26 26),Z7110,(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨Z1005,(R Z4266 u84 84),Z1005,Z1005⟩,⟨Z1643,Z5253,Z1643,Z1643⟩,⟨(R u113 Z2511 113),Z5829,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u109 Z3150 109),Z7423,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3500,Z7567,(R u8 Z159 8)⟩,⟨Z1201,Z4578,Z1201,Z1201⟩,⟨(R Z1965 u6 6),(R Z5382 u84 84),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨(R u113 Z2713 113),Z6738,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3713,(R Z7684 u128 128),(R u65 Z446 65)⟩,⟨Z1392,(R (R Z4955 u22 22) u76 76),Z1392,Z1392⟩,⟨Z2096,(R Z5503 u22 22),Z2096,Z2096⟩,⟨Z2844,Z6846,Z2844,Z2844⟩⟩,⟨⟨(R u16 (R u8 Z795 8) 16),Z3879,Z7798,(R u16 (R u8 Z795 8) 16)⟩,⟨Z1575,(R Z5043 u76 76),Z1575,Z1575⟩,⟨(R u109 Z2316 109),Z5753,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u90 Z2991 90),(R Z7143 u94 94),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨Z1083,(R Z4304 u84 84),Z1083,Z1083⟩,⟨Z1742,Z5271,Z1742,Z1742⟩,⟨(R u49 Z2527 49),Z5903,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R (R Z3208 u94 94) u128 128),(R Z7453 u94 94),(R (R Z3208 u94 94) u128 128),(R (R Z3208 u94 94) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3284,Z7483,(R u65 Z26 65)⟩,⟨Z1151,Z4378,Z1151,Z1151⟩,⟨Z1849,Z5299,Z1849,Z1849⟩,⟨(R u49 Z2578 49),(R Z6314 u94 94),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3572,Z7608,(R u65 Z233 65)⟩,⟨(R (R Z1252 u72 72) u84 84),Z4660,(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨Z2022,(R Z5415 u84 84),Z2022,Z2022⟩,⟨Z2769,Z6789,Z2769,Z2769⟩⟩,⟨⟨(R u107 Z556 107),Z3769,(R Z7737 u94 94),(R u107 Z556 107)⟩,⟨Z1422,(R Z4977 u76 76),Z1422,Z1422⟩,⟨Z2202,Z5567,Z2202,Z2202⟩,⟨Z2866,Z6869,Z2866,Z2866⟩⟩,⟨⟨Z957,(R Z4100 u76 76),(R Z7841 u128 128),Z957⟩,⟨(R u127 Z1608 127),(R Z5205 u84 84),(R u127 Z1608 127),(R u127 Z1608 127)⟩,⟨(R u109 Z2361 109),Z5776,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3073,(R Z7229 u94 94),Z3073,Z3073⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3392,(R Z7513 u94 94),(R u65 Z64 65)⟩,⟨Z1167,Z4480,Z1167,Z1167⟩,⟨Z1875,(R Z5331 u84 84),Z1875,Z1875⟩,⟨Z2647,Z6430,Z2647,Z2647⟩⟩,⟨⟨Z341,Z3613,Z7647,Z341⟩,⟨(R u90 Z1336 90),(R (R Z4922 u22 22) u76 76),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2052,(R Z5459 u22 22),Z2052,Z2052⟩,⟨Z2785,Z6808,Z2785,Z2785⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z3823,(R Z7768 u128 128),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1467,(R Z5009 u76 76),Z1467,Z1467⟩,⟨(R u107 Z2238 107),Z5664,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R Z2892 u128 128),Z7076,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨Z993,Z4216,Z993,Z993⟩,⟨Z1630,Z5225,Z1630,Z1630⟩,⟨(R u49 Z2490 49),Z5803,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3102,(R Z7402 u94 94),Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3460,Z7540,(R u65 Z117 65)⟩,⟨Z1188,Z4555,Z1188,Z1188⟩,⟨(R u45 Z1892 45),(R Z5361 u84 84),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R Z2676 u84 84),(R Z6594 u94 94),(R Z2676 u84 84),(R Z2676 u84 84)⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),Z3675,Z7668,(R u16 (R u8 Z362 8) 16)⟩,⟨Z1362,(R (R Z4941 u76 76) u84 84),Z1362,Z1362⟩,⟨(R u8 Z2068 8),(R Z5484 u22 22),(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨(R u127 Z2822 127),(R Z6830 u94 94),(R u127 Z2822 127),(R u127 Z2822 127)⟩⟩,⟨⟨(R (R Z772 u80 80) u111 111),Z3860,(R Z7785 u94 94),(R (R Z772 u80 80) u111 111)⟩,⟨(R Z1514 u94 94),(R Z5027 u76 76),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u107 Z2270 107),Z5709,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2975,(R Z7117 u128 128),Z2975,Z2975⟩⟩,⟨⟨Z1009,(R Z4274 u84 84),Z1009,Z1009⟩,⟨Z1656,Z5258,Z1656,Z1656⟩,⟨(R u113 Z2515 113),Z5835,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3169,Z7428,Z3169,Z3169⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3506,Z7574,(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R u8 Z1209 8),Z4590,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u70 Z1973 70),(R Z5387 u84 84),(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨(R u113 Z2720 113),Z6742,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z3719,(R Z7696 u128 128),(R (R Z480 u14 14) u26 26)⟩,⟨Z1397,(R (R Z4959 u22 22) u76 76),Z1397,Z1397⟩,⟨(R Z2100 u72 72),Z5522,(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2848,(R Z6850 u94 94),Z2848,Z2848⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4054 u76 76),(R Z7807 u128 128),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1583,(R Z5048 u76 76),Z1583,Z1583⟩,⟨(R u109 Z2324 109),Z5757,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u43 Z3009 43),Z7152,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z1093,(R Z4324 u22 22),Z1093,Z1093⟩,⟨Z1756,Z5275,Z1756,Z1756⟩,⟨(R u49 Z2531 49),Z5989,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨(R u127 Z3252 127),(R Z7457 u94 94),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38358 ok38358)
